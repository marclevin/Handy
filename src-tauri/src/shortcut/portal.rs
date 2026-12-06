//! XDG Desktop Portal `GlobalShortcuts` backend (Linux / Wayland).
//!
//! Wayland compositors don't let clients grab keys, so neither the Tauri
//! global-shortcut plugin (XGrabKey) nor handy-keys (rdev/X11) can see hotkeys
//! there. The `org.freedesktop.portal.GlobalShortcuts` portal is the standard
//! way for an app to ask the compositor for a shortcut, and it reports both
//! `Activated` (press) and `Deactivated` (release), so push-to-talk and
//! hold-or-toggle work exactly as on macOS/Windows.
//!
//! GNOME (48+) only grants the portal to apps it can identify. A
//! non-sandboxed app has no app id, so we first call
//! `org.freedesktop.host.portal.Registry.Register` with the id of Handy's
//! installed `.desktop` file. GNOME then shows a one-time dialog to confirm the
//! shortcut and remembers the choice.
//!
//! This backend transparently replaces the Tauri implementation when running
//! in a Wayland session ("Global Shortcut" in the settings), so no settings
//! migration is needed. Bindings keep Handy's own format (`ctrl+alt+space`);
//! they are converted to the portal's trigger format when bound.
//!
//! Set `HANDY_NO_PORTAL_SHORTCUTS=1` to disable it.

use log::{debug, error, info, warn};
use std::collections::{BTreeMap, HashMap};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, Sender};
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant};
use tauri::AppHandle;
use zbus::blocking::{Connection, MessageIterator};
use zbus::message::Type as MessageType;
use zbus::zvariant::{ObjectPath, OwnedValue, Value};
use zbus::MatchRule;

use crate::settings::ShortcutBinding;

use super::handler::handle_shortcut_event;

const PORTAL_DEST: &str = "org.freedesktop.portal.Desktop";
const PORTAL_PATH: &str = "/org/freedesktop/portal/desktop";
const GS_IFACE: &str = "org.freedesktop.portal.GlobalShortcuts";
const REGISTRY_IFACE: &str = "org.freedesktop.host.portal.Registry";
const REQUEST_IFACE: &str = "org.freedesktop.portal.Request";
const SESSION_IFACE: &str = "org.freedesktop.portal.Session";

/// Rebinding closes and recreates the portal session, so coalesce bursts of
/// register/unregister calls (startup, implementation switches, suspending
/// bindings while the user records a new shortcut).
const REBIND_DEBOUNCE: Duration = Duration::from_millis(250);

/// One wanted shortcut: the Handy binding id and its Handy-format accelerator.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Wanted {
    binding_id: String,
    name: String,
    accelerator: String,
    trigger: String,
}

struct PortalState {
    conn: Connection,
    /// Desired shortcuts keyed by binding id.
    wanted: Mutex<BTreeMap<String, Wanted>>,
    /// Shortcuts bound in the current session, keyed by portal shortcut id.
    bound: Mutex<HashMap<String, Wanted>>,
    /// Portal shortcut ids currently held down, with hold tracking.
    pressed: Mutex<HashMap<String, Hold>>,
    /// When each shortcut was last released (to drop late key repeats).
    released_at: Mutex<HashMap<String, Instant>>,
    session: Mutex<Option<String>>,
    rebind_tx: Mutex<Sender<()>>,
}

static STATE: OnceLock<Option<PortalState>> = OnceLock::new();
static TOKEN_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Whether the portal backend is in use. Initializes it on first call.
pub fn ensure_active(app: &AppHandle) -> bool {
    STATE
        .get_or_init(|| match init(app) {
            Ok(state) => Some(state),
            Err(e) => {
                if !e.is_empty() {
                    warn!("GlobalShortcuts portal unavailable, using Tauri shortcuts: {e}");
                }
                None
            }
        })
        .is_some()
}

fn state() -> Option<&'static PortalState> {
    STATE.get().and_then(|s| s.as_ref())
}

fn init(app: &AppHandle) -> Result<PortalState, String> {
    if crate::utils::env_flag_enabled("HANDY_NO_PORTAL_SHORTCUTS") {
        info!("Portal shortcuts disabled by HANDY_NO_PORTAL_SHORTCUTS");
        return Err(String::new());
    }
    if !crate::utils::is_wayland() {
        return Err(String::new());
    }

    let conn = Connection::session().map_err(|e| format!("session bus: {e}"))?;
    register_host_app(&conn);

    let version: u32 = conn
        .call_method(
            Some(PORTAL_DEST),
            PORTAL_PATH,
            Some("org.freedesktop.DBus.Properties"),
            "Get",
            &(GS_IFACE, "version"),
        )
        .and_then(|reply| reply.body().deserialize::<OwnedValue>())
        .map_err(|e| format!("GlobalShortcuts interface missing: {e}"))
        .and_then(|v| u32::try_from(v).map_err(|e| format!("bad version: {e}")))?;
    info!("Using XDG GlobalShortcuts portal (v{version}) for keyboard shortcuts");

    let (tx, rx) = mpsc::channel();
    let state = PortalState {
        conn: conn.clone(),
        wanted: Mutex::new(BTreeMap::new()),
        bound: Mutex::new(HashMap::new()),
        pressed: Mutex::new(HashMap::new()),
        released_at: Mutex::new(HashMap::new()),
        session: Mutex::new(None),
        rebind_tx: Mutex::new(tx),
    };

    // Signal listener: Activated / Deactivated.
    let rule = MatchRule::builder()
        .msg_type(MessageType::Signal)
        .interface(GS_IFACE)
        .map_err(|e| e.to_string())?
        .path(PORTAL_PATH)
        .map_err(|e| e.to_string())?
        .build();
    let signals = MessageIterator::for_match_rule(rule, &conn, Some(256))
        .map_err(|e| format!("subscribe to shortcut signals: {e}"))?;
    let app_for_signals = app.clone();
    std::thread::Builder::new()
        .name("portal-shortcut-signals".into())
        .spawn(move || listen_for_signals(app_for_signals, signals))
        .map_err(|e| e.to_string())?;

    std::thread::Builder::new()
        .name("portal-shortcut-binder".into())
        .spawn(move || rebind_loop(rx))
        .map_err(|e| e.to_string())?;

    let app_for_watchdog = app.clone();
    let repeat = KeyRepeat::from_gsettings();
    debug!("Key repeat for portal hold tracking: {repeat:?}");
    std::thread::Builder::new()
        .name("portal-shortcut-watchdog".into())
        .spawn(move || release_watchdog(app_for_watchdog, repeat))
        .map_err(|e| e.to_string())?;

    Ok(state)
}

/// Tell the portal which app we are. Required by GNOME for host (non-Flatpak)
/// apps; harmless elsewhere. Must precede any other portal call on `conn`.
fn register_host_app(conn: &Connection) {
    let mut candidates: Vec<String> = Vec::new();
    if let Ok(id) = std::env::var("HANDY_PORTAL_APP_ID") {
        if !id.trim().is_empty() {
            candidates.push(id.trim().to_string());
        }
    }
    // Tauri bundles install `Handy.desktop`; source installs may use the
    // reverse-DNS identifier.
    candidates.extend(["com.pais.handy".to_string(), "Handy".to_string()]);

    for id in candidates {
        let empty: HashMap<&str, Value> = HashMap::new();
        match conn.call_method(
            Some(PORTAL_DEST),
            PORTAL_PATH,
            Some(REGISTRY_IFACE),
            "Register",
            &(id.as_str(), empty),
        ) {
            Ok(_) => {
                info!("Registered with the portal as app id '{id}'");
                return;
            }
            Err(e) => debug!("Portal app id '{id}' not accepted: {e}"),
        }
    }
    warn!("Could not register a portal app id; GNOME may refuse global shortcuts");
}

pub fn register_shortcut(binding: ShortcutBinding) -> Result<(), String> {
    let Some(state) = state() else {
        return Err("portal backend not active".into());
    };
    super::tauri_impl::validate_shortcut(&binding.current_binding)?;
    let trigger = to_portal_trigger(&binding.current_binding)?;

    {
        let mut wanted = state.wanted.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(dup) = wanted
            .values()
            .find(|w| w.trigger == trigger && w.binding_id != binding.id)
        {
            return Err(format!(
                "Shortcut '{}' is already in use by '{}'",
                binding.current_binding, dup.binding_id
            ));
        }
        wanted.insert(
            binding.id.clone(),
            Wanted {
                binding_id: binding.id.clone(),
                name: binding.name.clone(),
                accelerator: binding.current_binding.clone(),
                trigger,
            },
        );
    }
    schedule_rebind(state);
    Ok(())
}

pub fn unregister_shortcut(binding: ShortcutBinding) -> Result<(), String> {
    let Some(state) = state() else {
        return Err("portal backend not active".into());
    };
    let removed = state
        .wanted
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .remove(&binding.id)
        .is_some();
    if removed {
        schedule_rebind(state);
    }
    Ok(())
}

fn schedule_rebind(state: &PortalState) {
    let _ = state
        .rebind_tx
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .send(());
}

fn rebind_loop(rx: Receiver<()>) {
    while rx.recv().is_ok() {
        // Debounce: keep absorbing requests until things go quiet.
        loop {
            match rx.recv_timeout(REBIND_DEBOUNCE) {
                Ok(()) => continue,
                Err(RecvTimeoutError::Timeout) => break,
                Err(RecvTimeoutError::Disconnected) => return,
            }
        }
        let Some(state) = state() else { return };
        if let Err(e) = rebind(state) {
            error!("Failed to bind portal shortcuts: {e}");
        }
    }
}

/// Portal shortcut id for a binding. The trigger is part of the id so that
/// changing a shortcut in Handy's settings makes the compositor ask about the
/// new key instead of silently reusing the trigger it stored for the old id.
fn shortcut_id(w: &Wanted) -> String {
    format!("{}:{}", w.binding_id, w.trigger)
}

fn rebind(state: &PortalState) -> Result<(), String> {
    let wanted: Vec<Wanted> = state
        .wanted
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .values()
        .cloned()
        .collect();

    {
        let bound = state.bound.lock().unwrap_or_else(|e| e.into_inner());
        let same = bound.len() == wanted.len()
            && wanted.iter().all(|w| bound.get(&shortcut_id(w)) == Some(w));
        if same
            && state
                .session
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .is_some()
        {
            return Ok(());
        }
    }

    close_session(state);
    if wanted.is_empty() {
        debug!("No portal shortcuts wanted; session closed");
        return Ok(());
    }

    let session = create_session(&state.conn)?;
    *state.session.lock().unwrap_or_else(|e| e.into_inner()) = Some(session.clone());

    let shortcuts: Vec<(String, HashMap<&str, Value>)> = wanted
        .iter()
        .map(|w| {
            let mut opts: HashMap<&str, Value> = HashMap::new();
            opts.insert("description", Value::from(w.name.clone()));
            opts.insert("preferred_trigger", Value::from(w.trigger.clone()));
            (shortcut_id(w), opts)
        })
        .collect();

    info!(
        "Binding portal shortcuts: {}",
        wanted
            .iter()
            .map(|w| format!("{}={}", w.binding_id, w.trigger))
            .collect::<Vec<_>>()
            .join(", ")
    );

    let session_path = ObjectPath::try_from(session.as_str()).map_err(|e| e.to_string())?;
    let (code, results) = portal_request(&state.conn, "BindShortcuts", |token| {
        let mut opts: HashMap<&str, Value> = HashMap::new();
        opts.insert("handle_token", Value::from(token.to_string()));
        state.conn.call_method(
            Some(PORTAL_DEST),
            PORTAL_PATH,
            Some(GS_IFACE),
            "BindShortcuts",
            &(&session_path, &shortcuts, "", opts),
        )
    })?;

    if code != 0 {
        close_session(state);
        return Err(format!(
            "the shortcut request was {} (code {code})",
            if code == 1 { "cancelled" } else { "rejected" }
        ));
    }

    if let Some(v) = results.get("shortcuts") {
        debug!("Portal bound shortcuts: {v:?}");
    }

    let mut bound = state.bound.lock().unwrap_or_else(|e| e.into_inner());
    bound.clear();
    for w in wanted {
        bound.insert(shortcut_id(&w), w);
    }
    Ok(())
}

fn close_session(state: &PortalState) {
    let previous = state
        .session
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .take();
    state
        .bound
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .clear();
    state
        .pressed
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .clear();
    if let Some(path) = previous {
        if let Err(e) = state.conn.call_method(
            Some(PORTAL_DEST),
            path.as_str(),
            Some(SESSION_IFACE),
            "Close",
            &(),
        ) {
            debug!("Closing portal session {path}: {e}");
        }
    }
}

fn create_session(conn: &Connection) -> Result<String, String> {
    let (code, results) = portal_request(conn, "CreateSession", |token| {
        let mut opts: HashMap<&str, Value> = HashMap::new();
        opts.insert("handle_token", Value::from(token.to_string()));
        opts.insert("session_handle_token", Value::from(format!("s{token}")));
        conn.call_method(
            Some(PORTAL_DEST),
            PORTAL_PATH,
            Some(GS_IFACE),
            "CreateSession",
            &(opts,),
        )
    })?;
    if code != 0 {
        return Err(format!("CreateSession failed (code {code})"));
    }
    let handle = results
        .get("session_handle")
        .ok_or("CreateSession returned no session_handle")?;
    // The spec types this as `s`, some implementations send `o`.
    match &**handle {
        Value::Str(s) => Ok(s.to_string()),
        Value::ObjectPath(p) => Ok(p.to_string()),
        other => Err(format!("unexpected session_handle {other:?}")),
    }
}

/// Run a portal method that answers through a `Request::Response` signal.
fn portal_request<F>(
    conn: &Connection,
    what: &str,
    call: F,
) -> Result<(u32, HashMap<String, OwnedValue>), String>
where
    F: FnOnce(&str) -> zbus::Result<zbus::Message>,
{
    let sender = conn
        .unique_name()
        .ok_or("no unique bus name")?
        .trim_start_matches(':')
        .replace('.', "_");
    let token = format!(
        "handy{}_{}",
        std::process::id(),
        TOKEN_COUNTER.fetch_add(1, Ordering::SeqCst)
    );
    let request_path = format!("{PORTAL_PATH}/request/{sender}/{token}");

    // Subscribe before calling so the response can't be missed.
    let rule = MatchRule::builder()
        .msg_type(MessageType::Signal)
        .interface(REQUEST_IFACE)
        .and_then(|b| b.member("Response"))
        .and_then(|b| b.path(request_path.as_str()))
        .map_err(|e| e.to_string())?
        .build();
    let mut responses =
        MessageIterator::for_match_rule(rule, conn, Some(4)).map_err(|e| e.to_string())?;

    call(&token).map_err(|e| format!("{what}: {e}"))?;

    match responses.next() {
        Some(Ok(msg)) => msg
            .body()
            .deserialize::<(u32, HashMap<String, OwnedValue>)>()
            .map_err(|e| format!("{what} response: {e}")),
        Some(Err(e)) => Err(format!("{what} response: {e}")),
        None => Err(format!("{what}: bus connection closed")),
    }
}

fn listen_for_signals(app: AppHandle, signals: MessageIterator) {
    for msg in signals {
        let msg = match msg {
            Ok(m) => m,
            Err(e) => {
                warn!("Portal shortcut signal error: {e}");
                continue;
            }
        };
        let header = msg.header();
        let Some(member) = header.member() else {
            continue;
        };
        let is_pressed = match member.as_str() {
            "Activated" => true,
            "Deactivated" => false,
            _ => continue,
        };
        let body = msg.body();
        let Ok((session, id, _ts, _opts)) =
            body.deserialize::<(ObjectPath<'_>, String, u64, HashMap<String, OwnedValue>)>()
        else {
            continue;
        };
        let Some(state) = state() else { continue };

        let current = state
            .session
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .clone();
        if current.as_deref() != Some(session.as_str()) {
            continue;
        }
        let Some(w) = state
            .bound
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .get(&id)
            .cloned()
        else {
            continue;
        };

        let now = Instant::now();
        let changed = {
            let mut pressed = state.pressed.lock().unwrap_or_else(|e| e.into_inner());
            let mut released_at = state.released_at.lock().unwrap_or_else(|e| e.into_inner());
            if is_pressed {
                if let Some(hold) = pressed.get_mut(&id) {
                    // Key repeat: GNOME re-sends Activated while the key is held.
                    hold.last_seen = now;
                    hold.repeating = true;
                    false
                } else if released_at
                    .get(&id)
                    .is_some_and(|t| now.duration_since(*t) < LATE_REPEAT_WINDOW)
                {
                    // A repeat that raced past the release; not a new press.
                    false
                } else {
                    pressed.insert(
                        id.clone(),
                        Hold {
                            wanted: w.clone(),
                            last_seen: now,
                            repeating: false,
                        },
                    );
                    true
                }
            } else if pressed.remove(&id).is_some() {
                released_at.insert(id.clone(), now);
                true
            } else {
                false // already released (e.g. by the watchdog)
            }
        };
        if changed {
            emit(&app, &w, is_pressed, "portal");
        }
    }
    warn!("Portal shortcut signal stream ended");
}

/// A Deactivated that never arrives (or arrives before the last repeat)
/// would leave the key "held" forever. Must exceed any gap between repeats.
const LATE_REPEAT_WINDOW: Duration = Duration::from_millis(120);

struct Hold {
    wanted: Wanted,
    last_seen: Instant,
    repeating: bool,
}

fn emit(app: &AppHandle, w: &Wanted, is_pressed: bool, source: &str) {
    debug!(
        "portal shortcut event ({source}): binding={}, shortcut={}, pressed={}",
        w.binding_id, w.accelerator, is_pressed
    );
    handle_shortcut_event(app, &w.binding_id, &w.accelerator, is_pressed);
}

/// The desktop's key-repeat settings. While a shortcut is held, GNOME repeats
/// `Activated` at this rate, so a silence longer than the repeat cadence means
/// the key was released even if `Deactivated` got lost.
#[derive(Debug, Clone, Copy)]
struct KeyRepeat {
    enabled: bool,
    delay: Duration,
    interval: Duration,
}

impl KeyRepeat {
    fn from_gsettings() -> Self {
        let get = |key: &str| -> Option<String> {
            let out = std::process::Command::new("gsettings")
                .args(["get", "org.gnome.desktop.peripherals.keyboard", key])
                .output()
                .ok()?;
            out.status
                .success()
                .then(|| String::from_utf8_lossy(&out.stdout).trim().to_string())
        };
        let ms = |key: &str, default: u64| -> u64 {
            get(key)
                .and_then(|v| v.rsplit(' ').next().and_then(|n| n.parse().ok()))
                .unwrap_or(default)
        };
        Self {
            // Unknown desktop: don't guess, rely on Deactivated alone.
            enabled: crate::utils::is_gnome() && get("repeat").as_deref() != Some("false"),
            delay: Duration::from_millis(ms("delay", 500)),
            interval: Duration::from_millis(ms("repeat-interval", 30)),
        }
    }

    /// How long without an Activated before a held key counts as released.
    fn silence_limit(&self, repeating: bool) -> Duration {
        let slack = (self.interval * 4).max(Duration::from_millis(150));
        if repeating {
            slack
        } else {
            self.delay + slack
        }
    }
}

fn release_watchdog(app: AppHandle, repeat: KeyRepeat) {
    if !repeat.enabled {
        return;
    }
    loop {
        std::thread::sleep(Duration::from_millis(40));
        let Some(state) = state() else { continue };
        let now = Instant::now();
        let expired: Vec<Wanted> = {
            let mut pressed = state.pressed.lock().unwrap_or_else(|e| e.into_inner());
            let mut released_at = state.released_at.lock().unwrap_or_else(|e| e.into_inner());
            let ids: Vec<String> = pressed
                .iter()
                .filter(|(_, h)| {
                    now.duration_since(h.last_seen) > repeat.silence_limit(h.repeating)
                })
                .map(|(id, _)| id.clone())
                .collect();
            ids.into_iter()
                .filter_map(|id| {
                    released_at.insert(id.clone(), now);
                    pressed.remove(&id).map(|h| h.wanted)
                })
                .collect()
        };
        for w in expired {
            emit(&app, &w, false, "repeat stopped");
        }
    }
}

/// Convert a Handy accelerator (`ctrl+alt+space`) to the portal's trigger
/// format (`CTRL+ALT+space`): modifiers CTRL/ALT/SHIFT/LOGO and an XKB keysym.
pub fn to_portal_trigger(raw: &str) -> Result<String, String> {
    let mut mods: Vec<&str> = Vec::new();
    let mut key: Option<String> = None;

    for part in raw.split('+').map(|p| p.trim().to_ascii_lowercase()) {
        let m = match part.as_str() {
            "ctrl" | "control" | "ctrl_left" | "ctrl_right" | "control_left" | "control_right" => {
                Some("CTRL")
            }
            "alt" | "option" | "alt_left" | "alt_right" | "option_left" | "option_right" => {
                Some("ALT")
            }
            "shift" | "shift_left" | "shift_right" => Some("SHIFT"),
            "super" | "meta" | "cmd" | "command" | "win" | "windows" | "super_left"
            | "super_right" | "command_left" | "command_right" | "meta_left" | "meta_right" => {
                Some("LOGO")
            }
            _ => None,
        };
        if let Some(m) = m {
            if !mods.contains(&m) {
                mods.push(m);
            }
            continue;
        }
        if key.is_some() {
            return Err(format!("'{raw}' has more than one non-modifier key"));
        }
        key = Some(keysym_name(&part).ok_or_else(|| format!("unsupported key '{part}'"))?);
    }

    let key = key.ok_or_else(|| format!("'{raw}' has no main key"))?;
    // Stable modifier order keeps shortcut ids stable.
    let order = ["CTRL", "ALT", "SHIFT", "LOGO"];
    let mut parts: Vec<String> = order
        .iter()
        .filter(|m| mods.contains(m))
        .map(|m| m.to_string())
        .collect();
    parts.push(key);
    Ok(parts.join("+"))
}

fn keysym_name(key: &str) -> Option<String> {
    let key = key
        .strip_prefix("key")
        .filter(|k| k.len() == 1)
        .or_else(|| key.strip_prefix("digit").filter(|k| k.len() == 1))
        .unwrap_or(key);

    if key.len() == 1 {
        let c = key.chars().next()?;
        if c.is_ascii_alphanumeric() {
            return Some(c.to_string());
        }
        let name = match c {
            ' ' => "space",
            ',' => "comma",
            '.' => "period",
            '/' => "slash",
            ';' => "semicolon",
            '\'' => "apostrophe",
            '[' => "bracketleft",
            ']' => "bracketright",
            '\\' => "backslash",
            '-' => "minus",
            '=' => "equal",
            '`' => "grave",
            _ => return None,
        };
        return Some(name.into());
    }

    if let Some(n) = key.strip_prefix('f') {
        if let Ok(n) = n.parse::<u8>() {
            if (1..=35).contains(&n) {
                return Some(format!("F{n}"));
            }
        }
    }

    let name = match key {
        "space" => "space",
        "enter" | "return" => "Return",
        "escape" | "esc" => "Escape",
        "tab" => "Tab",
        "backspace" => "BackSpace",
        "delete" | "del" => "Delete",
        "insert" => "Insert",
        "home" => "Home",
        "end" => "End",
        "pageup" | "page_up" => "Page_Up",
        "pagedown" | "page_down" => "Page_Down",
        "up" | "arrowup" => "Up",
        "down" | "arrowdown" => "Down",
        "left" | "arrowleft" => "Left",
        "right" | "arrowright" => "Right",
        "capslock" => "Caps_Lock",
        "scrolllock" => "Scroll_Lock",
        "pause" => "Pause",
        "printscreen" | "print" => "Print",
        "menu" | "contextmenu" => "Menu",
        "comma" => "comma",
        "period" => "period",
        "slash" => "slash",
        "semicolon" => "semicolon",
        "quote" | "apostrophe" => "apostrophe",
        "bracketleft" => "bracketleft",
        "bracketright" => "bracketright",
        "backslash" => "backslash",
        "minus" => "minus",
        "equal" => "equal",
        "backquote" | "grave" => "grave",
        _ => return None,
    };
    Some(name.into())
}

#[cfg(test)]
mod tests {
    use super::to_portal_trigger;

    #[test]
    fn converts_default_shortcuts() {
        assert_eq!(
            to_portal_trigger("ctrl+alt+space").unwrap(),
            "CTRL+ALT+space"
        );
        assert_eq!(
            to_portal_trigger("ctrl+alt+shift+space").unwrap(),
            "CTRL+ALT+SHIFT+space"
        );
        assert_eq!(to_portal_trigger("ctrl+space").unwrap(), "CTRL+space");
        assert_eq!(to_portal_trigger("escape").unwrap(), "Escape");
    }

    #[test]
    fn normalizes_modifier_order_and_keys() {
        assert_eq!(
            to_portal_trigger("shift+super+KeyA").unwrap(),
            "SHIFT+LOGO+a"
        );
        assert_eq!(to_portal_trigger("alt+f9").unwrap(), "ALT+F9");
        assert_eq!(to_portal_trigger("ctrl+digit1").unwrap(), "CTRL+1");
    }

    #[test]
    fn rejects_modifier_only_and_unknown_keys() {
        assert!(to_portal_trigger("ctrl+alt").is_err());
        assert!(to_portal_trigger("ctrl+fn").is_err());
    }
}
