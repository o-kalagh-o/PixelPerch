//! Media sessions from Windows' media controls (GSMTC): every app that shows
//! up in the Windows volume flyout — browser tabs, Spotify, media players.
//!
//! All discovery runs off the UI thread; the UI thread only gets
//! `AppEvent::Media` snapshots and calls `act` for buttons (non-blocking).

use std::collections::HashMap;
use std::fmt::Write;
use std::os::windows::io::{AsRawHandle, FromRawHandle, OwnedHandle};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, SyncSender};
use std::sync::{Arc, Mutex, Weak};
use std::time::{Duration, Instant};

use windows::Foundation::TypedEventHandler;
use windows::Media::Control::{
    GlobalSystemMediaTransportControlsSession as Session,
    GlobalSystemMediaTransportControlsSessionManager as Manager,
    GlobalSystemMediaTransportControlsSessionPlaybackInfo as PlaybackInfo,
    GlobalSystemMediaTransportControlsSessionPlaybackStatus as Status,
    IGlobalSystemMediaTransportControlsSessionManagerStatics as ManagerStatics,
};
use windows::Storage::Streams::DataReader;
use windows::Win32::Foundation::{E_FAIL, E_POINTER, ERROR_TIMEOUT, HANDLE, S_OK};
use windows::Win32::System::Com::{COWAIT_DISPATCH_WINDOW_MESSAGES, CoWaitForMultipleHandles};
use windows::Win32::System::SystemInformation::{GetSystemTimeAsFileTime, GetTickCount64};
use windows::Win32::System::Threading::{CreateEventW, SetEvent};
use windows::Win32::System::WinRT::{RO_INIT_MULTITHREADED, RO_INIT_SINGLETHREADED, RoGetActivationFactory, RoInitialize, RoUninitialize};
use windows::core::{Error, HSTRING, Interface, Result, RuntimeName, RuntimeType};
use windows_future::{AsyncOperationCompletedHandler, AsyncStatus, IAsyncOperation};

use super::debug::{self, Trace, Triggers};
use super::newsong::NewSong;
use super::timeline::{ART_RETRIES, Playback, SessionState, art_retry_due, automatic, choose_art, held};
use super::{MediaSnapshot, MusicAction, wasapi};
use crate::events::{AppEvent, EventSender};
use crate::log;

/// The player the island follows (`music.player`, #27); "" = the usual rule.
static PLAYER: Mutex<String> = Mutex::new(String::new());
/// Every player that had a session since PixelPerch started, for Settings.
static SEEN: Mutex<Vec<String>> = Mutex::new(Vec::new());
/// The running service, so a new choice shows at once.
static LIVE: Mutex<Option<Weak<Shared>>> = Mutex::new(None);

/// Follows `player` from now on ("" = the one playing).
pub fn set_player(player: &str) {
    let changed = PLAYER.lock().is_ok_and(|mut p| {
        let changed = *p != player;
        *p = player.to_string();
        changed
    });
    if changed && let Some(shared) = LIVE.lock().ok().and_then(|live| live.as_ref()?.upgrade()) {
        shared.request("player");
    }
}

/// A button pressed elsewhere than on the Music tab (the dock's Start).
pub fn press(a: MusicAction) {
    let live = LIVE.lock().ok().and_then(|l| l.as_ref()?.upgrade());
    if let Some(shared) = live {
        act_on(&shared, a);
    }
}

/// The players seen with music since PixelPerch started, oldest first.
pub fn players_seen() -> Vec<String> {
    SEEN.lock().map(|s| s.clone()).unwrap_or_default()
}

/// Largest thumbnail we read (bytes); art is small, this guards odd sources.
const MAX_ART_BYTES: u32 = 4 * 1024 * 1024;
const TICKS_PER_MS: i64 = 10_000;

struct Tracked {
    session: Session,
    id: String,
    last_status: Option<(bool, u64)>,
    last_active_ms: u64,
    listeners: Listeners<3>,
    songs: NewSong,
}

#[derive(Default)]
struct State {
    manager: Option<Managed>,
    wasapi: Option<wasapi::Fallback>,
    sessions: Vec<Tracked>,
    /// The track the picture is for.
    art_key: Option<(Session, String, String)>,
    art: Option<Arc<Vec<u8>>>,
    /// The last track's picture: a browser gives it a little longer.
    art_before: Option<Arc<Vec<u8>>>,
    /// Late-art lookups made for this track, and whether one is on its way.
    art_tries: u8,
    art_due: Option<Instant>,
    last_sent: Option<Option<MediaSnapshot>>,
    /// The player switched to by hand, and when (#261).
    hand: Option<(Session, u64)>,
}

/// Wait between looks for art that arrives after the title.
const ART_RETRY_MS: u64 = 700;

/// The session buttons act on, kept apart so the UI never waits on `State`.
#[derive(Default)]
enum Shown {
    #[default]
    Empty,
    Wasapi,
    Gsmtc { session: Session, start_ticks: i64, duration_ms: u64 },
}

struct Shared {
    tx: EventSender,
    shown: Mutex<Shown>,
    wake: SyncSender<()>,
    pending: Mutex<Triggers>,
    switch_from: Mutex<Option<Session>>,
}

impl Shared {
    fn request(&self, reason: &'static str) {
        if let Ok(mut pending) = self.pending.lock() {
            let count = pending.entry(reason).or_default();
            *count = count.saturating_add(1);
            let _ = self.wake.try_send(());
        }
    }
}

pub struct MusicService {
    shared: Arc<Shared>,
}

fn now_ms() -> u64 {
    unsafe { GetTickCount64() }
}

/// Converts a WinRT DateTime (100 ns since 1601, same as FILETIME) to tick ms.
fn datetime_to_tick_ms(universal: i64) -> u64 {
    let ft = unsafe { GetSystemTimeAsFileTime() };
    let now_ft = ((ft.dwHighDateTime as i64) << 32) | ft.dwLowDateTime as i64;
    let now = now_ms();
    if universal <= 0 || universal > now_ft {
        return now;
    }
    now.saturating_sub(((now_ft - universal) / TICKS_PER_MS) as u64)
}

impl MusicService {
    pub fn start(tx: EventSender) -> Self {
        let (wake, requests) = mpsc::sync_channel(1);
        let shared = Arc::new(Shared {
            tx, wake, shown: Mutex::default(), pending: Mutex::default(), switch_from: Mutex::default(),
        });
        let weak = Arc::downgrade(&shared);
        if let Ok(mut live) = LIVE.lock() {
            *live = Some(weak.clone());
        }
        let spawned = std::thread::Builder::new().name("music".into()).spawn(move || run(weak, requests));
        if let Err(error) = spawned {
            log::debug(&format!("music thread failed: {error}"));
            debug::record(format_args!("music thread failed: {error}"));
        }
        shared.request("startup");
        MusicService { shared }
    }

    pub fn recheck(&self) {
        self.shared.request("open");
    }

    /// Sends a button press to the shown session. Never blocks the caller.
    pub fn act(&self, a: MusicAction) {
        if a == MusicAction::Switch {
            if let Ok(mut from) = self.shared.switch_from.lock() {
                *from = self.shared.shown.lock().ok().and_then(|shown| match &*shown {
                    Shown::Gsmtc { session, .. } => Some(session.clone()),
                    _ => None,
                });
                self.shared.request("switch");
            }
            return;
        }
        act_on(&self.shared, a);
    }
}

fn act_on(shared: &Shared, a: MusicAction) {
    let Ok(shown) = shared.shown.lock() else { return };
    let (session, start_ticks, duration_ms) = match &*shown {
        Shown::Empty => return,
        Shown::Wasapi => {
            drop(shown);
            return wasapi::press(a);
        }
        Shown::Gsmtc { session, start_ticks, duration_ms } => (session.clone(), *start_ticks, *duration_ms),
    };
    drop(shown);
    let r = match a {
        MusicAction::PlayPause => session.TryTogglePlayPauseAsync().map(drop),
        MusicAction::Next => session.TrySkipNextAsync().map(drop),
        MusicAction::Prev => session.TrySkipPreviousAsync().map(drop),
        MusicAction::Seek(f) => {
            let ms = (f.clamp(0.0, 1.0) as f64 * duration_ms as f64) as i64;
            session.TryChangePlaybackPositionAsync(start_ticks + ms * TICKS_PER_MS).map(drop)
        }
        MusicAction::Switch => return,
    };
    if let Err(e) = r {
        log::debug(&format!("media action failed: {e}"));
    }
}

impl Drop for MusicService {
    fn drop(&mut self) {
        if let Ok(mut live) = LIVE.lock()
            && live.as_ref().is_some_and(|service| service.ptr_eq(&Arc::downgrade(&self.shared)))
        {
            *live = None;
        }
    }
}

const BACKOFF: [u64; 4] = [1, 3, 10, 30];

#[derive(Default)]
struct Retry {
    attempt: usize,
    due: Option<Instant>,
}

impl Retry {
    fn begin(&mut self, now: Instant, opened: bool) {
        if self.due.is_some_and(|due| now >= due) {
            self.due = None;
        } else if opened && self.due.is_none() && self.attempt == BACKOFF.len() {
            self.attempt = 0;
        }
    }

    fn finish(&mut self, now: Instant, failed: bool) {
        if !failed {
            *self = Self::default();
        } else if self.due.is_none() && let Some(delay) = BACKOFF.get(self.attempt) {
            self.due = Some(now + Duration::from_secs(*delay));
            self.attempt += 1;
        }
    }
}

#[derive(Default)]
struct Report {
    trace: Trace,
    last: HashMap<&'static str, Instant>,
    failed: bool,
    lost_manager: bool,
}

impl Report {
    fn note(&mut self, operation: &'static str, detail: impl std::fmt::Display) {
        if self.last.get(operation).is_none_or(|last| last.elapsed() >= Duration::from_secs(10)) {
            self.last.insert(operation, Instant::now());
            log::debug(&format!("media {operation}: {detail}"));
        }
    }

    fn read<T>(&mut self, operation: &'static str, result: Result<T>) -> Option<T> {
        result.map_err(|error| {
            self.failed = true;
            let _ = write!(self.trace.detail, " {operation} failed ({:?})", error.code());
            self.note(operation, format_args!("failed ({:?})", error.code()));
        }).ok()
    }

    fn manager<T>(&mut self, operation: &'static str, result: Result<T>) -> Option<T> {
        if let Err(error) = &result {
            self.lost_manager |= disconnected(error);
        }
        self.read(operation, result)
    }
}

fn disconnected(error: &windows::core::Error) -> bool {
    matches!(error.code().0 as u32, 0x80010108 | 0x800401fd | 0x800706ba | 0x800706be | 0x80000013)
}

fn wait_for<T: RuntimeType + 'static>(request: IAsyncOperation<T>) -> Result<T> {
    if request.Status()? == AsyncStatus::Started {
        let (done, completion) = mpsc::sync_channel(1);
        request.SetCompleted(&AsyncOperationCompletedHandler::new(move |_, _| {
            let _ = done.try_send(());
            Ok(())
        }))?;
        if completion.recv_timeout(Duration::from_secs(5)).is_err() && request.Status()? == AsyncStatus::Started {
            let _ = request.Cancel();
            return Err(Error::from_hresult(ERROR_TIMEOUT.to_hresult()));
        }
    }
    request.GetResults()
}

fn run(weak: Weak<Shared>, requests: Receiver<()>) {
    let mut state = State::default();
    let mut retry = Retry::default();
    let mut report = Report::default();
    let mut initialized = false;
    loop {
        let poll_due = state.wasapi.as_ref().map(|fallback| fallback.due);
        let deadline = retry.due.into_iter().chain(state.art_due).chain(poll_due).min();
        match deadline {
            Some(due) => {
                if requests.recv_timeout(due.saturating_duration_since(Instant::now())) == Err(RecvTimeoutError::Disconnected) {
                    break;
                }
            }
            None if requests.recv().is_err() => break,
            None => {}
        }
        let Some(shared) = weak.upgrade() else { break };
        let mut triggers = shared.pending.lock().map(|mut pending| std::mem::take(&mut *pending)).unwrap_or_default();
        drop(shared);
        let now = Instant::now();
        if retry.due.is_some_and(|due| now >= due) {
            triggers.insert("retry", 1);
        }
        let opened = triggers.contains_key("open");
        if opened { state.last_sent = None; }
        retry.begin(now, opened);
        if state.art_due.is_some_and(|due| now >= due) {
            triggers.insert("art", 1);
            state.art_due = None;
        }
        if !triggers.is_empty() {
            report.failed = false;
            report.lost_manager = false;
            if !initialized {
                let result = attempt("RoInitialize(MTA)", unsafe { RoInitialize(RO_INIT_MULTITHREADED) });
                initialized = report.read("RoInitialize(MTA)", result).is_some();
            }
            if initialized {
                refresh(&weak, &mut state, &mut report);
            }
            if report.lost_manager {
                state.manager = None;
            }
            if retry.attempt > 0 && !report.failed {
                report.note("recovered", "refresh succeeded");
            }
            report.trace.finish(triggers);
            retry.finish(Instant::now(), report.failed);
        }
        if let Some(fallback) = &mut state.wasapi && (opened || Instant::now() >= fallback.due) {
            let snapshot = fallback.poll();
            publish(&weak, &mut state, snapshot.map(|snap| (snap, 0)));
        }
    }
    drop(state);
    if initialized {
        unsafe { RoUninitialize() };
    }
}

struct Listeners<const COUNT: usize> {
    tokens: [Option<i64>; COUNT],
    active: Arc<AtomicBool>,
}

impl<const COUNT: usize> Listeners<COUNT> {
    fn new() -> Self {
        Self { tokens: [None; COUNT], active: Arc::new(AtomicBool::new(true)) }
    }

    fn listen(&mut self, index: usize, reason: &'static str, weak: &Weak<Shared>, add: impl FnOnce(Box<dyn Fn() -> Result<()> + Send + Sync>) -> Result<i64>) -> (&'static str, Result<bool>) {
        if self.tokens[index].is_some() {
            return (reason, Ok(false));
        }
        let weak = weak.clone();
        let active = self.active.clone();
        let token = add(Box::new(move || {
            if active.load(Ordering::Acquire) && let Some(shared) = weak.upgrade() {
                shared.request(reason);
            }
            Ok(())
        }));
        (reason, token.map(|token| {
            self.tokens[index] = Some(token);
            true
        }))
    }
}

struct Managed {
    manager: Manager,
    listeners: Listeners<2>,
}

impl Drop for Managed {
    fn drop(&mut self) {
        self.listeners.active.store(false, Ordering::Release);
        let [sessions, current] = self.listeners.tokens;
        if let Some(token) = sessions { let _ = self.manager.RemoveSessionsChanged(token); }
        if let Some(token) = current { let _ = self.manager.RemoveCurrentSessionChanged(token); }
    }
}

impl Drop for Tracked {
    fn drop(&mut self) {
        self.listeners.active.store(false, Ordering::Release);
        let [media, playback, timeline] = self.listeners.tokens;
        if let Some(token) = media { let _ = self.session.RemoveMediaPropertiesChanged(token); }
        if let Some(token) = playback { let _ = self.session.RemovePlaybackInfoChanged(token); }
        if let Some(token) = timeline { let _ = self.session.RemoveTimelinePropertiesChanged(token); }
    }
}

fn attempt<T>(name: &str, result: Result<T>) -> Result<T> {
    let code = result.as_ref().err().map_or(S_OK, Error::code);
    debug::record(format_args!("{name} {code:?}"));
    result
}

fn sta_manager() -> Result<Manager> {
    let factory: ManagerStatics = attempt("RoGetActivationFactory(STA, ManagerStatics)", unsafe {
        RoGetActivationFactory(&HSTRING::from(<Manager as RuntimeName>::NAME))
    })?;
    let request: IAsyncOperation<Manager> = attempt("manager RequestAsync(STA)", unsafe {
        let mut raw = std::ptr::null_mut();
        (factory.vtable().RequestAsync)(factory.as_raw(), &mut raw).and_then(|| windows_core::imp::from_abi(raw))
    })?;
    if request.Status()? == AsyncStatus::Started {
        let event = unsafe { CreateEventW(None, true, false, None)? };
        let signal = Arc::new(unsafe { OwnedHandle::from_raw_handle(event.0) });
        let done = signal.clone();
        request.SetCompleted(&AsyncOperationCompletedHandler::new(move |_, _| unsafe {
            SetEvent(HANDLE(done.as_raw_handle()))
        }))?;
        let wait = unsafe { CoWaitForMultipleHandles(COWAIT_DISPATCH_WINDOW_MESSAGES.0 as u32, 5000, &[event]) };
        if let Err(error) = wait && request.Status()? == AsyncStatus::Started {
            let _ = request.Cancel();
            return Err(error);
        }
    }
    request.GetResults()
}

fn request_manager(try_sta: bool) -> Result<Manager> {
    let primary = attempt("manager RequestAsync(MTA)", Manager::RequestAsync())
        .and_then(|request| attempt("manager RequestAsync completion(MTA)", wait_for(request)));
    if primary.is_ok() || !try_sta { return primary; }
    let (send, receive) = mpsc::sync_channel(1);
    std::thread::Builder::new().name("music-sta".into()).spawn(move || {
        let result = attempt("RoInitialize(STA)", unsafe { RoInitialize(RO_INIT_SINGLETHREADED) }).and_then(|()| {
            let result = sta_manager();
            unsafe { RoUninitialize() };
            result
        });
        let _ = send.send(result);
    }).map_err(|_| Error::from_hresult(E_FAIL))?;
    attempt("manager STA result", receive.recv_timeout(Duration::from_secs(6))
        .unwrap_or_else(|_| Err(Error::from_hresult(ERROR_TIMEOUT.to_hresult()))))
}

fn init(state: &mut State, weak: &Weak<Shared>, report: &mut Report) -> Option<Manager> {
    if state.manager.is_none() {
        let manager = report.read("manager activation", request_manager(state.wasapi.is_none()))?;
        if state.wasapi.take().is_some() {
            debug::record("GSMTC recovered; WASAPI fallback stopped");
            publish(weak, state, None);
        }
        report.note("manager", "created");
        state.manager = Some(Managed { manager, listeners: Listeners::new() });
    }
    let Managed { manager, listeners } = state.manager.as_mut()?;
    for (name, result) in [
        listeners.listen(0, "SessionsChanged", weak, |wake| manager.SessionsChanged(&TypedEventHandler::new(move |_, _| wake()))),
        listeners.listen(1, "CurrentSessionChanged", weak, |wake| manager.CurrentSessionChanged(&TypedEventHandler::new(move |_, _| wake()))),
    ] {
        if report.manager(name, result) == Some(true) {
            report.note(name, "registered");
            debug::record(format_args!("manager {name} registered"));
        }
    }
    (!report.lost_manager).then(|| manager.clone())
}

fn subscribe(tracked: &mut Tracked, weak: &Weak<Shared>, report: &mut Report) {
    let Tracked { session, listeners, .. } = tracked;
    for (name, result) in [
        listeners.listen(0, "MediaPropertiesChanged", weak, |wake| session.MediaPropertiesChanged(&TypedEventHandler::new(move |_, _| wake()))),
        listeners.listen(1, "PlaybackInfoChanged", weak, |wake| session.PlaybackInfoChanged(&TypedEventHandler::new(move |_, _| wake()))),
        listeners.listen(2, "TimelinePropertiesChanged", weak, |wake| session.TimelinePropertiesChanged(&TypedEventHandler::new(move |_, _| wake()))),
    ] {
        if report.read(name, result) == Some(true) {
            report.note(name, "registered");
        }
    }
}

fn enumerate(manager: &Manager, report: &mut Report) -> Option<Vec<Session>> {
    let sessions = report.manager("GetSessions", manager.GetSessions())?;
    let count = report.manager("GetSessions.Size", sessions.Size())?;
    let _ = write!(report.trace.detail, " sessions={count}");
    let list: Vec<_> = (0..count).filter_map(|index| report.read("GetAt", sessions.GetAt(index))).collect();
    (count == 0 || !list.is_empty()).then_some(list)
}

fn reconcile(state: &mut State, list: Option<Vec<Session>>) -> bool {
    let Some(list) = list else { return false };
    let mut previous = std::mem::take(&mut state.sessions);
    for session in list {
        let tracked = match previous.iter().position(|old| old.session == session) {
            Some(index) => previous.swap_remove(index),
            None => Tracked {
                session, id: String::new(), last_status: None, last_active_ms: now_ms(),
                listeners: Listeners::new(), songs: NewSong::default(),
            },
        };
        state.sessions.push(tracked);
    }
    if state.sessions.is_empty() {
        state.hand = None;
        state.clear_art();
    }
    true
}

fn playback(last: &mut Option<(bool, u64)>, reading: Option<bool>, now: u64) -> Playback {
    if let Some(playing) = reading {
        *last = Some((playing, now));
        return if playing { Playback::Playing } else { Playback::Paused };
    }
    match *last {
        Some((playing, when)) if now.saturating_sub(when) <= 5_000 => {
            if playing { Playback::Recent } else { Playback::Paused }
        }
        _ => Playback::Unknown,
    }
}

fn status(tracked: &mut Tracked, report: &mut Report, now: u64) -> (Option<Playback>, Option<PlaybackInfo>) {
    let result = tracked.session.GetPlaybackInfo();
    let mut vanished = result.as_ref().is_err_and(disconnected);
    let info = report.read("GetPlaybackInfo", result);
    let reading = info.as_ref().and_then(|info| {
        let result = info.PlaybackStatus();
        vanished |= result.as_ref().is_err_and(disconnected);
        report.read("PlaybackStatus", result)
    });
    let name = match reading {
        Some(Status::Playing) => "Playing",
        Some(Status::Paused) => "Paused",
        Some(Status::Stopped) => "Stopped",
        Some(Status::Opened) => "Opened",
        Some(Status::Changing) => "Changing",
        Some(Status::Closed) => "Closed",
        _ => "Unknown",
    };
    let _ = write!(report.trace.detail, " PlaybackStatus={name}");
    if vanished || reading == Some(Status::Closed) {
        tracked.last_status = None;
        report.failed = true;
        return (None, None);
    }
    let playing = match reading {
        Some(Status::Playing) => Some(true),
        Some(Status::Paused | Status::Stopped) => Some(false),
        _ => {
            report.failed = true;
            None
        }
    };
    if playing == Some(true) && !matches!(tracked.last_status, Some((true, _))) {
        tracked.last_active_ms = now;
    }
    (Some(playback(&mut tracked.last_status, playing, now)), info)
}

fn with_current<T: Clone>(list: Option<Vec<T>>, current: Option<&T>) -> Option<Vec<T>> {
    match (list, current) {
        (Some(list), _) if !list.is_empty() => Some(list),
        (_, Some(session)) => Some(vec![session.clone()]),
        (list, None) => list,
    }
}

fn fallback(unknown: &mut Vec<usize>, current: Option<usize>) -> Option<usize> {
    let index = unknown.iter().position(|index| Some(*index) == current).unwrap_or(0);
    (!unknown.is_empty()).then(|| unknown.remove(index))
}

fn refresh(weak: &Weak<Shared>, state: &mut State, report: &mut Report) {
    let Some(manager) = init(state, weak, report) else {
        if state.manager.is_none() && state.wasapi.is_none() {
            reconcile(state, Some(Vec::new()));
            state.wasapi = Some(wasapi::Fallback::start());
        }
        return;
    };
    let list = enumerate(&manager, report);
    let current = match manager.GetCurrentSession() {
        Err(error) if error.code() == E_POINTER => None,
        result => report.manager("GetCurrentSession", result),
    };
    if current.is_some() && list.as_ref().is_none_or(Vec::is_empty) {
        report.trace.detail.push_str(" using GetCurrentSession");
    }
    if !reconcile(state, with_current(list, current.as_ref())) { return; }
    report.note("sessions", state.sessions.len());
    if state.sessions.is_empty() {
        report.trace.detail.push_str(" current=none chosen=none UI=empty");
        publish(weak, state, None);
        return;
    }

    let now = now_ms();
    let mut states = Vec::with_capacity(state.sessions.len());
    let mut infos = Vec::with_capacity(state.sessions.len());
    let mut unknown = Vec::new();
    for (index, tracked) in state.sessions.iter_mut().enumerate() {
        let _ = write!(report.trace.detail, " [{index}]");
        subscribe(tracked, weak, report);
        if tracked.id.is_empty() && let Some(id) = report.read("SourceAppUserModelId", tracked.session.SourceAppUserModelId()) {
            tracked.id = id.to_string_lossy();
        }
        let _ = write!(report.trace.detail, " SourceAppUserModelId={:?}", tracked.id);
        let (reading, info) = status(tracked, report, now);
        if reading == Some(Playback::Unknown) { unknown.push(index); }
        infos.push(info);
        let playback = reading.unwrap_or(Playback::Unknown);
        states.push(SessionState { id: tracked.id.clone(), playback, last_active_ms: tracked.last_active_ms });
    }
    if let Ok(mut seen) = SEEN.lock() {
        for item in &states {
            if !item.id.is_empty() && !seen.iter().any(|id| id.eq_ignore_ascii_case(&item.id)) {
                seen.push(item.id.clone());
            }
        }
    }
    report.note("playback", format_args!("{:?}", states));
    let index_of = |session: &Session| state.sessions.iter().position(|tracked| tracked.session == *session);
    let current = current.as_ref().and_then(|session| {
        let index = index_of(session);
        if index.is_none() { report.trace.detail.push_str(" GetCurrentSession not in list"); }
        index
    });
    let _ = write!(report.trace.detail, " current={current:?}");
    let player = PLAYER.lock().map(|player| player.clone()).unwrap_or_default();
    if let Some(from) = weak.upgrade().and_then(|shared| shared.switch_from.lock().ok()?.take()) {
        let next = index_of(&from).map_or(0, |index| (index + 1) % states.len());
        state.hand = Some((state.sessions[next].session.clone(), now));
    }
    let hand = state.hand.as_ref().and_then(|(session, since)| held(&states, index_of(session), *since));
    if hand.is_none() {
        state.hand = None;
    }
    let mut pick = hand.filter(|index| states[*index].playback != Playback::Unknown)
        .or_else(|| automatic(&states, &player, current));
    while let Some(index) = pick.or_else(|| fallback(&mut unknown, current)) {
        let _ = write!(report.trace.detail, " candidate={index}");
        if let Some(built) = snapshot(state, index, states[index].playback, infos[index].as_ref(), report) {
            report.note("chosen", &states[index].id);
            let _ = write!(report.trace.detail, " chosen={index} {:?} UI=media", states[index].id);
            publish(weak, state, Some(built));
            return;
        }
        states[index].playback = Playback::Unknown;
        pick = automatic(&states, &player, current);
    }
    report.trace.detail.push_str(" chosen=none UI=unchanged");
}

fn publish(weak: &Weak<Shared>, state: &mut State, built: Option<(MediaSnapshot, i64)>) {
    let Some(shared) = weak.upgrade() else { return };
    let Ok(mut shown) = shared.shown.lock() else { return };
    *shown = match &built {
        Some((snap, _)) if snap.wasapi => Shown::Wasapi,
        Some((snap, start_ticks)) => Shown::Gsmtc {
            session: state.sessions[snap.player].session.clone(),
            start_ticks: *start_ticks,
            duration_ms: snap.duration_ms,
        },
        None => Shown::Empty,
    };
    drop(shown);
    let snap = built.map(|(snap, _)| snap);
    if state.last_sent.as_ref() != Some(&snap) {
        state.last_sent = Some(snap.clone());
        shared.tx.send(AppEvent::Media(snap));
    }
}

impl State {
    fn clear_art(&mut self) {
        self.art_key = None;
        self.art = None;
        self.art_before = None;
        self.art_due = None;
        self.art_tries = 0;
    }
}

/// Apple Music for Windows puts "Artist — Album" in the artist and leaves
/// the album empty, which hides the song from the lyrics search. Only spaced
/// em or en dashes split it, so a name like "AC-DC" stays whole.
const APPLE_MUSIC_ID: &str = "applemusic";
const APPLE_SEPARATORS: [&str; 2] = [" \u{2014} ", " \u{2013} "];

/// The artist and album, told apart when the app ran them together.
fn artist_and_album(app_id: &str, artist: &str, album: &str) -> (String, String) {
    let whole = (artist.to_string(), album.to_string());
    if !album.is_empty() || !app_id.to_ascii_lowercase().contains(APPLE_MUSIC_ID) {
        return whole;
    }
    APPLE_SEPARATORS
        .iter()
        .find_map(|sep| artist.split_once(sep))
        .map(|(a, b)| (a.trim().to_string(), b.trim().to_string()))
        .filter(|(a, _)| !a.is_empty())
        .unwrap_or(whole)
}

/// Extracts (position_ms, duration_ms, start_ticks) from GSMTC timeline ticks,
/// falling back to MinSeekTime/MaxSeekTime when a player leaves EndTime at 0.
fn parse_timeline(start: i64, end: i64, min_seek: i64, max_seek: i64, pos: i64) -> (u64, u64, i64) {
    let (origin, finish) = if end > start {
        (start, end)
    } else if max_seek > min_seek {
        (min_seek, max_seek)
    } else if max_seek > 0 {
        (0, max_seek)
    } else {
        (start, end)
    };
    let pos_ms = ((pos - origin).max(0) / TICKS_PER_MS) as u64;
    let dur_ms = ((finish - origin).max(0) / TICKS_PER_MS) as u64;
    (pos_ms, dur_ms, origin)
}

fn snapshot(st: &mut State, index: usize, playback: Playback, info: Option<&PlaybackInfo>, report: &mut Report) -> Option<(MediaSnapshot, i64)> {
    let tracked = &st.sessions[index];
    let session = &tracked.session;
    let metadata = session.TryGetMediaPropertiesAsync().and_then(wait_for);
    let props = report.read("TryGetMediaPropertiesAsync", metadata);
    if props.is_none() && info.is_none() {
        return None;
    }
    let title = props.as_ref().and_then(|props| report.read("Title", props.Title())).map(|text| text.to_string_lossy()).unwrap_or_default();
    let artist = props.as_ref().and_then(|props| report.read("Artist", props.Artist())).map(|text| text.to_string_lossy()).unwrap_or_default();
    let _ = write!(report.trace.detail, " title={title:?} artist={artist:?}");
    let album = props.as_ref().and_then(|props| report.read("AlbumTitle", props.AlbumTitle())).map(|text| text.to_string_lossy()).unwrap_or_default();
    let (artist, album) = artist_and_album(&tracked.id, &artist, &album);
    let raw_rate = info.and_then(|p| p.PlaybackRate().ok()).and_then(|r| r.Value().ok()).unwrap_or(1.0);
    let rate = if raw_rate.is_finite() && raw_rate > 0.0 { raw_rate } else { 1.0 };
    // Only a clear no: a player that doesn't say keeps a bar to drag.
    let no_seek = info.and_then(|p| p.Controls().ok()).and_then(|c| c.IsPlaybackPositionEnabled().ok()) == Some(false);
    let timeline = session.GetTimelineProperties();
    let (position_ms, duration_ms, start_ticks, updated_at_ms) = match report.read("GetTimelineProperties", timeline) {
        Some(tl) => {
            let start = tl.StartTime().map(|d| d.duration).unwrap_or(0);
            let end = tl.EndTime().map(|d| d.duration).unwrap_or(0);
            let min_seek = tl.MinSeekTime().map(|d| d.duration).unwrap_or(0);
            let max_seek = tl.MaxSeekTime().map(|d| d.duration).unwrap_or(0);
            let pos = tl.Position().map(|d| d.duration).unwrap_or(0);
            let upd = tl.LastUpdatedTime().map(|d| d.universal_time).unwrap_or(0);
            let (pos_ms, dur_ms, origin) = parse_timeline(start, end, min_seek, max_seek, pos);
            (pos_ms, dur_ms, origin, datetime_to_tick_ms(upd))
        }
        None => (0, 0, 0, now_ms()),
    };
    let app_id = tracked.id.clone();

    let key = (session.clone(), title.clone(), artist.clone());
    if title.is_empty() {
        st.clear_art();
    } else if st.art_key.as_ref() != Some(&key) {
        st.art_before = st.art.take().or(st.art_before.take());
        st.art_key = Some(key);
        st.art_tries = 0;
        st.art_due = None;
    }
    // Apps often send the title first and the thumbnail a moment later, so
    // it is read again until the last late look.
    if st.art_key.is_some() && st.art_tries <= ART_RETRIES {
        let settled = st.art_tries == ART_RETRIES && st.art_due.is_none();
        let read = props.as_ref().and_then(read_thumbnail).map(Arc::new);
        st.art = choose_art(read, st.art.take(), st.art_before.as_ref(), settled);
        if st.art_due.is_none() && art_retry_due(st.art_tries) {
            st.art_tries += 1;
            st.art_due = Some(Instant::now() + Duration::from_millis(ART_RETRY_MS));
        } else if settled {
            st.art_tries += 1;
        }
    }
    let told = MediaSnapshot {
        wasapi: false,
        app_id,
        title,
        artist,
        album,
        playing: playback.playing(),
        position_ms,
        duration_ms,
        updated_at_ms,
        rate,
        art: st.art.clone(),
        no_seek,
        player: index,
        players: st.sessions.len(),
    };
    let mut snap = settle(&mut st.sessions[index].songs, told, now_ms());
    snap.player = index;
    snap.players = st.sessions.len();
    Some((snap, start_ticks))
}

fn settle(songs: &mut NewSong, told: MediaSnapshot, now: u64) -> MediaSnapshot {
    if told.title.is_empty() {
        *songs = NewSong::default();
        told
    } else {
        songs.settle(told, now)
    }
}

fn read_thumbnail(props: &windows::Media::Control::GlobalSystemMediaTransportControlsSessionMediaProperties) -> Option<Vec<u8>> {
    let stream = wait_for(props.Thumbnail().ok()?.OpenReadAsync().ok()?).ok()?;
    let size = stream.Size().ok()?;
    if size == 0 || size > MAX_ART_BYTES as u64 {
        return None;
    }
    let reader = DataReader::CreateDataReader(&stream.GetInputStreamAt(0).ok()?).ok()?;
    let n = wait_for(reader.LoadAsync(size as u32).ok()?).ok()?;
    let mut buf = vec![0u8; n as usize];
    reader.ReadBytes(&mut buf).ok()?;
    Some(buf)
}

#[cfg(test)]
mod tests {
    use super::*;

    const APPLE: &str = "AppleInc.AppleMusicWin_nzyj5cx40ttqa!App";

    #[test]
    fn windows_current_session_can_stand_in_for_an_empty_or_failed_scan() {
        assert_eq!(with_current(None, Some(&7)), Some(vec![7]));
        assert_eq!(with_current(Some(vec![]), Some(&7)), Some(vec![7]));
        assert_eq!(with_current(Some(vec![3, 7]), Some(&7)), Some(vec![3, 7]));
        assert_eq!(with_current::<u32>(None, None), None);
        assert_eq!(with_current::<u32>(Some(vec![]), None), Some(vec![]));
    }

    #[test]
    fn unknown_status_tries_the_current_session_then_each_other_candidate_once() {
        let mut candidates = vec![1, 3];
        assert_eq!(fallback(&mut candidates, Some(3)), Some(3));
        assert_eq!(fallback(&mut candidates, Some(3)), Some(1));
        assert_eq!(fallback(&mut candidates, Some(3)), None);
    }

    #[test]
    fn a_missing_status_only_borrows_this_sessions_recent_reading() {
        let mut last = None;
        assert_eq!(playback(&mut last, None, 0), Playback::Unknown);
        assert_eq!(playback(&mut last, Some(true), 100), Playback::Playing);
        assert_eq!(playback(&mut last, None, 1_100), Playback::Recent);
        assert_eq!(playback(&mut last, None, 5_101), Playback::Unknown);
        assert_eq!(playback(&mut last, Some(false), 6_000), Playback::Paused);
        assert_eq!(playback(&mut last, None, 6_500), Playback::Paused);
    }

    #[test]
    fn missing_metadata_keeps_transport_but_not_the_previous_track() {
        let mut songs = NewSong::default();
        let old = MediaSnapshot { title: "old".into(), art: Some(Arc::new(vec![1])), ..Default::default() };
        settle(&mut songs, old, 100);
        let transport = MediaSnapshot { playing: true, position_ms: 42, player: 1, players: 2, ..Default::default() };
        let shown = settle(&mut songs, transport, 101);
        assert!(shown.playing && shown.title.is_empty() && shown.art.is_none());
        assert_eq!((shown.position_ms, shown.player, shown.players), (42, 1, 2));
    }

    #[test]
    fn only_a_successful_empty_scan_clears_the_picture() {
        let mut state = State { art: Some(Arc::new(vec![1])), last_sent: Some(Some(MediaSnapshot::default())), ..Default::default() };
        assert!(!reconcile(&mut state, None));
        assert!(state.art.is_some() && matches!(state.last_sent, Some(Some(_))));
        assert!(reconcile(&mut state, Some(Vec::new())));
        assert!(state.art.is_none());
    }

    #[test]
    fn unchanged_audio_polls_keep_media_keys_without_redrawing() {
        let (tx, events) = EventSender::new(Default::default());
        let (wake, _requests) = mpsc::sync_channel(1);
        let shared = Arc::new(Shared {
            tx, wake, shown: Mutex::default(), pending: Mutex::default(), switch_from: Mutex::default(),
        });
        let weak = Arc::downgrade(&shared);
        let mut state = State::default();
        let snap = MediaSnapshot { wasapi: true, playing: true, ..Default::default() };
        publish(&weak, &mut state, Some((snap.clone(), 0)));
        publish(&weak, &mut state, Some((snap, 0)));
        assert!(matches!(*shared.shown.lock().unwrap(), Shown::Wasapi));
        assert!(matches!(events.try_recv(), Ok(AppEvent::Media(Some(_)))));
        assert!(events.try_recv().is_err());
        publish(&weak, &mut state, None);
        assert!(matches!(*shared.shown.lock().unwrap(), Shown::Empty));
        assert!(matches!(events.try_recv(), Ok(AppEvent::Media(None))));
    }

    #[test]
    fn a_burst_leaves_one_rerun_and_drop_cancels_the_wait() {
        let (wake, requests) = mpsc::sync_channel(1);
        wake.try_send(()).unwrap();
        requests.recv().unwrap();
        wake.try_send(()).unwrap();
        assert!(matches!(wake.try_send(()), Err(mpsc::TrySendError::Full(()))));
        requests.recv().unwrap();
        drop(wake);
        assert_eq!(requests.recv_timeout(Duration::from_secs(30)), Err(RecvTimeoutError::Disconnected));
    }

    #[test]
    fn retries_coalesce_stop_and_restart_on_open_or_recovery() {
        let mut now = Instant::now();
        let mut retry = Retry::default();
        for delay in [1, 3, 10, 30] {
            retry.finish(now, true);
            retry.finish(now + Duration::from_millis(200), true);
            now += Duration::from_secs(delay);
            assert_eq!(retry.due, Some(now));
            retry.begin(now, false);
        }
        retry.finish(now, true);
        assert_eq!(retry.due, None);
        retry.begin(now, true);
        retry.finish(now, true);
        assert_eq!(retry.due, Some(now + Duration::from_secs(1)));
        retry.finish(now, false);
        assert_eq!((retry.attempt, retry.due), (0, None));
    }

    #[test]
    fn timeline_falls_back_to_seek_bounds_when_end_time_is_zero() {
        assert_eq!(parse_timeline(0, 0, 0, 180_000 * TICKS_PER_MS, 45_000 * TICKS_PER_MS), (45_000, 180_000, 0));
        assert_eq!(parse_timeline(10 * TICKS_PER_MS, 100 * TICKS_PER_MS, 0, 0, 40 * TICKS_PER_MS), (30, 90, 10 * TICKS_PER_MS));
        assert_eq!(parse_timeline(0, 0, 0, 0, 0), (0, 0, 0));
    }

    #[test]
    fn apple_music_artist_and_album_are_told_apart() {
        // Apple Music for Windows sends "Artist — Album" as the artist and
        // leaves the album empty.
        let got = artist_and_album(APPLE, "Queen \u{2014} A Night at the Opera", "");
        assert_eq!(got, ("Queen".to_string(), "A Night at the Opera".to_string()));
        let got = artist_and_album(APPLE, "Queen \u{2013} Jazz", "");
        assert_eq!(got, ("Queen".to_string(), "Jazz".to_string()));
    }

    #[test]
    fn other_artists_and_apps_are_left_as_they_are() {
        let keep = |id: &str, a: &str, b: &str| artist_and_album(id, a, b) == (a.to_string(), b.to_string());
        assert!(keep(APPLE, "AC-DC", ""));
        assert!(keep(APPLE, "Queen \u{2014} Live", "Live Killers"));
        assert!(keep("Spotify.exe", "Queen \u{2014} Jazz", ""));
    }
}
