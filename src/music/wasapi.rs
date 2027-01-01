//! Playback from Core Audio when Windows can't provide a media manager.

use std::sync::Arc;
use std::time::{Duration, Instant};

use windows::Win32::Foundation::HWND;
use windows::Win32::Graphics::Imaging::{CLSID_WICImagingFactory, IWICImagingFactory};
use windows::Win32::System::Com::{CLSCTX_INPROC_SERVER, CoCreateInstance};
use windows::Win32::UI::Input::KeyboardAndMouse::{VK_MEDIA_NEXT_TRACK, VK_MEDIA_PLAY_PAUSE, VK_MEDIA_PREV_TRACK};
use windows::core::{HRESULT, Result};

use super::{MediaSnapshot, MusicAction, debug};
use crate::controls::{audio::Audio, system};
use crate::taskbar::{icons, winwatch};
use crate::taskmgr::sys::exe_path;

const INTERVAL: Duration = Duration::from_secs(2);

pub(super) struct Fallback {
    pub due: Instant,
    audio: Option<Audio>,
    current: Option<Player>,
    error: Option<HRESULT>,
}

struct Player {
    pid: u32,
    path: String,
    window: Option<isize>,
    art: Option<Arc<Vec<u8>>>,
    retry: Instant,
}

impl Fallback {
    pub fn start() -> Self {
        debug::record("GSMTC unavailable; WASAPI fallback active (2s, global media keys)");
        Self { due: Instant::now(), audio: None, current: None, error: None }
    }

    pub fn poll(&mut self) -> Option<MediaSnapshot> {
        let reading = self.read();
        self.due = Instant::now() + INTERVAL;
        match reading {
            Ok(snapshot) => {
                self.error = None;
                snapshot
            }
            Err(error) => {
                if self.error != Some(error.code()) {
                    debug::record(format_args!("WASAPI scan failed ({:?})", error.code()));
                    self.error = Some(error.code());
                }
                self.audio = None;
                None
            }
        }
    }

    fn read(&mut self) -> Result<Option<MediaSnapshot>> {
        let previous = self.current.as_ref().map(|player| player.pid);
        let audio = match &mut self.audio {
            Some(audio) => audio,
            None => self.audio.insert(Audio::new()?),
        };
        let mut streams = audio.playback(previous)?;
        rank(&mut streams, previous);
        let selected = streams.into_iter().find_map(|(pid, active, _)| Some((pid, active, exe_path(pid)?)));
        let Some((pid, playing, path)) = selected else {
            self.current = None;
            return Ok(None);
        };
        let now = Instant::now();
        let mut player = self.current.take().filter(|old| old.pid == pid && old.path == path)
            .unwrap_or(Player { pid, path, window: None, art: None, retry: now });
        if player.window.is_some_and(|handle| !matches_window(handle, &player.path)) {
            player.window = None;
            player.art = None;
            player.retry = now;
        }
        if player.art.is_none() && now >= player.retry {
            player.window = player.window.or_else(|| main_window(pid, &player.path));
            player.art = player.window.and_then(|handle| window_png(handle).ok()).map(Arc::new);
            player.retry = now + Duration::from_secs(10);
        }
        if !playing && player.window.is_none() { return Ok(None); }
        if previous != Some(pid) {
            debug::record(format_args!("WASAPI pid={pid} window={} icon={}", player.window.is_some(), player.art.is_some()));
        }
        let app_id = player.path.rsplit('\\').next().unwrap_or_default().to_string();
        let title = player.window.map(|handle| winwatch::title_of(HWND(handle as *mut _)))
            .filter(|title| !title.trim().is_empty()).unwrap_or_else(|| super::panel::app_name(&app_id));
        let snapshot = MediaSnapshot {
            wasapi: true, app_id, title, playing, art: player.art.clone(), no_seek: true, players: 1,
            ..Default::default()
        };
        self.current = Some(player);
        Ok(Some(snapshot))
    }
}

fn rank(streams: &mut [(u32, bool, f32)], previous: Option<u32>) {
    streams.sort_by_key(|&(pid, active, peak)| (!active, peak <= 0.0, Some(pid) != previous));
}

fn matches_window(handle: isize, path: &str) -> bool {
    let hwnd = HWND(handle as *mut _);
    winwatch::is_open(handle) && winwatch::process_of(hwnd).1.eq_ignore_ascii_case(path)
}

fn main_window(pid: u32, path: &str) -> Option<isize> {
    let mut sibling = None;
    for handle in winwatch::task_handles() {
        let (owner, program) = winwatch::process_of(HWND(handle as *mut _));
        if owner == pid { return Some(handle); }
        if sibling.is_none() && program.eq_ignore_ascii_case(path) { sibling = Some(handle); }
    }
    sibling
}

fn window_png(handle: isize) -> Result<Vec<u8>> {
    let icon = icons::window_icon_handle(handle)?;
    unsafe {
        let wic: IWICImagingFactory = CoCreateInstance(&CLSID_WICImagingFactory, None, CLSCTX_INPROC_SERVER)?;
        let bitmap = wic.CreateBitmapFromHICON(icon)?;
        crate::clipboard::imaging::encode_png(&wic, &bitmap)
    }
}

fn media_key(action: MusicAction) -> Option<u16> {
    match action {
        MusicAction::PlayPause => Some(VK_MEDIA_PLAY_PAUSE.0),
        MusicAction::Next => Some(VK_MEDIA_NEXT_TRACK.0),
        MusicAction::Prev => Some(VK_MEDIA_PREV_TRACK.0),
        MusicAction::Seek(_) | MusicAction::Switch => None,
    }
}

pub(super) fn press(action: MusicAction) {
    if let Some(key) = media_key(action) { system::send_keys(&[key]); }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn audible_streams_win_without_switching_on_each_peak() {
        let mut streams = [(2, true, 0.7), (1, true, 0.1), (3, true, 0.0)];
        rank(&mut streams, Some(1));
        assert_eq!(streams[0].0, 1);
        streams[0].2 = 0.0;
        rank(&mut streams, Some(1));
        assert_eq!(streams[0].0, 2);
    }

    #[test]
    fn even_a_quiet_active_stream_beats_the_paused_player() {
        let mut streams = [(1, false, 0.5), (2, true, 0.0)];
        rank(&mut streams, Some(1));
        assert_eq!(streams[0].0, 2);
    }

    #[test]
    fn only_transport_buttons_send_media_keys() {
        assert_eq!(media_key(MusicAction::PlayPause), Some(VK_MEDIA_PLAY_PAUSE.0));
        assert_eq!(media_key(MusicAction::Next), Some(VK_MEDIA_NEXT_TRACK.0));
        assert_eq!(media_key(MusicAction::Prev), Some(VK_MEDIA_PREV_TRACK.0));
        assert_eq!(media_key(MusicAction::Switch), None);
        assert_eq!(media_key(MusicAction::Seek(0.5)), None);
    }
}
