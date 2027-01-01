//! Local diagnostics for the media-detection build. No disk work in event handlers.

use std::collections::BTreeMap;
use std::fs::OpenOptions;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

const FILE: &str = "music-debug.log";
const LIMIT: usize = 256 * 1024;

pub(super) type Triggers = BTreeMap<&'static str, u32>;

fn paths() -> Vec<PathBuf> {
    if crate::store::STORE { return Vec::new(); }
    let Ok(exe) = std::env::current_exe() else { return Vec::new() };
    let mut paths = vec![exe.with_file_name(FILE)];
    if exe.parent() != crate::setup::install::installed().as_deref() {
        paths.push(crate::config::data_dir().join(FILE));
    }
    paths
}

fn append(path: &Path, line: &str) -> io::Result<()> {
    let mut file = OpenOptions::new().create(true).append(true).open(path)?;
    if file.metadata()?.len() + line.len() as u64 > LIMIT as u64 {
        drop(file);
        return std::fs::write(path, line);
    }
    file.write_all(line.as_bytes())
}

pub(super) fn record(detail: impl std::fmt::Display) {
    static PATHS: OnceLock<Vec<PathBuf>> = OnceLock::new();
    let paths = PATHS.get_or_init(paths);
    if paths.is_empty() { return; }
    let mut line = format!("{} {detail}", chrono::Local::now().format("%Y-%m-%d %H:%M:%S%.3f"));
    line.truncate(line.floor_char_boundary(LIMIT - 1));
    line.push('\n');
    for path in paths {
        if let Err(error) = append(path, &line) {
            crate::log::debug(&format!("{FILE}: {error}"));
        }
    }
}

#[derive(Default)]
pub(super) struct Trace {
    pub detail: String,
    previous: String,
    counts: Triggers,
}

impl Trace {
    fn should_write(&mut self, triggers: Triggers) -> bool {
        let mut write = self.detail != self.previous;
        for (reason, count) in triggers {
            write |= !self.counts.contains_key(reason) || matches!(reason, "open" | "switch" | "player" | "retry");
            let total = self.counts.entry(reason).or_default();
            *total = total.saturating_add(count);
        }
        std::mem::swap(&mut self.detail, &mut self.previous);
        self.detail.clear();
        write
    }

    pub fn finish(&mut self, triggers: Triggers) {
        if self.should_write(triggers) {
            let pending: Triggers = self.counts.iter().filter(|(_, count)| **count > 0).map(|(&name, &count)| (name, count)).collect();
            record(format_args!("refresh {pending:?}{}", self.previous));
            for count in self.counts.values_mut() { *count = 0; }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unchanged_timeline_events_are_counted_without_rewriting_the_log() {
        let mut trace = Trace::default();
        let tick = Triggers::from([("TimelinePropertiesChanged", 1)]);
        trace.detail.push_str("playing");
        assert!(trace.should_write(tick.clone()));
        trace.detail.push_str("playing");
        assert!(!trace.should_write(tick.clone()));
        assert_eq!(trace.counts["TimelinePropertiesChanged"], 2);
        trace.detail.push_str("paused");
        assert!(trace.should_write(tick));
    }

    #[test]
    fn the_log_appends_until_the_next_line_would_exceed_the_cap() {
        let path = std::env::temp_dir().join(format!("music-debug-{}.log", std::process::id()));
        std::fs::write(&path, vec![b'-'; LIMIT - 3]).unwrap();
        append(&path, "ok\n").unwrap();
        assert_eq!(std::fs::metadata(&path).unwrap().len(), LIMIT as u64);
        append(&path, "new\n").unwrap();
        assert_eq!(std::fs::read_to_string(&path).unwrap(), "new\n");
        std::fs::remove_file(path).unwrap();
    }
}
