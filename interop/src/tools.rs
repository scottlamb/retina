// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Finding the external programs, and skipping tests that lack them.

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Mutex, OnceLock};

/// Where `interop/fetch-tools.sh` installs its pinned builds by default.
pub const TOOLS_DIR: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../target/interop-tools/bin");

/// The variable that names `program`'s path: `RETINA_INTEROP_` and the name
/// in upper case, other characters as `_` (`gst-launch-1.0` is
/// `RETINA_INTEROP_GST_LAUNCH_1_0`).
pub fn env_name(program: &str) -> String {
    let mut name = String::from("RETINA_INTEROP_");
    name.extend(program.chars().map(|c| {
        if c.is_ascii_alphanumeric() {
            c.to_ascii_uppercase()
        } else {
            '_'
        }
    }));
    name
}

/// Finds `program`: first as its variable ([`env_name`]) names it, then in
/// `$RETINA_INTEROP_TOOLS_DIR` (default [`TOOLS_DIR`]), then on `PATH`.
pub fn find(program: &str) -> Option<PathBuf> {
    if let Some(path) = std::env::var_os(env_name(program)) {
        return Some(path.into());
    }
    let dir = std::env::var_os("RETINA_INTEROP_TOOLS_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(TOOLS_DIR));
    let candidate = dir.join(program);
    if candidate.is_file() {
        return Some(candidate);
    }
    std::env::split_paths(&std::env::var_os("PATH")?)
        .map(|dir| dir.join(program))
        .find(|candidate| candidate.is_file())
}

/// True if `RETINA_INTEROP_REQUIRE_ALL` is set (and not `0`): a missing
/// program fails the test rather than skipping it.
pub fn require_all() -> bool {
    std::env::var_os("RETINA_INTEROP_REQUIRE_ALL").is_some_and(|v| !v.is_empty() && v != "0")
}

/// True if `program` is named in `RETINA_INTEROP_OPTIONAL` (space-separated):
/// its absence skips a test even under [`require_all`].
fn optional(program: &str) -> bool {
    std::env::var("RETINA_INTEROP_OPTIONAL")
        .is_ok_and(|v| v.split_whitespace().any(|p| p == program))
}

/// Skips `test` for `why`: says so on stderr, or panics under
/// [`require_all`].
pub fn skip(test: &str, why: &str) {
    skip_unless_required(test, why, require_all())
}

fn skip_unless_required(test: &str, why: &str, required: bool) {
    if required {
        panic!("{test}: {why} (and RETINA_INTEROP_REQUIRE_ALL is set)");
    }
    eprintln!("SKIPPED {test}: {why}");
}

/// The programs a test found.
#[derive(Debug)]
pub struct Tools(HashMap<&'static str, PathBuf>);

impl Tools {
    /// The path of `program`, which the test must have required.
    pub fn get(&self, program: &str) -> &Path {
        self.0
            .get(program)
            .unwrap_or_else(|| panic!("{program} wasn't required"))
    }
}

/// Finds every one of `programs`, or skips `test` and returns `None`.
pub fn require(test: &str, programs: &[&'static str]) -> Option<Tools> {
    let mut found = HashMap::new();
    let mut missing = Vec::new();
    for &program in programs {
        match find(program) {
            Some(path) => {
                found.insert(program, path);
            }
            None => missing.push(program),
        }
    }
    if missing.is_empty() {
        return Some(Tools(found));
    }
    let vars: Vec<String> = missing.iter().map(|p| env_name(p)).collect();
    let required = require_all() && !missing.iter().all(|p| optional(p));
    skip_unless_required(
        test,
        &format!(
            "{} not found; put it on PATH or name it with {} (interop/fetch-tools.sh fetches \
             MediaMTX, ffmpeg and ffprobe; interop/Dockerfile has all but VLC)",
            missing.join(", "),
            vars.join(", "),
        ),
        required,
    );
    None
}

/// The encoders `ffmpeg -encoders` lists.
fn ffmpeg_encoders(ffmpeg: &Path) -> HashSet<String> {
    static CACHE: OnceLock<Mutex<HashMap<PathBuf, HashSet<String>>>> = OnceLock::new();
    let mut cache = CACHE.get_or_init(Default::default).lock().unwrap();
    cache
        .entry(ffmpeg.to_owned())
        .or_insert_with(|| {
            let Ok(out) = Command::new(ffmpeg)
                .args(["-hide_banner", "-encoders"])
                .stdin(Stdio::null())
                .output()
            else {
                return HashSet::new();
            };
            // Lines like ` V....D libx264  libx264 H.264 / AVC ...`.
            String::from_utf8_lossy(&out.stdout)
                .lines()
                .filter_map(|l| {
                    let mut words = l.split_whitespace();
                    let flags = words.next()?;
                    (flags.len() == 6).then_some(())?;
                    words.next().map(str::to_owned)
                })
                .collect()
        })
        .clone()
}

/// True if the found ffmpeg has all of `encoders`, else skips `test`.
pub fn require_encoders(test: &str, tools: &Tools, encoders: &[&str]) -> bool {
    let ffmpeg = tools.get("ffmpeg");
    let have = ffmpeg_encoders(ffmpeg);
    let missing: Vec<&str> = encoders
        .iter()
        .copied()
        .filter(|e| !have.contains(*e))
        .collect();
    if missing.is_empty() {
        return true;
    }
    skip(
        test,
        &format!(
            "{} lacks encoder(s) {}; interop/fetch-tools.sh fetches an ffmpeg with them",
            ffmpeg.display(),
            missing.join(", ")
        ),
    );
    false
}

/// True if GStreamer has every one of `elements` (`gst-inspect-1.0`, which
/// `tools` must have), else skips `test`.
pub fn require_gst_elements(test: &str, tools: &Tools, elements: &[&str]) -> bool {
    let inspect = tools.get("gst-inspect-1.0");
    let missing: Vec<&str> = elements
        .iter()
        .copied()
        .filter(|e| {
            !Command::new(inspect)
                .arg("--exists")
                .arg(e)
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status()
                .is_ok_and(|s| s.success())
        })
        .collect();
    if missing.is_empty() {
        return true;
    }
    skip(
        test,
        &format!("GStreamer lacks element(s) {}", missing.join(", ")),
    );
    false
}
