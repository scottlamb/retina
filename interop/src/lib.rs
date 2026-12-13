// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Interop tests: Retina against RTSP servers and clients that aren't ours.
//!
//! The stream is not ours, so a test against it doesn't repeat our own
//! reading of the RFCs (as rocko's `mediamtx.rs` puts it).
//!
//! *   `tests/client.rs`: Retina's client reads MediaMTX (published by
//!     ffmpeg), live555's `testOnDemandRTSPServer` and `live555ProxyServer`,
//!     and gst-rtsp-server's `test-launch`, over TCP and UDP.
//! *   `tests/server.rs`: Retina's server, as the `proxy` example (a Retina
//!     client upstream, `server::ConnectionCore` downstream), is read by
//!     ffmpeg, GStreamer's `rtspsrc`, live555's `openRTSP`, VLC, and
//!     MediaMTX as a proxy.
//!
//! # How the output is checked
//!
//! Every test starts from the same kind of clip ([`media::Source`]): ffmpeg
//! encodes 30 seconds of `testsrc2` (whose frames all differ, with a frame
//! counter) and seeded noise into Matroska, H.264 or H.265 with AAC or Opus.
//! The reference is ffmpeg's `framemd5` of every decoded video frame and of
//! every audio packet as stored. The output at the far end (Retina's frames,
//! or the file another client wrote) is decoded the same way, without a
//! single error message from the decoder, and its hashes must be a
//! contiguous run of the reference's: no frame lost, repeated, reordered or
//! changed, from the random access point the reader started at.
//!
//! # Running
//!
//! The tests are `#[ignore]`d, so plain `cargo test` only builds them:
//!
//! ```text
//! interop/fetch-tools.sh       # pinned MediaMTX, ffmpeg and ffprobe, once
//! cargo test -p retina-interop -- --ignored --nocapture
//! scripts/interop.sh           # all of them, in Docker (interop/Dockerfile)
//! ```
//!
//! Each finds its programs as [`tools::find`] says, and is skipped, with a
//! `SKIPPED` line on stderr, when one is missing. With
//! `RETINA_INTEROP_REQUIRE_ALL=1` (as in Docker), a missing program fails
//! the test instead, unless it's named in `RETINA_INTEROP_OPTIONAL`
//! (space-separated; Docker names `cvlc`, as Debian's VLC has no RTSP
//! client).
//!
//! Each test's files (the clip, logs of every program it started, what was
//! received) are left in `target/tmp/<test>/` for a look after a failure.

pub mod capture;
pub mod media;
pub mod mediamtx;
pub mod proc;
pub mod tools;

use std::path::PathBuf;

/// One test's name and its directory of files.
pub struct Ctx {
    pub name: String,
    pub dir: PathBuf,
}

impl Ctx {
    /// Creates (empty) `tmp/name`; `tmp` is a test's `env!("CARGO_TARGET_TMPDIR")`.
    pub fn new(tmp: &str, name: &str) -> anyhow::Result<Self> {
        let dir = PathBuf::from(tmp).join(name);
        match std::fs::remove_dir_all(&dir) {
            Ok(()) => {}
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(anyhow::Error::new(e).context(format!("{}", dir.display()))),
        }
        std::fs::create_dir_all(&dir)?;
        eprintln!("{name}: files in {}", dir.display());
        Ok(Self {
            name: name.to_owned(),
            dir,
        })
    }
}
