// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! MediaMTX, as a server fed by ffmpeg ([`Camera`]) or as a proxy.

use std::io::{Read as _, Write as _};
use std::net::{Ipv4Addr, SocketAddr, TcpStream};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail};
use serde_json::Value;

use crate::Ctx;
use crate::media::{self, Source};
use crate::proc::{self, Proc};

/// The committed configuration.
pub const CONFIG: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/mediamtx.yml");

/// The path ffmpeg publishes to.
pub const PATH: &str = "cam";

/// How long to wait for the API, or for a path to be ready.
const TIMEOUT: Duration = Duration::from_secs(20);

/// How often MediaMTX is started on new ports when it exits at once: a port
/// [`proc::free_tcp_port`] found was taken before it bound it.
const START_ATTEMPTS: u32 = 4;

/// A running MediaMTX on free loopback ports.
pub struct MediaMtx {
    proc: Proc,
    rtsp_port: u16,
    api_port: u16,
}

impl MediaMtx {
    /// Starts MediaMTX as `name` with the committed configuration, plus the
    /// YAML `paths` (each line indented by two spaces) added under `paths:`.
    pub fn start(ctx: &Ctx, mediamtx: &Path, name: &str, paths: &str) -> Result<Self> {
        let config = if paths.is_empty() {
            PathBuf::from(CONFIG)
        } else {
            let base = std::fs::read_to_string(CONFIG)?;
            let config = ctx.dir.join(format!("{name}.yml"));
            let Some((head, tail)) = base.split_once("\npaths:\n") else {
                bail!("{CONFIG} has no paths: section");
            };
            std::fs::write(&config, format!("{head}\npaths:\n{paths}{tail}"))?;
            config
        };
        let mut attempt = 1;
        loop {
            let rtsp_port = proc::free_tcp_port()?;
            let api_port = proc::free_tcp_port()?;
            let rtp_port = proc::free_udp_pair()?;
            let at = |port: u16| format!("127.0.0.1:{port}");
            let mut cmd = Command::new(mediamtx);
            cmd.arg(&config)
                .env("MTX_RTSPADDRESS", at(rtsp_port))
                .env("MTX_RTPADDRESS", at(rtp_port))
                .env("MTX_RTCPADDRESS", at(rtp_port + 1))
                .env("MTX_APIADDRESS", at(api_port));
            let mut mtx = Self {
                proc: Proc::spawn(ctx, name, cmd)?,
                rtsp_port,
                api_port,
            };
            match mtx.wait_api() {
                Ok(()) => return Ok(mtx),
                Err(e) if attempt < START_ATTEMPTS && mtx.proc.check_running().is_err() => {
                    eprintln!("{name} didn't start (attempt {attempt}), trying new ports: {e}");
                    attempt += 1;
                }
                Err(e) => return Err(e),
            }
        }
    }

    /// The RTSP URL of `path`.
    pub fn url(&self, path: &str) -> String {
        format!("rtsp://127.0.0.1:{}/{path}", self.rtsp_port)
    }

    /// The log so far.
    pub fn log_tail(&self) -> String {
        self.proc.log_tail()
    }

    /// `GET` of the API's `endpoint` over HTTP/1.0: the status and body.
    fn get(&self, endpoint: &str) -> Result<(u16, String)> {
        let addr = SocketAddr::from((Ipv4Addr::LOCALHOST, self.api_port));
        let mut s = TcpStream::connect_timeout(&addr, Duration::from_secs(2))?;
        s.set_read_timeout(Some(Duration::from_secs(5)))?;
        write!(s, "GET {endpoint} HTTP/1.0\r\nHost: 127.0.0.1\r\n\r\n")?;
        let mut response = String::new();
        s.read_to_string(&mut response)?;
        let (head, body) = response
            .split_once("\r\n\r\n")
            .context("no end of HTTP headers")?;
        let status = head
            .split_whitespace()
            .nth(1)
            .and_then(|s| s.parse().ok())
            .context("bad HTTP status line")?;
        Ok((status, body.to_owned()))
    }

    fn wait_api(&mut self) -> Result<()> {
        let deadline = Instant::now() + TIMEOUT;
        loop {
            self.proc.check_running()?;
            match self.get("/v3/paths/list") {
                Ok((200, _)) => return Ok(()),
                Ok(_) | Err(_) if Instant::now() < deadline => {
                    std::thread::sleep(Duration::from_millis(50))
                }
                Ok((status, body)) => bail!("MediaMTX API: {status} {body}"),
                Err(e) => return Err(e.context(format!("MediaMTX API\n{}", self.log_tail()))),
            }
        }
    }

    /// Waits until `path` is ready with `tracks` tracks.
    pub fn wait_ready(&mut self, path: &str, tracks: usize, also: &mut [&mut Proc]) -> Result<()> {
        let deadline = Instant::now() + TIMEOUT;
        loop {
            self.proc.check_running()?;
            for p in also.iter_mut() {
                p.check_running()?;
            }
            let (status, body) = self.get(&format!("/v3/paths/get/{path}"))?;
            if status == 200 {
                let v: Value = serde_json::from_str(&body)?;
                let ready = v.get("ready").and_then(Value::as_bool) == Some(true);
                let n = v
                    .get("tracks")
                    .and_then(Value::as_array)
                    .map_or(0, Vec::len);
                if ready && n == tracks {
                    return Ok(());
                }
            }
            if Instant::now() >= deadline {
                bail!(
                    "MediaMTX path {path} not ready with {tracks} track(s) after {TIMEOUT:?}: \
                     {body}\n{}",
                    self.log_tail()
                );
            }
            std::thread::sleep(Duration::from_millis(100));
        }
    }
}

/// A camera made of third-party parts: ffmpeg publishing a [`Source`] in
/// real time to MediaMTX, which serves it at [`Camera::url`].
pub struct Camera {
    // Declared first, so dropped (killed) first.
    publisher: Proc,
    pub mtx: MediaMtx,
}

impl Camera {
    pub fn start(ctx: &Ctx, mediamtx: &Path, ffmpeg: &Path, source: &Source) -> Result<Self> {
        let mut mtx = MediaMtx::start(ctx, mediamtx, "mediamtx", "")?;
        let mut publisher = media::publish(ctx, ffmpeg, source, &mtx.url(PATH))?;
        mtx.wait_ready(PATH, source.audio.tracks(), &mut [&mut publisher])?;
        Ok(Self { publisher, mtx })
    }

    pub fn url(&self) -> String {
        self.mtx.url(PATH)
    }

    /// Fails if ffmpeg or MediaMTX has exited.
    pub fn check_running(&mut self) -> Result<()> {
        self.publisher.check_running()?;
        self.mtx.proc.check_running()
    }
}
