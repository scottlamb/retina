// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Retina's server, as the `proxy` example, read by third-party RTSP clients.
//!
//! The chain is ffmpeg → MediaMTX → proxy (Retina's client upstream,
//! `server::ConnectionCore` downstream, video repacketized by
//! `VideoPacketizer`, audio passed through) → the client under test, which
//! writes what it got to a file for ffmpeg to check against the clip. See the
//! crate's documentation (`src/lib.rs`).
//!
//! The proxy is built with `cargo build -p proxy` on first use, or taken from
//! `RETINA_INTEROP_PROXY`.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;
use std::time::Duration;

use anyhow::{Context as _, Result, bail};
use retina_interop::media::{self, Audio, Source, Video};
use retina_interop::mediamtx::{Camera, MediaMtx};
use retina_interop::proc::{self, Proc};
use retina_interop::{Ctx, tools};

const TMP: &str = env!("CARGO_TARGET_TMPDIR");

/// Video frames a client reads: three groups of pictures.
const VIDEO_FRAMES: usize = 90;

/// Audio frames a client reads: about two seconds.
const AUDIO_FRAMES: usize = 100;

/// Fewer than [`VIDEO_FRAMES`], for clients that read for a duration
/// rather than a frame count.
const MIN_VIDEO_FRAMES: usize = 60;

/// How long clients that read for a duration (GStreamer, openRTSP, VLC)
/// read.
const READ_FOR: Duration = Duration::from_secs(5);

/// How long a client may take.
const CLIENT_TIMEOUT: Duration = Duration::from_secs(30);

/// The proxy example's binary.
fn proxy_bin() -> Result<PathBuf> {
    if let Some(p) = std::env::var_os("RETINA_INTEROP_PROXY") {
        return Ok(p.into());
    }
    static BUILT: OnceLock<Result<PathBuf, String>> = OnceLock::new();
    BUILT
        .get_or_init(|| build_proxy().map_err(|e| format!("{e:#}")))
        .clone()
        .map_err(anyhow::Error::msg)
}

fn build_proxy() -> Result<PathBuf> {
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let out = Command::new(cargo)
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/.."))
        .args(["build", "--quiet", "-p", "proxy", "--message-format=json"])
        .stderr(std::process::Stdio::inherit())
        .output()
        .context("running cargo build -p proxy")?;
    if !out.status.success() {
        bail!("cargo build -p proxy failed: {}", out.status);
    }
    for line in String::from_utf8_lossy(&out.stdout).lines() {
        let Ok(v) = serde_json::from_str::<serde_json::Value>(line) else {
            continue;
        };
        if v["reason"] == "compiler-artifact"
            && v["target"]["name"] == "proxy"
            && let Some(exe) = v["executable"].as_str()
        {
            return Ok(exe.into());
        }
    }
    bail!("cargo build -p proxy named no executable")
}

/// The source of a test: ffmpeg → MediaMTX → proxy.
struct Chain {
    // Dropped in this order: the proxy, then the camera.
    proxy: Proc,
    camera: Camera,
    port: u16,
}

impl Chain {
    /// Starts the chain; the proxy reads MediaMTX over `upstream` (`tcp` or
    /// `udp`).
    fn start(ctx: &Ctx, tools: &tools::Tools, source: &Source, upstream: &str) -> Result<Self> {
        let proxy_bin = proxy_bin()?;
        let camera = Camera::start(ctx, tools.get("mediamtx"), tools.get("ffmpeg"), source)?;
        let port = proc::free_tcp_port()?;
        let mut cmd = Command::new(proxy_bin);
        cmd.args(["--url", &camera.url(), "--transport", upstream])
            .args(["--listen", &format!("127.0.0.1:{port}"), "--path", "stream"])
            .env("RUST_LOG", "info");
        let mut proxy = Proc::spawn(ctx, "proxy", cmd)?;
        proc::wait_listening(&mut proxy, port, Duration::from_secs(20))?;
        Ok(Self {
            proxy,
            camera,
            port,
        })
    }

    fn url(&self) -> String {
        format!("rtsp://127.0.0.1:{}/stream", self.port)
    }

    /// Fails if any part has exited.
    fn check_running(&mut self) -> Result<()> {
        self.camera.check_running()?;
        self.proxy.check_running()
    }
}

/// Skips unless every program and the clip's encoders are found.
fn require(
    name: &str,
    programs: &[&'static str],
    video: Video,
    audio: Audio,
) -> Option<tools::Tools> {
    let tools = tools::require(name, programs)?;
    tools::require_encoders(name, &tools, &media::encoders(video, audio)).then_some(tools)
}

/// ffmpeg reads `url` over RTP/AVP/TCP: decodes [`VIDEO_FRAMES`] video
/// frames and takes [`AUDIO_FRAMES`] audio packets as they are, hashing
/// each into `<name>-{video,audio}.framemd5`. Fails if ffmpeg says
/// anything at level `error`.
fn ffmpeg_read(
    ctx: &Ctx,
    ffmpeg: &Path,
    name: &str,
    url: &str,
    audio: Audio,
) -> Result<(Vec<String>, Vec<String>)> {
    let video_out = ctx.dir.join(format!("{name}-video.framemd5"));
    let audio_out = ctx.dir.join(format!("{name}-audio.framemd5"));
    let mut cmd = Command::new(ffmpeg);
    cmd.args([
        "-hide_banner",
        "-nostdin",
        "-v",
        "error",
        "-rtsp_transport",
        "tcp",
        "-i",
        url,
    ])
    .args(["-map", "0:v:0", "-fps_mode", "passthrough"])
    .args(["-frames:v", &VIDEO_FRAMES.to_string(), "-f", "framemd5"])
    .arg(&video_out);
    if audio != Audio::None {
        cmd.args(["-map", "0:a:0", "-c", "copy"])
            .args(["-frames:a", &AUDIO_FRAMES.to_string(), "-f", "framemd5"])
            .arg(&audio_out);
    }
    let log = proc::run(ctx, name, cmd, CLIENT_TIMEOUT)?;
    if !log.trim().is_empty() {
        bail!("{name} complained:\n{log}");
    }
    let read = |p: &Path| -> Result<Vec<String>> {
        Ok(media::parse_framemd5(
            &std::fs::read_to_string(p).with_context(|| format!("{}", p.display()))?,
        ))
    };
    let video = read(&video_out)?;
    let audio = if audio == Audio::None {
        Vec::new()
    } else {
        read(&audio_out)?
    };
    Ok((video, audio))
}

/// Decodes a raw (Annex B) video file another client wrote and checks it.
fn check_raw_video(
    ctx: &Ctx,
    ffmpeg: &Path,
    source: &Source,
    who: &str,
    file: &Path,
    min: usize,
) -> Result<()> {
    let decoded = media::decode_video(
        ctx,
        ffmpeg,
        &format!("{who}-decoded"),
        [
            "-f".as_ref(),
            source.video.raw_format().as_ref(),
            "-i".as_ref(),
            file.as_os_str(),
        ],
    )?;
    source.check_video(who, &decoded, min)
}

/// ffmpeg reads the proxy.
async fn ffmpeg(name: &str, video: Video, audio: Audio, upstream: &str) -> Result<()> {
    let Some(tools) = require(name, &["mediamtx", "ffmpeg"], video, audio) else {
        return Ok(());
    };
    let ffmpeg = tools.get("ffmpeg");
    let ctx = Ctx::new(TMP, name)?;
    let source = Source::encode(&ctx, ffmpeg, video, audio)?;
    let mut chain = Chain::start(&ctx, &tools, &source, upstream)?;
    let read = ffmpeg_read(&ctx, ffmpeg, "ffmpeg-reader", &chain.url(), audio);
    let (v, a) = proc::and_also(read, chain.check_running())?;
    source.check_video("ffmpeg", &v, VIDEO_FRAMES)?;
    if audio != Audio::None {
        source.check_audio("ffmpeg", &a, AUDIO_FRAMES)?;
    }
    Ok(())
}

/// GStreamer's `rtspsrc` reads the proxy over TCP for [`READ_FOR`] and
/// writes the video, depayloaded and parsed, to a file; the audio goes to a
/// `fakesink`.
async fn gst_rtspsrc(name: &str, video: Video, audio: Audio) -> Result<()> {
    let Some(tools) = require(
        name,
        &["mediamtx", "ffmpeg", "gst-launch-1.0", "gst-inspect-1.0"],
        video,
        audio,
    ) else {
        return Ok(());
    };
    let depay = match video {
        Video::H264 => ["rtph264depay", "h264parse"],
        Video::H265 => ["rtph265depay", "h265parse"],
    };
    if !tools::require_gst_elements(
        name,
        &tools,
        &["rtspsrc", depay[0], depay[1], "filesink", "fakesink"],
    ) {
        return Ok(());
    }
    let ffmpeg = tools.get("ffmpeg");
    let ctx = Ctx::new(TMP, name)?;
    let source = Source::encode(&ctx, ffmpeg, video, audio)?;
    let mut chain = Chain::start(&ctx, &tools, &source, "tcp")?;
    let out = ctx.dir.join("gst-video.raw");
    let caps = match video {
        Video::H264 => "video/x-h264,stream-format=byte-stream,alignment=au",
        Video::H265 => "video/x-h265,stream-format=byte-stream,alignment=au",
    };
    let mut cmd = Command::new(tools.get("gst-launch-1.0"));
    cmd.args([
        "-e", // On SIGINT, end the stream so the file is complete.
        "rtspsrc",
        &format!("location={}", chain.url()),
        "protocols=tcp",
        "name=src",
        "src.",
        "!",
        "application/x-rtp,media=video",
        "!",
        depay[0],
        "!",
        depay[1],
        "config-interval=-1",
        "!",
        caps,
        "!",
        "filesink",
        &format!("location={}", out.display()),
    ]);
    if audio != Audio::None {
        cmd.args([
            "src.",
            "!",
            "application/x-rtp,media=audio",
            "!",
            "fakesink",
        ]);
    }
    let mut gst = Proc::spawn(&ctx, "gst-launch", cmd)?;
    std::thread::sleep(READ_FOR);
    proc::and_also(gst.check_running(), chain.check_running())?;
    gst.interrupt()?;
    let result = gst.wait_success(CLIENT_TIMEOUT);
    proc::and_also(result, chain.check_running())?;
    check_raw_video(&ctx, ffmpeg, &source, "gst", &out, MIN_VIDEO_FRAMES)
}

/// live555's `openRTSP` reads the proxy over TCP (`-t`) for [`READ_FOR`],
/// writing each stream to a file.
async fn openrtsp(name: &str, video: Video, audio: Audio) -> Result<()> {
    let Some(tools) = require(name, &["mediamtx", "ffmpeg", "openRTSP"], video, audio) else {
        return Ok(());
    };
    let ffmpeg = tools.get("ffmpeg");
    let ctx = Ctx::new(TMP, name)?;
    let source = Source::encode(&ctx, ffmpeg, video, audio)?;
    let mut chain = Chain::start(&ctx, &tools, &source, "tcp")?;
    let mut cmd = Command::new(tools.get("openRTSP"));
    cmd.current_dir(&ctx.dir).args([
        "-t",
        "-d",
        &READ_FOR.as_secs().to_string(),
        "-F",
        "openrtsp-",
        &chain.url(),
    ]);
    let result = proc::run(&ctx, "openRTSP", cmd, CLIENT_TIMEOUT);
    proc::and_also(result, chain.check_running())?;
    let file = ctx
        .dir
        .join(format!("openrtsp-video-{}-1", video.encoding_name()));
    check_raw_video(&ctx, ffmpeg, &source, "openRTSP", &file, MIN_VIDEO_FRAMES)
}

/// VLC (`cvlc`) reads the proxy over TCP for [`READ_FOR`], remuxing it to
/// MPEG-TS without transcoding.
async fn vlc(name: &str, video: Video, audio: Audio) -> Result<()> {
    let Some(tools) = require(name, &["mediamtx", "ffmpeg", "cvlc"], video, audio) else {
        return Ok(());
    };
    let ffmpeg = tools.get("ffmpeg");
    let ctx = Ctx::new(TMP, name)?;
    let source = Source::encode(&ctx, ffmpeg, video, audio)?;
    let mut chain = Chain::start(&ctx, &tools, &source, "tcp")?;
    let out = ctx.dir.join("vlc.ts");
    let mut cmd = Command::new(tools.get("cvlc"));
    cmd.args(["-I", "dummy", "--rtsp-tcp"])
        .arg(format!(
            "--sout=#std{{access=file,mux=ts,dst={}}}",
            out.display()
        ))
        .arg(chain.url());
    // Stopped by SIGINT: `--run-time` doesn't stop VLC 3.0.24 (macOS)
    // reading RTSP.
    let mut vlc = Proc::spawn(&ctx, "vlc", cmd)?;
    std::thread::sleep(READ_FOR);
    proc::and_also(vlc.check_running(), chain.check_running())?;
    vlc.interrupt()?;
    // Its exit status doesn't matter: the file is checked. (The macOS
    // build dies of the SIGINT.)
    let result = vlc.wait_timeout(CLIENT_TIMEOUT);
    proc::and_also(result, chain.check_running())?;
    let decoded = media::decode_video(
        &ctx,
        ffmpeg,
        "vlc-decoded",
        ["-i".as_ref(), out.as_os_str()],
    )?;
    source.check_video("VLC", &decoded, MIN_VIDEO_FRAMES)
}

/// MediaMTX proxies the proxy (pulling over TCP), and ffmpeg reads that.
async fn mediamtx_proxy(name: &str, video: Video, audio: Audio) -> Result<()> {
    let Some(tools) = require(name, &["mediamtx", "ffmpeg"], video, audio) else {
        return Ok(());
    };
    let ffmpeg = tools.get("ffmpeg");
    let ctx = Ctx::new(TMP, name)?;
    let source = Source::encode(&ctx, ffmpeg, video, audio)?;
    let mut chain = Chain::start(&ctx, &tools, &source, "tcp")?;
    let paths = format!(
        "  proxied:\n    source: {}\n    rtspTransport: tcp\n",
        chain.url()
    );
    let mut mtx = MediaMtx::start(&ctx, tools.get("mediamtx"), "mediamtx-proxy", &paths)?;
    mtx.wait_ready("proxied", audio.tracks(), &mut [])?;
    let read = ffmpeg_read(&ctx, ffmpeg, "ffmpeg-reader", &mtx.url("proxied"), audio);
    let (v, a) = proc::and_also(read, chain.check_running())?;
    source.check_video("MediaMTX proxy → ffmpeg", &v, VIDEO_FRAMES)?;
    if audio != Audio::None {
        source.check_audio("MediaMTX proxy → ffmpeg", &a, AUDIO_FRAMES)?;
    }
    Ok(())
}

/// Defines `#[ignore]`d tests, each named for its cell: `name => f(args)`
/// runs `f(name, args)`.
macro_rules! cells {
    ($($name:ident => $f:ident($($arg:expr),*);)*) => {
        $(
            #[tokio::test]
            #[ignore = "starts external programs; see src/lib.rs"]
            async fn $name() -> Result<()> {
                $f(stringify!($name), $($arg),*).await
            }
        )*
    };
}

cells! {
    proxy_ffmpeg_h264_aac => ffmpeg(Video::H264, Audio::Aac, "tcp");
    proxy_ffmpeg_h264_opus => ffmpeg(Video::H264, Audio::Opus, "tcp");
    proxy_ffmpeg_h265_aac => ffmpeg(Video::H265, Audio::Aac, "tcp");
    proxy_ffmpeg_h265_opus => ffmpeg(Video::H265, Audio::Opus, "tcp");
    proxy_udp_upstream_ffmpeg_h264_aac => ffmpeg(Video::H264, Audio::Aac, "udp");

    proxy_gst_rtspsrc_h264_aac => gst_rtspsrc(Video::H264, Audio::Aac);
    proxy_gst_rtspsrc_h265_opus => gst_rtspsrc(Video::H265, Audio::Opus);

    proxy_openrtsp_h264_aac => openrtsp(Video::H264, Audio::Aac);
    proxy_openrtsp_h265_aac => openrtsp(Video::H265, Audio::Aac);

    proxy_vlc_h264_aac => vlc(Video::H264, Audio::Aac);
    proxy_vlc_h265_aac => vlc(Video::H265, Audio::Aac);

    proxy_mediamtx_proxy_h264_aac => mediamtx_proxy(Video::H264, Audio::Aac);
    proxy_mediamtx_proxy_h265_opus => mediamtx_proxy(Video::H265, Audio::Opus);
}
