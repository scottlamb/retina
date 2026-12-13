// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Retina's client against third-party RTSP servers, over TCP and UDP.
//! See the crate's documentation (`src/lib.rs`) for how to run them and what
//! they check.

use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail};
use retina_interop::capture::{self, Capture, Want};
use retina_interop::media::{self, Audio, Source, Video};
use retina_interop::mediamtx::Camera;
use retina_interop::proc::{self, Proc};
use retina_interop::{Ctx, tools};

const TMP: &str = env!("CARGO_TARGET_TMPDIR");

/// Video frames to read: three groups of pictures.
const VIDEO_FRAMES: usize = 90;

/// Audio frames to read: about two seconds.
const AUDIO_FRAMES: usize = 100;

/// Checks what Retina read against the clip: no problems reported, every
/// video frame decodes as the reference's did, and the audio frames are the
/// reference's packets.
fn check(ctx: &Ctx, ffmpeg: &Path, source: &Source, cap: &Capture, want: &Want) -> Result<()> {
    if !cap.problems.is_empty() {
        bail!("Retina reported problems: {:#?}", cap.problems);
    }
    if want.video_frames > 0 {
        let decoded = media::decode_video(
            ctx,
            ffmpeg,
            "retina-video",
            [
                "-f".as_ref(),
                source.video.raw_format().as_ref(),
                "-i".as_ref(),
                cap.video_file.as_os_str(),
            ],
        )?;
        if decoded.len() != cap.video_frames {
            bail!(
                "Retina wrote {} video frames; ffmpeg decoded {}",
                cap.video_frames,
                decoded.len()
            );
        }
        source.check_video("Retina", &decoded, want.video_frames)?;
    }
    if want.audio_frames > 0 {
        source.check_audio("Retina", &cap.audio_md5, want.audio_frames)?;
    }
    Ok(())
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

fn audio_frames(audio: Audio) -> usize {
    if audio == Audio::None {
        0
    } else {
        AUDIO_FRAMES
    }
}

/// MediaMTX, fed by ffmpeg.
async fn mediamtx(name: &str, video: Video, audio: Audio, transport: &str) -> Result<()> {
    let Some(tools) = require(name, &["mediamtx", "ffmpeg"], video, audio) else {
        return Ok(());
    };
    let ffmpeg = tools.get("ffmpeg");
    let ctx = Ctx::new(TMP, name)?;
    let source = Source::encode(&ctx, ffmpeg, video, audio)?;
    let mut camera = Camera::start(&ctx, tools.get("mediamtx"), ffmpeg, &source)?;
    let want = Want::new(transport, VIDEO_FRAMES, audio_frames(audio));
    let cap = capture::capture(&ctx, &camera.url(), &want).await;
    let cap = proc::and_also(cap, camera.check_running())?;
    check(&ctx, ffmpeg, &source, &cap, &want)
}

/// live555's `live555ProxyServer`, proxying MediaMTX (fed by ffmpeg),
/// fetching from it over TCP (`-t`).
async fn live555_proxy(name: &str, video: Video, audio: Audio, transport: &str) -> Result<()> {
    let Some(tools) = require(
        name,
        &["mediamtx", "ffmpeg", "live555ProxyServer"],
        video,
        audio,
    ) else {
        return Ok(());
    };
    let ffmpeg = tools.get("ffmpeg");
    let ctx = Ctx::new(TMP, name)?;
    let source = Source::encode(&ctx, ffmpeg, video, audio)?;
    let mut camera = Camera::start(&ctx, tools.get("mediamtx"), ffmpeg, &source)?;
    let port = proc::free_tcp_port()?;
    let mut cmd = Command::new(tools.get("live555ProxyServer"));
    cmd.args(["-t", "-p", &port.to_string(), &camera.url()]);
    let mut server = Proc::spawn(&ctx, "live555ProxyServer", cmd)?;
    proc::wait_listening(&mut server, port, Duration::from_secs(10))?;
    let mut want = Want::new(transport, VIDEO_FRAMES, audio_frames(audio));
    want.describe_retry = Duration::from_secs(10);
    let cap = capture::capture(&ctx, &format!("rtsp://127.0.0.1:{port}/proxyStream"), &want).await;
    let running = camera.check_running().and_then(|()| server.check_running());
    let cap = proc::and_also(cap, running)?;
    check(&ctx, ffmpeg, &source, &cap, &want)
}

/// One `testOnDemandRTSPServer` at a time: it listens on fixed ports.
static LIVE555_ON_DEMAND: tokio::sync::Mutex<()> = tokio::sync::Mutex::const_new(());

/// What of the clip live555's `testOnDemandRTSPServer` serves.
#[derive(Copy, Clone)]
enum OnDemand {
    Video(Video),
    Aac,
}

/// live555's `testOnDemandRTSPServer`, serving elementary stream files
/// extracted from the clip: `test.264` (`h264ESVideoTest`), `test.265`
/// (`h265ESVideoTest`) or `test.aac` (`aacAudioTest`, ADTS).
async fn live555_on_demand(name: &str, what: OnDemand, transport: &str) -> Result<()> {
    let (video, audio) = match what {
        OnDemand::Video(v) => (v, Audio::None),
        OnDemand::Aac => (Video::H264, Audio::Aac),
    };
    let Some(tools) = require(name, &["ffmpeg", "testOnDemandRTSPServer"], video, audio) else {
        return Ok(());
    };
    let ffmpeg = tools.get("ffmpeg");
    let ctx = Ctx::new(TMP, name)?;
    let source = Source::encode(&ctx, ffmpeg, video, audio)?;
    let (stream, want) = match what {
        OnDemand::Video(Video::H264) => {
            source.extract_video(&ctx, ffmpeg, "test.264")?;
            ("h264ESVideoTest", Want::new(transport, VIDEO_FRAMES, 0))
        }
        OnDemand::Video(Video::H265) => {
            source.extract_video(&ctx, ffmpeg, "test.265")?;
            ("h265ESVideoTest", Want::new(transport, VIDEO_FRAMES, 0))
        }
        OnDemand::Aac => {
            source.extract_adts(&ctx, ffmpeg, "test.aac")?;
            ("aacAudioTest", Want::new(transport, 0, AUDIO_FRAMES))
        }
    };
    let _guard = LIVE555_ON_DEMAND.lock().await;
    let mut cmd = Command::new(tools.get("testOnDemandRTSPServer"));
    cmd.current_dir(&ctx.dir);
    let mut server = Proc::spawn(&ctx, "testOnDemandRTSPServer", cmd)?;

    // It listens on port 8554, or 8000 if that's taken, and says which in
    // lines like `Play this stream using the URL "rtsp://<ip>:8554/name"`.
    let deadline = Instant::now() + Duration::from_secs(10);
    let port = loop {
        server.check_running()?;
        let log = server.log();
        let needle = format!("/{stream}\"");
        if let Some(line) = log.lines().find(|l| l.contains(&needle)) {
            let port = line
                .rsplit_once(':')
                .and_then(|(_, rest)| rest.split('/').next())
                .and_then(|p| p.parse::<u16>().ok())
                .with_context(|| format!("no port in {line:?}"))?;
            break port;
        }
        if Instant::now() >= deadline {
            bail!(
                "testOnDemandRTSPServer didn't announce {stream}\n{}",
                server.log_tail()
            );
        }
        std::thread::sleep(Duration::from_millis(50));
    };
    proc::wait_listening(&mut server, port, Duration::from_secs(10))?;
    let cap = capture::capture(&ctx, &format!("rtsp://127.0.0.1:{port}/{stream}"), &want).await;
    let cap = proc::and_also(cap, server.check_running())?;
    check(&ctx, ffmpeg, &source, &cap, &want)
}

/// gst-rtsp-server's `test-launch` example, serving the clip from its
/// Matroska file (demuxed, parsed and payloaded by GStreamer).
async fn gst_test_launch(name: &str, video: Video, audio: Audio, transport: &str) -> Result<()> {
    let Some(tools) = require(name, &["ffmpeg", "test-launch"], video, audio) else {
        return Ok(());
    };
    let ffmpeg = tools.get("ffmpeg");
    let ctx = Ctx::new(TMP, name)?;
    let source = Source::encode(&ctx, ffmpeg, video, audio)?;
    let video_pay = match video {
        Video::H264 => "h264parse ! rtph264pay",
        Video::H265 => "h265parse ! rtph265pay",
    };
    let audio_pay = match audio {
        Audio::None => String::new(),
        Audio::Aac => "d.audio_0 ! queue ! aacparse ! rtpmp4gpay name=pay1 pt=97".to_owned(),
        Audio::Opus => "d.audio_0 ! queue ! opusparse ! rtpopuspay name=pay1 pt=97".to_owned(),
    };
    let launch = format!(
        "( filesrc location={} ! matroskademux name=d d.video_0 ! queue ! {video_pay} name=pay0 \
         pt=96 config-interval=-1 {audio_pay} )",
        source.path.display()
    );
    let port = proc::free_tcp_port()?;
    let mut cmd = Command::new(tools.get("test-launch"));
    cmd.args(["-p", &port.to_string(), &launch]);
    let mut server = Proc::spawn(&ctx, "test-launch", cmd)?;
    proc::wait_listening(&mut server, port, Duration::from_secs(10))?;
    let want = Want::new(transport, VIDEO_FRAMES, audio_frames(audio));
    let cap = capture::capture(&ctx, &format!("rtsp://127.0.0.1:{port}/test"), &want).await;
    let cap = proc::and_also(cap, server.check_running())?;
    check(&ctx, ffmpeg, &source, &cap, &want)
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
    mediamtx_h264_aac_tcp => mediamtx(Video::H264, Audio::Aac, "tcp");
    mediamtx_h264_aac_udp => mediamtx(Video::H264, Audio::Aac, "udp");
    mediamtx_h264_opus_tcp => mediamtx(Video::H264, Audio::Opus, "tcp");
    mediamtx_h264_opus_udp => mediamtx(Video::H264, Audio::Opus, "udp");
    mediamtx_h265_aac_tcp => mediamtx(Video::H265, Audio::Aac, "tcp");
    mediamtx_h265_aac_udp => mediamtx(Video::H265, Audio::Aac, "udp");
    mediamtx_h265_opus_tcp => mediamtx(Video::H265, Audio::Opus, "tcp");
    mediamtx_h265_opus_udp => mediamtx(Video::H265, Audio::Opus, "udp");

    live555_proxy_h264_aac_tcp => live555_proxy(Video::H264, Audio::Aac, "tcp");
    live555_proxy_h264_aac_udp => live555_proxy(Video::H264, Audio::Aac, "udp");
    live555_proxy_h265_aac_tcp => live555_proxy(Video::H265, Audio::Aac, "tcp");
    live555_proxy_h265_aac_udp => live555_proxy(Video::H265, Audio::Aac, "udp");

    live555_on_demand_h264_tcp => live555_on_demand(OnDemand::Video(Video::H264), "tcp");
    live555_on_demand_h264_udp => live555_on_demand(OnDemand::Video(Video::H264), "udp");
    live555_on_demand_h265_tcp => live555_on_demand(OnDemand::Video(Video::H265), "tcp");
    live555_on_demand_h265_udp => live555_on_demand(OnDemand::Video(Video::H265), "udp");
    live555_on_demand_aac_tcp => live555_on_demand(OnDemand::Aac, "tcp");
    live555_on_demand_aac_udp => live555_on_demand(OnDemand::Aac, "udp");

    gst_test_launch_h264_aac_tcp => gst_test_launch(Video::H264, Audio::Aac, "tcp");
    gst_test_launch_h264_aac_udp => gst_test_launch(Video::H264, Audio::Aac, "udp");
    gst_test_launch_h265_opus_tcp => gst_test_launch(Video::H265, Audio::Opus, "tcp");
    gst_test_launch_h265_opus_udp => gst_test_launch(Video::H265, Audio::Opus, "udp");
}
