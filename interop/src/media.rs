// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! The test clip, its reference hashes, and checking output against them.

use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use anyhow::{Context as _, Result, bail};

use crate::Ctx;
use crate::proc::{self, Proc};

/// The picture's size.
pub const WIDTH: u32 = 320;
pub const HEIGHT: u32 = 240;

/// Frames per second; also the frames of a group of pictures (one second).
pub const FPS: u32 = 30;

/// The clip's length: enough for any test's reads, after its servers start.
pub const CLIP_SECS: u32 = 30;

/// How long an ffmpeg that runs to completion (encode, decode) may take.
const FFMPEG_TIMEOUT: Duration = Duration::from_secs(120);

/// The clip's video codec.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Video {
    /// H.264 High from libx264, with B-frames.
    H264,

    /// H.265 Main from libx265, without B-frames, the parameter sets
    /// repeated before each IDR picture, as cameras send them.
    H265,
}

impl Video {
    pub fn name(self) -> &'static str {
        match self {
            Video::H264 => "h264",
            Video::H265 => "h265",
        }
    }

    /// ffmpeg's name of the raw (Annex B) format: `-f h264` or `-f hevc`.
    pub fn raw_format(self) -> &'static str {
        match self {
            Video::H264 => "h264",
            Video::H265 => "hevc",
        }
    }

    /// The most consecutive B-frames the encoder makes.
    pub fn max_b_frames(self) -> usize {
        match self {
            Video::H264 => 2,
            Video::H265 => 0,
        }
    }

    /// The RTP encoding name (RFC 6184, RFC 7798), as GStreamer and live555
    /// name it.
    pub fn encoding_name(self) -> &'static str {
        match self {
            Video::H264 => "H264",
            Video::H265 => "H265",
        }
    }

    fn encoder(self) -> &'static str {
        match self {
            Video::H264 => "libx264",
            Video::H265 => "libx265",
        }
    }

    fn encoder_args(self) -> Vec<String> {
        let gop = FPS.to_string();
        let args: Vec<&str> = match self {
            Video::H264 => vec![
                "-c:v",
                "libx264",
                "-preset",
                "veryfast",
                "-profile:v",
                "high",
                "-bf",
                "2",
                "-g",
                &gop,
                "-keyint_min",
                &gop,
                "-sc_threshold",
                "0",
            ],
            Video::H265 => vec![
                "-c:v",
                "libx265",
                "-preset",
                "ultrafast",
                "-tune",
                "zerolatency",
                "-x265-params",
                "log-level=warning:keyint=30:min-keyint=30:scenecut=0:open-gop=0:repeat-headers=1",
            ],
        };
        args.into_iter().map(str::to_owned).collect()
    }
}

/// The clip's audio codec.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Audio {
    None,

    /// AAC-LC from ffmpeg's native encoder, 48 kHz mono (RFC 3640
    /// `MPEG4-GENERIC` over RTP).
    Aac,

    /// Opus from libopus, 48 kHz mono, 20 ms frames (RFC 7587).
    Opus,
}

impl Audio {
    pub fn name(self) -> &'static str {
        match self {
            Audio::None => "none",
            Audio::Aac => "aac",
            Audio::Opus => "opus",
        }
    }

    fn encoder(self) -> Option<&'static str> {
        match self {
            Audio::None => None,
            Audio::Aac => Some("aac"),
            Audio::Opus => Some("libopus"),
        }
    }

    fn encoder_args(self) -> &'static [&'static str] {
        match self {
            Audio::None => &[],
            Audio::Aac => &["-c:a", "aac", "-b:a", "64k", "-ac", "1", "-ar", "48000"],
            Audio::Opus => &[
                "-c:a",
                "libopus",
                "-b:a",
                "32k",
                "-ac",
                "1",
                "-ar",
                "48000",
                "-frame_duration",
                "20",
            ],
        }
    }

    /// Tracks a clip with this audio has.
    pub fn tracks(self) -> usize {
        match self {
            Audio::None => 1,
            Audio::Aac | Audio::Opus => 2,
        }
    }
}

/// The ffmpeg encoders a clip of `video` and `audio` needs.
pub fn encoders(video: Video, audio: Audio) -> Vec<&'static str> {
    std::iter::once(video.encoder())
        .chain(audio.encoder())
        .collect()
}

/// A clip in Matroska and its reference hashes.
pub struct Source {
    pub video: Video,
    pub audio: Audio,
    pub path: PathBuf,

    /// The `framemd5` hash of each decoded video frame, in output order.
    pub video_md5: Vec<String>,

    /// The `framemd5` hash of each audio packet (an AAC access unit or Opus
    /// packet, without framing), in order.
    pub audio_md5: Vec<String>,
}

impl Source {
    /// Encodes [`CLIP_SECS`] of `testsrc2` (whose frames all differ) and
    /// seeded noise (whose packets all differ) to `<test dir>/source.mkv`,
    /// with a random access point (IDR picture) every second.
    pub fn encode(ctx: &Ctx, ffmpeg: &Path, video: Video, audio: Audio) -> Result<Self> {
        let path = ctx.dir.join("source.mkv");
        let mut cmd = Command::new(ffmpeg);
        cmd.args([
            "-hide_banner",
            "-nostdin",
            "-v",
            "warning",
            "-f",
            "lavfi",
            "-i",
        ])
        .arg(format!("testsrc2=size={WIDTH}x{HEIGHT}:rate={FPS}"));
        if audio != Audio::None {
            cmd.args(["-f", "lavfi", "-i"])
                .arg("anoisesrc=sample_rate=48000:amplitude=0.1:seed=1")
                .args(["-map", "0:v", "-map", "1:a"]);
        }
        cmd.args(["-t", &CLIP_SECS.to_string(), "-pix_fmt", "yuv420p"])
            .args(video.encoder_args())
            .args(audio.encoder_args())
            .arg(&path);
        proc::run(ctx, "encode", cmd, FFMPEG_TIMEOUT)?;
        let video_md5 = decode_video(
            ctx,
            ffmpeg,
            "reference-video",
            [OsStr::new("-i"), path.as_os_str()],
        )?;
        let audio_md5 = if audio == Audio::None {
            Vec::new()
        } else {
            audio_packets(
                ctx,
                ffmpeg,
                "reference-audio",
                [OsStr::new("-i"), path.as_os_str()],
            )?
        };
        Ok(Self {
            video,
            audio,
            path,
            video_md5,
            audio_md5,
        })
    }

    /// Writes the video as a raw elementary stream (Annex B) to
    /// `<test dir>/<name>`, for live555's `testOnDemandRTSPServer`.
    pub fn extract_video(&self, ctx: &Ctx, ffmpeg: &Path, name: &str) -> Result<PathBuf> {
        let out = ctx.dir.join(name);
        let mut cmd = Command::new(ffmpeg);
        cmd.args(["-hide_banner", "-nostdin", "-v", "error", "-i"])
            .arg(&self.path)
            .args(["-map", "0:v:0", "-c", "copy", "-f", self.video.raw_format()])
            .arg(&out);
        proc::run(ctx, &format!("extract-{name}"), cmd, FFMPEG_TIMEOUT)?;
        Ok(out)
    }

    /// Writes AAC audio as ADTS to `<test dir>/<name>`.
    pub fn extract_adts(&self, ctx: &Ctx, ffmpeg: &Path, name: &str) -> Result<PathBuf> {
        assert_eq!(self.audio, Audio::Aac);
        let out = ctx.dir.join(name);
        let mut cmd = Command::new(ffmpeg);
        cmd.args(["-hide_banner", "-nostdin", "-v", "error", "-i"])
            .arg(&self.path)
            .args(["-map", "0:a:0", "-c", "copy", "-f", "adts"])
            .arg(&out);
        proc::run(ctx, &format!("extract-{name}"), cmd, FFMPEG_TIMEOUT)?;
        Ok(out)
    }

    /// Checks decoded video hashes: at least `min` of them, a contiguous run
    /// of the reference's (see [`check_contiguous`] for the slack at the end).
    pub fn check_video(&self, what: &str, decoded: &[String], min: usize) -> Result<()> {
        check_contiguous(
            &format!("{what} video"),
            &self.video_md5,
            decoded,
            min,
            self.video.max_b_frames(),
        )
    }

    /// Checks audio packet hashes likewise.
    pub fn check_audio(&self, what: &str, packets: &[String], min: usize) -> Result<()> {
        check_contiguous(&format!("{what} audio"), &self.audio_md5, packets, min, 0)
    }
}

/// Parses `framemd5` output: lines of `stream, dts, pts, duration, size,
/// hash[, side data...]`, after `#` comments.
pub fn parse_framemd5(text: &str) -> Vec<String> {
    text.lines()
        .filter(|l| !l.starts_with('#') && !l.trim().is_empty())
        .filter_map(|l| l.split(',').nth(5).map(|h| h.trim().to_owned()))
        .collect()
}

/// Runs `ffmpeg -v error`, with `args` between its global options and the
/// output `<test dir>/<name>.framemd5`, and returns the hashes. Fails if
/// ffmpeg says anything at all at level `error`: a decoder that complains
/// (a missing reference, a corrupt slice) fails the test even if it then
/// conceals the damage.
fn framemd5<I, S>(ctx: &Ctx, ffmpeg: &Path, name: &str, args: I) -> Result<Vec<String>>
where
    I: IntoIterator<Item = S>,
    S: AsRef<OsStr>,
{
    let out = ctx.dir.join(format!("{name}.framemd5"));
    let mut cmd = Command::new(ffmpeg);
    cmd.args(["-hide_banner", "-nostdin", "-v", "error"])
        .args(args)
        .args(["-f", "framemd5"])
        .arg(&out);
    let log = proc::run(ctx, name, cmd, FFMPEG_TIMEOUT)?;
    if !log.trim().is_empty() {
        bail!("ffmpeg complained while making {name}:\n{log}");
    }
    let text = std::fs::read_to_string(&out).with_context(|| format!("{}", out.display()))?;
    Ok(parse_framemd5(&text))
}

/// Decodes the first video stream of the input `input` names (e.g. `-f
/// h264 -i file`) and returns each frame's hash. See [`framemd5`].
pub fn decode_video<I, S>(ctx: &Ctx, ffmpeg: &Path, name: &str, input: I) -> Result<Vec<String>>
where
    I: IntoIterator<Item = S>,
    S: AsRef<OsStr>,
{
    let mut args: Vec<std::ffi::OsString> = input.into_iter().map(|a| a.as_ref().into()).collect();
    args.extend(["-map", "0:v:0", "-fps_mode", "passthrough"].map(Into::into));
    framemd5(ctx, ffmpeg, name, args)
}

/// Hashes the packets of the first audio stream of `input`, as stored.
pub fn audio_packets<I, S>(ctx: &Ctx, ffmpeg: &Path, name: &str, input: I) -> Result<Vec<String>>
where
    I: IntoIterator<Item = S>,
    S: AsRef<OsStr>,
{
    let mut args: Vec<std::ffi::OsString> = input.into_iter().map(|a| a.as_ref().into()).collect();
    args.extend(["-map", "0:a:0", "-c", "copy"].map(Into::into));
    framemd5(ctx, ffmpeg, name, args)
}

/// Checks that `received` has at least `min` entries and is a contiguous run
/// of `reference`, except perhaps for its last `tail_slack` entries, which
/// need only appear in order after that run.
///
/// The slack is for video with B-frames read for a duration: cut off at an
/// arbitrary point in decoding order, the output can lack the B-frames
/// before the last reference frame in output order.
pub fn check_contiguous(
    what: &str,
    reference: &[String],
    received: &[String],
    min: usize,
    tail_slack: usize,
) -> Result<()> {
    if received.len() < min {
        bail!("{what}: {} frames, expected at least {min}", received.len());
    }
    let mut best = (0, 0); // (start in reference, matching length)
    for start in 0..reference.len() {
        let n = reference[start..]
            .iter()
            .zip(received)
            .take_while(|(a, b)| a == b)
            .count();
        if n > best.1 {
            best = (start, n);
        }
        if n == received.len() {
            break;
        }
    }
    let (start, n) = best;
    if n == 0 {
        bail!(
            "{what}: the first of {} frames isn't in the reference's {}",
            received.len(),
            reference.len()
        );
    }
    let tail = &received[n..];
    if tail.len() <= tail_slack {
        let mut rest = reference[start + n..].iter();
        if tail.iter().all(|t| rest.any(|r| r == t)) {
            return Ok(());
        }
    }
    bail!(
        "{what}: frames [0, {n}) match the reference's [{start}, {end}), then frame {n} of {} \
         doesn't (lost, repeated or changed)",
        received.len(),
        end = start + n,
    )
}

/// ffmpeg publishing `source` to `url` over RTSP (`ANNOUNCE`/`RECORD`, RTP
/// interleaved on TCP), in real time, as stored.
pub fn publish(ctx: &Ctx, ffmpeg: &Path, source: &Source, url: &str) -> Result<Proc> {
    let mut cmd = Command::new(ffmpeg);
    cmd.args(["-hide_banner", "-nostdin", "-v", "warning", "-re", "-i"])
        .arg(&source.path)
        // `-muxdelay 0`: one AAC access unit per RTP packet, as cameras send
        // it, rather than up to 0.7 s of them.
        .args(["-map", "0", "-c", "copy", "-muxdelay", "0"])
        .args(["-f", "rtsp", "-rtsp_transport", "tcp", url]);
    Proc::spawn(ctx, "publisher", cmd)
}
