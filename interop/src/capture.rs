// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Retina's client reading a server: its frames, written out to check.

use std::fs::File;
use std::io::{BufWriter, Write as _};
use std::path::PathBuf;
use std::time::Duration;

use anyhow::{Context as _, Result, bail};
use md5::{Digest as _, Md5};
use retina::PacketContext;
use retina::client::{PlayOptions, PlayingItem, Session, SessionOptions, SetupOptions, Transport};
use retina::codec::{
    Accumulate, AudioFrameRef, AudioHandler, Depacketizer, FrameFormat, Loss, VideoFrameEnd,
    VideoFrameStart, VideoHandler,
};

use crate::Ctx;

/// What to read, and for how long.
#[derive(Clone, Debug)]
pub struct Want {
    pub transport: Transport,

    /// Video frames to read, from the first random access point.
    pub video_frames: usize,

    /// Audio frames to read; 0 means don't set up audio streams.
    pub audio_frames: usize,

    pub timeout: Duration,

    /// How long to retry a failed `DESCRIBE`, for a proxy which answers it
    /// only once it has described its upstream.
    pub describe_retry: Duration,
}

impl Want {
    /// Video and audio, without retries.
    pub fn new(transport: &str, video_frames: usize, audio_frames: usize) -> Self {
        Self {
            transport: transport.parse().expect("tcp or udp"),
            video_frames,
            audio_frames,
            timeout: Duration::from_secs(20),
            describe_retry: Duration::ZERO,
        }
    }
}

/// What Retina read.
#[derive(Debug, Default)]
pub struct Capture {
    /// The video stream's encoding name (`h264`, `h265`), if it had one.
    pub video_encoding: Option<String>,

    /// The video frames from the first random access point, in Annex B with
    /// parameter sets before each random access point
    /// ([`FrameFormat::SIMPLE`]).
    pub video_file: PathBuf,
    pub video_frames: usize,

    /// The MD5 of each audio frame, raw ([`FrameFormat::MP4`]: an AAC
    /// access unit without ADTS, or an Opus packet).
    pub audio_md5: Vec<String>,

    /// Anything that shouldn't happen on loopback with no loss: loss events,
    /// undecodable frames after the first random access point, timestamps
    /// that go backwards.
    pub problems: Vec<String>,
}

struct VideoSink {
    out: BufWriter<File>,
    started: bool,
    frames: usize,
    problems: Vec<String>,
}

impl VideoHandler<PacketContext> for VideoSink {
    fn frame_start(&mut self, fs: &mut VideoFrameStart<'_, PacketContext>) -> Accumulate {
        if !self.started && fs.is_random_access_point() {
            self.started = true;
        }
        if self.started {
            Accumulate::Yes
        } else {
            Accumulate::No
        }
    }

    fn frame_end(&mut self, fe: &mut VideoFrameEnd<'_, PacketContext>) {
        if !self.started {
            return;
        }
        let ts = fe.timestamp();
        if self.frames == 0 && !fe.is_random_access_point() {
            self.problems.push(format!(
                "video frame {ts}: random access point at start, not at end"
            ));
        }
        if !fe.is_usable() {
            self.problems
                .push(format!("video frame {ts}: not decodable"));
        }
        match fe.complete_frame(FrameFormat::SIMPLE) {
            Some(data) => {
                if let Err(e) = self.out.write_all(&data) {
                    self.problems.push(format!("writing video: {e}"));
                }
                self.frames += 1;
            }
            None => self
                .problems
                .push(format!("video frame {ts}: complete_frame returned None")),
        }
    }

    fn loss(&mut self, loss: &Loss<'_, PacketContext>) {
        self.problems
            .push(format!("video loss: {:?}", loss.reason()));
    }
}

struct AudioSink {
    md5: Vec<String>,
    last_ts: Option<i64>,
    problems: Vec<String>,
}

impl AudioHandler<PacketContext> for AudioSink {
    fn audio_frame(&mut self, frame: &AudioFrameRef<'_, PacketContext>) {
        let ts = frame.timestamp().elapsed();
        if let Some(last) = self.last_ts
            && ts <= last
        {
            self.problems
                .push(format!("audio timestamp {ts} after {last}"));
        }
        self.last_ts = Some(ts);
        match frame.data(FrameFormat::MP4) {
            Ok(data) => self.md5.push(hex::encode(Md5::digest(&data))),
            Err(e) => self.problems.push(format!("audio frame data: {e}")),
        }
    }

    fn loss(&mut self, loss: &Loss<'_, PacketContext>) {
        self.problems
            .push(format!("audio loss: {:?}", loss.reason()));
    }
}

enum Sink {
    Video(retina::codec::VideoDepacketizer<PacketContext>, VideoSink),
    Audio(retina::codec::AudioDepacketizer<PacketContext>, AudioSink),
}

async fn describe(url: url::Url, retry: Duration) -> Result<Session<retina::client::Described>> {
    let deadline = tokio::time::Instant::now() + retry;
    loop {
        match Session::describe(
            url.clone(),
            SessionOptions::default().user_agent("retina-interop".to_owned()),
        )
        .await
        {
            Ok(s) => return Ok(s),
            Err(e) if tokio::time::Instant::now() < deadline => {
                eprintln!("DESCRIBE failed; retrying: {e}");
                tokio::time::sleep(Duration::from_millis(250)).await;
            }
            Err(e) => return Err(anyhow::Error::new(e).context("DESCRIBE")),
        }
    }
}

/// Reads `url` with Retina's tokio client: sets up its (first) video stream
/// and, if `want.audio_frames > 0`, its (first) audio stream; plays until it
/// has `want`'s frames or `want.timeout` passes. Errors from Retina are
/// returned as such, so a test shows them.
pub async fn capture(ctx: &Ctx, url: &str, want: &Want) -> Result<Capture> {
    let url = url::Url::parse(url)?;
    let video_file = ctx.dir.join("retina-video.raw");
    let mut session = describe(url, want.describe_retry).await?;
    let mut sinks: Vec<Option<Sink>> = Vec::new();
    let mut video_encoding = None;
    let mut have_audio = false;
    for s in session.streams() {
        let encoding = s.payload_formats()[0].format().encoding_name().to_owned();
        let sink = match s.media() {
            "video" if video_encoding.is_none() => match s.new_depacketizer() {
                Ok(Depacketizer::Video(d)) => {
                    video_encoding = Some(encoding);
                    Some(Sink::Video(
                        d,
                        VideoSink {
                            out: BufWriter::new(File::create(&video_file)?),
                            started: false,
                            frames: 0,
                            problems: Vec::new(),
                        },
                    ))
                }
                _ => None,
            },
            "audio" if want.audio_frames > 0 && !have_audio => match s.new_depacketizer() {
                Ok(Depacketizer::Audio(d)) => {
                    have_audio = true;
                    Some(Sink::Audio(
                        d,
                        AudioSink {
                            md5: Vec::new(),
                            last_ts: None,
                            problems: Vec::new(),
                        },
                    ))
                }
                _ => None,
            },
            _ => None,
        };
        sinks.push(sink);
    }
    if video_encoding.is_none() && !have_audio {
        bail!("no video or audio stream Retina can depacketize");
    }
    for (i, sink) in sinks.iter().enumerate() {
        if sink.is_some() {
            session
                .setup(i, SetupOptions::default().transport(want.transport.clone()))
                .await
                .with_context(|| format!("SETUP of stream {i}"))?;
        }
    }
    let mut session = session.play(PlayOptions::default()).await.context("PLAY")?;

    let done = |sinks: &[Option<Sink>]| {
        sinks.iter().flatten().all(|s| match s {
            Sink::Video(_, v) => v.frames >= want.video_frames,
            Sink::Audio(_, a) => a.md5.len() >= want.audio_frames,
        })
    };
    let read = async {
        while !done(&sinks) {
            let Some(item) = session.next_item().await else {
                bail!("server ended the session");
            };
            if let PlayingItem::Rtp(pkt) = item.context("reading")? {
                match &mut sinks[pkt.stream_id()] {
                    Some(Sink::Video(d, h)) => d.push(pkt.packet(), h),
                    Some(Sink::Audio(d, h)) => d.push(pkt.packet(), h),
                    None => {}
                }
            }
        }
        Ok(())
    };
    let result = tokio::time::timeout(want.timeout, read).await;
    drop(session);
    // Let the session's TEARDOWN (sent by a task the drop spawns) finish, so
    // the client closes the connection, not the server when the test kills
    // it. Otherwise live555's testOnDemandRTSPServer (live.2026.06.24, in
    // Docker), started again on its fixed port, says it serves on 8554 but
    // nothing accepts connections on 127.0.0.1:8554.
    tokio::time::sleep(Duration::from_millis(500)).await;

    let mut capture = Capture {
        video_encoding,
        video_file,
        ..Default::default()
    };
    for sink in sinks.into_iter().flatten() {
        match sink {
            Sink::Video(_, mut v) => {
                v.out.flush()?;
                capture.video_frames = v.frames;
                capture.problems.extend(v.problems);
            }
            Sink::Audio(_, a) => {
                capture.audio_md5 = a.md5;
                capture.problems.extend(a.problems);
            }
        }
    }
    match result {
        Ok(r) => r?,
        Err(_) => bail!(
            "read {} video and {} audio frames in {:?}, wanted {} and {}; problems: {:?}",
            capture.video_frames,
            capture.audio_md5.len(),
            want.timeout,
            want.video_frames,
            want.audio_frames,
            capture.problems,
        ),
    }
    Ok(capture)
}
