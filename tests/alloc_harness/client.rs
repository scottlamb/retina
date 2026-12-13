// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Runs a real [`retina::client::Session`] against the canned server and
//! records the client thread's allocations per GOP.
//!
//! The session runs on a current-thread tokio runtime with paused time. The
//! server runs as a `spawn_blocking` task, which (with tokio's `test-util`)
//! keeps the runtime from auto-advancing time while it waits for I/O. Time
//! instead moves only as the client advances it to match each video packet's
//! RTP timestamp, so keepalives and receiver reports happen at deterministic
//! points in the media, as they would at real speed.

use std::fmt::Write as _;
use std::future::Future as _;
use std::sync::Arc;
use std::sync::atomic::Ordering;
use std::task::Poll;
use std::time::Duration;

use retina::PacketContext;
use retina::client::{
    PlayOptions, PlayingItem, ReceiverReportPolicy, Session, SessionOptions, SetupOptions,
    TeardownPolicy, Transport, UdpTransportOptions,
};
use retina::codec::{
    Accumulate, AudioFrameRef, AudioHandler, Depacketizer, FrameFormat, Loss, VideoData,
    VideoFrameEnd, VideoFrameStart, VideoHandler,
};

use super::Counts;
use super::media::{self, Codec, RtpSource};
use super::server::{self, Dest, Out, Plan, Shared, StreamPlan};

/// How the video handler consumes frames.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Style {
    /// `Accumulate::No`: uses only the streamed `data` events.
    Streaming,

    /// `Accumulate::Yes` and `VideoFrameEnd::visit_frame_data`.
    VisitFrameData,

    /// `Accumulate::Yes` and `VideoFrameEnd::complete_frame`, which returns
    /// a new `Vec` per frame.
    CompleteFrame,
}

/// Packet loss to simulate (by not sending packets).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum LossPattern {
    None,

    /// In each GOP from `from_gop` on, drop one packet from the middle of a
    /// P frame (the second packet of the GOP's middle frame).
    OnePerGop {
        from_gop: usize,
    },
}

#[derive(Clone, Debug)]
pub struct Scenario {
    pub codec: Codec,
    pub udp: bool,
    pub style: Style,
    pub gops: usize,
    pub gop_len: usize,

    /// RTP timestamp increment per frame, at 90 kHz.
    pub ticks_per_frame: u32,

    pub idr_len: usize,
    pub p_len: usize,

    /// Repeat the parameter sets in-band before each IDR, as many cameras do.
    pub inband_parameter_sets: bool,

    /// Make this GOP's IDR `big_idr_factor` times as large as any before.
    pub big_idr_gop: Option<usize>,
    pub big_idr_factor: usize,

    /// Add an AAC stream, one packet per video frame.
    pub audio: bool,

    /// Put an `abs-capture-time` header extension on every packet.
    pub abs_capture_time: bool,

    pub loss: LossPattern,

    /// Over UDP, swap the first two packets of every fifth frame.
    pub reorder: bool,

    /// Before each video frame, send a packet from a foreign SSRC (same
    /// payload type: `Pushed::Unselected`) and one with an unknown payload
    /// type (`Pushed::Filtered`) on the video channel.
    pub foreign: bool,

    /// Send an RTCP sender report for each stream every this many frames.
    pub sender_report_every: Option<usize>,

    pub receiver_reports: bool,

    /// A counter to record per GOP, beside the allocation counts.
    pub probe: Option<fn() -> u64>,
}

impl Scenario {
    pub fn new(codec: Codec) -> Self {
        Scenario {
            codec,
            udp: false,
            style: Style::Streaming,
            gops: 6,
            gop_len: 30,
            ticks_per_frame: 3000,
            idr_len: 60_000,
            p_len: 3_000,
            inband_parameter_sets: true,
            big_idr_gop: None,
            big_idr_factor: 4,
            audio: false,
            abs_capture_time: false,
            loss: LossPattern::None,
            reorder: false,
            foreign: false,
            sender_report_every: None,
            receiver_reports: false,
            probe: None,
        }
    }

    fn frames(&self) -> usize {
        self.gops * self.gop_len
    }

    /// The length of frame `i`'s slice. P frames vary a bit, the same way in
    /// every GOP.
    fn frame_len(&self, i: usize) -> usize {
        let gop = i / self.gop_len;
        let i_in_gop = i % self.gop_len;
        if i_in_gop == 0 {
            if self.big_idr_gop == Some(gop) {
                self.idr_len * self.big_idr_factor
            } else {
                self.idr_len
            }
        } else {
            self.p_len / 2 + (i_in_gop * 7919) % self.p_len
        }
    }
}

const VIDEO_SSRC: u32 = 0x4cac_c3d1;
const VIDEO_INITIAL_SEQ: u16 = 24_104;
const AUDIO_SSRC: u32 = 0x1234_5678;
const AUDIO_INITIAL_SEQ: u16 = 9_000;
const INITIAL_RTPTIME: u32 = 1_000;

/// Builds the SDP and packets the server will send.
fn plan(s: &Scenario) -> Plan {
    let mut sdp = String::new();
    write!(
        sdp,
        "v=0\r\n\
         o=- 0 0 IN IP4 127.0.0.1\r\n\
         s=alloc test\r\n\
         t=0 0\r\n\
         a=control:*\r\n\
         m=video 0 RTP/AVP 96\r\n\
         a=rtpmap:96 {}\r\n\
         a=fmtp:96 {}\r\n\
         a=control:trackID=1\r\n",
        s.codec.rtpmap(),
        s.codec.fmtp()
    )
    .unwrap();
    if s.abs_capture_time {
        write!(
            sdp,
            "a=extmap:{} {}\r\n",
            media::ABS_CAPTURE_TIME_ID,
            media::ABS_CAPTURE_TIME_URI
        )
        .unwrap();
    }
    let mut streams = vec![StreamPlan {
        control: "trackID=1".to_owned(),
        ssrc: VIDEO_SSRC,
        initial_seq: VIDEO_INITIAL_SEQ,
        initial_rtptime: INITIAL_RTPTIME,
    }];
    if s.audio {
        write!(
            sdp,
            "m=audio 0 RTP/AVP 97\r\n\
             a=rtpmap:97 {}\r\n\
             a=fmtp:97 {}\r\n\
             a=control:trackID=2\r\n",
            media::AAC_RTPMAP,
            media::AAC_FMTP,
        )
        .unwrap();
        if s.abs_capture_time {
            write!(
                sdp,
                "a=extmap:{} {}\r\n",
                media::ABS_CAPTURE_TIME_ID,
                media::ABS_CAPTURE_TIME_URI
            )
            .unwrap();
        }
        streams.push(StreamPlan {
            control: "trackID=2".to_owned(),
            ssrc: AUDIO_SSRC,
            initial_seq: AUDIO_INITIAL_SEQ,
            initial_rtptime: INITIAL_RTPTIME,
        });
    }

    let mut video = RtpSource::new(VIDEO_SSRC, 96, VIDEO_INITIAL_SEQ);
    video.abs_capture_time = s.abs_capture_time;
    let mut audio = RtpSource::new(AUDIO_SSRC, 97, AUDIO_INITIAL_SEQ);
    audio.abs_capture_time = s.abs_capture_time;
    let mut unselected = RtpSource::new(0xdead_beef, 96, 1);
    let mut filtered = RtpSource::new(0xfeed_face, 100, 1);
    let mut outs = Vec::new();
    // Each frame's packets wait for the client to receive the previous frame's.
    let mut sent = 0u32;
    let mut payloads = Vec::new();
    let mut pkts = Vec::new();
    for i in 0..s.frames() {
        let gop = i / s.gop_len;
        let i_in_gop = i % s.gop_len;
        let gate = sent;
        let ts = INITIAL_RTPTIME.wrapping_add(u32::try_from(i).unwrap() * s.ticks_per_frame);
        if let Some(n) = s.sender_report_every
            && i % n == 0
        {
            let secs = u32::try_from(i).unwrap() * s.ticks_per_frame / 90_000;
            outs.push(Out {
                dest: Dest::Rtcp(0),
                data: video.sender_report(ts, secs),
                gate,
            });
            if s.audio {
                let ats = INITIAL_RTPTIME
                    .wrapping_add(u32::try_from(i).unwrap() * media::AAC_FRAME_LENGTH);
                outs.push(Out {
                    dest: Dest::Rtcp(1),
                    data: audio.sender_report(ats, secs),
                    gate,
                });
            }
        }
        if s.foreign {
            let p = s.codec.slice(1, 100);
            outs.push(Out {
                dest: Dest::Rtp(0),
                data: unselected.packet(ts, true, &p),
                gate,
            });
            outs.push(Out {
                dest: Dest::Rtp(0),
                data: filtered.packet(ts, true, &p),
                gate,
            });
        }
        if s.audio {
            let ats =
                INITIAL_RTPTIME.wrapping_add(u32::try_from(i).unwrap() * media::AAC_FRAME_LENGTH);
            outs.push(Out {
                dest: Dest::Rtp(1),
                data: audio.packet(ats, true, &media::aac_payload(200)),
                gate,
            });
        }
        payloads.clear();
        payloads.extend(s.codec.access_unit(
            i_in_gop,
            s.frame_len(i),
            i_in_gop == 0 && s.inband_parameter_sets,
        ));
        let n = payloads.len();
        pkts.clear();
        for (j, p) in payloads.iter().enumerate() {
            let rel_seq = u32::from(video.next_seq.wrapping_sub(VIDEO_INITIAL_SEQ));
            let pkt = video.packet(ts, j == n - 1, p);
            let lose = match s.loss {
                LossPattern::None => false,
                LossPattern::OnePerGop { from_gop } => {
                    gop >= from_gop && i_in_gop == s.gop_len / 2 && j == 1
                }
            };
            if !lose {
                pkts.push((rel_seq, pkt));
            }
        }
        if s.udp && s.reorder && i % 5 == 2 && pkts.len() >= 2 {
            pkts.swap(0, 1);
        }
        for (rel_seq, pkt) in pkts.drain(..) {
            sent = sent.max(rel_seq + 1);
            outs.push(Out {
                dest: Dest::Rtp(0),
                data: pkt,
                gate,
            });
        }
    }
    assert!(
        video.next_seq.wrapping_sub(VIDEO_INITIAL_SEQ) < u16::MAX / 2,
        "too many packets for the server's progress tracking"
    );
    Plan {
        sdp,
        streams,
        outs,
        // With UDP loss, the client's reorder buffer holds packets after a
        // gap until more arrive, so the server must send ahead.
        window: if s.udp && s.loss != LossPattern::None {
            8
        } else {
            0
        },
    }
}

/// The client thread's allocations during one GOP.
#[derive(Copy, Clone, Debug)]
pub struct Gop {
    /// Allocations and bytes since the end of the previous GOP (or `PLAY`),
    /// and live bytes at the end of this one.
    pub counts: Counts,
    pub frames: usize,
    pub losses: usize,
    pub audio_frames: usize,
    pub rtcp: usize,

    /// The change in [`Scenario::probe`].
    pub probe: u64,
}

#[derive(Debug)]
pub struct Report {
    pub gops: Vec<Gop>,

    /// For [`Style::CompleteFrame`], each frame's `complete_frame` allocations.
    pub complete_frame_allocs: Vec<u64>,

    pub frames: usize,
    pub decodable_frames: usize,

    /// Frames with an `abs-capture-time` header extension (always 0 without
    /// the `unstable-extensions` feature).
    pub frames_with_abs_capture_time: usize,

    pub losses: usize,
    pub audio_frames: usize,
    pub rtcp: usize,
    pub requests_after_play: usize,
    pub interleaved_from_client: usize,
}

impl Report {
    /// Returns the GOPs' allocation counts.
    pub fn allocs(&self) -> Vec<u64> {
        self.gops.iter().map(|g| g.counts.allocs).collect()
    }

    /// Returns the GOPs' live bytes at their end.
    pub fn live(&self) -> Vec<i64> {
        self.gops.iter().map(|g| g.counts.live).collect()
    }

    /// Prints a summary, for the record (`cargo test -- --nocapture`).
    pub fn print(&self, name: &str) {
        let live0 = self.gops[0].counts.live;
        eprintln!(
            "{name}: {} frames ({} decodable), {} losses, {} audio frames, {} RTCP items, \
             {} requests and {} interleaved messages from client after PLAY\n  \
             allocs per GOP: {:?}\n  bytes per GOP: {:?}\n  \
             live bytes at end of GOP, relative to first: {:?}",
            self.frames,
            self.decodable_frames,
            self.losses,
            self.audio_frames,
            self.rtcp,
            self.requests_after_play,
            self.interleaved_from_client,
            self.allocs(),
            self.gops.iter().map(|g| g.counts.bytes).collect::<Vec<_>>(),
            self.gops
                .iter()
                .map(|g| g.counts.live - live0)
                .collect::<Vec<_>>(),
        );
    }
}

struct Video {
    style: Style,
    frames: usize,
    decodable_frames: usize,
    frames_with_abs_capture_time: usize,
    losses: usize,
    sink: u64,
    last_frame_ts: Option<i64>,
    complete_frame_allocs: Vec<u64>,
}

impl VideoHandler<PacketContext> for Video {
    fn frame_start(&mut self, _: &mut VideoFrameStart<'_, PacketContext>) -> Accumulate {
        match self.style {
            Style::Streaming => Accumulate::No,
            Style::VisitFrameData | Style::CompleteFrame => Accumulate::Yes,
        }
    }

    fn data(&mut self, d: &VideoData<'_>) {
        self.sink += d.len() as u64;
    }

    fn frame_end(&mut self, f: &mut VideoFrameEnd<'_, PacketContext>) {
        match self.style {
            Style::Streaming => {}
            Style::VisitFrameData => {
                let mut n = 0u64;
                assert!(f.visit_frame_data(FrameFormat::MP4, &mut |c| n += c.len() as u64));
                self.sink += n;
            }
            Style::CompleteFrame => {
                let (frame, c) = super::count(|| f.complete_frame(FrameFormat::MP4).unwrap());
                self.sink += frame.len() as u64;
                drop(frame);
                self.complete_frame_allocs.push(c.allocs);
            }
        }
        self.frames += 1;
        if f.is_usable() {
            self.decodable_frames += 1;
        }
        #[cfg(feature = "unstable-extensions")]
        if f.extensions()
            .get::<retina::rtp::AbsCaptureTime>()
            .is_some()
        {
            self.frames_with_abs_capture_time += 1;
        }
        let ts = f.timestamp().timestamp();
        self.last_frame_ts = Some(ts);
    }

    fn loss(&mut self, _: &Loss<'_, PacketContext>) {
        self.losses += 1;
    }
}

#[derive(Default)]
struct Audio {
    frames: usize,
    sink: u64,
}

impl AudioHandler<PacketContext> for Audio {
    fn audio_frame(&mut self, f: &AudioFrameRef<'_, PacketContext>) {
        self.frames += 1;
        self.sink += u64::from(f.frame_length().get());
    }
}

/// Runs `s`, returning the client's allocations per GOP.
pub fn run(s: &Scenario) -> Report {
    let plan = plan(s);
    let n_streams = plan.streams.len();
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let shared = Arc::new(Shared::default());
    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .start_paused(true)
        .build()
        .unwrap();
    rt.block_on(async {
        let server = tokio::task::spawn_blocking({
            let shared = shared.clone();
            move || server::serve(listener, plan, shared)
        });
        let url = url::Url::parse(&format!("rtsp://{addr}/")).unwrap();
        let mut session = Session::describe(
            url,
            SessionOptions::default()
                .teardown(TeardownPolicy::Never)
                .receiver_reports(if s.receiver_reports {
                    ReceiverReportPolicy::Always
                } else {
                    ReceiverReportPolicy::Never
                }),
        )
        .await
        .unwrap();
        let transport = if s.udp {
            Transport::Udp(
                UdpTransportOptions::default().reorder(
                    retina::rtp::ReorderOptions::default()
                        // Give up on a lost packet after a few later ones
                        // arrive. (By time, it'd never give up: the client
                        // doesn't advance time while waiting for packets.)
                        .max_packets(4),
                ),
            )
        } else {
            Transport::default()
        };
        for i in 0..n_streams {
            session
                .setup(i, SetupOptions::default().transport(transport.clone()))
                .await
                .unwrap();
        }
        let Ok(Depacketizer::Video(mut video_d)) = session.streams()[0].new_depacketizer() else {
            panic!("expected video depacketizer");
        };
        let mut audio_d = if s.audio {
            let Ok(Depacketizer::Audio(d)) = session.streams()[1].new_depacketizer() else {
                panic!("expected audio depacketizer");
            };
            Some(d)
        } else {
            None
        };
        let mut session = session.play(PlayOptions::default()).await.unwrap();
        let frames = s.frames();
        let mut video = Video {
            style: s.style,
            frames: 0,
            decodable_frames: 0,
            frames_with_abs_capture_time: 0,
            losses: 0,
            sink: 0,
            last_frame_ts: None,
            complete_frame_allocs: Vec::with_capacity(frames),
        };
        let mut audio = Audio::default();
        let mut rtcp = 0;
        let mut progress = 0;
        let mut gops = Vec::with_capacity(s.gops);
        let start = tokio::time::Instant::now();
        let probe = || s.probe.map_or(0, |p| p());
        let mut prev = (Counts::now(), 0, 0, 0, 0, probe());
        let last_ts = i64::from(INITIAL_RTPTIME)
            + i64::try_from(frames - 1).unwrap() * i64::from(s.ticks_per_frame);
        let mut next_gop_end_ts = i64::from(INITIAL_RTPTIME)
            + i64::try_from(s.gop_len - 1).unwrap() * i64::from(s.ticks_per_frame);
        loop {
            // Let the server send more only once the session has nothing left
            // to read, so it's checked its keepalive and receiver report
            // timers at the current time.
            let item = {
                let mut next = std::pin::pin!(session.next_item());
                match std::future::poll_fn(|cx| Poll::Ready(next.as_mut().poll(cx))).await {
                    Poll::Ready(item) => item,
                    Poll::Pending => {
                        shared.progress.store(progress, Ordering::Release);
                        if let Some(t) = shared.server_thread.get() {
                            t.unpark();
                        }
                        next.await
                    }
                }
            };
            let item = item.expect("session ended early").expect("session error");
            let mut video_ts = None;
            match item {
                PlayingItem::Rtp(pkt) => match pkt.stream_id() {
                    0 => {
                        let h = pkt.header();
                        progress =
                            u32::from(h.sequence_number().wrapping_sub(VIDEO_INITIAL_SEQ)) + 1;
                        video_ts = Some(h.timestamp());
                        video_d.push(pkt.packet(), &mut video);
                    }
                    1 => audio_d.as_mut().unwrap().push(pkt.packet(), &mut audio),
                    _ => unreachable!(),
                },
                PlayingItem::Rtcp(_) => rtcp += 1,
                _ => {}
            }

            // Record each GOP's allocations as its last frame ends.
            if video.last_frame_ts.is_some_and(|ts| ts >= next_gop_end_ts) {
                let now = Counts::now();
                let probe = probe();
                gops.push(Gop {
                    counts: now.since(prev.0),
                    frames: video.frames - prev.1,
                    losses: video.losses - prev.2,
                    audio_frames: audio.frames - prev.3,
                    rtcp: rtcp - prev.4,
                    probe: probe - prev.5,
                });
                prev = (now, video.frames, video.losses, audio.frames, rtcp, probe);

                if next_gop_end_ts >= last_ts {
                    break;
                }
                next_gop_end_ts += i64::try_from(s.gop_len).unwrap() * i64::from(s.ticks_per_frame);
            }

            // Move time along with the media.
            if let Some(ts) = video_ts {
                let elapsed = Duration::from_micros(
                    u64::from(ts.wrapping_sub(INITIAL_RTPTIME)) * 1_000_000 / 90_000,
                );
                let target = start + elapsed;
                let now = tokio::time::Instant::now();
                if target > now {
                    tokio::time::advance(target - now).await;
                }
            }
        }
        drop(session);
        server.await.unwrap();
        let _ = (video.sink, audio.sink);
        Report {
            gops,
            complete_frame_allocs: video.complete_frame_allocs,
            frames: video.frames,
            decodable_frames: video.decodable_frames,
            frames_with_abs_capture_time: video.frames_with_abs_capture_time,
            losses: video.losses,
            audio_frames: audio.frames,
            rtcp,
            requests_after_play: shared.requests_after_play.load(Ordering::Relaxed),
            interleaved_from_client: shared.interleaved_from_client.load(Ordering::Relaxed),
        }
    })
}
