// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! The client's sans-I/O [`SessionCore`], driven through `DESCRIBE`, `SETUP`,
//! `PLAY`, playing, and `TEARDOWN` against a server whose every byte is fuzzed.
//!
//! This reaches the RTSP response parser, authentication challenges, SDP and
//! `fmtp` parsing (with depacketizer creation), `Transport`, `Session`, and
//! `RTP-Info` parsing, interleaved framing and its recovery, UDP datagrams,
//! SSRC selection, the reorder buffer, RTCP, keepalives, receiver reports, and
//! the depacketizers.
//!
//! Input format:
//!
//! ```text
//! [flags: u8][opts: u8][setup_mask: u8][n: u8]
//! n sections: [len: u16 le][bytes]
//! then records: [tag: u8][len: u16 le], then (for bytes) len bytes
//! ```
//!
//! Each time the core writes a request, the next section is supplied as the
//! bytes the server sends in reply (it may hold several messages, or part of
//! one). When the sections run out, the server closes the connection.
//!
//! `flags`:
//!
//! *   bit 0: rewrite each `CSeq:` line in a section to the CSeq of the
//!     request it answers, so seeds and mutations needn't track CSeqs.
//! *   bit 1: set up streams with UDP rather than TCP (interleaved) transport.
//! *   bit 2: supply credentials, to exercise `401` challenges.
//! *   bit 3: tear down at the end (`TEARDOWN`'s reply is the next section).
//! *   bits 4–5: `SessionIdPolicy`.
//! *   bits 6–7: `UnassignedChannelDataPolicy`.
//!
//! `opts`:
//!
//! *   bits 0–1: `InitialTimestampPolicy`.
//! *   bits 2–3: `InitialSequenceNumberPolicy`.
//! *   bits 4–5: `UnknownRtcpSsrcPolicy`.
//! *   bit 6: send receiver reports (`ReceiverReportPolicy::Always`).
//! *   bit 7: accumulate video frames (`Accumulate::Yes`).
//!
//! `setup_mask` bit `i` sets up stream `i` (of the first 8).
//!
//! Records, once playing, by `tag`:
//!
//! *   `0x00..=0x3f`: bytes the server sends on the RTSP connection.
//! *   `0x40..=0x7f`: a UDP datagram for stream `(tag >> 1) & 0x1f`, on its
//!     RTCP socket if bit 0 is set, else its RTP socket. Ignored unless that
//!     stream is set up with UDP.
//! *   `0x80..=0xbf`: time passes, `len` milliseconds; no bytes follow.
//! *   `0xc0..=0xff`: the server closes the connection; no bytes follow.

use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::time::{Duration, Instant};

use retina::PacketContext;
use retina::client::{
    ChannelType, Credentials, InitialSequenceNumberPolicy, InitialTimestampPolicy, PlayOptions,
    PlayingItem, ReceiverReportPolicy, SessionCore, SessionEvent, SessionIdPolicy, SessionOptions,
    SetupTransport, UdpTransportOptions, UnassignedChannelDataPolicy, UnknownRtcpSsrcPolicy,
};
use retina::codec::{Accumulate, Depacketizer};

use crate::CheckingHandler;
use crate::cursor::Cursor;
use crate::media::{AudioChecker, MessageChecker};

/// Bounds a frame's bytes, as a caller with a memory budget would. The
/// `-malloc_limit_mb` in `fuzz.sh` allows for this.
pub const MAX_FRAME_BYTES: usize = 4 << 20;

/// Bounds the session's retained bytes; see `SessionOptions::max_retained_bytes`.
pub const MAX_RETAINED_BYTES: usize = 8 << 20;

const LOCAL: SocketAddr = SocketAddr::new(IpAddr::V4(Ipv4Addr::new(192, 0, 2, 2)), 50000);
const PEER: SocketAddr = SocketAddr::new(IpAddr::V4(Ipv4Addr::new(192, 0, 2, 1)), 554);

struct Driver<'a> {
    core: SessionCore,
    sections: std::slice::Iter<'a, &'a [u8]>,
    fix_cseq: bool,
    now: Instant,
}

/// Returns the value of the last `CSeq` header in `req`.
fn cseq(req: &[u8]) -> Option<&[u8]> {
    req.split(|&b| b == b'\n').rev().find_map(|l| {
        let (name, value) = l.split_at_checked(5)?;
        name.eq_ignore_ascii_case(b"CSeq:")
            .then(|| value.trim_ascii())
    })
}

/// Rewrites each `CSeq:` line in `section` to `cseq`.
fn fix_cseq(section: &[u8], cseq: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(section.len() + 16);
    for (i, line) in section.split(|&b| b == b'\n').enumerate() {
        if i > 0 {
            out.push(b'\n');
        }
        if line.len() >= 5 && line[..5].eq_ignore_ascii_case(b"CSeq:") {
            out.extend_from_slice(b"CSeq: ");
            out.extend_from_slice(cseq);
            if line.ends_with(b"\r") {
                out.push(b'\r');
            }
        } else {
            out.extend_from_slice(line);
        }
    }
    out
}

impl Driver<'_> {
    /// Takes everything the core has to write, returning the last request's
    /// CSeq if it wrote anything.
    fn transmit(&mut self) -> Option<Vec<u8>> {
        let (a, b) = self.core.transmit_buf();
        if a.is_empty() {
            assert!(b.is_empty());
            return None;
        }
        let written = [a, b].concat();
        self.core.advance_transmit(written.len());
        Some(cseq(&written).unwrap_or_default().to_vec())
    }

    /// Supplies the reply to a request with the given CSeq.
    fn reply(&mut self, cseq: &[u8]) {
        match self.sections.next() {
            Some(s) if self.fix_cseq => {
                let s = fix_cseq(s, cseq);
                self.core.read_buf().extend(&s);
            }
            Some(s) => self.core.read_buf().extend(s),
            None => self.core.handle_eof(),
        }
    }

    /// Runs a request to completion.
    fn request(&mut self) -> Result<SessionEvent, retina::client::Error> {
        loop {
            if let Some(cseq) = self.transmit() {
                self.reply(&cseq);
            } else if !self.core.is_closed() {
                self.core.handle_eof();
            }
            // Writing and reading take a little time.
            self.now += Duration::from_millis(1);
            if let Some(r) = self.core.poll_event(self.now) {
                return r;
            }
            assert!(
                !self.core.is_closed() || !self.core.transmit_buf().0.is_empty(),
                "request neither completed nor failed after EOF"
            );
        }
    }
}

enum Stream {
    Video(
        retina::codec::VideoDepacketizer<PacketContext>,
        CheckingHandler,
    ),
    Audio(
        retina::codec::AudioDepacketizer<PacketContext>,
        AudioChecker,
    ),
    Message(
        retina::codec::MessageDepacketizer<PacketContext>,
        MessageChecker,
    ),
}

pub fn run(data: &[u8]) {
    crate::init_logging();
    let mut c = Cursor(data);
    let flags = c.u8();
    let opts = c.u8();
    let setup_mask = c.u8();
    let n = c.u8();
    let sections: Vec<&[u8]> = (0..n).map(|_| c.section()).collect();

    let options = SessionOptions::default()
        .creds((flags & 0b100 != 0).then(|| Credentials::password("user", "pass")))
        .session_id(match (flags >> 4) & 0b11 {
            0 => SessionIdPolicy::Default,
            1 => SessionIdPolicy::RequireMatch,
            _ => SessionIdPolicy::UseFirst,
        })
        .unassigned_channel_data(match flags >> 6 {
            0 => UnassignedChannelDataPolicy::Auto,
            1 => UnassignedChannelDataPolicy::AssumeStaleSession,
            2 => UnassignedChannelDataPolicy::Error,
            _ => UnassignedChannelDataPolicy::Ignore,
        })
        .receiver_reports(if opts & 0x40 != 0 {
            ReceiverReportPolicy::Always
        } else {
            ReceiverReportPolicy::Default
        })
        .max_retained_bytes(MAX_RETAINED_BYTES);
    let mut d = Driver {
        core: SessionCore::new(LOCAL, PEER, options),
        sections: sections.iter(),
        fix_cseq: flags & 1 != 0,
        now: Instant::now(),
    };
    let result = describe_setup_play(&mut d, flags, opts, setup_mask, &mut c);
    let _ = result;
    if flags & 0b1000 != 0 && d.core.teardown().is_ok() {
        let _ = d.request();
    }
}

fn describe_setup_play(
    d: &mut Driver<'_>,
    flags: u8,
    opts: u8,
    setup_mask: u8,
    records: &mut Cursor<'_>,
) -> Result<(), retina::client::Error> {
    d.core
        .describe(url::Url::parse("rtsp://192.0.2.1/stream").unwrap())?;
    let ev = d.request()?;
    assert!(matches!(ev, SessionEvent::Described), "{ev:?}");
    for s in d.core.streams() {
        std::hint::black_box((s.media(), s.control(), s.framerate(), s.direction()));
        for f in s.payload_formats() {
            std::hint::black_box((f.payload_type(), f.format()));
        }
    }

    let mut streams: Vec<Option<Stream>> = Vec::new();
    let n_streams = d.core.streams().len();
    for i in 0..n_streams.min(8) {
        if setup_mask & (1 << i) == 0 {
            continue;
        }
        let transport = if flags & 0b10 != 0 {
            SetupTransport::Udp {
                client_rtp_port: 5000 + 2 * (i as u16),
                options: UdpTransportOptions::default(),
            }
        } else {
            SetupTransport::Tcp
        };
        d.core.setup(i, transport)?;
        let ev = d.request()?;
        let SessionEvent::SetUp { stream_i, .. } = ev else {
            panic!("unexpected {ev:?}");
        };
        assert_eq!(stream_i, i);
        streams.resize_with(n_streams, || None);
        streams[i] = match d.core.streams()[i].new_depacketizer() {
            Ok(Depacketizer::Video(mut v)) => {
                v.set_max_frame_bytes(MAX_FRAME_BYTES);
                let accumulate = if opts & 0x80 != 0 {
                    Accumulate::Yes
                } else {
                    Accumulate::No
                };
                // JPEG frames' streamed data isn't comparable; see `depacketize_jpeg`.
                let compare = !d.core.streams()[i].payload_formats()[0]
                    .format()
                    .encoding_name()
                    .eq_ignore_ascii_case("jpeg");
                Some(Stream::Video(v, CheckingHandler::new(accumulate, compare)))
            }
            Ok(Depacketizer::Audio(a)) => Some(Stream::Audio(a, AudioChecker::default())),
            Ok(Depacketizer::Message(mut m)) => {
                m.set_max_message_bytes(crate::media::MAX_MESSAGE_BYTES);
                Some(Stream::Message(
                    m,
                    MessageChecker {
                        max_message_bytes: Some(crate::media::MAX_MESSAGE_BYTES),
                        ..Default::default()
                    },
                ))
            }
            _ => None,
        };
    }
    while let Some(t) = d.core.poll_transmit_udp() {
        std::hint::black_box(t);
    }

    d.core.play(
        PlayOptions::default()
            .initial_timestamp(match opts & 0b11 {
                0 => InitialTimestampPolicy::Default,
                1 => InitialTimestampPolicy::Require,
                2 => InitialTimestampPolicy::Ignore,
                _ => InitialTimestampPolicy::Permissive,
            })
            .initial_seq(match (opts >> 2) & 0b11 {
                0 => InitialSequenceNumberPolicy::Default,
                1 => InitialSequenceNumberPolicy::Respect,
                2 => InitialSequenceNumberPolicy::IgnoreSuspiciousValues,
                _ => InitialSequenceNumberPolicy::Ignore,
            })
            .unknown_rtcp_ssrc(match (opts >> 4) & 0b11 {
                0 => UnknownRtcpSsrcPolicy::Default,
                1 => UnknownRtcpSsrcPolicy::AbortSession,
                2 => UnknownRtcpSsrcPolicy::DropPackets,
                _ => UnknownRtcpSsrcPolicy::ProcessPackets,
            }),
    )?;
    let ev = d.request()?;
    assert!(matches!(ev, SessionEvent::Playing), "{ev:?}");
    assert!(d.core.is_playing());

    // Bytes already buffered after the `PLAY` response are processed first.
    play(d, &mut streams)?;
    while !records.is_empty() {
        let tag = records.u8();
        match tag {
            0x00..=0x3f => d.core.read_buf().extend(records.section()),
            0x40..=0x7f => {
                let bytes = records.section();
                let stream_i = usize::from((tag >> 1) & 0x1f);
                let channel_type = if tag & 1 != 0 {
                    ChannelType::Rtcp
                } else {
                    ChannelType::Rtp
                };
                // `is_udp` panics on an index out of range.
                if stream_i < d.core.streams().len() && d.core.is_udp(stream_i) {
                    let len = bytes.len();
                    let buf = d.core.udp_buf(stream_i);
                    let (first, second) = buf.spare_capacity(len);
                    let n = first.len().min(len);
                    first[..n].copy_from_slice(&bytes[..n]);
                    second[..len - n].copy_from_slice(&bytes[n..]);
                    d.core
                        .udp_received(stream_i, channel_type, u16::try_from(len).unwrap(), d.now);
                }
            }
            0x80..=0xbf => d.now += Duration::from_millis(u64::from(records.u16())),
            0xc0..=0xff => {
                d.core.handle_eof();
                break;
            }
        }
        play(d, &mut streams)?;
        if d.core.is_closed() {
            break;
        }
    }
    d.core.handle_eof();
    play(d, &mut streams)
}

/// Processes everything buffered, as a driver does before waiting for more.
fn play(d: &mut Driver<'_>, streams: &mut [Option<Stream>]) -> Result<(), retina::client::Error> {
    loop {
        let now = d.now;
        while let Some(item) = d.core.poll_item(now) {
            match item {
                Ok(PlayingItem::Rtp(pkt)) => {
                    let stream_id = pkt.stream_id();
                    std::hint::black_box((pkt.header(), pkt.raw().len()));
                    match streams.get_mut(stream_id).and_then(Option::as_mut) {
                        Some(Stream::Video(v, h)) => v.push(pkt.packet(), h),
                        Some(Stream::Audio(a, h)) => a.push(pkt.packet(), h),
                        Some(Stream::Message(m, h)) => m.push(pkt.packet(), h),
                        None => {}
                    }
                }
                Ok(PlayingItem::Rtcp(pkt)) => {
                    std::hint::black_box((pkt.rtp_timestamp(), pkt.stream_id()));
                    for p in pkt.pkts() {
                        let _ = p.as_typed();
                    }
                }
                Ok(_) => {}
                Err(e) if e.is_fatal() => return Err(e),
                Err(_) => {}
            }
        }
        let timeout = d.core.poll_timeout().expect("playing core has a timeout");
        if timeout <= now {
            d.core.handle_timeout(now)?;
        }
        // The driver writes promptly: keepalives and receiver reports.
        let wrote = d.transmit().is_some();
        while let Some(t) = d.core.poll_transmit_udp() {
            std::hint::black_box(t);
        }
        if !wrote {
            break;
        }
    }
    let timeout = d.core.poll_timeout().expect("playing core has a timeout");
    assert!(
        timeout > d.now,
        "poll_timeout {:?} is due, but nothing remains to do",
        d.now.saturating_duration_since(timeout)
    );
    Ok(())
}
