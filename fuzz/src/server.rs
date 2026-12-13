// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! The server's sans-I/O [`ConnectionCore`], fed arbitrary client bytes and
//! answering its requests in fuzzed ways.
//!
//! Checks that everything the core writes parses as RTSP responses, and that
//! once events are drained and timeouts handled, no timeout is already due.
//!
//! Input format: records `[tag: u8][len: u16 le]`, then (for bytes) `len`
//! bytes. By `tag`:
//!
//! *   `0x00..=0x7f`: bytes the client sends. Each `%S` in them is replaced by
//!     the newest session's id, which is random, so that seeds and mutations
//!     can name it. Bits 0–1 choose how to answer the requests they complete:
//!     0 accepts, 1 rejects (with `WWW-Authenticate` for a `DESCRIBE`), 2
//!     accepts after the next record, 3 drops the request unanswered.
//! *   `0x80..=0xbf`: time passes, `len` seconds; no bytes follow.
//! *   `0xc0..=0xff`: the client closes the connection; no bytes follow.

use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::time::{Duration, Instant};

use retina::rtsp::msg::{HeaderName, HeaderValue, Message, StatusCode};
use retina::server::{ConnectionCore, Event, RtpInfo, ServerOptions, SessionId};

use crate::cursor::Cursor;

const LOCAL: SocketAddr = SocketAddr::new(IpAddr::V4(Ipv4Addr::new(192, 0, 2, 1)), 554);
const PEER: SocketAddr = SocketAddr::new(IpAddr::V4(Ipv4Addr::new(192, 0, 2, 2)), 50000);

const SDP: &str = "v=0\r\no=- 0 0 IN IP4 0.0.0.0\r\ns=fuzz\r\nt=0 0\r\n\
                   m=video 0 RTP/AVP 96\r\na=control:trackID=0\r\na=rtpmap:96 H264/90000\r\n";

struct Harness {
    core: ConnectionCore<u32>,
    now: Instant,
    newest_session: Option<SessionId>,
    deferred: Vec<Event<u32>>,
    next_ssrc: u32,
}

impl Harness {
    /// Answers `ev` per `policy` (see the module doc).
    fn answer(&mut self, ev: Event<u32>, policy: u8) {
        if policy == 2 {
            self.deferred.push(ev);
            return;
        }
        if policy == 3 {
            // Dropped: the core answers 500 at the next `poll_event`.
            return;
        }
        let reject = policy == 1;
        match ev {
            Event::Describe(p) => {
                std::hint::black_box((p.url(), p.request(), p.span()));
                if reject {
                    self.core.reject(
                        p,
                        StatusCode::UNAUTHORIZED,
                        &[(
                            HeaderName::WWW_AUTHENTICATE,
                            HeaderValue::try_from("Basic realm=\"fuzz\"").unwrap(),
                        )],
                    );
                } else {
                    self.core.respond_describe(p, Ok(SDP));
                }
            }
            Event::Setup(p) => {
                let id = p.session_id();
                let new = p.is_new_session();
                assert!(
                    p.channel() < 255,
                    "channel {} leaves no room for RTCP",
                    p.channel()
                );
                std::hint::black_box(p.url());
                if !new {
                    assert!(
                        self.core.streams(id).is_some(),
                        "existing session not found"
                    );
                }
                let r = if reject {
                    Err(StatusCode::NOT_FOUND)
                } else {
                    self.next_ssrc = self.next_ssrc.wrapping_add(1);
                    Ok((self.next_ssrc, self.next_ssrc))
                };
                let got = self
                    .core
                    .respond_setup(p, r)
                    .expect("the outstanding request's session exists");
                assert_eq!(got, id);
                if !reject {
                    self.newest_session = Some(id);
                    assert!(self.core.streams(id).is_some_and(|s| !s.is_empty()));
                }
            }
            Event::Play(p) => {
                let id = p.session_id();
                if reject {
                    self.core
                        .respond_play(p, Err(StatusCode::NOT_FOUND))
                        .unwrap();
                } else {
                    let n = self
                        .core
                        .streams_mut(id)
                        .expect("the outstanding request's session exists")
                        .len();
                    let info: Vec<RtpInfo> = (0..n)
                        .map(|i| RtpInfo {
                            seq: (i % 2 == 0).then_some(i as u16),
                            rtptime: Some(i as u32),
                        })
                        .collect();
                    self.core.respond_play(p, Ok(&info)).unwrap();
                }
            }
            Event::Teardown(p) => {
                let id = p.session_id();
                std::hint::black_box(p.url());
                if reject {
                    self.core.reject(p, StatusCode::NOT_FOUND, &[]);
                } else {
                    let streams = self.core.respond_teardown(p).unwrap();
                    assert!(self.core.streams(id).is_none());
                    std::hint::black_box(streams);
                }
            }
            Event::SessionTimedOut(s) => {
                assert!(self.core.streams(s.id).is_none());
            }
            _ => {}
        }
    }

    /// Polls for events, answering each per `policy`.
    fn poll(&mut self, policy: u8) {
        loop {
            match self.core.poll_event(self.now) {
                None => break,
                Some(Ok(ev)) => self.answer(ev, policy),
                Some(Err(e)) => {
                    std::hint::black_box(e.to_string());
                    self.core.handle_eof();
                    break;
                }
            }
        }
    }

    /// Checks and discards what the core has written.
    fn check_transmit(&mut self) {
        let (a, b) = self.core.transmit_buf();
        let written = [a, b].concat();
        self.core.advance_transmit(written.len());
        let mut input = &written[..];
        while !input.is_empty() {
            match retina::rtsp::parse::Parser::default().feed(&mut input) {
                Ok(Some((Message::Response(r), _body))) => {
                    std::hint::black_box(r);
                }
                o => panic!(
                    "server wrote something other than a response: {o:?}\n{:?}",
                    String::from_utf8_lossy(&written)
                ),
            }
        }
    }
}

/// Replaces each `%S` in `bytes` with `id`.
fn substitute_session(bytes: &[u8], id: Option<SessionId>) -> std::borrow::Cow<'_, [u8]> {
    let Some(id) = id else {
        return bytes.into();
    };
    if !bytes.windows(2).any(|w| w == b"%S") {
        return bytes.into();
    }
    let id = id.to_string();
    let mut out = Vec::with_capacity(bytes.len() + 16);
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i..].starts_with(b"%S") {
            out.extend_from_slice(id.as_bytes());
            i += 2;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    out.into()
}

pub fn run(data: &[u8]) {
    crate::init_logging();
    let mut c = Cursor(data);
    let mut h = Harness {
        core: ConnectionCore::new(
            LOCAL,
            PEER,
            ServerOptions::default().session_timeout(Some(Duration::from_secs(60))),
        ),
        now: Instant::now(),
        newest_session: None,
        deferred: Vec::new(),
        next_ssrc: 0,
    };
    while !c.is_empty() {
        let tag = c.u8();
        let deferred = std::mem::take(&mut h.deferred);
        match tag {
            0x00..=0x7f => {
                let bytes = c.section();
                if h.core.wants_read() {
                    let bytes = substitute_session(bytes, h.newest_session);
                    h.core.read_buf().extend(&bytes);
                }
            }
            0x80..=0xbf => {
                h.now += Duration::from_secs(u64::from(c.u16()));
                h.core.handle_timeout(h.now);
            }
            _ => {
                c.u16();
                h.core.handle_eof();
            }
        }
        for ev in deferred {
            h.answer(ev, 0);
        }
        h.poll(tag & 0b11);
        h.check_transmit();
        if let Some(t) = h.core.poll_timeout() {
            if t <= h.now {
                h.core.handle_timeout(h.now);
                h.poll(0);
                h.check_transmit();
            }
            if let Some(t) = h.core.poll_timeout() {
                // A session with an outstanding (deferred) request doesn't
                // time out, so it doesn't count here.
                assert!(
                    t > h.now || !h.deferred.is_empty(),
                    "timeout is due after handling it"
                );
            }
        }
        for (id, streams) in h.core.sessions() {
            assert!(!streams.is_empty(), "session {id} has no streams");
        }
    }
    for ev in std::mem::take(&mut h.deferred) {
        h.answer(ev, 0);
    }
    h.poll(0);
    h.check_transmit();
    for s in h.core.into_sessions() {
        std::hint::black_box(s);
    }
}
