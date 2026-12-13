// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! A canned RTSP server for the allocation tests, run on threads other than
//! the client's so its allocations aren't counted.
//!
//! It answers `DESCRIBE`, `SETUP` (TCP interleaved or UDP), `PLAY`, and any
//! other request (e.g. keepalives) with success, then sends a prepared list
//! of RTP/RTCP packets. It's paced by the client's progress: each packet has
//! a gate, typically the end of the previous video frame, and is sent only
//! once the client has received video packets that far (less a window) and
//! found no more to read. So, as with a real-time camera, the client keeps up
//! and drains the connection between frames. (Retina checks its keepalive and receiver report timers
//! only when no data is ready to read, so a client that's always behind sends
//! neither.) This also keeps UDP from overflowing socket buffers.

use std::io::{BufRead, BufReader, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream, UdpSocket};
use std::sync::atomic::{AtomicU32, AtomicUsize, Ordering};
use std::sync::mpsc;
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};

#[derive(Copy, Clone, Debug)]
pub enum Dest {
    Rtp(usize),
    Rtcp(usize),
}

/// A packet to send after `PLAY`.
pub struct Out {
    pub dest: Dest,
    pub data: Vec<u8>,

    /// Send only once [`Shared::progress`] is at least `gate - Plan::window`.
    pub gate: u32,
}

pub struct StreamPlan {
    /// The stream's SDP `a=control` value, relative to the base URL.
    pub control: String,
    pub ssrc: u32,
    pub initial_seq: u16,
    pub initial_rtptime: u32,
}

pub struct Plan {
    /// The SDP, with `{base}` standing for the base URL's authority.
    pub sdp: String,
    pub streams: Vec<StreamPlan>,
    pub outs: Vec<Out>,

    /// How far (in video packets) the server may get ahead of the gates.
    pub window: u32,
}

/// Shared between the client and the server.
#[derive(Default)]
pub struct Shared {
    /// The client's progress as of when it last had nothing to read: one more
    /// than the position (sequence number relative to the first) of the last
    /// video packet it received.
    pub progress: AtomicU32,

    /// The server's thread, to unpark when `progress` advances.
    pub server_thread: OnceLock<std::thread::Thread>,

    /// Requests the server received after `PLAY` (e.g. keepalives).
    pub requests_after_play: AtomicUsize,

    /// Interleaved data messages (RTCP receiver reports) the client sent.
    pub interleaved_from_client: AtomicUsize,
}

struct Request {
    method: String,
    cseq: String,
    transport: Option<String>,
}

enum Msg {
    Request(Request),
    Data,
}

fn read_msg(r: &mut BufReader<TcpStream>) -> std::io::Result<Option<Msg>> {
    let buf = r.fill_buf()?;
    if buf.is_empty() {
        return Ok(None);
    }
    if buf[0] == b'$' {
        let mut hdr = [0u8; 4];
        r.read_exact(&mut hdr)?;
        let mut body = vec![0u8; usize::from(u16::from_be_bytes([hdr[2], hdr[3]]))];
        r.read_exact(&mut body)?;
        return Ok(Some(Msg::Data));
    }
    let mut line = String::new();
    if r.read_line(&mut line)? == 0 {
        return Ok(None);
    }
    let method = line.split(' ').next().unwrap().to_owned();
    let mut cseq = String::new();
    let mut transport = None;
    let mut content_length = 0;
    loop {
        line.clear();
        if r.read_line(&mut line)? == 0 {
            return Ok(None);
        }
        let l = line.trim_end();
        if l.is_empty() {
            break;
        }
        let (name, value) = l.split_once(':').unwrap();
        let value = value.trim();
        match &*name.to_ascii_lowercase() {
            "cseq" => cseq = value.to_owned(),
            "transport" => transport = Some(value.to_owned()),
            "content-length" => content_length = value.parse().unwrap(),
            _ => {}
        }
    }
    let mut body = vec![0u8; content_length];
    r.read_exact(&mut body)?;
    Ok(Some(Msg::Request(Request {
        method,
        cseq,
        transport,
    })))
}

const SESSION: &str = "12345678";

fn response(cseq: &str, headers: &str, body: &str) -> Vec<u8> {
    let mut r = format!("RTSP/1.0 200 OK\r\nCSeq: {cseq}\r\n{headers}");
    if !body.is_empty() {
        r.push_str(&format!("Content-Length: {}\r\n", body.len()));
    }
    r.push_str("\r\n");
    r.push_str(body);
    r.into_bytes()
}

/// UDP sockets for one stream: the server's and the client's addresses.
struct UdpStream {
    rtp: UdpSocket,
    rtcp: UdpSocket,
    client_rtp: SocketAddr,
    client_rtcp: SocketAddr,
}

/// Binds a pair of adjacent UDP ports, as the client expects RTCP on the RTP
/// port plus one.
fn bind_udp_pair() -> (UdpSocket, UdpSocket) {
    loop {
        let rtp = UdpSocket::bind("127.0.0.1:0").unwrap();
        let port = rtp.local_addr().unwrap().port();
        if port == u16::MAX {
            continue;
        }
        if let Ok(rtcp) = UdpSocket::bind(("127.0.0.1", port + 1)) {
            return (rtp, rtcp);
        }
    }
}

/// Serves one session on the first connection to `listener`, then returns.
///
/// Returns once all of `plan.outs` are sent and the client has closed the
/// connection (or the connection fails).
pub fn serve(listener: TcpListener, plan: Plan, shared: Arc<Shared>) {
    shared.server_thread.set(std::thread::current()).unwrap();
    let (mut stream, _) = listener.accept().unwrap();
    stream.set_nodelay(true).unwrap();
    let base = format!("rtsp://{}/", listener.local_addr().unwrap());
    let sdp = plan.sdp.replace("{base}", &base);
    let mut reader = BufReader::new(stream.try_clone().unwrap());
    let mut udp: Vec<Option<UdpStream>> = plan.streams.iter().map(|_| None).collect();
    let mut setups = 0;

    // Handle requests through `PLAY`.
    loop {
        let Some(Msg::Request(req)) = read_msg(&mut reader).unwrap() else {
            panic!("expected request before PLAY");
        };
        let resp = match &*req.method {
            "OPTIONS" => response(
                &req.cseq,
                "Public: OPTIONS, DESCRIBE, SETUP, PLAY, GET_PARAMETER, TEARDOWN\r\n",
                "",
            ),
            "DESCRIBE" => response(
                &req.cseq,
                &format!("Content-Base: {base}\r\nContent-Type: application/sdp\r\n"),
                &sdp,
            ),
            "SETUP" => {
                let i = setups;
                setups += 1;
                let t = req.transport.unwrap();
                let ssrc = plan.streams[i].ssrc;
                let transport = if t.starts_with("RTP/AVP/TCP") {
                    format!("{t};ssrc={ssrc:08X}")
                } else {
                    let ports = t
                        .split(';')
                        .find_map(|p| p.strip_prefix("client_port="))
                        .unwrap();
                    let (a, b) = ports.split_once('-').unwrap();
                    let (rtp, rtcp) = bind_udp_pair();
                    let server_port = rtp.local_addr().unwrap().port();
                    udp[i] = Some(UdpStream {
                        rtp,
                        rtcp,
                        client_rtp: SocketAddr::from(([127, 0, 0, 1], a.parse().unwrap())),
                        client_rtcp: SocketAddr::from(([127, 0, 0, 1], b.parse().unwrap())),
                    });
                    format!(
                        "RTP/AVP/UDP;unicast;client_port={ports};\
                         server_port={server_port}-{};ssrc={ssrc:08X}",
                        server_port + 1
                    )
                };
                response(
                    &req.cseq,
                    &format!("Session: {SESSION};timeout=60\r\nTransport: {transport}\r\n"),
                    "",
                )
            }
            "PLAY" => {
                let rtp_info = plan
                    .streams
                    .iter()
                    .map(|s| {
                        format!(
                            "url={base}{};seq={};rtptime={}",
                            s.control, s.initial_seq, s.initial_rtptime
                        )
                    })
                    .collect::<Vec<_>>()
                    .join(",");
                response(
                    &req.cseq,
                    &format!("Session: {SESSION}\r\nRTP-Info: {rtp_info}\r\n"),
                    "",
                )
            }
            m => panic!("unexpected {m} before PLAY"),
        };
        stream.write_all(&resp).unwrap();
        if req.method == "PLAY" {
            break;
        }
    }

    // Answer later requests from another thread, via this one, so responses
    // are interleaved with data messages properly.
    let (resp_tx, resp_rx) = mpsc::channel::<Vec<u8>>();
    {
        let shared = shared.clone();
        std::thread::spawn(move || {
            while let Ok(Some(msg)) = read_msg(&mut reader) {
                match msg {
                    Msg::Request(req) => {
                        shared.requests_after_play.fetch_add(1, Ordering::Relaxed);
                        if resp_tx
                            .send(response(&req.cseq, &format!("Session: {SESSION}\r\n"), ""))
                            .is_err()
                        {
                            return;
                        }
                        shared.server_thread.get().unwrap().unpark();
                    }
                    Msg::Data => {
                        shared
                            .interleaved_from_client
                            .fetch_add(1, Ordering::Relaxed);
                    }
                }
            }
        });
    }

    let mut tcp_buf = Vec::new();
    let mut i = 0;
    while i < plan.outs.len() {
        // Wait for the client to catch up, answering requests meanwhile.
        let start = Instant::now();
        loop {
            loop {
                match resp_rx.try_recv() {
                    Ok(r) => tcp_buf.extend_from_slice(&r),
                    Err(mpsc::TryRecvError::Empty) => break,
                    Err(mpsc::TryRecvError::Disconnected) => return, // client closed.
                }
            }
            if !tcp_buf.is_empty() {
                if stream.write_all(&tcp_buf).is_err() {
                    return;
                }
                tcp_buf.clear();
            }
            if plan.outs[i].gate <= shared.progress.load(Ordering::Acquire) + plan.window {
                break;
            }
            assert!(
                start.elapsed() < Duration::from_secs(30),
                "client stalled before packet {i}"
            );
            std::thread::park_timeout(Duration::from_millis(10));
        }

        // Send all packets which are allowed now.
        let limit = shared.progress.load(Ordering::Acquire) + plan.window;
        while i < plan.outs.len() && plan.outs[i].gate <= limit {
            let out = &plan.outs[i];
            i += 1;
            let (stream_i, rtcp) = match out.dest {
                Dest::Rtp(s) => (s, false),
                Dest::Rtcp(s) => (s, true),
            };
            match &udp[stream_i] {
                None => {
                    let channel = u8::try_from(2 * stream_i + usize::from(rtcp)).unwrap();
                    tcp_buf.push(b'$');
                    tcp_buf.push(channel);
                    tcp_buf
                        .extend_from_slice(&u16::try_from(out.data.len()).unwrap().to_be_bytes());
                    tcp_buf.extend_from_slice(&out.data);
                }
                Some(u) => {
                    let (sock, to) = if rtcp {
                        (&u.rtcp, u.client_rtcp)
                    } else {
                        (&u.rtp, u.client_rtp)
                    };
                    if sock.send_to(&out.data, to).is_err() {
                        return;
                    }
                }
            }
        }
        if !tcp_buf.is_empty() {
            if stream.write_all(&tcp_buf).is_err() {
                return;
            }
            tcp_buf.clear();
        }
    }

    // Keep answering requests until the client closes the connection.
    while let Ok(r) = resp_rx.recv() {
        if stream.write_all(&r).is_err() {
            return;
        }
    }
}
