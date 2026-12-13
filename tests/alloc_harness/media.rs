// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Synthetic media for the allocation tests: H.264/H.265 access units, AAC
//! frames, and the RTP/RTCP packets a camera would send for them.
//!
//! Packetization is hand-rolled (single NAL units and fragmentation units, as
//! cameras typically send) rather than via Retina's own packetizer, so the
//! client tests don't depend on the send side.

use base64::Engine as _;

/// The largest RTP payload to generate, as a camera with a 1500-byte MTU might.
pub const MAX_PAYLOAD: usize = 1400;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Codec {
    H264,
    H265,
}

const H264_SPS: &str = "Z00AKZpkA8ARPyzUBAQFAAADA+gAAOpgBA==";
const H264_PPS: &str = "aO48gA==";

// As in `tests/repacketize_h265.rs`.
const H265_VPS: &str = "QAEMAf//AWAAAAMAsAAAAwAAAwBarAwAAAMABAAAAwAyqA==";
const H265_SPS: &str = "QgEBAWAAAAMAsAAAAwAAAwBaoAWCAeFja5JFL83BQYFBAAADAAEAAAMADKE=";
const H265_PPS: &str = "RAHA8saNA7NA";

fn b64(s: &str) -> Vec<u8> {
    base64::engine::general_purpose::STANDARD.decode(s).unwrap()
}

impl Codec {
    /// The SDP `rtpmap` encoding name and clock rate.
    pub fn rtpmap(self) -> &'static str {
        match self {
            Codec::H264 => "H264/90000",
            Codec::H265 => "H265/90000",
        }
    }

    pub fn fmtp(self) -> String {
        match self {
            Codec::H264 => format!(
                "packetization-mode=1;profile-level-id=4D0029;\
                 sprop-parameter-sets={H264_SPS},{H264_PPS}"
            ),
            Codec::H265 => {
                format!("sprop-vps={H265_VPS};sprop-sps={H265_SPS};sprop-pps={H265_PPS}")
            }
        }
    }

    /// The parameter set NAL units, the same as those in [`Codec::fmtp`].
    pub fn parameter_sets(self) -> Vec<Vec<u8>> {
        match self {
            Codec::H264 => vec![b64(H264_SPS), b64(H264_PPS)],
            Codec::H265 => vec![b64(H265_VPS), b64(H265_SPS), b64(H265_PPS)],
        }
    }

    /// Returns a slice NAL unit of about `len` bytes for frame `i_in_gop`
    /// (0 being the IDR), with a parseable slice header.
    pub fn slice(self, i_in_gop: usize, len: usize) -> Vec<u8> {
        let len = len.max(8);
        // Filler with no `00 00` sequences, so no emulation prevention needed.
        let mut nal = vec![0x55; len];
        match self {
            Codec::H264 => {
                // As in `benches/client.rs`; the H.264 analyzer only parses
                // slice headers around recovery points.
                nal[0] = if i_in_gop == 0 { 0x65 } else { 0x41 };
                // `first_mb_in_slice` = 0, so each slice starts a picture;
                // then `slice_type` = 0 and the filler's bits as before.
                nal[1] = 0xd5;
            }
            Codec::H265 => {
                // A first slice segment header valid for `H265_SPS` and
                // `H265_PPS`; see `tests/repacketize_h265.rs`. Each TRAIL_R
                // picture references the previous one.
                if i_in_gop == 0 {
                    nal[0] = 19 << 1; // IDR_W_RADL
                    nal[1] = 0x01;
                    nal[2] = 0xac | (nal[2] & 0x03);
                } else {
                    nal[0] = 1 << 1; // TRAIL_R
                    nal[1] = 0x01;
                    let poc = u32::try_from(i_in_gop).unwrap();
                    assert!(poc < 1 << 16);
                    #[allow(clippy::unusual_byte_groupings)] // grouped by field.
                    let bits: u32 = (0b1_1_011 << 24) | (poc << 8) | 0b0_010_1_1_1_1;
                    let bytes = (bits << 3).to_be_bytes();
                    nal[2..5].copy_from_slice(&bytes[..3]);
                    nal[5] = bytes[3] | (nal[5] & 0x07);
                }
            }
        }
        nal
    }

    /// Splits a NAL unit into RTP payloads: itself if it fits, or else
    /// fragmentation units (H.264 FU-A, RFC 6184 section 5.8; H.265 FU, RFC
    /// 7798 section 4.4.3).
    pub fn packetize(self, nal: &[u8], out: &mut Vec<Vec<u8>>) {
        if nal.len() <= MAX_PAYLOAD {
            out.push(nal.to_vec());
            return;
        }
        let (hdr_len, payload_hdr, nal_type): (usize, Vec<u8>, u8) = match self {
            Codec::H264 => (1, vec![(nal[0] & 0xe0) | 28], nal[0] & 0x1f),
            Codec::H265 => (
                2,
                vec![(nal[0] & 0x81) | (49 << 1), nal[1]],
                (nal[0] >> 1) & 0x3f,
            ),
        };
        let body = &nal[hdr_len..];
        let chunk = MAX_PAYLOAD - payload_hdr.len() - 1;
        let n = body.len().div_ceil(chunk);
        for (i, c) in body.chunks(chunk).enumerate() {
            let mut p = Vec::with_capacity(payload_hdr.len() + 1 + c.len());
            p.extend_from_slice(&payload_hdr);
            let s = if i == 0 { 0x80 } else { 0 };
            let e = if i == n - 1 { 0x40 } else { 0 };
            p.push(s | e | nal_type);
            p.extend_from_slice(c);
            out.push(p);
        }
    }

    /// Returns the RTP payloads of an access unit: the parameter sets (if
    /// `with_parameter_sets`) and one slice of about `len` bytes.
    pub fn access_unit(
        self,
        i_in_gop: usize,
        len: usize,
        with_parameter_sets: bool,
    ) -> Vec<Vec<u8>> {
        let mut out = Vec::new();
        if with_parameter_sets {
            for p in self.parameter_sets() {
                self.packetize(&p, &mut out);
            }
        }
        self.packetize(&self.slice(i_in_gop, len), &mut out);
        out
    }
}

/// SDP `a=extmap` id used for `abs-capture-time`.
pub const ABS_CAPTURE_TIME_ID: u8 = 1;
pub const ABS_CAPTURE_TIME_URI: &str =
    "http://www.webrtc.org/experiments/rtp-hdrext/abs-capture-time";

/// Builds a source's RTP packets.
pub struct RtpSource {
    pub ssrc: u32,
    pub payload_type: u8,
    pub next_seq: u16,

    /// Whether to put an `abs-capture-time` header extension on every packet.
    pub abs_capture_time: bool,
}

impl RtpSource {
    pub fn new(ssrc: u32, payload_type: u8, initial_seq: u16) -> Self {
        Self {
            ssrc,
            payload_type,
            next_seq: initial_seq,
            abs_capture_time: false,
        }
    }

    /// Returns a packet with the next sequence number.
    pub fn packet(&mut self, timestamp: u32, mark: bool, payload: &[u8]) -> Vec<u8> {
        let seq = self.next_seq;
        self.next_seq = seq.wrapping_add(1);
        let mut pkt = Vec::with_capacity(12 + 16 + payload.len());
        pkt.push(if self.abs_capture_time { 0x90 } else { 0x80 });
        pkt.push(if mark { 0x80 } else { 0 } | self.payload_type);
        pkt.extend_from_slice(&seq.to_be_bytes());
        pkt.extend_from_slice(&timestamp.to_be_bytes());
        pkt.extend_from_slice(&self.ssrc.to_be_bytes());
        if self.abs_capture_time {
            // RFC 8285 one-byte header form: one 8-byte element (the 64-bit
            // NTP capture timestamp), padded to a 32-bit boundary.
            pkt.extend_from_slice(&[0xbe, 0xde, 0x00, 0x03]);
            pkt.push((ABS_CAPTURE_TIME_ID << 4) | (8 - 1));
            let ntp = (0xeb00_0000u64 << 32) + u64::from(timestamp) * 47_722; // ~ 2^32 / 90_000
            pkt.extend_from_slice(&ntp.to_be_bytes());
            pkt.extend_from_slice(&[0, 0, 0]);
        }
        pkt.extend_from_slice(payload);
        pkt
    }

    /// Returns an RTCP sender report (RFC 3550 section 6.4.1) with no
    /// reception report blocks.
    pub fn sender_report(&self, rtp_timestamp: u32, ntp_secs: u32) -> Vec<u8> {
        let mut pkt = Vec::with_capacity(28);
        pkt.extend_from_slice(&[0x80, 200, 0x00, 0x06]);
        pkt.extend_from_slice(&self.ssrc.to_be_bytes());
        pkt.extend_from_slice(&(0xeb00_0000u32 + ntp_secs).to_be_bytes());
        pkt.extend_from_slice(&0u32.to_be_bytes());
        pkt.extend_from_slice(&rtp_timestamp.to_be_bytes());
        pkt.extend_from_slice(&0u32.to_be_bytes()); // packet count
        pkt.extend_from_slice(&0u32.to_be_bytes()); // octet count
        pkt
    }
}

/// AAC-LC, 48 kHz mono, as in `dahua_describe_h264_aac_onvif.txt`.
pub const AAC_RTPMAP: &str = "MPEG4-GENERIC/48000/1";
pub const AAC_FMTP: &str = "streamtype=5;profile-level-id=1;mode=AAC-hbr;sizelength=13;\
                            indexlength=3;indexdeltalength=3;config=1188";
pub const AAC_CLOCK_RATE: u32 = 48_000;
pub const AAC_FRAME_LENGTH: u32 = 1024;

/// Returns an RFC 3640 `AAC-hbr` payload holding one access unit of `len` bytes.
pub fn aac_payload(len: usize) -> Vec<u8> {
    let mut p = Vec::with_capacity(4 + len);
    p.extend_from_slice(&16u16.to_be_bytes()); // AU-headers-length, in bits.
    p.extend_from_slice(&(u16::try_from(len).unwrap() << 3).to_be_bytes()); // size; index 0.
    p.extend(std::iter::repeat_n(0x21, len));
    p
}
