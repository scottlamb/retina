// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Handles RTP data as described in
//! [RFC 3550 section 5.1](https://datatracker.ietf.org/doc/html/rfc3550#section-5.1).

use std::ops::Range;

use crate::buf::{MarkBuf, Split};
use crate::inputs::Input;

mod extension;
mod receiver;
mod reorder;
#[cfg(feature = "unstable-send")]
mod sender;
mod seq;
mod source;
mod timeline;

pub_if_unstable_extensions! {
    pub use extension::{
        AbsCaptureTime, Element, Elements, Extension, ExtensionIds, Extensions, HeaderExtension,
    };
}
#[cfg(feature = "unstable-rtp-receive")]
#[cfg_attr(docsrs, doc(cfg(feature = "unstable-rtp-receive")))]
pub use receiver::{
    OtherSource, PayloadTypeSet, Pushed, Received, Receiver, ReceiverCounters, ReceiverOptions,
    ReceptionReport, RtcpOutcome,
};
#[cfg(not(feature = "unstable-rtp-receive"))]
#[allow(unused_imports)]
pub(crate) use receiver::{
    OtherSource, PayloadTypeSet, Pushed, Received, Receiver, ReceiverCounters, ReceiverOptions,
    ReceptionReport, RtcpOutcome,
};

pub use reorder::ReorderOptions;
#[cfg(feature = "unstable-send")]
pub use sender::{OutgoingPacketRef, Sender, SenderOptions, SenderSink};

/// An error from [`PacketHeader::validate`]: the packet is malformed.
///
/// This is opaque; its [`std::fmt::Display`] output describes the problem.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseError(&'static str);

impl std::fmt::Display for ParseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.0)
    }
}

impl std::error::Error for ParseError {}

/// Fixed RTP packet header (no CSRCs, payload, or extensions).
///
/// This is a thin wrapper around the raw 12-byte header, with accessor
/// methods for the individual fields. It can be obtained via
/// [`PacketHeader::validate`], or from a packet handled elsewhere in Retina,
/// e.g. [`crate::client::RtpPacket::header`].
#[derive(Clone, Copy, Eq, PartialEq)]
pub struct PacketHeader(
    /// ```text
    ///  0                   1                   2                   3
    ///  0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
    /// +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
    /// |V=2|P|X|  CC   |M|     PT      |       sequence number         |
    /// +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
    /// |                           timestamp                           |
    /// +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
    /// |           synchronization source (SSRC) identifier            |
    /// +=+=+=+=+=+=+=+=+=+=+=+=+=+=+=+=+=+=+=+=+=+=+=+=+=+=+=+=+=+=+=+=+
    /// ```
    pub(crate) [u8; Self::LEN as usize],
);

impl PacketHeader {
    pub(crate) const LEN: u16 = 12;

    /// Validates an RTP packet, returning its fixed header and the location of
    /// its payload.
    ///
    /// Accepts any [`Input`] implementation: a `&[u8]` or a
    /// [`Split`] pair of ring-buffer slices.
    pub fn validate<'i>(input: impl Input<'i>) -> Result<ValidatedPacket, ParseError> {
        let len = u16::try_from(input.len()).map_err(|_| ParseError("too long"))?;
        if len < Self::LEN {
            return Err(ParseError("too short"));
        }
        let header = Self(input.peek_array::<{ Self::LEN as usize }>());
        if (header.0[0] & 0b1100_0000) != 2 << 6 {
            return Err(ParseError("must be version 2"));
        }
        let has_padding = (header.0[0] & 0b0010_0000) != 0;
        let has_extension = (header.0[0] & 0b0001_0000) != 0;
        let csrc_count = header.0[0] & 0b0000_1111;
        let csrc_end = Self::LEN + (4 * u16::from(csrc_count));
        let mut extension = None;
        let payload_start = if has_extension {
            if input.len() < usize::from(csrc_end + 4) {
                return Err(ParseError("extension is after end of packet"));
            }
            let profile = u16::from_be_bytes([
                input.byte_at(usize::from(csrc_end)),
                input.byte_at(usize::from(csrc_end) + 1),
            ]);
            let extension_len = u16::from_be_bytes([
                input.byte_at(usize::from(csrc_end) + 2),
                input.byte_at(usize::from(csrc_end) + 3),
            ]);
            let end = extension_len
                .checked_mul(4)
                .and_then(|e| e.checked_add(csrc_end + 4))
                .ok_or(ParseError("extension extends beyond maximum packet size"))?;
            extension = Some(ExtensionRange {
                profile,
                data: csrc_end + 4..end,
            });
            end
        } else {
            csrc_end
        };
        if len < payload_start {
            return Err(ParseError("payload start is after end of packet"));
        }
        let payload_end = if has_padding {
            if len == payload_start {
                return Err(ParseError("missing padding"));
            }
            let padding_len = u16::from(input.byte_at(input.len() - 1));
            if padding_len == 0 {
                return Err(ParseError("invalid padding length 0"));
            }
            let payload_end = len
                .checked_sub(padding_len)
                .ok_or(ParseError("padding larger than packet"))?;
            if payload_end < payload_start {
                return Err(ParseError("bad padding"));
            }
            payload_end
        } else {
            len
        };
        Ok(ValidatedPacket {
            header,
            extension,
            payload: payload_start..payload_end,
        })
    }

    /// Returns the raw 12-byte header.
    #[inline]
    pub fn as_bytes(&self) -> &[u8; Self::LEN as usize] {
        &self.0
    }

    #[inline]
    pub fn mark(&self) -> bool {
        (self.0[1] & 0b1000_0000) != 0
    }

    #[inline]
    pub fn payload_type(&self) -> u8 {
        self.0[1] & 0b0111_1111
    }

    #[inline]
    pub fn sequence_number(&self) -> u16 {
        u16::from_be_bytes([self.0[2], self.0[3]])
    }

    #[inline]
    pub fn timestamp(&self) -> u32 {
        u32::from_be_bytes([self.0[4], self.0[5], self.0[6], self.0[7]])
    }

    #[inline]
    pub fn ssrc(&self) -> u32 {
        u32::from_be_bytes([self.0[8], self.0[9], self.0[10], self.0[11]])
    }
}

impl std::fmt::Debug for PacketHeader {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PacketHeader")
            .field("mark", &self.mark())
            .field("payload_type", &self.payload_type())
            .field("sequence_number", &self.sequence_number())
            .field("timestamp", &self.timestamp())
            .field("ssrc", &self.ssrc())
            .finish()
    }
}

/// An RTP packet's layout, as returned by [`PacketHeader::validate`].
///
/// This is `#[non_exhaustive]` so that the locations of other parts of the
/// packet can be added later.
#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub struct ValidatedPacket {
    /// The packet's fixed header.
    pub header: PacketHeader,

    /// The packet's header extension, if any.
    ///
    /// See [`ValidatedPacket::extension`] to access it.
    #[cfg(feature = "unstable-extensions")]
    #[cfg_attr(docsrs, doc(cfg(feature = "unstable-extensions")))]
    pub extension: Option<ExtensionRange>,
    #[cfg(not(feature = "unstable-extensions"))]
    pub(crate) extension: Option<ExtensionRange>,

    /// The byte range of the payload within the packet, excluding any padding.
    pub payload: Range<u16>,
}

impl ValidatedPacket {
    pub_if_unstable_extensions! {
        /// Returns the packet's header extension, given the packet's bytes.
        ///
        /// `packet` must be the slice passed to [`PacketHeader::validate`].
        /// With a [`Split`], use [`crate::inputs::Input::to_cow`] first;
        /// extensions are small, so copying the rare one which spans a ring
        /// buffer's wrap is cheap.
        #[inline]
        pub fn extension<'a>(&self, packet: &'a [u8]) -> Option<HeaderExtension<'a>> {
            self.extension.as_ref().map(|e| e.get(packet))
        }
    }
}

pub_if_unstable_extensions! {
    /// The location of a packet's header extension, as found by
    /// [`PacketHeader::validate`].
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct ExtensionRange {
        /// The 16-bit "defined by profile" field; see [`HeaderExtension::profile`].
        pub profile: u16,

        /// The byte range of the extension's data within the packet, excluding
        /// the 4-byte profile and length header.
        pub data: Range<u16>,
    }
}

impl ExtensionRange {
    /// Returns the header extension within `packet`.
    ///
    /// # Panics
    ///
    /// If `packet` is too short, as it may be if it's not the packet this
    /// range was found in.
    #[inline]
    pub fn get<'a>(&self, packet: &'a [u8]) -> HeaderExtension<'a> {
        HeaderExtension::new(
            self.profile,
            &packet[usize::from(self.data.start)..usize::from(self.data.end)],
        )
    }
}

/// Metadata about an RTP packet, as supplied to a depacketizer such as
/// [`crate::codec::VideoDepacketizer`]
/// within a [`ReceivedPacketRef`].
///
/// `Ctx` is a caller-chosen packet context type, returned with the events the
/// packet contributes to. See [`crate::codec::VideoHandler`].
///
/// This is `#[non_exhaustive]` so that fields can be added later; construct
/// it via [`ReceivedPacketMeta::new`].
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct ReceivedPacketMeta<Ctx> {
    /// The caller's context for this packet.
    pub ctx: Ctx,

    /// The packet's timestamp, extended from the RTP header's 32-bit
    /// timestamp to avoid wraparound.
    pub timestamp: crate::Timestamp,

    /// The RTP payload type.
    pub payload_type: u8,

    /// The RTP sequence number.
    pub sequence_number: u16,

    /// The RTP synchronization source.
    pub ssrc: u32,

    /// The RTP marker bit.
    pub mark: bool,

    /// How this packet relates to the previous one in sequence.
    pub continuity: Continuity,

    /// The values of known header extensions, as read via
    /// [`ExtensionIds::read`]. Empty unless the caller sets them via
    /// [`ReceivedPacketMeta::with_extensions`]; [`crate::client`] does so
    /// for extensions declared in the stream's SDP.
    #[cfg(feature = "unstable-extensions")]
    #[cfg_attr(docsrs, doc(cfg(feature = "unstable-extensions")))]
    pub extensions: Extensions,
    #[cfg(not(feature = "unstable-extensions"))]
    pub(crate) extensions: Extensions,
}

impl<Ctx> ReceivedPacketMeta<Ctx> {
    /// Creates metadata with the given field values.
    #[inline]
    pub fn new(
        ctx: Ctx,
        timestamp: crate::Timestamp,
        payload_type: u8,
        sequence_number: u16,
        ssrc: u32,
        mark: bool,
        continuity: Continuity,
    ) -> Self {
        Self {
            ctx,
            timestamp,
            payload_type,
            sequence_number,
            ssrc,
            mark,
            continuity,
            extensions: Extensions::default(),
        }
    }

    pub_if_unstable_extensions! {
        /// Returns `self` with the given header extension values.
        #[inline]
        pub fn with_extensions(self, extensions: Extensions) -> Self {
            Self { extensions, ..self }
        }
    }
}

/// How an RTP packet relates to the previous one in its stream, as reported
/// in [`ReceivedPacketMeta::continuity`].
///
/// This is `#[non_exhaustive]` so that other kinds of break, such as a change
/// of source, can get their own variants later. Depacketizers treat any
/// variant but [`Continuity::Contiguous`] as a break.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
#[non_exhaustive]
pub enum Continuity {
    /// The packet directly follows the previous one, or is the first.
    #[default]
    Contiguous,

    /// This many packets were lost immediately before this one, as indicated
    /// by a gap in sequence numbers.
    Lost(std::num::NonZeroU16),

    /// The packet is unrelated to the previous one: the sender restarted its
    /// sequence numbers, as recognized by the receiver's sequence number
    /// tracking ([RFC 3550 appendix
    /// A.1](https://datatracker.ietf.org/doc/html/rfc3550#appendix-A.1)). Any
    /// number of packets may have been lost, and timestamps may not be
    /// comparable across it.
    Discontinuity,
}

impl Continuity {
    /// Returns [`Continuity::Lost`] with `packets`, or
    /// [`Continuity::Contiguous`] if `packets` is 0.
    #[inline]
    pub fn from_loss(packets: u16) -> Self {
        std::num::NonZeroU16::new(packets).map_or(Continuity::Contiguous, Continuity::Lost)
    }

    /// Returns true if this packet directly follows the previous one.
    #[inline]
    pub fn is_contiguous(self) -> bool {
        matches!(self, Continuity::Contiguous)
    }

    /// Returns a count for depacketizers' internal bookkeeping, which only
    /// distinguishes zero from nonzero: the packets lost, or 1 at a
    /// discontinuity.
    #[inline]
    #[cfg(any(feature = "h264", feature = "h265"))]
    pub(crate) fn loss_count(self) -> u16 {
        match self {
            Continuity::Contiguous => 0,
            Continuity::Lost(n) => n.get(),
            Continuity::Discontinuity => 1,
        }
    }

    /// Returns the continuity of a packet whose stream skipped packets with
    /// continuity `self`, before one with continuity `next`: everything lost
    /// before either.
    pub(crate) fn then(self, next: Continuity) -> Continuity {
        match (self, next) {
            (Continuity::Discontinuity, _) | (_, Continuity::Discontinuity) => {
                Continuity::Discontinuity
            }
            (Continuity::Contiguous, c) | (c, Continuity::Contiguous) => c,
            (Continuity::Lost(a), Continuity::Lost(b)) => {
                Continuity::Lost(a.saturating_add(b.get()))
            }
        }
    }
}

/// An RTP packet whose payload is in a [`MarkBuf`].
///
/// Passed to depacketizers such as [`crate::codec::VideoDepacketizer::push`],
/// bundling packet metadata with buffer access.
pub struct ReceivedPacketRef<'a, Ctx> {
    /// The packet's metadata.
    pub meta: ReceivedPacketMeta<Ctx>,
    buf: &'a MarkBuf,
    payload_pos: u64,
    payload_len: u16,

    /// The position a depacketizer pins to retain this packet's payload and
    /// that of every packet pushed after it; see `with_pin_pos`.
    pin_pos: u64,
}

#[cfg_attr(not(any(feature = "h264", feature = "h265")), allow(dead_code))]
impl<'a, Ctx> ReceivedPacketRef<'a, Ctx> {
    /// Creates a `ReceivedPacketRef` for a payload at stream positions
    /// `[payload_pos, payload_pos + payload_len)` in `buf`.
    ///
    /// # Panics
    ///
    /// Panics if the payload isn't within `buf`'s parsed bytes, `[start(),
    /// unparsed())`. See the [`MarkBuf`] contract.
    pub fn new(
        meta: ReceivedPacketMeta<Ctx>,
        buf: &'a MarkBuf,
        payload_pos: u64,
        payload_len: u16,
    ) -> Self {
        assert!(
            payload_pos >= buf.start()
                && payload_pos
                    .checked_add(u64::from(payload_len))
                    .is_some_and(|end| end <= buf.unparsed()),
            "payload [{payload_pos}, +{payload_len}) must be within parsed bytes [{}, {})",
            buf.start(),
            buf.unparsed(),
        );
        Self {
            meta,
            buf,
            payload_pos,
            payload_len,
            pin_pos: payload_pos,
        }
    }

    /// Sets the position a depacketizer pins to retain this packet's data.
    ///
    /// A depacketizer holding data from several packets pins only the first
    /// one's position, relying on a [`MarkBuf`] to retain everything after
    /// it. That holds when packets are pushed in the order they were received.
    /// When they aren't, as after reordering, each packet's pin position must
    /// be at or before the payload of every packet pushed after it. The
    /// reorder buffer supplies such a position; callers get it via
    /// `rtp::Received::packet_ref`.
    ///
    /// # Panics
    ///
    /// Panics unless `pin_pos` is within `[start(), payload_pos]`, where
    /// `start()` is the oldest position still in the buffer.
    pub(crate) fn with_pin_pos(self, pin_pos: u64) -> Self {
        assert!(
            pin_pos >= self.buf.start() && pin_pos <= self.payload_pos,
            "pin_pos {pin_pos} must be within [{}, {}]",
            self.buf.start(),
            self.payload_pos,
        );
        Self { pin_pos, ..self }
    }

    /// Returns a copy of this packet with `continuity` instead.
    pub(crate) fn with_continuity(&self, continuity: Continuity) -> Self
    where
        Ctx: Clone,
    {
        Self {
            meta: ReceivedPacketMeta {
                continuity,
                ..self.meta.clone()
            },
            ..*self
        }
    }

    /// The position to pin to retain this packet's data and that of every
    /// packet pushed after it; see [`ReceivedPacketRef::with_pin_pos`].
    #[inline]
    pub(crate) fn pin_pos(&self) -> u64 {
        self.pin_pos
    }

    /// Ring-buffer position of the first payload byte.
    #[inline]
    pub(crate) fn payload_pos(&self) -> u64 {
        self.payload_pos
    }

    /// Payload length in bytes.
    #[inline]
    pub(crate) fn payload_len(&self) -> u16 {
        self.payload_len
    }

    /// Returns the payload.
    #[inline]
    pub fn payload(&self) -> Split<'a> {
        self.buf
            .split(self.payload_pos, usize::from(self.payload_len))
    }

    /// Returns the buffer holding the payload.
    #[inline]
    pub(crate) fn buf(&self) -> &'a MarkBuf {
        self.buf
    }
}

/// Builds a raw RTP packet with the given header fields and payload.
#[cfg(test)]
pub(crate) fn build_raw_rtp<P: IntoIterator<Item = u8>>(
    sequence_number: u16,
    timestamp: u32,
    payload_type: u8,
    ssrc: u32,
    mark: bool,
    payload: P,
) -> Result<bytes::Bytes, &'static str> {
    if payload_type >= 0x80 {
        return Err("payload type too large");
    }
    let data: bytes::Bytes = [
        2 << 6, // version=2, no padding, no extensions, no CSRCs.
        if mark { 0b1000_0000 } else { 0 } | payload_type,
    ]
    .into_iter()
    .chain(sequence_number.to_be_bytes())
    .chain(timestamp.to_be_bytes())
    .chain(ssrc.to_be_bytes())
    .chain(payload)
    .collect();
    let _ = u16::try_from(data.len()).map_err(|_| "payload too long")?;
    Ok(data)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::init_logging;

    #[test]
    pub fn pkt_with_extension() {
        init_logging();
        let data = b"\x90\x60\x4c\x62\x01\xbb\x3c\xb5\x1c\x04\x15\xb1\xab\xac\x00\x03\
                     \x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x01\x67\x64\x00\x32\
                     \xac\x3c\x6b\x81\x7c\x05\x46\x9b\x82\x80\x82\xa0\x00\x00\x03\x00\
                     \x20\x00\x00\x07\x90\x80\x00";
        let pkt = PacketHeader::validate(&data[..]).unwrap();
        assert_eq!(pkt.payload, 28..55);
        let ext = pkt.extension(&data[..]).unwrap();
        assert_eq!(ext.profile(), 0xABAC); // ONVIF replay extension.
        assert_eq!(ext.data().len(), 12);
        assert_eq!(data[pkt.payload.start as usize], 0x67);
        assert!(!pkt.header.mark());
    }

    /// CSRCs, extensions and padding each move the payload's bounds.
    #[test]
    fn validate_layouts() {
        const HDR: [u8; 12] = [0x80, 0x60, 0, 1, 0, 0, 0, 2, 0, 0, 0, 3];
        let pkt = |b0: u8, rest: &[u8]| {
            let mut p = HDR.to_vec();
            p[0] = b0;
            p.extend_from_slice(rest);
            p
        };
        let csrcs = [1, 1, 1, 1, 2, 2, 2, 2];

        // Two CSRCs, then the payload.
        let p = pkt(0x82, &[&csrcs[..], b"xy"].concat());
        assert_eq!(PacketHeader::validate(&p[..]).unwrap().payload, 20..22);
        assert!(PacketHeader::validate(&p[..19]).is_err());

        // An empty extension after the CSRCs, ending the packet exactly.
        let p = pkt(0x92, &[&csrcs[..], &[0xab, 0xcd, 0, 0]].concat());
        let v = PacketHeader::validate(&p[..]).unwrap();
        assert_eq!(v.payload, 24..24);
        let e = v.extension.unwrap();
        assert_eq!((e.profile, e.data), (0xabcd, 24..24));
        for short in [21, 22, 23] {
            assert_eq!(
                PacketHeader::validate(&p[..short]),
                Err(ParseError("extension is after end of packet")),
                "{short}"
            );
        }

        // An extension of one word without CSRCs.
        let p = pkt(0x90, &[0xab, 0xcd, 0, 1, 9, 9, 9, 9, b'z']);
        let v = PacketHeader::validate(&p[..]).unwrap();
        assert_eq!(v.payload, 20..21);
        assert_eq!(v.extension.unwrap().data, 16..20);
        assert_eq!(
            PacketHeader::validate(&p[..19]),
            Err(ParseError("payload start is after end of packet"))
        );

        // Padding: two payload bytes, then three of padding, the last its count.
        let p = pkt(0xa0, b"ab\0\0\x03");
        assert_eq!(PacketHeader::validate(&p[..]).unwrap().payload, 12..14);
        let p = pkt(0xa0, b"\x01");
        assert_eq!(PacketHeader::validate(&p[..]).unwrap().payload, 12..12);
        let p = pkt(0xa0, b"");
        let e = PacketHeader::validate(&p[..]).unwrap_err();
        assert_eq!(e.to_string(), "missing padding");
        let p = pkt(0xa0, b"\x00");
        assert_eq!(
            PacketHeader::validate(&p[..]),
            Err(ParseError("invalid padding length 0"))
        );
        let p = pkt(0xa0, b"\x02");
        assert_eq!(
            PacketHeader::validate(&p[..]),
            Err(ParseError("bad padding"))
        );
    }

    fn meta() -> ReceivedPacketMeta<()> {
        crate::rtp::ReceivedPacketMeta {
            ctx: (),
            timestamp: crate::Timestamp::new(0, std::num::NonZeroU32::new(90_000).unwrap(), 0)
                .unwrap(),
            payload_type: 96,
            sequence_number: 0,
            ssrc: 0,
            mark: false,
            continuity: crate::rtp::Continuity::Contiguous,
            extensions: Default::default(),
        }
    }

    #[test]
    #[should_panic(expected = "must be within parsed bytes")]
    fn packet_ref_unparsed() {
        let mut buf = MarkBuf::new(64);
        buf.extend(b"hello");
        let _ = ReceivedPacketRef::new(meta(), &buf, 0, 5);
    }

    #[test]
    #[should_panic(expected = "must be within parsed bytes")]
    fn packet_ref_beyond_end() {
        let mut buf = MarkBuf::new(64);
        buf.extend(b"hello");
        buf.advance_unparsed(5);
        let _ = ReceivedPacketRef::new(meta(), &buf, 1, 5);
    }

    #[test]
    fn packet_ref_ok() {
        let mut buf = MarkBuf::new(64);
        buf.extend(b"hello");
        buf.advance_unparsed(5);
        let pkt = ReceivedPacketRef::new(meta(), &buf, 1, 4);
        assert_eq!(pkt.payload().to_vec(), b"ello");
    }
}

#[cfg(test)]
mod proptests;
