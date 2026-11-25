// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! [JPEG](https://www.itu.int/rec/T-REC-T.81-199209-I/en)-encoded video.
//! [RTP Payload Format for JPEG-compressed Video](https://datatracker.ietf.org/doc/html/rfc2435)
//!
//! # Representation in `.mp4` (ISO BMFF) container files
//!
//! ISO/IEC 14496-12 section C.5 ("Storage of new media types") says that media
//! codecs should be represented either via "MPEG-4 systems constructs" and
//! `mp4v` sample entries or via dedicated sample entry fourccs. Only the former
//! appears to be defined for MJPEG. Other software appears to support this
//! representation:
//!
//! * encoding in FFmpeg and MediaMTX
//! * decoding in FFmpeg, VLC, and Apple QuickTime Player
//!
//! Retina matches this.

use bytes::Bytes;

use crate::buf::{BufRange, Mark, MarkBuf};
use crate::inputs::{Input as _, Split};
use crate::rtp::ReceivedPacketRef;
use crate::{Timestamp, codec::AllPixelDimensions};

use super::{Accumulate, FrameBody, Position, VideoData, VideoFrameEnd, VideoFrameStart};
use super::{VideoHandler, VideoParameters};

#[rustfmt::skip]
const ZIGZAG : [usize; 64] = [
    0, 1, 8, 16, 9, 2, 3, 10,
    17, 24, 32, 25, 18, 11, 4, 5,
    12, 19, 26, 33, 40, 48, 41, 34,
    27, 20, 13, 6, 7, 14, 21, 28,
    35, 42, 49, 56, 57, 50, 43, 36,
    29, 22, 15, 23, 30, 37, 44, 51,
    58, 59, 52, 45, 38, 31, 39, 46,
    53, 60, 61, 54, 47, 55, 62, 63
];

// The following constants and functions are ported from the reference
// C code in RFC 2435 Appendix A and B.

// Appendix A. from RFC 2435

/// Table K.1 from JPEG spec.
#[rustfmt::skip]
const JPEG_LUMA_QUANTIZER: [i32; 8 * 8] = [
    16, 11, 10, 16, 24, 40, 51, 61,
    12, 12, 14, 19, 26, 58, 60, 55,
    14, 13, 16, 24, 40, 57, 69, 56,
    14, 17, 22, 29, 51, 87, 80, 62,
    18, 22, 37, 56, 68, 109, 103, 77,
    24, 35, 55, 64, 81, 104, 113, 92,
    49, 64, 78, 87, 103, 121, 120, 101,
    72, 92, 95, 98, 112, 100, 103, 99,
];

/// Table K.2 from JPEG spec.
#[rustfmt::skip]
const JPEG_CHROMA_QUANTIZER: [i32; 8 * 8] = [
    17, 18, 24, 47, 99, 99, 99, 99,
    18, 21, 26, 66, 99, 99, 99, 99,
    24, 26, 56, 99, 99, 99, 99, 99,
    47, 66, 99, 99, 99, 99, 99, 99,
    99, 99, 99, 99, 99, 99, 99, 99,
    99, 99, 99, 99, 99, 99, 99, 99,
    99, 99, 99, 99, 99, 99, 99, 99,
    99, 99, 99, 99, 99, 99, 99, 99,
];

/// Calculate luma and chroma quantizer tables based on the given quality factor.
fn make_tables(q: i32) -> [u8; 128] {
    let factor = q.clamp(1, 99);
    let q = if factor < 50 {
        5000 / factor
    } else {
        200 - factor * 2
    };

    let mut qtable = [0u8; 128];
    for i in 0..64 {
        let lq = (JPEG_LUMA_QUANTIZER[ZIGZAG[i]] * q + 50) / 100;
        let cq = (JPEG_CHROMA_QUANTIZER[ZIGZAG[i]] * q + 50) / 100;

        /* Limit the quantizers to 1 <= q <= 255 */
        qtable[i] = lq.clamp(1, 255) as u8;
        qtable[i + 64] = cq.clamp(1, 255) as u8;
    }

    qtable
}

// End of Appendix A.

// Appendix B. from RFC 2435

const LUM_DC_CODELENS: [u8; 16] = [0, 1, 5, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0];
const LUM_DC_SYMBOLS: [u8; 12] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
const LUM_AC_CODELENS: [u8; 16] = [0, 2, 1, 3, 3, 2, 4, 3, 5, 5, 4, 4, 0, 0, 1, 0x7d];

#[rustfmt::skip]
const LUM_AC_SYMBOLS: [u8; 162] = [
    0x01, 0x02, 0x03, 0x00, 0x04, 0x11, 0x05, 0x12,
    0x21, 0x31, 0x41, 0x06, 0x13, 0x51, 0x61, 0x07,
    0x22, 0x71, 0x14, 0x32, 0x81, 0x91, 0xa1, 0x08,
    0x23, 0x42, 0xb1, 0xc1, 0x15, 0x52, 0xd1, 0xf0,
    0x24, 0x33, 0x62, 0x72, 0x82, 0x09, 0x0a, 0x16,
    0x17, 0x18, 0x19, 0x1a, 0x25, 0x26, 0x27, 0x28,
    0x29, 0x2a, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39,
    0x3a, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49,
    0x4a, 0x53, 0x54, 0x55, 0x56, 0x57, 0x58, 0x59,
    0x5a, 0x63, 0x64, 0x65, 0x66, 0x67, 0x68, 0x69,
    0x6a, 0x73, 0x74, 0x75, 0x76, 0x77, 0x78, 0x79,
    0x7a, 0x83, 0x84, 0x85, 0x86, 0x87, 0x88, 0x89,
    0x8a, 0x92, 0x93, 0x94, 0x95, 0x96, 0x97, 0x98,
    0x99, 0x9a, 0xa2, 0xa3, 0xa4, 0xa5, 0xa6, 0xa7,
    0xa8, 0xa9, 0xaa, 0xb2, 0xb3, 0xb4, 0xb5, 0xb6,
    0xb7, 0xb8, 0xb9, 0xba, 0xc2, 0xc3, 0xc4, 0xc5,
    0xc6, 0xc7, 0xc8, 0xc9, 0xca, 0xd2, 0xd3, 0xd4,
    0xd5, 0xd6, 0xd7, 0xd8, 0xd9, 0xda, 0xe1, 0xe2,
    0xe3, 0xe4, 0xe5, 0xe6, 0xe7, 0xe8, 0xe9, 0xea,
    0xf1, 0xf2, 0xf3, 0xf4, 0xf5, 0xf6, 0xf7, 0xf8,
    0xf9, 0xfa
];

const CHM_DC_CODELENS: [u8; 16] = [0, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0];
const CHM_DC_SYMBOLS: [u8; 12] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
const CHM_AC_CODELENS: [u8; 16] = [0, 2, 1, 2, 4, 4, 3, 4, 7, 5, 4, 4, 0, 1, 2, 0x77];

#[rustfmt::skip]
const CHM_AC_SYMBOLS: [u8; 162] = [
    0x00, 0x01, 0x02, 0x03, 0x11, 0x04, 0x05, 0x21,
    0x31, 0x06, 0x12, 0x41, 0x51, 0x07, 0x61, 0x71,
    0x13, 0x22, 0x32, 0x81, 0x08, 0x14, 0x42, 0x91,
    0xa1, 0xb1, 0xc1, 0x09, 0x23, 0x33, 0x52, 0xf0,
    0x15, 0x62, 0x72, 0xd1, 0x0a, 0x16, 0x24, 0x34,
    0xe1, 0x25, 0xf1, 0x17, 0x18, 0x19, 0x1a, 0x26,
    0x27, 0x28, 0x29, 0x2a, 0x35, 0x36, 0x37, 0x38,
    0x39, 0x3a, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48,
    0x49, 0x4a, 0x53, 0x54, 0x55, 0x56, 0x57, 0x58,
    0x59, 0x5a, 0x63, 0x64, 0x65, 0x66, 0x67, 0x68,
    0x69, 0x6a, 0x73, 0x74, 0x75, 0x76, 0x77, 0x78,
    0x79, 0x7a, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87,
    0x88, 0x89, 0x8a, 0x92, 0x93, 0x94, 0x95, 0x96,
    0x97, 0x98, 0x99, 0x9a, 0xa2, 0xa3, 0xa4, 0xa5,
    0xa6, 0xa7, 0xa8, 0xa9, 0xaa, 0xb2, 0xb3, 0xb4,
    0xb5, 0xb6, 0xb7, 0xb8, 0xb9, 0xba, 0xc2, 0xc3,
    0xc4, 0xc5, 0xc6, 0xc7, 0xc8, 0xc9, 0xca, 0xd2,
    0xd3, 0xd4, 0xd5, 0xd6, 0xd7, 0xd8, 0xd9, 0xda,
    0xe2, 0xe3, 0xe4, 0xe5, 0xe6, 0xe7, 0xe8, 0xe9,
    0xea, 0xf2, 0xf3, 0xf4, 0xf5, 0xf6, 0xf7, 0xf8,
    0xf9, 0xfa
];

/// Writes a DQT segment; `sixteen_bit` selects 16-bit (128-byte) rather than
/// 8-bit (64-byte) table values.
fn make_quant_header(p: &mut Vec<u8>, qt: Split<'_>, table_no: u8, sixteen_bit: bool) {
    assert!(qt.len() < (u8::MAX - 3) as usize);

    p.push(0xff);
    p.push(0xdb); // DQT
    p.push(0); // length msb
    p.push(qt.len() as u8 + 3); // length lsb
    p.push(u8::from(sixteen_bit) << 4 | table_no); // Pq, Tq
    let (s1, s2) = qt.slices();
    p.extend_from_slice(s1);
    p.extend_from_slice(s2);
}

fn make_huffman_header(
    p: &mut Vec<u8>,
    codelens: &[u8],
    symbols: &[u8],
    table_no: u8,
    table_class: u8,
) {
    p.push(0xff);
    p.push(0xc4); // DHT
    p.push(0); // length msb
    p.push((3 + codelens.len() + symbols.len()) as u8); // length lsb
    p.push((table_class << 4) | table_no);
    p.extend_from_slice(codelens);
    p.extend_from_slice(symbols);
}

fn make_dri_header(p: &mut Vec<u8>, dri: u16) {
    p.push(0xff);
    p.push(0xdd); // DRI
    p.push(0x0); // length msb
    p.push(4); // length lsb
    p.push((dri >> 8) as u8); // dri msb
    p.push((dri & 0xff) as u8); // dri lsb
}

/// Writes the JPEG headers, from SOI through SOS, to `p`.
///
/// These are the same for every frame with the same RTP/JPEG header fields and
/// quantization tables, so callers needn't rebuild them for each frame.
fn make_headers(
    p: &mut Vec<u8>,
    image_type: u8,
    width: u16,
    height: u16,
    mut qtable: Split<'_>,
    precision: u8,
    dri: u16,
) -> Result<(), String> {
    p.push(0xff);
    p.push(0xd8); // SOI

    for (table_no, sixteen_bit) in [(0, (precision & 1) > 0), (1, (precision & 2) > 0)] {
        let size = if sixteen_bit { 128 } else { 64 };
        if qtable.len() < size {
            return Err("Qtable too small".to_string());
        }
        make_quant_header(p, qtable.next_slice(size), table_no, sixteen_bit);
    }

    if dri != 0 {
        make_dri_header(p, dri);
    }

    p.push(0xff);
    p.push(0xc0); // SOF
    p.push(0); // length msb
    p.push(17); // length lsb
    p.push(8); // 8-bit precision
    p.push((height >> 8) as u8); // height msb
    p.push(height as u8); // height lsb
    p.push((width >> 8) as u8); // width msb
    p.push(width as u8); // width lsb
    p.push(3); // number of components

    p.push(0); // comp 0
    if (image_type & 0x3f) == 0 {
        p.push(0x21); // hsamp = 2, vsamp = 1
    } else {
        p.push(0x22); // hsamp = 2, vsamp = 2
    }
    p.push(0); // quant table 0

    p.push(1); // comp 1
    p.push(0x11); // hsamp = 1, vsamp = 1
    p.push(1); // quant table 1

    p.push(2); // comp 2
    p.push(0x11); // hsamp = 1, vsamp = 1
    p.push(1); // quant table 1

    make_huffman_header(p, &LUM_DC_CODELENS, &LUM_DC_SYMBOLS, 0, 0);
    make_huffman_header(p, &LUM_AC_CODELENS, &LUM_AC_SYMBOLS, 0, 1);
    make_huffman_header(p, &CHM_DC_CODELENS, &CHM_DC_SYMBOLS, 1, 0);
    make_huffman_header(p, &CHM_AC_CODELENS, &CHM_AC_SYMBOLS, 1, 1);

    p.push(0xff);
    p.push(0xda); // SOS
    p.push(0); // length msb
    p.push(12); // length lsb
    p.push(3); // 3 components

    p.push(0); // comp 0
    p.push(0); // huffman table 0

    p.push(1); // comp 1
    p.push(0x11); // huffman table 1

    p.push(2); // comp 2
    p.push(0x11); // huffman table 1

    p.push(0); // first DCT coeff
    p.push(63); // last DCT coeff
    p.push(0); // successive approx.

    Ok(())
}

// End of Appendix B.

/// The EOI marker, which ends a JPEG image.
const EOI: [u8; 2] = [0xff, 0xd9];

/// The RTP/JPEG header fields which determine [`make_headers`]'s output, for a
/// frame without an in-band quantization table.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
struct HeaderKey {
    image_type: u8,
    q: u8,
    width: u16,
    height: u16,
    dri: u16,
}

/// A frame in progress.
#[derive(Debug)]
struct Frame<Ctx> {
    start_ctx: Ctx,
    extensions: crate::rtp::Extensions,
    timestamp: Timestamp,

    /// The frame's parameters, if they differ from [`Depacketizer::parameters`].
    /// They're committed when the frame ends.
    new_parameters: Option<VideoParameters>,

    /// The fragment offset expected of the next packet: the number of bytes
    /// of JPEG scan data received so far.
    next_offset: u32,

    /// If the handler requested accumulation, pins the scan data referenced
    /// by [`Depacketizer::pieces`].
    mark: Option<Mark>,

    /// RTP payload bytes retained, for [`Depacketizer::max_frame_bytes`].
    retained: usize,

    /// The last two bytes of the frame's data so far, to decide whether to
    /// append an EOI marker.
    tail: [u8; 2],
}

/// A [super::Depacketizer] implementation which combines fragmented RTP/JPEG
/// into complete image frames as specified in [RFC
/// 2435](https://www.rfc-editor.org/rfc/rfc2435.txt).
///
/// Like the H.264 and H.265 depacketizers, this calls
/// [`VideoHandler::frame_start`] on a frame's first packet and delivers each
/// packet's data as it arrives, referring to it in place within the
/// [`MarkBuf`]. It retains the data (by pinning the buffer) only if the
/// handler requests [`Accumulate::Yes`].
///
/// RTP/JPEG has no JPEG headers on the wire; the depacketizer synthesizes them
/// from the RTP/JPEG headers into [`Depacketizer::header`] and prepends them to
/// each frame, much as the H.26x depacketizers prepend parameter sets they
/// hold.
#[derive(Debug)]
pub struct Depacketizer<Ctx> {
    /// The frame in progress, if any.
    frame: Option<Frame<Ctx>>,

    /// The in-progress frame's scan data within the buffer, if accumulating.
    ///
    /// This is kept between frames to reuse the allocation.
    pieces: Vec<BufRange>,

    /// The JPEG headers (SOI through SOS) for the in-progress or most recent
    /// frame.
    header: Vec<u8>,

    /// The inputs `header` was built from, if it can be reused for a frame
    /// with the same inputs; `None` if it was built from an in-band
    /// quantization table, or not built successfully.
    header_key: Option<HeaderKey>,

    /// Cached static quantization tables (Q 128–254) received in-band, with
    /// their precision bits, indexed by Q - 128.
    qtables: Vec<Option<(u8, Vec<u8>)>>,

    /// Completed items ready to be pulled via the test-only `push_collect`/`pull` interface.
    #[cfg(test)]
    pending: super::testutil::Pending,

    parameters: Option<VideoParameters>,

    /// See [`super::VideoDepacketizer::set_max_frame_bytes`].
    max_frame_bytes: usize,
}

impl<Ctx: Clone> Depacketizer<Ctx> {
    pub(super) fn new() -> Self {
        Depacketizer {
            frame: None,
            pieces: Vec::new(),
            header: Vec::new(),
            header_key: None,
            #[cfg(test)]
            pending: Default::default(),
            qtables: vec![None; 127],
            parameters: None,
            max_frame_bytes: usize::MAX,
        }
    }

    pub(super) fn set_max_frame_bytes(&mut self, max_frame_bytes: usize) {
        self.max_frame_bytes = max_frame_bytes;
    }

    /// Supplies a new packet, delivering any resulting events to `handler`.
    ///
    /// The caller is expected to have reported any packet loss before this
    /// packet to `handler`.
    pub(super) fn push(
        &mut self,
        pkt: &ReceivedPacketRef<'_, Ctx>,
        handler: &mut impl VideoHandler<Ctx>,
    ) {
        if let Err(description) = self.push_inner(pkt, handler) {
            // Reporting the corruption abandons any frame in progress.
            self.abandon();
            super::report_corrupt(pkt, description, |l| handler.loss(l));
        }
    }

    /// Discards the frame in progress, if any, without reporting it.
    fn abandon(&mut self) {
        self.frame = None;
        self.pieces.clear();
    }

    fn push_inner(
        &mut self,
        pkt: &ReceivedPacketRef<'_, Ctx>,
        handler: &mut impl VideoHandler<Ctx>,
    ) -> Result<(), String> {
        let meta = &pkt.meta;
        if let Some(frame) = &self.frame {
            if !meta.continuity.is_contiguous() {
                // As with the other codecs, discard a frame with interior loss
                // rather than returning it with a gap. The caller has already
                // reported the loss, which abandons the frame. If this packet
                // starts a new frame, it's handled below; otherwise the rest
                // of this frame's packets are ignored as having no header.
                tracing::debug!(
                    scan_bytes = frame.next_offset,
                    continuity = ?meta.continuity,
                    "discarding JPEG frame prefix after packet loss"
                );
                self.abandon();
            } else if frame.mark.as_ref().is_some_and(Mark::is_revoked) {
                // The rest of this frame's packets are ignored, as above.
                self.abandon();
                handler.loss(&super::Loss {
                    ctx: &meta.ctx,
                    reason: super::LossReason::Evicted,
                });
            }
        }

        let mut payload = pkt.payload();
        if payload.len() < 8 {
            return Err("Too short RTP/JPEG packet".to_string());
        }

        //  0                   1                   2                   3
        //  0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
        // +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
        // | Type-specific |              Fragment Offset                  |
        // +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
        // |      Type     |       Q       |     Width     |     Height    |
        // +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
        let [_, o1, o2, o3, image_type, q, width, height] = payload.peek_array::<8>();
        payload.advance(8);
        let frag_offset = u32::from_be_bytes([0, o1, o2, o3]);
        let width = u16::from(width) * 8;
        let height = u16::from(height) * 8;

        let mut dri: u16 = 0;
        if image_type > 63 {
            if payload.len() < 4 {
                return Err("Too short RTP/JPEG packet".to_string());
            }

            //  0                   1                   2                   3
            //  0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
            // +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
            // |       Restart Interval        |F|L|       Restart Count       |
            // +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
            let [d1, d2, _, _] = payload.peek_array::<4>();
            dri = u16::from_be_bytes([d1, d2]);
            payload.advance(4);
        }

        let first = frag_offset == 0;
        if first {
            if self.frame.is_some() {
                // A new frame without loss, so the last one's final packet
                // lacked the mark bit.
                self.abandon();
                super::report_corrupt(
                    pkt,
                    "RTP/JPEG frame ended without mark bit".to_string(),
                    |l| handler.loss(l),
                );
            }
            self.prepare_header(image_type, q, width, height, dri, &mut payload)?;
            self.start_frame(pkt, width, height, handler);
        } else {
            let Some(frame) = &mut self.frame else {
                // This can happen if we somehow drop the first packet in a frame
                tracing::debug!("Got JPEG fragment when we have no header");
                return Ok(());
            };
            if frame.timestamp.timestamp != meta.timestamp.timestamp {
                // This seems to happen when you connect to certain cameras.
                // We return Ok here instead of an error to not spam the log.
                return Ok(());
            }
            frame.extensions.fill_from(&meta.extensions);
        }

        let frame = self.frame.as_mut().expect("frame is in progress");
        if frag_offset != frame.next_offset {
            // Discard the incomplete frame. (Packet loss has been handled
            // above, so this frame's packets were misplaced.)
            return Err(format!(
                "RTP/JPEG fragment offset {frag_offset}, expected {}",
                frame.next_offset
            ));
        }
        let scan_len = payload.len();
        frame.next_offset = frag_offset + scan_len as u32;

        if let Some(mark) = &frame.mark {
            assert!(
                mark.belongs_to(pkt.buf()),
                "depacketizer holding data from one MarkBuf was supplied data from another"
            );
            frame.retained += usize::from(pkt.payload_len());
            if frame.retained > self.max_frame_bytes {
                // The rest of this frame's packets are ignored as having no header.
                self.abandon();
                handler.loss(&super::Loss {
                    ctx: &meta.ctx,
                    reason: super::LossReason::TooLarge {
                        limit: self.max_frame_bytes,
                    },
                });
                return Ok(());
            }
            if scan_len > 0 {
                self.pieces.push(BufRange {
                    pos: pkt.payload_pos()
                        + crate::to_u64(usize::from(pkt.payload_len()) - scan_len),
                    len: scan_len as u32,
                });
            }
        }

        let (s1, s2) = payload.slices();
        for s in [s1, s2] {
            frame.tail = match *s {
                [] => frame.tail,
                [b] => [frame.tail[1], b],
                [.., a, b] => [a, b],
            };
        }

        // Deliver this packet's data, adding an EOI marker if necessary.
        let last = meta.mark;
        let eoi = last && frame.tail != EOI;
        let mut slices: [&[u8]; 4] = [&[]; 4];
        let mut n = 0;
        for s in [
            if first { &self.header[..] } else { &[] },
            s1,
            s2,
            if eoi { &EOI[..] } else { &[] },
        ] {
            if !s.is_empty() {
                slices[n] = s;
                n += 1;
            }
        }
        if n > 0 || last {
            handler.data(&VideoData {
                position: Position::new(first, last),
                data: &slices[..n],
            });
        }

        if last {
            let frame = self.frame.take().expect("frame is in progress");
            let has_new_parameters = frame.new_parameters.is_some();
            if let Some(p) = frame.new_parameters {
                self.parameters = Some(p);
            }
            handler.frame_end(&mut VideoFrameEnd {
                is_usable: true,
                missing_prefix: false,
                is_rasl: false,
                breaks_link: false,
                timestamp: frame.timestamp,
                start_ctx: &frame.start_ctx,
                end_ctx: &meta.ctx,
                extensions: frame.extensions,
                is_random_access_point: true,
                is_disposable: true,
                has_new_parameters,
                body: FrameBody::Jpeg(FrameEndBody {
                    data: frame.mark.is_some().then_some(FrameData {
                        header: &self.header,
                        pieces: &self.pieces,
                        buf: pkt.buf(),
                        eoi,
                    }),
                    parameters: self.parameters.as_ref(),
                }),
            });
            self.pieces.clear();
        }

        Ok(())
    }

    /// Ensures [`Depacketizer::header`] matches a frame's first packet,
    /// consuming its quantization table header from `payload`, if any.
    fn prepare_header(
        &mut self,
        image_type: u8,
        q: u8,
        width: u16,
        height: u16,
        dri: u16,
        payload: &mut Split<'_>,
    ) -> Result<(), String> {
        let mut in_band = None;
        if q >= 128 {
            if payload.len() < 4 {
                return Err("Too short RTP/JPEG packet".to_string());
            }

            //  0                   1                   2                   3
            //  0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
            // +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
            // |      MBZ      |   Precision   |             Length            |
            // +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
            // |                    Quantization Table Data                    |
            // |                              ...                              |
            // +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
            let [_, precision, l1, l2] = payload.peek_array::<4>();
            let length = usize::from(u16::from_be_bytes([l1, l2]));
            payload.advance(4);
            if length > payload.len() {
                return Err(format!(
                    "Invalid RTP/JPEG packet. Length {length} larger than payload {}",
                    payload.len()
                ));
            }
            let table = payload.next_slice(length);
            if length > 0 {
                if q != 255 {
                    // Q values 128-254 are static, so later frames may omit
                    // the table (Length = 0) and expect the decoder to reuse
                    // this one.
                    let (p, t) = self.qtables[usize::from(q - 128)].get_or_insert_default();
                    *p = precision;
                    t.clear();
                    let (s1, s2) = table.slices();
                    t.extend_from_slice(s1);
                    t.extend_from_slice(s2);
                }
                in_band = Some((precision, table));
            } else if q == 255 {
                // RFC 2435 section 3.1.8:
                // "A Q value of 255 denotes that the quantization table mapping is dynamic and can change on every frame.
                // Decoders MUST NOT depend on any previous version of the tables, and need to reload these tables on every frame.
                // Packets MUST NOT contain Q = 255 and Length = 0."
                return Err("Invalid RTP/JPEG packet. Quantization tables not found".to_string());
            }
        }

        let key = in_band.is_none().then_some(HeaderKey {
            image_type,
            q,
            width,
            height,
            dri,
        });
        if key.is_some() && key == self.header_key {
            return Ok(());
        }
        let computed;
        let (precision, qtable) = match in_band {
            Some(t) => t,
            None if q < 128 => {
                computed = make_tables(i32::from(q));
                (0, Split::new(&computed, &[]))
            }
            None => match &self.qtables[usize::from(q - 128)] {
                Some((precision, table)) => (*precision, Split::new(table, &[])),
                None => {
                    return Err("Invalid RTP/JPEG packet. Missing quantization tables".to_string());
                }
            },
        };
        self.header_key = None;
        self.header.clear();
        make_headers(
            &mut self.header,
            image_type,
            width,
            height,
            qtable,
            precision,
            dri,
        )?;
        self.header_key = key;
        Ok(())
    }

    /// Starts a frame with the given packet, calling
    /// [`VideoHandler::frame_start`].
    fn start_frame(
        &mut self,
        pkt: &ReceivedPacketRef<'_, Ctx>,
        width: u16,
        height: u16,
        handler: &mut impl VideoHandler<Ctx>,
    ) {
        let meta = &pkt.meta;
        let new_parameters = match &self.parameters {
            Some(p) if p.all_pixel_dimensions.coded == (width, height) => None,
            _ => Some(VideoParameters {
                all_pixel_dimensions: AllPixelDimensions {
                    coded: (width, height),
                    display: (width, height),
                },
                rfc6381_codec: "mp4v.6C".to_owned(),
                pixel_aspect_ratio: None,
                frame_rate: None,
                decoder_config_record: Bytes::new(),
                #[cfg(any(feature = "h264", feature = "h265"))]
                annex_b_parameter_sets: Bytes::new(),
                codec: super::VideoCodec::Jpeg,
                parameter_sets: Box::default(),
            }),
        };
        let accumulate = handler.frame_start(&mut VideoFrameStart {
            is_usable: true,
            missing_prefix: false,
            is_rasl: false,
            breaks_link: false,
            timestamp: meta.timestamp,
            ctx: &meta.ctx,
            extensions: meta.extensions,
            is_random_access_point: true,
            is_disposable: true,
            has_new_parameters: new_parameters.is_some(),
            parameters: new_parameters.as_ref().or(self.parameters.as_ref()),
            param_override: None,
        });
        let mark = (accumulate == Accumulate::Yes).then(|| pkt.buf().add_mark_at(pkt.pin_pos()));
        self.frame = Some(Frame {
            start_ctx: meta.ctx.clone(),
            extensions: meta.extensions,
            timestamp: meta.timestamp,
            new_parameters,
            next_offset: 0,
            mark,
            retained: 0,
            tail: [0; 2],
        });
    }

    pub(super) fn parameters(&self) -> Option<&VideoParameters> {
        self.parameters.as_ref()
    }
}

/// Access to a finished frame, for [`VideoFrameEnd`].
pub(crate) struct FrameEndBody<'a> {
    /// The frame's data, if accumulated and not yet taken.
    data: Option<FrameData<'a>>,
    parameters: Option<&'a VideoParameters>,
}

struct FrameData<'a> {
    header: &'a [u8],
    pieces: &'a [BufRange],
    buf: &'a MarkBuf,

    /// True if an EOI marker should follow the scan data.
    eoi: bool,
}

impl FrameData<'_> {
    fn len(&self) -> usize {
        self.header.len()
            + self
                .pieces
                .iter()
                .map(|p| crate::to_usize(p.len))
                .sum::<usize>()
            + if self.eoi { EOI.len() } else { 0 }
    }

    fn visit(&self, visitor: &mut impl FnMut(&[u8])) {
        visitor(self.header);
        for piece in self.pieces {
            let (s1, s2) = self
                .buf
                .split(piece.pos, crate::to_usize(piece.len))
                .slices();
            visitor(s1);
            if !s2.is_empty() {
                visitor(s2);
            }
        }
        if self.eoi {
            visitor(&EOI);
        }
    }
}

impl FrameEndBody<'_> {
    pub(super) fn parameters(&self) -> Option<&VideoParameters> {
        self.parameters
    }

    pub(super) fn visit(&self, visitor: &mut impl FnMut(&[u8])) -> bool {
        match &self.data {
            Some(d) => {
                d.visit(visitor);
                true
            }
            None => false,
        }
    }

    pub(super) fn build(&mut self) -> Option<Vec<u8>> {
        let d = self.data.take()?;
        let mut data = Vec::with_capacity(d.len());
        d.visit(&mut |chunk| data.extend_from_slice(chunk));
        debug_assert_eq!(data.len(), d.len());
        Some(data)
    }
}

/// Writes the embedded ESDBox (`esds`), as in ISO/IEC 14496-14 section 5.6.1.
///
/// This is actually entirely static, but we construct it at runtime with the
/// `write_mp4_box!` and `write_mpeg4_descriptor!` macros for readability.
pub(super) fn append_esds(buf: &mut Vec<u8>) {
    write_mp4_box!(buf, *b"esds", {
        buf.extend_from_slice(&0u32.to_be_bytes()[..]); // version
        write_mpeg4_descriptor!(buf, 0x03 /* ES_DescrTag */, {
            // The ESDBox contains an ES_Descriptor, defined in ISO/IEC 14496-1 section 8.3.3.
            // ISO/IEC 14496-14 section 3.1.2 has advice on how to set its
            // fields within the scope of a .mp4 file.
            buf.extend_from_slice(&[
                0, 0,    // ES_ID=0
                0x00, // streamDependenceFlag, URL_Flag, OCRStreamFlag, streamPriority.
            ]);

            // DecoderConfigDescriptor, defined in ISO/IEC 14496-1 section 7.2.6.6.
            write_mpeg4_descriptor!(buf, 0x04 /* DecoderConfigDescrTag */, {
                buf.extend_from_slice(&[
                    0x6C, // objectTypeIndication = Visual ISO/IEC 10918-1 (aka JPEG)
                    0x11, // streamType = visual, upstream = false, reserved = 1
                    // XXX: does any reader expect valid values here? They wouldn't be
                    // trivial to calculate ahead of time.
                    0x00, 0x00, 0x00, // bufferSizeDB
                    0x00, 0x00, 0x00, 0x00, // maxBitrate
                    0x00, 0x00, 0x00, 0x00, // avgBitrate
                ]);
                // No DecoderSpecificInfo.
                // DecoderSpecificInfo, 2 of them?
                // No profileLevelIndicatorIndexDescr.
            });

            // SLConfigDescriptor, ISO/IEC 14496-1 section 7.3.2.3.1.
            write_mpeg4_descriptor!(buf, 0x06 /* SLConfigDescrTag */, {
                buf.push(2); // predefined = reserved for use in MP4 files
            });
        });
    });
}

impl<Ctx: Clone> Default for Depacketizer<Ctx> {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
impl Depacketizer<crate::PacketContext> {
    /// Supplies a new packet via the test-only `push_collect`/`pull` interface.
    ///
    /// Between any two calls to `push_collect`, the caller must call `pull`
    /// until it returns `None`.
    fn push_collect(&mut self, pkt: &ReceivedPacketRef<'_, crate::PacketContext>) {
        let mut pending = std::mem::take(&mut self.pending);
        pending.push(pkt, super::FrameFormat::TEST, |c| self.push(pkt, c));
        self.pending = pending;
    }

    fn pull(&mut self) -> Option<Result<super::testutil::Item, String>> {
        self.pending.pull()
    }
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroU32;

    use crate::buf::MarkBuf;
    use crate::codec::testutil::Item;
    use crate::testutil::TestPacket;
    use crate::testutil::{assert_eq_hex, init_logging};

    // Raw RTP payload from a MJPEG encoded Big Buck Bunny stream
    // Big Buck Bunny is (c) copyright 2008, Blender Foundation, licensed via
    // Creative Commons Attribution 3.0. See https://peach.blender.org/about/

    const START_PACKET: &[u8] =
        b"\x00\x00\x00\x00\x01\xff\x28\x17\x00\x00\x00\x80\x59\x3d\x43\x4e\x43\x38\x59\x4e\
    \x48\x4e\x64\x5e\x59\x69\x85\xde\x90\x85\x7a\x7a\x85\xff\xc2\xcd\xa1\xde\xff\xff\
    \xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\
    \xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\x5e\x64\x64\x85\
    \x75\x85\xff\x90\x90\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\
    \xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\
    \xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\
    \xb1\x45\x14\x50\x30\xa2\x8a\x28\x00\xa2\x8a\x28\x01\x68\xa4\xa2\x80\x0a\x28\xa2\
    \x80\x0a\x28\xa2\x80\x0a\x5a\x4a\x28\x01\x71\x45\x14\x50\x01\x45\x14\x52\x10\x52\
    \x52\xd1\x4c\x62\x51\x45\x14\x00\x52\xd2\x52\xd0\x01\x45\x14\x50\x20\xa2\x98\x1b\
    \x26\x9f\x40\x05\x14\x50\x68\x01\x0d\x1d\x69\x71\x9a\x43\xc0\x34\x00\xc6\x3d\xfd\
    \x29\x33\xcf\xaf\xbd\x21\x3c\x52\x0f\x98\xf1\x40\x85\x39\x1d\x7a\x52\xf1\x49\xfc\
    \x3c\xd2\xe7\x1f\x4a\x40\x27\x6e\xb4\xe0\x78\xeb\x4c\xe2\x97\x38\x14\x00\xa7\x83\
    \x46\xee\x3a\xd2\x67\x8a\x05\x00\x4b\x45\x14\x53\x28\x28\xa2\x8a\x00\x28\xa2\x8a\
    \x00\x28\xa2\x8a\x00\x28\xa2\x8a\x00\x28\xa2\x8a\x00\x28\xa2\x8a\x00\x29\x69\x29\
    \x68\x00\xa2\x8a\x29\x00\x51\x45\x14\x00\x52\x52\xd1\x40\x05\x14\x94\x53\x01\x69\
    \xae\x70\xb4\xea\x8a\x53\x93\x8c\xd0\x21\x14\xf3\xcd\x4c\x0e\x45\x57\x07\x9e\xb5\
    \x32\x9e\x28\x12\x1d\x48\x4d\x1d\x69\xbe\xd4\xae\x02\xee\x00\xfb\x52\x33\x0f\x7a\
    \x46\x1c\x7d\x69\x98\xe7\x9e\x94\xc0\x09\xed\xd6\x81\xd2\x80\x40\xed\x9a\x0f\x22\
    \x90\x0b\xde\x93\x76\x78\xa0\x75\xa0\xf0\x73\x40\xc0\xf5\xed\x45\x26\x71\x9a\x50\
    \x78\xa0\x03\x34\xb9\x3f\x9d\x27\x7c\x52\x9c\x03\xcf\x34\x01\x2d\x14\x51\x4c\x61\
    \x45\x14\x50\x01\x45\x14\x50\x01\x45\x14\x50\x01\x45\x14\x50\x01\x45\x14\x50\x01\
    \x45\x14\x50\x01\x45\x14\x50\x01\x45\x14\x50\x02\xd1\x49\x4b\x48\x02\x8a\x28\xa0\
    \x04\xa2\x8a\x29\x80\x1e\x95\x01\x39\x39\xef\x52\x3e\x7a\x0a\x8b\xbd\x02\x63\x86\
    \x0e\x39\xa7\xab\x54\x63\xaf\x14\xf1\xc9\xcd\x0c\x43\xb3\xd3\x8a\x52\x39\xf4\xa4\
    \xe7\x38\x14\xbc\xe3\x9a\x90\x10\xfe\x74\xd3\xf2\xd3\xb2\x29\x87\xda\x9a\x01\xb8\
    \xe6\x9d\xdb\xad\x27\xf5\xa5\xc7\x3d\x68\x01\x33\x46\x28\xf5\xa3\x9c\x62\x81\x8a\
    \x06\x47\x14\x98\x19\xeb\x47\x3d\xff\x00\x95\x20\xa0\x07\x77\x3d\xe9\x3b\xf1\x40\
    \xc5\x2f\xe3\x40\x12\xd1\x45\x14\xc6\x14\x51\x45\x00\x14\x51\x45\x00\x14\x51\x45\
    \x00\x14\x51\x45\x00\x14\x51\x45\x00\x14\x51\x45\x00\x14\x51\x45\x00\x14\x51\x45\
    \x00\x14\x51\x45\x20\x16\x8a\x40\x68\xa0\x02\x8e\x94\x53\x59\xb0\x0f\xad\x30\x23\
    \x76\xe7\xaf\x14\xdc\x8a\x31\xc5\x00\xfb\x7e\x74\x12\x28\x39\x3e\x94\xe0\x70\x7a\
    \xe6\x98\x7e\xf7\x63\x4e\xc7\x19\xf4\xa0\x07\x82\x3d\x69\x0b\x76\xa6\xe7\x07\xad\
    \x0c\x79\xcd\x4b\x01\x69\x38\xea\x78\xa0\x62\x8a\x60\x1c\x13\x49\xf5\xa5\x07\x1d\
    \xbe\x94\x13\x9a\x00\x4c\xe2\x8c\x67\x26\x83\x80\x78\x34\x64\xfa\xd0\x30\xfa\x52\
    \xe4\x67\xbd\x27\x7a\x3a\xe6\x80\x17\xf0\xa4\xeb\x46\x48\xa4\xa0\x0b\x14\x51\x45\
    \x31\x85\x14\x51\x40\x05\x14\x51\x40\x05\x14\x51\x40\x05\x14\x51\x40\x05\x14\x51\
    \x40\x05\x14\x51\x40\x05\x14\x51\x40\x05\x14\x51\x40\x05\x04\xf1\x45\x23\x52\x01\
    \x05\x3a\x98\x3e\xb4\xa4\xfa\x51\x71\x21\x49\xc5\x44\xc4\x73\x4f\x24\x6d\xa8\x5f\
    \x93\xd6\x80\x61\x9f\xc4\xd2\x0c\x9a\x55\xe3\xde\x94\x64\x1c\x93\xcd\x31\x0a\xc4\
    \x83\x8c\x73\x49\xc7\xbd\x04\x93\xc9\xef\x49\x8a\x60\x85\x24\x11\x46\x69\x28\x06\
    \x93\x18\xf1\xed\x9a\x0d\x20\xe0\xf3\x46\x7d\x29\x08\x33\x8a\x0f\x7e\x39\xa4\x3c\
    \x1a\x33\x40\xc0\x91\x4a\x7a\x75\xa6\xe4\x03\xfc\xe9\x71\x81\x9a\x00\x33\x83\xc5\
    \x1f\x85\x1d\x68\xa0\x05\xcf\x5f\x7a\x33\x8f\xad\x21\xe0\xd1\x91\x9e\x9c\x50\x05\
    \x8a\x28\xa2\x81\x85\x14\x51\x40\x05\x14\x51\x40\x05\x14\x51\x40\x05\x14\x51\x4c\
    \x02\x8a\x4c\xd1\x9a\x00\x5a\x29\x33\x46\x68\x01\x68\xa4\xcd\x19\xa0\x2e\x2d\x14\
    \x99\xa6\xb1\x34\x85\x71\xc4\x8a\x63\x36\x38\xef\x46\x70\x0e\x48\x22\x99\xbb\x1d\
    \x0d\x21\x0a\x49\xe9\x4b\xf9\xd3\x73\xf3\x7f\x5a\x39\xce\x73\x40\x0a\x73\x9f\xe9\
    \x51\x9c\x67\xde\x9c\x49\xa6\x0f\x7e\x94\xd0\x0b\x9c\x73\xde\x9c\xbc\x8e\x7a\xd3\
    \x3b\x53\xb3\x8e\x84\xd3\x00\xc1\x39\xe6\x8a\x50\x47\x7e\x69\x0b\x03\xd0\x71\x4c\
    \x04\xcd\x02\x92\x96\x91\x43\xf3\xc7\x1d\x0d\x27\x4a\x07\x4a\x0d\x21\x01\xe3\x39\
    \xa3\xd7\x02\x90\xf4\xa5\x04\xe3\x02\x80\x00\x09\x14\x7a\xf6\xa4\xc6\x4d\x03\x8a\
    \x00\x5c\xd2\x0a\x0f\xb5\x00\xf6\xa0\x05\xcf\xcb\xfd\x69\x33\xc6\x29\x7a\x03\x9a\
    \x6e\x41\xef\x40\x16\xa8\xa6\xee\xa6\x92\x4d\x3b\x05\xc9\x29\x32\x29\x94\x53\xb0\
    \x5c\x76\xea\x37\x53\x68\xa2\xc2\xb8\xed\xd4\x66\x9b\x45\x01\x71\xd9\xa3\x34\xda\
    \x28\x01\x73\x46\x69\x28\xa0\x05\xcd\x2e\x69\xb4\x50\x03\xa8\xa6\xd1\x40\x03\x74\
    \xe0\xd3\x41\xcf\x1f\x8d\x38\xd3\x57\x81\x9e\xf5\x22\x1b\x9c\x1c\xfe\x06\x94\x8c\
    \x74\x5e\x29\x32\x73\x9a\x5e\x9c\xd0\x31\x0e\x32\x39\xe2\x83\x49\xe9\x4a\x0e\x78\
    \xcd\x00\x27\x34\x98\xf5\x34\xa7\x26\x93\x93\x4d\x00\xa7\x1d\x05\x07\xaf\x1c\x50\
    \x0f\x7e\xf4\x80\x9e\x69\x80\xa3\x20\x67\x9e\x69\xbf\x5a\x5d\xc7\xa5\x18\xcf\x22\
    \x80\x12\x94\x52\x51\x9e\x69\x0c\x7a\xfa\x0a\x0e\x69\xb9\xe7\x34\xec\xe3\x9e\xb4\
    \x84\x1c\x63\x14\xda\x77\x38\xe2\x90\xd0\x01\x8f\x4a\x06\x7a\xe7\x8a\x0f\xa5\x1c\
    \xd0\x00\x7d\x7b\x51\xd0\x0a\x4a\x19\xb9\xc7\xf2\xa0\x03\x23\xa7\x6a\x38\xa3\x39\
    \xc5\x2f\x5e\x78\x14\xc0\x97\x9a\x4e\x69\xd8\x38\xcd\x25\x4f\x30\x09\xcf\xa5\x1f\
    \x85\x2d\x2d\x1c\xc0\x37\x9a\x39\xa7\x51\x4b\x98\x06\xf3\x46\x0d\x3b\x14\x62\x8e\
    \x70\xb0\x9c\xd2\x73\x4e\xc1\xa4\xa7\xcc\x16\x13\x9f\x6a\x39\xa5\xa2\x8b\x80\x98\
    \x34\xbc\xd1\x40\xa2\xe0\x1c\xd0\x33\xde\x94\x8c\x51\x9e\x0d\x3b\x80\xd2\x4f\x4e\
    \x94\x8c\x78\x14\xa3\x1d\xfa\xd3\x4f\x7f\x4a\x04\x27\xf5\xa3\xa0\xeb\xc5\x1d\x28\
    \xe9\x40\xc4\xcd\x25\x2f\x14\x76\xa6\x02\x62\x8e\x3d\x68\xce\x28\xce\x7d\xa8\x00\
    \xc8\xec\x28\xce\x17\x34\xa0\x6e";

    const END_PACKET: &[u8] =
        b"\x00\x00\x04\xe0\x01\xff\x28\x17\x3e\xd4\xd3\xc9\xa0\x03\x8a\x76\x70\x3a\xd3\x71\
    \xc5\x14\xc0\x29\x29\x49\x1d\xa9\x28\x18\xa2\x94\x51\x8e\x28\xc5\x48\x07\x38\xc7\
    \xbd\x38\xf2\x7a\xfb\x52\x62\x90\x2f\x27\x3d\x28\x10\xbd\x0d\x21\xe3\x22\x9c\x38\
    \x14\x87\x9a\x00\x6b\x1e\x29\x83\x93\x4f\x2a\x4f\x7a\x02\xe2\x9d\xc6\x34\xd3\xb2\
    \x71\x46\xda\x36\x9a\x00\xb1\x9a\x5e\x29\xb9\xcf\x4a\x2b\x20\x1d\xc5\x18\xa6\x67\
    \xda\x9c\x1a\x80\x0c\x51\x40\x34\x13\x8a\x00\x5a\x29\x37\x71\x9a\x5c\xd2\x01\x73\
    \x40\x34\x99\x06\x97\x8a\x68\x03\x00\xd2\x6d\xa2\x8c\xd0\x02\x60\xd2\x60\xd3\xb3\
    \x45\x00\x20\x3c\x52\x52\x93\x8a\x4c\x8a\x68\x04\x3f\xa5\x30\xe2\x9f\x91\xed\x46\
    \x57\xda\xaa\xe2\xb1\x1f\x5a\x5e\x48\xa7\x6e\x14\x6e\x14\x5c\x2c\x37\x69\xf4\xa3\
    \x6d\x3b\x75\x26\xea\x2e\xc6\x34\xa1\xa5\x09\xeb\x46\xea\x37\x51\x76\x02\xe3\x02\
    \x93\x68\xf5\xa4\xcd\x19\x34\x6a\x2b\x0b\x81\x46\x05\x25\x14\x0c\x5e\x28\xcd\x25\
    \x14\x00\xb9\xa2\x92\x8a\x00\x28\xa2\x92\x80\x17\x34\x66\x92\x8a\x00\x5c\xd2\x51\
    \x45\x00\x14\x51\x47\x5a\x00\x95\x40\xed\x4e\x09\xef\x48\x30\x38\x14\xf0\x73\x4a\
    \xc0\x31\xc1\x1e\xf4\xd1\xc5\x4b\xd7\x83\x51\x9c\x86\x22\x90\xc3\x34\x13\xc6\x0d\
    \x21\xce\x7a\xd0\x0f\x3c\xd0\x21\x78\x34\xbc\x53\x73\x8e\xbd\xe8\xc8\xa2\xc0\x3b\
    \x00\x1a\x5e\xb4\xdc\xf7\xa3\x38\x34\x80\x77\x4a\x33\x4d\x2d\x46\x28\x01\xf9\x14\
    \x99\x14\x94\x01\xea\x68\xb0\x0e\xeb\x4d\x2a\x0f\x6a\x09\x51\xde\x94\x36\x29\xa4\
    \x02\x79\x74\x9b\x29\xfb\xc5\x21\x3d\xe8\x01\xbb\x68\xdb\x4b\x91\x4b\x45\xc0\x66\
    \xda\x0a\xd3\xe9\x30\x0d\x17\x01\x98\xa5\xdb\x4e\xa3\x8a\x2e\x03\x08\xa4\x34\xf2\
    \x3d\x29\x30\x7a\x51\x70\x1b\x8a\x31\xef\x4e\xc5\x04\x76\xc5\x3b\x80\xde\x28\xc0\
    \xa7\x05\xe6\x8c\x62\x8b\x80\xdc\x51\x4f\x55\xeb\x9a\x71\xe4\x12\xc2\x80\x21\xc5\
    \x18\xa7\x6d\x20\x52\x50\x02\x63\x9a\x31\x4b\x83\x9e\x94\x11\x9a\x00\x42\x05\x26\
    \x29\xd8\xed\x49\xd2\x98\x09\xf8\x51\x4b\xd6\x8f\xc0\xd0\x21\xfd\x09\xa5\x07\xd2\
    \x8c\x0c\xd0\x70\x29\x5c\x64\x80\xd3\x1c\xf2\x31\x4d\xa5\xa4\x30\x1c\x0a\x4c\x52\
    \xf7\xa0\xd2\x10\x6d\xcb\x52\x11\x8e\x94\xb9\x3f\x85\x07\x8a\x60\x27\x22\x82\x38\
    \xa3\x3e\xb4\x13\x40\x09\xb4\xd2\xf3\x49\xba\x97\x3c\x50\x02\xe7\x02\x93\x34\xb4\
    \xda\x00\x53\x47\x5a\x42\x38\xcf\xbd\x28\xe3\xf2\xa0\x04\xe9\x4e\xce\x05\x37\x34\
    \xb8\xc8\xcd\x3b\x80\xa0\x8c\x66\x80\x72\x28\xc5\x18\xa4\x02\xf3\x8a\x39\xa4\x3e\
    \x94\xbd\x29\x00\xde\x77\x52\xf3\x47\x19\xa0\x9a\x00\x0e\x69\x73\xde\x93\x9a\x30\
    \x73\x4c\x05\x07\x8a\x33\xcd\x20\x1e\xf4\x52\x01\x41\xf5\xa1\x73\xd6\x8e\x7a\x0a\
    \x4c\x9e\xd4\xc0\x50\x4f\x7a\x5c\xe7\xd4\xd2\x1e\x29\x03\x73\x43\x60\x29\x23\x3f\
    \xd2\x8f\xc2\x8c\xe7\xad\x26\x06\x29\x00\xb4\x64\x53\x76\x9c\x52\xfd\x28\x01\x78\
    \xa6\xec\x18\x34\xb4\x03\x4c\x05\x2a\x00\xe2\x93\x00\xf5\xa0\x67\x18\xa0\x67\x34\
    \x00\x83\xa5\x29\xe8\x68\xa2\x90\x05\x1d\xa8\xa2\x80\x14\x52\x35\x14\x50\x02\x03\
    \xc5\x2f\x51\x45\x14\xc0\x43\x4c\x6a\x28\xa0\x00\x0e\x4d\x3f\xb5\x14\x53\x60\x20\
    \xef\x4a\xbc\x9a\x28\xa4\x00\x4e\x28\xef\x45\x14\x80\x50\x29\x68\xa2\x80\x00\x78\
    \xa2\x8a\x28\x01\x29\x28\xa2\x80\x0f\x43\x4b\xfc\x54\x51\x4c\x07\x52\x76\xa2\x8a\
    \x40\x21\xa4\xc9\xa2\x8a\x00\x71\xeb\x45\x14\x50\x03\x4f\x6a\x31\xc8\xa2\x8a\x60\
    \x1f\xe3\x4a\x4f\x02\x8a\x28\x00\xcf\x14\xb9\xe6\x8a\x29\x00\x51\xd2\x8a\x28\x00\
    \x3c\x52\x03\x45\x14\x01\xff\xd9";

    const VALID_JPEG_IMAGE: &[u8] =
        b"\xff\xd8\xff\xdb\x00\x43\x00\x59\x3d\x43\x4e\x43\x38\x59\x4e\x48\x4e\x64\x5e\x59\
    \x69\x85\xde\x90\x85\x7a\x7a\x85\xff\xc2\xcd\xa1\xde\xff\xff\xff\xff\xff\xff\xff\
    \xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\
    \xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xdb\x00\x43\x01\x5e\x64\x64\x85\
    \x75\x85\xff\x90\x90\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\
    \xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\
    \xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\
    \xff\xc0\x00\x11\x08\x00\xb8\x01\x40\x03\x00\x22\x00\x01\x11\x01\x02\x11\x01\xff\
    \xc4\x00\x1f\x00\x00\x01\x05\x01\x01\x01\x01\x01\x01\x00\x00\x00\x00\x00\x00\x00\
    \x00\x01\x02\x03\x04\x05\x06\x07\x08\x09\x0a\x0b\xff\xc4\x00\xb5\x10\x00\x02\x01\
    \x03\x03\x02\x04\x03\x05\x05\x04\x04\x00\x00\x01\x7d\x01\x02\x03\x00\x04\x11\x05\
    \x12\x21\x31\x41\x06\x13\x51\x61\x07\x22\x71\x14\x32\x81\x91\xa1\x08\x23\x42\xb1\
    \xc1\x15\x52\xd1\xf0\x24\x33\x62\x72\x82\x09\x0a\x16\x17\x18\x19\x1a\x25\x26\x27\
    \x28\x29\x2a\x34\x35\x36\x37\x38\x39\x3a\x43\x44\x45\x46\x47\x48\x49\x4a\x53\x54\
    \x55\x56\x57\x58\x59\x5a\x63\x64\x65\x66\x67\x68\x69\x6a\x73\x74\x75\x76\x77\x78\
    \x79\x7a\x83\x84\x85\x86\x87\x88\x89\x8a\x92\x93\x94\x95\x96\x97\x98\x99\x9a\xa2\
    \xa3\xa4\xa5\xa6\xa7\xa8\xa9\xaa\xb2\xb3\xb4\xb5\xb6\xb7\xb8\xb9\xba\xc2\xc3\xc4\
    \xc5\xc6\xc7\xc8\xc9\xca\xd2\xd3\xd4\xd5\xd6\xd7\xd8\xd9\xda\xe1\xe2\xe3\xe4\xe5\
    \xe6\xe7\xe8\xe9\xea\xf1\xf2\xf3\xf4\xf5\xf6\xf7\xf8\xf9\xfa\xff\xc4\x00\x1f\x01\
    \x00\x03\x01\x01\x01\x01\x01\x01\x01\x01\x01\x00\x00\x00\x00\x00\x00\x01\x02\x03\
    \x04\x05\x06\x07\x08\x09\x0a\x0b\xff\xc4\x00\xb5\x11\x00\x02\x01\x02\x04\x04\x03\
    \x04\x07\x05\x04\x04\x00\x01\x02\x77\x00\x01\x02\x03\x11\x04\x05\x21\x31\x06\x12\
    \x41\x51\x07\x61\x71\x13\x22\x32\x81\x08\x14\x42\x91\xa1\xb1\xc1\x09\x23\x33\x52\
    \xf0\x15\x62\x72\xd1\x0a\x16\x24\x34\xe1\x25\xf1\x17\x18\x19\x1a\x26\x27\x28\x29\
    \x2a\x35\x36\x37\x38\x39\x3a\x43\x44\x45\x46\x47\x48\x49\x4a\x53\x54\x55\x56\x57\
    \x58\x59\x5a\x63\x64\x65\x66\x67\x68\x69\x6a\x73\x74\x75\x76\x77\x78\x79\x7a\x82\
    \x83\x84\x85\x86\x87\x88\x89\x8a\x92\x93\x94\x95\x96\x97\x98\x99\x9a\xa2\xa3\xa4\
    \xa5\xa6\xa7\xa8\xa9\xaa\xb2\xb3\xb4\xb5\xb6\xb7\xb8\xb9\xba\xc2\xc3\xc4\xc5\xc6\
    \xc7\xc8\xc9\xca\xd2\xd3\xd4\xd5\xd6\xd7\xd8\xd9\xda\xe2\xe3\xe4\xe5\xe6\xe7\xe8\
    \xe9\xea\xf2\xf3\xf4\xf5\xf6\xf7\xf8\xf9\xfa\xff\xda\x00\x0c\x03\x00\x00\x01\x11\
    \x02\x11\x00\x3f\x00\xb1\x45\x14\x50\x30\xa2\x8a\x28\x00\xa2\x8a\x28\x01\x68\xa4\
    \xa2\x80\x0a\x28\xa2\x80\x0a\x28\xa2\x80\x0a\x5a\x4a\x28\x01\x71\x45\x14\x50\x01\
    \x45\x14\x52\x10\x52\x52\xd1\x4c\x62\x51\x45\x14\x00\x52\xd2\x52\xd0\x01\x45\x14\
    \x50\x20\xa2\x98\x1b\x26\x9f\x40\x05\x14\x50\x68\x01\x0d\x1d\x69\x71\x9a\x43\xc0\
    \x34\x00\xc6\x3d\xfd\x29\x33\xcf\xaf\xbd\x21\x3c\x52\x0f\x98\xf1\x40\x85\x39\x1d\
    \x7a\x52\xf1\x49\xfc\x3c\xd2\xe7\x1f\x4a\x40\x27\x6e\xb4\xe0\x78\xeb\x4c\xe2\x97\
    \x38\x14\x00\xa7\x83\x46\xee\x3a\xd2\x67\x8a\x05\x00\x4b\x45\x14\x53\x28\x28\xa2\
    \x8a\x00\x28\xa2\x8a\x00\x28\xa2\x8a\x00\x28\xa2\x8a\x00\x28\xa2\x8a\x00\x28\xa2\
    \x8a\x00\x29\x69\x29\x68\x00\xa2\x8a\x29\x00\x51\x45\x14\x00\x52\x52\xd1\x40\x05\
    \x14\x94\x53\x01\x69\xae\x70\xb4\xea\x8a\x53\x93\x8c\xd0\x21\x14\xf3\xcd\x4c\x0e\
    \x45\x57\x07\x9e\xb5\x32\x9e\x28\x12\x1d\x48\x4d\x1d\x69\xbe\xd4\xae\x02\xee\x00\
    \xfb\x52\x33\x0f\x7a\x46\x1c\x7d\x69\x98\xe7\x9e\x94\xc0\x09\xed\xd6\x81\xd2\x80\
    \x40\xed\x9a\x0f\x22\x90\x0b\xde\x93\x76\x78\xa0\x75\xa0\xf0\x73\x40\xc0\xf5\xed\
    \x45\x26\x71\x9a\x50\x78\xa0\x03\x34\xb9\x3f\x9d\x27\x7c\x52\x9c\x03\xcf\x34\x01\
    \x2d\x14\x51\x4c\x61\x45\x14\x50\x01\x45\x14\x50\x01\x45\x14\x50\x01\x45\x14\x50\
    \x01\x45\x14\x50\x01\x45\x14\x50\x01\x45\x14\x50\x01\x45\x14\x50\x02\xd1\x49\x4b\
    \x48\x02\x8a\x28\xa0\x04\xa2\x8a\x29\x80\x1e\x95\x01\x39\x39\xef\x52\x3e\x7a\x0a\
    \x8b\xbd\x02\x63\x86\x0e\x39\xa7\xab\x54\x63\xaf\x14\xf1\xc9\xcd\x0c\x43\xb3\xd3\
    \x8a\x52\x39\xf4\xa4\xe7\x38\x14\xbc\xe3\x9a\x90\x10\xfe\x74\xd3\xf2\xd3\xb2\x29\
    \x87\xda\x9a\x01\xb8\xe6\x9d\xdb\xad\x27\xf5\xa5\xc7\x3d\x68\x01\x33\x46\x28\xf5\
    \xa3\x9c\x62\x81\x8a\x06\x47\x14\x98\x19\xeb\x47\x3d\xff\x00\x95\x20\xa0\x07\x77\
    \x3d\xe9\x3b\xf1\x40\xc5\x2f\xe3\x40\x12\xd1\x45\x14\xc6\x14\x51\x45\x00\x14\x51\
    \x45\x00\x14\x51\x45\x00\x14\x51\x45\x00\x14\x51\x45\x00\x14\x51\x45\x00\x14\x51\
    \x45\x00\x14\x51\x45\x00\x14\x51\x45\x20\x16\x8a\x40\x68\xa0\x02\x8e\x94\x53\x59\
    \xb0\x0f\xad\x30\x23\x76\xe7\xaf\x14\xdc\x8a\x31\xc5\x00\xfb\x7e\x74\x12\x28\x39\
    \x3e\x94\xe0\x70\x7a\xe6\x98\x7e\xf7\x63\x4e\xc7\x19\xf4\xa0\x07\x82\x3d\x69\x0b\
    \x76\xa6\xe7\x07\xad\x0c\x79\xcd\x4b\x01\x69\x38\xea\x78\xa0\x62\x8a\x60\x1c\x13\
    \x49\xf5\xa5\x07\x1d\xbe\x94\x13\x9a\x00\x4c\xe2\x8c\x67\x26\x83\x80\x78\x34\x64\
    \xfa\xd0\x30\xfa\x52\xe4\x67\xbd\x27\x7a\x3a\xe6\x80\x17\xf0\xa4\xeb\x46\x48\xa4\
    \xa0\x0b\x14\x51\x45\x31\x85\x14\x51\x40\x05\x14\x51\x40\x05\x14\x51\x40\x05\x14\
    \x51\x40\x05\x14\x51\x40\x05\x14\x51\x40\x05\x14\x51\x40\x05\x14\x51\x40\x05\x04\
    \xf1\x45\x23\x52\x01\x05\x3a\x98\x3e\xb4\xa4\xfa\x51\x71\x21\x49\xc5\x44\xc4\x73\
    \x4f\x24\x6d\xa8\x5f\x93\xd6\x80\x61\x9f\xc4\xd2\x0c\x9a\x55\xe3\xde\x94\x64\x1c\
    \x93\xcd\x31\x0a\xc4\x83\x8c\x73\x49\xc7\xbd\x04\x93\xc9\xef\x49\x8a\x60\x85\x24\
    \x11\x46\x69\x28\x06\x93\x18\xf1\xed\x9a\x0d\x20\xe0\xf3\x46\x7d\x29\x08\x33\x8a\
    \x0f\x7e\x39\xa4\x3c\x1a\x33\x40\xc0\x91\x4a\x7a\x75\xa6\xe4\x03\xfc\xe9\x71\x81\
    \x9a\x00\x33\x83\xc5\x1f\x85\x1d\x68\xa0\x05\xcf\x5f\x7a\x33\x8f\xad\x21\xe0\xd1\
    \x91\x9e\x9c\x50\x05\x8a\x28\xa2\x81\x85\x14\x51\x40\x05\x14\x51\x40\x05\x14\x51\
    \x40\x05\x14\x51\x4c\x02\x8a\x4c\xd1\x9a\x00\x5a\x29\x33\x46\x68\x01\x68\xa4\xcd\
    \x19\xa0\x2e\x2d\x14\x99\xa6\xb1\x34\x85\x71\xc4\x8a\x63\x36\x38\xef\x46\x70\x0e\
    \x48\x22\x99\xbb\x1d\x0d\x21\x0a\x49\xe9\x4b\xf9\xd3\x73\xf3\x7f\x5a\x39\xce\x73\
    \x40\x0a\x73\x9f\xe9\x51\x9c\x67\xde\x9c\x49\xa6\x0f\x7e\x94\xd0\x0b\x9c\x73\xde\
    \x9c\xbc\x8e\x7a\xd3\x3b\x53\xb3\x8e\x84\xd3\x00\xc1\x39\xe6\x8a\x50\x47\x7e\x69\
    \x0b\x03\xd0\x71\x4c\x04\xcd\x02\x92\x96\x91\x43\xf3\xc7\x1d\x0d\x27\x4a\x07\x4a\
    \x0d\x21\x01\xe3\x39\xa3\xd7\x02\x90\xf4\xa5\x04\xe3\x02\x80\x00\x09\x14\x7a\xf6\
    \xa4\xc6\x4d\x03\x8a\x00\x5c\xd2\x0a\x0f\xb5\x00\xf6\xa0\x05\xcf\xcb\xfd\x69\x33\
    \xc6\x29\x7a\x03\x9a\x6e\x41\xef\x40\x16\xa8\xa6\xee\xa6\x92\x4d\x3b\x05\xc9\x29\
    \x32\x29\x94\x53\xb0\x5c\x76\xea\x37\x53\x68\xa2\xc2\xb8\xed\xd4\x66\x9b\x45\x01\
    \x71\xd9\xa3\x34\xda\x28\x01\x73\x46\x69\x28\xa0\x05\xcd\x2e\x69\xb4\x50\x03\xa8\
    \xa6\xd1\x40\x03\x74\xe0\xd3\x41\xcf\x1f\x8d\x38\xd3\x57\x81\x9e\xf5\x22\x1b\x9c\
    \x1c\xfe\x06\x94\x8c\x74\x5e\x29\x32\x73\x9a\x5e\x9c\xd0\x31\x0e\x32\x39\xe2\x83\
    \x49\xe9\x4a\x0e\x78\xcd\x00\x27\x34\x98\xf5\x34\xa7\x26\x93\x93\x4d\x00\xa7\x1d\
    \x05\x07\xaf\x1c\x50\x0f\x7e\xf4\x80\x9e\x69\x80\xa3\x20\x67\x9e\x69\xbf\x5a\x5d\
    \xc7\xa5\x18\xcf\x22\x80\x12\x94\x52\x51\x9e\x69\x0c\x7a\xfa\x0a\x0e\x69\xb9\xe7\
    \x34\xec\xe3\x9e\xb4\x84\x1c\x63\x14\xda\x77\x38\xe2\x90\xd0\x01\x8f\x4a\x06\x7a\
    \xe7\x8a\x0f\xa5\x1c\xd0\x00\x7d\x7b\x51\xd0\x0a\x4a\x19\xb9\xc7\xf2\xa0\x03\x23\
    \xa7\x6a\x38\xa3\x39\xc5\x2f\x5e\x78\x14\xc0\x97\x9a\x4e\x69\xd8\x38\xcd\x25\x4f\
    \x30\x09\xcf\xa5\x1f\x85\x2d\x2d\x1c\xc0\x37\x9a\x39\xa7\x51\x4b\x98\x06\xf3\x46\
    \x0d\x3b\x14\x62\x8e\x70\xb0\x9c\xd2\x73\x4e\xc1\xa4\xa7\xcc\x16\x13\x9f\x6a\x39\
    \xa5\xa2\x8b\x80\x98\x34\xbc\xd1\x40\xa2\xe0\x1c\xd0\x33\xde\x94\x8c\x51\x9e\x0d\
    \x3b\x80\xd2\x4f\x4e\x94\x8c\x78\x14\xa3\x1d\xfa\xd3\x4f\x7f\x4a\x04\x27\xf5\xa3\
    \xa0\xeb\xc5\x1d\x28\xe9\x40\xc4\xcd\x25\x2f\x14\x76\xa6\x02\x62\x8e\x3d\x68\xce\
    \x28\xce\x7d\xa8\x00\xc8\xec\x28\xce\x17\x34\xa0\x6e\x3e\xd4\xd3\xc9\xa0\x03\x8a\
    \x76\x70\x3a\xd3\x71\xc5\x14\xc0\x29\x29\x49\x1d\xa9\x28\x18\xa2\x94\x51\x8e\x28\
    \xc5\x48\x07\x38\xc7\xbd\x38\xf2\x7a\xfb\x52\x62\x90\x2f\x27\x3d\x28\x10\xbd\x0d\
    \x21\xe3\x22\x9c\x38\x14\x87\x9a\x00\x6b\x1e\x29\x83\x93\x4f\x2a\x4f\x7a\x02\xe2\
    \x9d\xc6\x34\xd3\xb2\x71\x46\xda\x36\x9a\x00\xb1\x9a\x5e\x29\xb9\xcf\x4a\x2b\x20\
    \x1d\xc5\x18\xa6\x67\xda\x9c\x1a\x80\x0c\x51\x40\x34\x13\x8a\x00\x5a\x29\x37\x71\
    \x9a\x5c\xd2\x01\x73\x40\x34\x99\x06\x97\x8a\x68\x03\x00\xd2\x6d\xa2\x8c\xd0\x02\
    \x60\xd2\x60\xd3\xb3\x45\x00\x20\x3c\x52\x52\x93\x8a\x4c\x8a\x68\x04\x3f\xa5\x30\
    \xe2\x9f\x91\xed\x46\x57\xda\xaa\xe2\xb1\x1f\x5a\x5e\x48\xa7\x6e\x14\x6e\x14\x5c\
    \x2c\x37\x69\xf4\xa3\x6d\x3b\x75\x26\xea\x2e\xc6\x34\xa1\xa5\x09\xeb\x46\xea\x37\
    \x51\x76\x02\xe3\x02\x93\x68\xf5\xa4\xcd\x19\x34\x6a\x2b\x0b\x81\x46\x05\x25\x14\
    \x0c\x5e\x28\xcd\x25\x14\x00\xb9\xa2\x92\x8a\x00\x28\xa2\x92\x80\x17\x34\x66\x92\
    \x8a\x00\x5c\xd2\x51\x45\x00\x14\x51\x47\x5a\x00\x95\x40\xed\x4e\x09\xef\x48\x30\
    \x38\x14\xf0\x73\x4a\xc0\x31\xc1\x1e\xf4\xd1\xc5\x4b\xd7\x83\x51\x9c\x86\x22\x90\
    \xc3\x34\x13\xc6\x0d\x21\xce\x7a\xd0\x0f\x3c\xd0\x21\x78\x34\xbc\x53\x73\x8e\xbd\
    \xe8\xc8\xa2\xc0\x3b\x00\x1a\x5e\xb4\xdc\xf7\xa3\x38\x34\x80\x77\x4a\x33\x4d\x2d\
    \x46\x28\x01\xf9\x14\x99\x14\x94\x01\xea\x68\xb0\x0e\xeb\x4d\x2a\x0f\x6a\x09\x51\
    \xde\x94\x36\x29\xa4\x02\x79\x74\x9b\x29\xfb\xc5\x21\x3d\xe8\x01\xbb\x68\xdb\x4b\
    \x91\x4b\x45\xc0\x66\xda\x0a\xd3\xe9\x30\x0d\x17\x01\x98\xa5\xdb\x4e\xa3\x8a\x2e\
    \x03\x08\xa4\x34\xf2\x3d\x29\x30\x7a\x51\x70\x1b\x8a\x31\xef\x4e\xc5\x04\x76\xc5\
    \x3b\x80\xde\x28\xc0\xa7\x05\xe6\x8c\x62\x8b\x80\xdc\x51\x4f\x55\xeb\x9a\x71\xe4\
    \x12\xc2\x80\x21\xc5\x18\xa7\x6d\x20\x52\x50\x02\x63\x9a\x31\x4b\x83\x9e\x94\x11\
    \x9a\x00\x42\x05\x26\x29\xd8\xed\x49\xd2\x98\x09\xf8\x51\x4b\xd6\x8f\xc0\xd0\x21\
    \xfd\x09\xa5\x07\xd2\x8c\x0c\xd0\x70\x29\x5c\x64\x80\xd3\x1c\xf2\x31\x4d\xa5\xa4\
    \x30\x1c\x0a\x4c\x52\xf7\xa0\xd2\x10\x6d\xcb\x52\x11\x8e\x94\xb9\x3f\x85\x07\x8a\
    \x60\x27\x22\x82\x38\xa3\x3e\xb4\x13\x40\x09\xb4\xd2\xf3\x49\xba\x97\x3c\x50\x02\
    \xe7\x02\x93\x34\xb4\xda\x00\x53\x47\x5a\x42\x38\xcf\xbd\x28\xe3\xf2\xa0\x04\xe9\
    \x4e\xce\x05\x37\x34\xb8\xc8\xcd\x3b\x80\xa0\x8c\x66\x80\x72\x28\xc5\x18\xa4\x02\
    \xf3\x8a\x39\xa4\x3e\x94\xbd\x29\x00\xde\x77\x52\xf3\x47\x19\xa0\x9a\x00\x0e\x69\
    \x73\xde\x93\x9a\x30\x73\x4c\x05\x07\x8a\x33\xcd\x20\x1e\xf4\x52\x01\x41\xf5\xa1\
    \x73\xd6\x8e\x7a\x0a\x4c\x9e\xd4\xc0\x50\x4f\x7a\x5c\xe7\xd4\xd2\x1e\x29\x03\x73\
    \x43\x60\x29\x23\x3f\xd2\x8f\xc2\x8c\xe7\xad\x26\x06\x29\x00\xb4\x64\x53\x76\x9c\
    \x52\xfd\x28\x01\x78\xa6\xec\x18\x34\xb4\x03\x4c\x05\x2a\x00\xe2\x93\x00\xf5\xa0\
    \x67\x18\xa0\x67\x34\x00\x83\xa5\x29\xe8\x68\xa2\x90\x05\x1d\xa8\xa2\x80\x14\x52\
    \x35\x14\x50\x02\x03\xc5\x2f\x51\x45\x14\xc0\x43\x4c\x6a\x28\xa0\x00\x0e\x4d\x3f\
    \xb5\x14\x53\x60\x20\xef\x4a\xbc\x9a\x28\xa4\x00\x4e\x28\xef\x45\x14\x80\x50\x29\
    \x68\xa2\x80\x00\x78\xa2\x8a\x28\x01\x29\x28\xa2\x80\x0f\x43\x4b\xfc\x54\x51\x4c\
    \x07\x52\x76\xa2\x8a\x40\x21\xa4\xc9\xa2\x8a\x00\x71\xeb\x45\x14\x50\x03\x4f\x6a\
    \x31\xc8\xa2\x8a\x60\x1f\xe3\x4a\x4f\x02\x8a\x28\x00\xcf\x14\xb9\xe6\x8a\x29\x00\
    \x51\xd2\x8a\x28\x00\x3c\x52\x03\x45\x14\x01\xff\xd9";

    /// Depacketizes a two-packet frame: `START_PACKET` then `end_packet`.
    fn depacketize_frame(end_packet: &[u8]) -> Vec<u8> {
        let mut d = super::Depacketizer::new();
        let mut buf = MarkBuf::new(65536);
        push_frame(&mut d, &mut buf, 0, START_PACKET, end_packet)
    }

    /// Depacketizes a two-packet frame: `start_packet` then `END_PACKET`.
    fn depacketize_frame_with_start(start_packet: &[u8]) -> Vec<u8> {
        let mut d = super::Depacketizer::new();
        let mut buf = MarkBuf::new(65536);
        push_frame(&mut d, &mut buf, 0, start_packet, END_PACKET)
    }

    /// Pushes a two-packet frame, the `frame_i`th on this depacketizer, and
    /// returns its data.
    fn push_frame(
        d: &mut super::Depacketizer<crate::PacketContext>,
        buf: &mut MarkBuf,
        frame_i: u16,
        start_packet: &[u8],
        end_packet: &[u8],
    ) -> Vec<u8> {
        let timestamp = crate::Timestamp {
            timestamp: i64::from(frame_i) * 3000,
            clock_rate: NonZeroU32::new(90_000).unwrap(),
            start: 0,
        };
        for (i, payload) in [start_packet, end_packet].into_iter().enumerate() {
            let pkt = TestPacket {
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: frame_i * 2 + i as u16,
                loss: 0,
                mark: i == 1,
                payload_type: 0,
            }
            .write(buf, payload.iter().copied());
            d.push_collect(&pkt);
            if i == 0 {
                assert!(d.pull().is_none());
            }
        }
        match d.pull() {
            Some(Ok(Item::Video(frame))) => frame.into_data(),
            _ => panic!(),
        }
    }

    /// Pushes one packet of the `frame_i`th frame, returning the frame it
    /// completes, if any.
    fn push_packet(
        d: &mut super::Depacketizer<crate::PacketContext>,
        buf: &mut MarkBuf,
        frame_i: u16,
        sequence_number: u16,
        loss: u16,
        payload: &[u8],
    ) -> Option<crate::codec::testutil::VideoFrame> {
        let pkt = TestPacket {
            ctx: crate::PacketContext::dummy(),
            timestamp: crate::Timestamp {
                timestamp: i64::from(frame_i) * 3000,
                clock_rate: NonZeroU32::new(90_000).unwrap(),
                start: 0,
            },
            ssrc: 0,
            sequence_number,
            loss,
            mark: payload == END_PACKET,
            payload_type: 0,
        }
        .write(buf, payload.iter().copied());
        d.push_collect(&pkt);
        match d.pull() {
            None => None,
            Some(Ok(Item::Video(frame))) => Some(frame),
            o => panic!("unexpected pull result: {o:?}"),
        }
    }

    /// Like the other codecs, a frame with packet loss is dropped rather than
    /// returned with a gap, and the loss is reported on the next frame.
    #[test]
    fn depacketize_loss() {
        init_logging();
        let mut d = super::Depacketizer::new();
        let mut buf = MarkBuf::new(65536);

        // Frame 0 loses a packet between its start and end.
        assert!(push_packet(&mut d, &mut buf, 0, 0, 0, START_PACKET).is_none());
        assert!(push_packet(&mut d, &mut buf, 0, 2, 1, END_PACKET).is_none());

        // Frame 1 loses its start.
        assert!(push_packet(&mut d, &mut buf, 1, 4, 1, END_PACKET).is_none());

        // Frame 2 is complete and reports both losses.
        assert!(push_packet(&mut d, &mut buf, 2, 5, 0, START_PACKET).is_none());
        let frame = push_packet(&mut d, &mut buf, 2, 6, 0, END_PACKET).unwrap();
        assert_eq!(frame.loss, 2);
        assert_eq_hex!(frame.into_data(), VALID_JPEG_IMAGE);

        // Frame 3 has no loss to report.
        assert!(push_packet(&mut d, &mut buf, 3, 7, 0, START_PACKET).is_none());
        let frame = push_packet(&mut d, &mut buf, 3, 8, 0, END_PACKET).unwrap();
        assert_eq!(frame.loss, 0);
    }

    #[test]
    fn depacketize() {
        init_logging();
        assert_eq_hex!(depacketize_frame(END_PACKET), VALID_JPEG_IMAGE)
    }

    /// Data ending in `xx d9` (not an EOI marker) should get one appended.
    #[test]
    fn depacketize_adds_eoi() {
        init_logging();
        let mut end_packet = END_PACKET[..END_PACKET.len() - 2].to_vec();
        end_packet.extend_from_slice(&[0x00, 0xd9]);
        let mut expected = VALID_JPEG_IMAGE[..VALID_JPEG_IMAGE.len() - 2].to_vec();
        expected.extend_from_slice(&[0x00, 0xd9, 0xff, 0xd9]);
        assert_eq_hex!(depacketize_frame(&end_packet), expected)
    }

    /// A static Q (128-254) table sent once may be omitted (Length = 0) from
    /// later frames, per RFC 2435 section 3.1.8.
    #[test]
    fn depacketize_reuses_static_qtable() {
        init_logging();
        // `START_PACKET` has Q = 255, a quantization table header with
        // Length = 128 at bytes 8..12, then the table.
        let mut with_table = START_PACKET.to_vec();
        with_table[5] = 200;
        let mut without_table = with_table[..8].to_vec();
        without_table.extend_from_slice(&[0, 0, 0, 0]);
        without_table.extend_from_slice(&with_table[12 + 128..]);

        let mut d = super::Depacketizer::new();
        let mut buf = MarkBuf::new(65536);
        assert_eq_hex!(
            push_frame(&mut d, &mut buf, 0, &with_table, END_PACKET),
            VALID_JPEG_IMAGE
        );
        assert_eq_hex!(
            push_frame(&mut d, &mut buf, 1, &without_table, END_PACKET),
            VALID_JPEG_IMAGE
        );
    }

    /// A 16-bit quantization table should be written with Pq = 1.
    #[test]
    fn depacketize_16bit_qtable() {
        init_logging();
        let luma = &START_PACKET[12..12 + 64];
        let chroma = &START_PACKET[12 + 64..12 + 128];
        let luma16: Vec<u8> = luma.iter().flat_map(|&b| [0, b]).collect();
        let mut start = START_PACKET[..8].to_vec();
        start.extend_from_slice(&[0, 1, 0, 192]); // precision: luma is 16-bit
        start.extend_from_slice(&luma16);
        start.extend_from_slice(chroma);
        start.extend_from_slice(&START_PACKET[12 + 128..]);

        // `VALID_JPEG_IMAGE` starts with SOI, then the 8-bit luma DQT segment
        // (`ff db 00 43 00` + 64 bytes).
        let mut expected = VALID_JPEG_IMAGE[..2].to_vec();
        expected.extend_from_slice(&[0xff, 0xdb, 0x00, 0x83, 0x10]);
        expected.extend_from_slice(&luma16);
        expected.extend_from_slice(&VALID_JPEG_IMAGE[2 + 5 + 64..]);
        assert_eq_hex!(depacketize_frame_with_start(&start), expected);
    }

    /// Returns a RTP/JPEG packet: type 1, Q 50, `width8` x 8 pixels, then the
    /// given scan data.
    fn small_pkt(frag_offset: u32, width8: u8, data: &[u8]) -> Vec<u8> {
        let mut p = vec![0];
        p.extend_from_slice(&frag_offset.to_be_bytes()[1..]);
        p.extend_from_slice(&[1, 50, width8, 1]);
        p.extend_from_slice(data);
        p
    }

    /// Returns the headers the depacketizer synthesizes for `small_pkt`.
    fn small_header(width8: u8) -> Vec<u8> {
        let mut h = Vec::new();
        super::make_headers(
            &mut h,
            1,
            u16::from(width8) * 8,
            8,
            crate::inputs::Split::new(&super::make_tables(50), &[]),
            0,
            0,
        )
        .unwrap();
        h
    }

    /// Pushes a packet directly to the codec's depacketizer, which doesn't
    /// report packet loss itself; see `Pending::push`.
    fn push_events(
        d: &mut super::Depacketizer<crate::PacketContext>,
        buf: &mut MarkBuf,
        (sequence_number, frame_i, mark): (u16, i64, bool),
        payload: &[u8],
        h: &mut crate::codec::events::testutil::Recorder,
    ) {
        let pkt = TestPacket {
            ctx: crate::PacketContext::dummy(),
            timestamp: crate::Timestamp::new(frame_i * 3000, NonZeroU32::new(90_000).unwrap(), 0)
                .unwrap(),
            ssrc: 0,
            sequence_number,
            loss: 0,
            mark,
            payload_type: 0,
        }
        .write(buf, payload.iter().copied());
        d.push(&pkt, h);
    }

    /// Frames start on their first packet, and each packet's data is
    /// delivered as it arrives. Data is retained only when accumulating.
    #[test]
    fn events_stream() {
        use crate::codec::Accumulate;
        use crate::codec::Position;
        use crate::codec::events::testutil::{Event, Recorder, hex};
        init_logging();
        for accumulate in [Accumulate::Yes, Accumulate::No] {
            let mut d = super::Depacketizer::new();
            let mut buf = MarkBuf::new(65536);
            let mut h = Recorder::unframed(accumulate);
            let start = |has_new_parameters| Event::FrameStart {
                is_random_access_point: true,
                is_disposable: true,
                has_new_parameters,
            };
            let end = |has_new_parameters, data: &[&[u8]]| Event::FrameEnd {
                is_random_access_point: true,
                is_disposable: true,
                has_new_parameters,
                data: (accumulate == Accumulate::Yes).then(|| hex(&data.concat())),
            };

            push_events(
                &mut d,
                &mut buf,
                (0, 0, false),
                &small_pkt(0, 1, b"abcd"),
                &mut h,
            );
            let header = small_header(1);
            assert_eq!(
                h.take(),
                [
                    start(true),
                    Event::Data(Position::Start, hex(&[&header[..], b"abcd"].concat())),
                ]
            );
            let pinned = d.frame.as_ref().unwrap().mark.is_some();
            assert_eq!(pinned, accumulate == Accumulate::Yes);
            assert_eq!(
                d.parameters(),
                None,
                "parameters are committed at frame end"
            );

            push_events(
                &mut d,
                &mut buf,
                (1, 0, false),
                &small_pkt(4, 1, b"efgh"),
                &mut h,
            );
            assert_eq!(h.take(), [Event::Data(Position::Middle, hex(b"efgh"))]);

            // The EOI marker is added.
            push_events(
                &mut d,
                &mut buf,
                (2, 0, true),
                &small_pkt(8, 1, b"ij"),
                &mut h,
            );
            assert_eq!(
                h.take(),
                [
                    Event::Data(Position::End, hex(b"ij\xff\xd9")),
                    end(true, &[&header, b"abcdefghij\xff\xd9"]),
                ]
            );
            assert!(d.frame.is_none());
            assert_eq!(d.parameters().unwrap().pixel_dimensions(), (8, 8),);

            // A single-packet frame with the same parameters, already ending
            // in an EOI marker.
            push_events(
                &mut d,
                &mut buf,
                (3, 1, true),
                &small_pkt(0, 1, b"k\xff\xd9"),
                &mut h,
            );
            assert_eq!(
                h.take(),
                [
                    start(false),
                    Event::Data(
                        Position::Complete,
                        hex(&[&header[..], b"k\xff\xd9"].concat())
                    ),
                    end(false, &[&header, b"k\xff\xd9"]),
                ]
            );

            // An EOI marker split across packets is recognized; a frame with
            // new dimensions has new parameters and headers.
            push_events(
                &mut d,
                &mut buf,
                (4, 2, false),
                &small_pkt(0, 2, b"l\xff"),
                &mut h,
            );
            push_events(
                &mut d,
                &mut buf,
                (5, 2, true),
                &small_pkt(2, 2, b"\xd9"),
                &mut h,
            );
            let header2 = small_header(2);
            assert_eq!(
                h.take(),
                [
                    start(true),
                    Event::Data(Position::Start, hex(&[&header2[..], b"l\xff"].concat())),
                    Event::Data(Position::End, hex(b"\xd9")),
                    end(true, &[&header2, b"l\xff\xd9"]),
                ]
            );
            assert_eq!(d.parameters().unwrap().pixel_dimensions(), (16, 8),);
        }
    }

    /// A frame whose retained data exceeds the limit is abandoned, and the
    /// rest of it skipped.
    #[test]
    fn too_large() {
        use crate::codec::events::testutil::{Event, Recorder};
        use crate::codec::{Accumulate, LossReason, Position};
        init_logging();
        let mut d = super::Depacketizer::new();
        d.set_max_frame_bytes(20);
        let mut buf = MarkBuf::new(65536);
        let mut h = Recorder::unframed(Accumulate::Yes);

        // 16 bytes: within the limit.
        push_events(
            &mut d,
            &mut buf,
            (0, 0, false),
            &small_pkt(0, 1, b"abcdefgh"),
            &mut h,
        );
        assert!(matches!(
            &h.take()[..],
            [Event::FrameStart { .. }, Event::Data(Position::Start, _)]
        ));

        // 32 bytes: beyond it.
        push_events(
            &mut d,
            &mut buf,
            (1, 0, false),
            &small_pkt(8, 1, b"ijklmnop"),
            &mut h,
        );
        assert_eq!(h.take(), [Event::Loss(LossReason::TooLarge { limit: 20 })]);
        assert!(d.frame.is_none(), "the frame's data is released");

        // The rest of the frame is skipped.
        push_events(
            &mut d,
            &mut buf,
            (2, 0, true),
            &small_pkt(16, 1, b"qr"),
            &mut h,
        );
        assert_eq!(h.take(), []);

        // The next frame is fine.
        push_events(
            &mut d,
            &mut buf,
            (3, 1, true),
            &small_pkt(0, 1, b"abcd"),
            &mut h,
        );
        assert!(matches!(
            &h.take()[..],
            [
                Event::FrameStart { .. },
                Event::Data(Position::Complete, _),
                Event::FrameEnd { data: Some(_), .. },
            ]
        ));
    }

    /// Without accumulation, nothing is retained, so there's no limit.
    #[test]
    fn streaming_unlimited() {
        use crate::codec::Accumulate;
        use crate::codec::events::testutil::{Event, Recorder};
        init_logging();
        let mut d = super::Depacketizer::new();
        d.set_max_frame_bytes(20);
        let mut buf = MarkBuf::new(65536);
        let mut h = Recorder::unframed(Accumulate::No);
        for i in 0..10 {
            push_events(
                &mut d,
                &mut buf,
                (i, 0, i == 9),
                &small_pkt(u32::from(i) * 16, 1, &[0; 16]),
                &mut h,
            );
        }
        let events = h.take();
        assert!(
            !events.iter().any(|e| matches!(e, Event::Loss(_))),
            "{events:#?}"
        );
        assert!(
            matches!(events.last(), Some(Event::FrameEnd { data: None, .. })),
            "{events:#?}"
        );
    }

    /// If the buffer discards a frame's retained data, the frame is abandoned.
    #[test]
    fn evicted() {
        use crate::codec::events::testutil::{Event, Recorder};
        use crate::codec::{Accumulate, LossReason};
        init_logging();
        let mut d = super::Depacketizer::new();
        let mut buf = MarkBuf::new(64);
        buf.set_max_retained(256);
        let mut h = Recorder::unframed(Accumulate::Yes);
        push_events(
            &mut d,
            &mut buf,
            (0, 0, false),
            &small_pkt(0, 1, b"abcd"),
            &mut h,
        );
        h.take();

        // Another stream's packets.
        for _ in 0..16 {
            buf.extend(&[0u8; 32]);
            buf.advance_unparsed(buf.end());
        }

        push_events(
            &mut d,
            &mut buf,
            (1, 0, true),
            &small_pkt(4, 1, b"efgh"),
            &mut h,
        );
        assert_eq!(h.take(), [Event::Loss(LossReason::Evicted)]);
        push_events(
            &mut d,
            &mut buf,
            (2, 1, true),
            &small_pkt(0, 1, b"abcd"),
            &mut h,
        );
        assert!(matches!(
            &h.take()[..],
            [
                Event::FrameStart { .. },
                Event::Data(..),
                Event::FrameEnd { data: Some(_), .. },
            ]
        ));
    }

    /// A frame which starts before the last one ended abandons the last one.
    #[test]
    fn missing_mark() {
        use crate::codec::events::testutil::{Event, Recorder};
        use crate::codec::{Accumulate, LossReason};
        init_logging();
        let mut d = super::Depacketizer::new();
        let mut buf = MarkBuf::new(65536);
        let mut h = Recorder::unframed(Accumulate::Yes);
        push_events(
            &mut d,
            &mut buf,
            (0, 0, false),
            &small_pkt(0, 1, b"abcd"),
            &mut h,
        );
        h.take();
        push_events(
            &mut d,
            &mut buf,
            (1, 1, true),
            &small_pkt(0, 1, b"abcd"),
            &mut h,
        );
        assert!(matches!(
            &h.take()[..],
            [
                Event::Loss(LossReason::Corrupt(_)),
                Event::FrameStart { .. },
                Event::Data(..),
                Event::FrameEnd { data: Some(_), .. },
            ]
        ));
    }

    /// Corrupt data mid-frame abandons the frame; the rest of it is skipped.
    #[test]
    fn corrupt_mid_frame() {
        use crate::codec::events::testutil::{Event, Recorder};
        use crate::codec::{Accumulate, LossReason};
        init_logging();
        let mut d = super::Depacketizer::new();
        let mut buf = MarkBuf::new(65536);
        let mut h = Recorder::unframed(Accumulate::Yes);
        push_events(
            &mut d,
            &mut buf,
            (0, 0, false),
            &small_pkt(0, 1, b"abcd"),
            &mut h,
        );
        h.take();
        push_events(&mut d, &mut buf, (1, 0, false), b"short", &mut h);
        assert!(matches!(
            &h.take()[..],
            [Event::Loss(LossReason::Corrupt(_))]
        ));
        assert!(d.frame.is_none());
        push_events(
            &mut d,
            &mut buf,
            (2, 0, true),
            &small_pkt(4, 1, b"efgh"),
            &mut h,
        );
        assert_eq!(h.take(), []);
    }
}
