// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Codec-specific logic (for audio, video, and application media types).
//!
//! This has a receive side and a send side, each usable by either a client or
//! a server:
//!
//! | | receive side | send side |
//! |---|---|---|
//! | used by | client `PLAY`; server `RECORD` | server `PLAY`; client `RECORD` |
//! | converts | RTP packets → frames | frames → RTP payloads |
//! | entry point | [`Depacketizer`] | [`VideoPacketizer`], [`AudioPacketizer`] |
//! | delivers to | [`VideoHandler`], [`AudioHandler`], [`MessageHandler`] | [`PayloadSink`] |
//!
//! Parameter types such as [`VideoParameters`], and [`PayloadFormat`], are
//! shared by both. A proxy can connect the receive side to the send side; see
//! "Repacketizing" on [`VideoPacketizer`].
//!
//! The send side requires the `unstable-send` feature and is exempt from
//! semver: it may change in any release.
//!
//! Beneath the H.264 and H.265 depacketizers is a transport-independent codec
//! layer, [`h26x::NalAnalyzer`], for transports Retina doesn't handle itself
//! (such as FLV). It requires the `unstable-codec-analyzer` feature and is
//! likewise exempt from semver.

#![cfg_attr(docsrs, feature(doc_cfg))]

use std::borrow::Cow;
use std::num::NonZeroU8;
use std::num::{NonZeroU16, NonZeroU32};
use std::sync::Arc;

use crate::rtp::ReceivedPacketRef;

/// Writes an `.mp4` (more properly, ISO/IEC 14496-12 BMFF) box.
///
/// See ISO/IEC 14496-12 section 4.2. This macro reserves space for the
/// compact/32-bit size, writes the compact/32-bit type (specified in `fourcc`),
/// runs the supplied block `b` which is expected to fill the contents, and then
/// sets the length accordingly.
macro_rules! write_mp4_box {
    ($buf:expr, $fourcc:expr, $b:block) => {{
        let _: &mut Vec<u8> = $buf; // type-check.
        let pos_start = $buf.len();
        let fourcc: [u8; 4] = $fourcc;
        $buf.extend_from_slice(&[0, 0, 0, 0, fourcc[0], fourcc[1], fourcc[2], fourcc[3]]);
        let r = {
            $b;
        };
        let pos_end = $buf.len();
        let len = pos_end
            .checked_sub(pos_start)
            .expect("buf should not shrink during `write_mp4_box` block");
        let len = u32::try_from(len).expect("box size should not exceed u32::MAX");
        $buf[pos_start..pos_start + 4].copy_from_slice(&len.to_be_bytes()[..]);
        r
    }};
}

/// Overwrites a buffer with a varint length, returning the length of the length.
/// See ISO/IEC 14496-1 section 8.3.3.
fn set_iso14496_length(len: usize, data: &mut [u8]) -> usize {
    if len < 1 << 7 {
        data[0] = len as u8;
        1
    } else if len < 1 << 14 {
        data[0] = ((len & 0x7F) | 0x80) as u8;
        data[1] = (len >> 7) as u8;
        2
    } else if len < 1 << 21 {
        data[0] = ((len & 0x7F) | 0x80) as u8;
        data[1] = (((len >> 7) & 0x7F) | 0x80) as u8;
        data[2] = (len >> 14) as u8;
        3
    } else if len < 1 << 28 {
        data[0] = ((len & 0x7F) | 0x80) as u8;
        data[1] = (((len >> 7) & 0x7F) | 0x80) as u8;
        data[2] = (((len >> 14) & 0x7F) | 0x80) as u8;
        data[3] = (len >> 21) as u8;
        4
    } else {
        // BaseDescriptor sets a maximum length of 2**28 - 1.
        panic!("ISO 14496 descriptor should not exceed maximum length of 2**28 - 1")
    }
}

/// Writes a descriptor tag and length for everything appended in the supplied
/// scope. See ISO/IEC 14496-1 Table 1 for the `tag`.
macro_rules! write_mpeg4_descriptor {
    ($buf:expr, $tag:expr, $b:block) => {{
        let _: &mut Vec<u8> = $buf; // type-check.
        let _: u8 = $tag;
        let pos_start = $buf.len();

        // Overallocate room for the varint length and append the body.
        $buf.extend_from_slice(&[$tag, 0, 0, 0, 0]);
        let r = {
            $b;
        };
        let pos_end = $buf.len();

        // Then fix it afterward: write the correct varint length and move
        // the body backward. This approach seems better than requiring the
        // caller to first prepare the body in a separate allocation (and
        // awkward code ordering), or (as ffmpeg does) writing a "varint"
        // which is padded with leading 0x80 bytes.
        let len = pos_end
            .checked_sub(pos_start + 5)
            .expect("`buf` should not shrink during `write_iso14496_descriptor` block");
        let len_len =
            crate::codec::set_iso14496_length(len, &mut $buf[pos_start + 1..pos_start + 4]);
        $buf.copy_within(pos_start + 5..pos_end, pos_start + 1 + len_len);
        $buf.truncate(pos_end + len_len - 4);
        r
    }};
}

struct FmtpParser<'a> {
    params: std::str::Split<'a, char>,
}

impl<'a> FmtpParser<'a> {
    fn new(params: &'a str) -> Self {
        Self {
            params: params.split(';'),
        }
    }
}

impl<'a> Iterator for FmtpParser<'a> {
    type Item = (&'a str, &'a str);

    fn next(&mut self) -> Option<Self::Item> {
        let p = loop {
            let p = self.params.next()?.trim();
            if p.is_empty() {
                continue;
            }
            break p;
        };
        Some(p.split_once('=').unwrap_or((p, "")))
    }
}

pub mod aac;
pub(crate) mod deps;
mod error;
pub(crate) mod events;
pub(crate) mod g723;
#[cfg(any(feature = "h264", feature = "h265"))]
pub mod h26x;
pub(crate) mod jpeg;

#[cfg(feature = "h264")]
pub mod h264;

#[cfg(feature = "h265")]
#[doc(hidden)]
pub mod h265;

pub(crate) mod onvif;
pub(crate) mod opus;
#[cfg(feature = "unstable-send")]
pub(crate) mod packetize;
pub(crate) mod simple_audio;

#[cfg(test)]
mod testutil;

#[cfg(feature = "unstable-frame-deps")]
#[cfg_attr(docsrs, doc(cfg(feature = "unstable-frame-deps")))]
pub use deps::{Catchup, CatchupIndex, DecodeTracker, FrameDeps};
pub use error::{Error, ErrorKind};
pub(crate) use events::FrameBody;
pub use events::{
    Accumulate, AudioFrameRef, AudioHandler, Corruption, FormatError, Loss, LossReason,
    MessageFrameRef, MessageHandler, Position, VideoData, VideoFrameEnd, VideoFrameStart,
    VideoHandler,
};
#[cfg(feature = "unstable-send")]
pub use packetize::{
    AudioPacketizer, AudioPacketizerOptions, Payload, PayloadSink, VideoFrameInfo, VideoPacketizer,
    VideoPacketizerOptions,
};

/// Options controlling how frames are formatted.
///
/// This controls codec-specific framing (e.g. H.26x NAL unit framing, AAC
/// framing) and parameter set insertion. Each codec picks out the knobs
/// relevant to it and ignores the rest.
///
/// It's supplied wherever frame data or matching "extra data" is produced:
/// [`VideoFrameEnd::complete_frame`], [`VideoFrameEnd::visit_frame_data`],
/// [`AudioFrameRef::data`], [`VideoParameters::extra_data`], and
/// [`AudioParameters::extra_data`]. On the send side, it describes
/// the frame data supplied to [`VideoPacketizer::push_frame`], which uses
/// only the framing knobs.
///
/// Preset constants are provided for common use cases:
///
/// * [`FrameFormat::MP4`] — suitable for writing ISO BMFF / `.mp4` files.
/// * [`FrameFormat::SIMPLE`] — self-describing output (Annex B + inline
///   parameter sets for H.26x, ADTS for AAC), suitable for piping to a decoder
///   without needing to handle extra data separately.
///
/// This is `#[non_exhaustive]` so that knobs for more codecs can be added
/// later. Start from a preset and adjust it with the `with_*` methods or by
/// assigning fields:
///
/// ```
/// use retina::codec::{FrameFormat, ParameterSetInsertion};
/// const FORMAT: FrameFormat =
///     FrameFormat::SIMPLE.with_parameter_set_insertion(ParameterSetInsertion::Never);
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct FrameFormat {
    /// How to frame H.26x NAL units.
    #[cfg(any(feature = "h264", feature = "h265"))]
    pub h26x_framing: h26x::Framing,

    /// When to insert parameter sets (SPS/PPS/VPS) into frame data.
    pub parameter_set_insertion: ParameterSetInsertion,

    /// How to frame AAC audio.
    pub aac_framing: aac::Framing,
}

impl FrameFormat {
    /// Suitable for ISO BMFF / `.mp4` files: 4-byte length-prefixed NALs,
    /// no inline parameter sets (they go in the sample entry), raw AAC.
    pub const MP4: Self = Self {
        #[cfg(any(feature = "h264", feature = "h265"))]
        h26x_framing: h26x::Framing::FourByteLength,
        parameter_set_insertion: ParameterSetInsertion::Never,
        aac_framing: aac::Framing::Raw,
    };

    /// For unit tests: 4-byte length-prefixed NALs, parameter sets prepended
    /// to every key frame, raw AAC. (This was `FrameFormat::default()`
    /// before that was removed.)
    #[cfg(test)]
    pub(crate) const TEST: Self = Self {
        #[cfg(any(feature = "h264", feature = "h265"))]
        h26x_framing: h26x::Framing::FourByteLength,
        parameter_set_insertion: ParameterSetInsertion::EachKeyFrame,
        aac_framing: aac::Framing::Raw,
    };

    /// Suitable for piping to a decoder without handling extra data separately:
    /// Annex B start codes, parameter sets prepended to every key frame,
    /// ADTS-wrapped AAC.
    pub const SIMPLE: Self = Self {
        #[cfg(any(feature = "h264", feature = "h265"))]
        h26x_framing: h26x::Framing::AnnexB,
        parameter_set_insertion: ParameterSetInsertion::EachKeyFrame,
        aac_framing: aac::Framing::Adts,
    };

    /// Returns a copy with [`FrameFormat::h26x_framing`] replaced.
    #[cfg(any(feature = "h264", feature = "h265"))]
    pub const fn with_h26x_framing(mut self, h26x_framing: h26x::Framing) -> Self {
        self.h26x_framing = h26x_framing;
        self
    }

    /// Returns a copy with [`FrameFormat::parameter_set_insertion`] replaced.
    pub const fn with_parameter_set_insertion(
        mut self,
        parameter_set_insertion: ParameterSetInsertion,
    ) -> Self {
        self.parameter_set_insertion = parameter_set_insertion;
        self
    }

    /// Returns a copy with [`FrameFormat::aac_framing`] replaced.
    pub const fn with_aac_framing(mut self, aac_framing: aac::Framing) -> Self {
        self.aac_framing = aac_framing;
        self
    }
}

/// When to insert parameter sets (SPS/PPS for H.264; VPS/SPS/PPS for H.265)
/// in-band.
///
/// This is used in two places:
///
/// *   [`FrameFormat::parameter_set_insertion`]: when a depacketizer prepends
///     parameter sets to the frame data it produces, as with
///     [`VideoFrameEnd::complete_frame`].
/// *   [`VideoPacketizerOptions::parameter_set_insertion`]: when a packetizer sends
///     parameter sets in the RTP stream, before a frame's own codec units.
///
/// Either way, they're also available out of band via [`VideoParameters`]
/// (and, for an RTP stream, the SDP; see [`VideoPacketizer::payload_format`]).
///
/// Parameters change only at random access points (key frames). A
/// depacketizer reports frames which follow a mid-GOP change as lost, with
/// [`LossReason::ParametersChangedMidGop`], until the next random access
/// point presents it; a packetizer drops them.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum ParameterSetInsertion {
    /// Before each random access point (key frame), every parameter set in
    /// its [`VideoParameters`]. Default.
    ///
    /// The result is self-contained: a decoder can start at any random
    /// access point without out-of-band parameters, and recovers at the next
    /// one if it lost a parameter set. A depacketizer also inserts them
    /// before the first frame with parameters, if that isn't a random access
    /// point.
    #[default]
    EachKeyFrame,

    /// Never. The parameters travel out of band: in an `avc1`/`hvc1` sample
    /// entry, a WebCodecs `description`, or SDP.
    ///
    /// A packetizer should use this only if the parameters can't change, or
    /// the application describes the stream again when they do. RTP has no
    /// other way to tell existing receivers of a change.
    Never,
}

/// Reference to parameters which describe a stream.
///
/// On the receive side, parameters are often, but not always, available from
/// the SDP media description before any packets arrive: a depacketizer
/// starts with them (e.g. via [`Depacketizer::parameters`] on one from
/// [`crate::client::Stream::new_depacketizer`] after `DESCRIBE`). They should
/// always be available from the depacketizer after the first frame. On the send side, the caller
/// supplies them; see [`VideoPacketizer::set_parameters`].
///
/// Video streams' parameters may change mid-stream, at a random access
/// point; if so, the frame which changed them will have
/// [`VideoFrameEnd::has_new_parameters`] set, and [`VideoFrameEnd::parameters`]
/// and [`Depacketizer::parameters`] will return the new value.
///
/// Currently audio and message streams' parameters never change mid-stream.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum ParametersRef<'a> {
    Video(&'a VideoParameters),
    Audio(&'a AudioParameters),
    Message(&'a MessageParameters),
}

/// Parameters which describe a video stream.
///
/// On the receive side, a video stream's parameters are often, but not always,
/// available from the SDP media description before any packets arrive: a
/// depacketizer starts with them (see [`ParametersRef`]). They should always
/// be available from the depacketizer after the first frame. On the send
/// side, the caller supplies them; see [`VideoPacketizer::set_parameters`].
///
/// Video streams' parameters may change mid-stream, at a random access
/// point; if so, the frame which changed them will have
/// [`VideoFrameEnd::has_new_parameters`] set, and [`VideoFrameEnd::parameters`]
/// and [`VideoDepacketizer::parameters`] will return the new value.
///
/// This is a reference-counted handle: cloning it is cheap, and clones
/// compare equal without comparing contents.
#[derive(Clone)]
pub struct VideoParameters(Arc<VideoParametersInner>);

#[derive(PartialEq, Eq, Hash)]
struct VideoParametersInner {
    all_pixel_dimensions: AllPixelDimensions,
    rfc6381_codec: Box<str>,
    pixel_aspect_ratio: Option<(u32, u32)>,
    frame_rate: Option<(u32, u32)>,

    /// The codec, for internal use in sample entry construction.
    ///
    /// This is more straightforward than reparsing the RFC 6381 codec string.
    codec: VideoCodec,

    /// For H.264/H.265, the `AVCDecoderConfigurationRecord` or
    /// `HEVCDecoderConfigurationRecord`. Empty for other codecs.
    decoder_config_record: Box<[u8]>,

    /// For H.264/H.265, the parameter sets with Annex B start codes. Empty for other codecs.
    annex_b_parameter_sets: Box<[u8]>,

    /// For H.264 and H.265, each parameter set's raw NAL unit, as a range of
    /// `annex_b_parameter_sets`, in the order they're inserted in-band: (for
    /// H.265) VPS, then SPS, then PPS. Empty for other codecs.
    parameter_sets: Box<[std::ops::Range<u32>]>,
}

impl PartialEq for VideoParameters {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0) || self.0 == other.0
    }
}

impl Eq for VideoParameters {}

impl std::hash::Hash for VideoParameters {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.hash(state)
    }
}

/// Public for fuzz testing.
#[doc(hidden)]
#[derive(Copy, Clone, PartialEq, Eq, Hash)]
pub struct AllPixelDimensions {
    pub display: (u16, u16),
    pub coded: (u16, u16),
}

impl VideoParameters {
    /// Returns parameters with the given fields. `parameter_sets` are raw NAL
    /// units, in insertion order; see [`VideoParameters::parameter_sets`].
    pub(crate) fn new(
        codec: VideoCodec,
        rfc6381_codec: String,
        all_pixel_dimensions: AllPixelDimensions,
        pixel_aspect_ratio: Option<(u32, u32)>,
        frame_rate: Option<(u32, u32)>,
        decoder_config_record: &[u8],
        parameter_sets: &[&[u8]],
    ) -> Self {
        const START_CODE: [u8; 4] = [0, 0, 0, 1];
        let mut annex_b = Vec::with_capacity(
            parameter_sets
                .iter()
                .map(|s| START_CODE.len() + s.len())
                .sum(),
        );
        let mut ranges = Vec::with_capacity(parameter_sets.len());
        for set in parameter_sets {
            annex_b.extend_from_slice(&START_CODE);
            let start = u32::try_from(annex_b.len()).expect("parameter sets fit in u32");
            annex_b.extend_from_slice(set);
            let end = u32::try_from(annex_b.len()).expect("parameter sets fit in u32");
            ranges.push(start..end);
        }
        Self(Arc::new(VideoParametersInner {
            all_pixel_dimensions,
            rfc6381_codec: rfc6381_codec.into_boxed_str(),
            pixel_aspect_ratio,
            frame_rate,
            codec,
            decoder_config_record: decoder_config_record.into(),
            annex_b_parameter_sets: annex_b.into_boxed_slice(),
            parameter_sets: ranges.into_boxed_slice(),
        }))
    }

    /// Returns parameters for the given H.264 parameter sets.
    ///
    /// It's sometimes useful to "fix" a video source's parameters, e.g.:
    ///
    /// * adding missing pixel aspect ratio information to the SPS VUI so that
    ///   anamorphic video is displayed at the correct aspect ratio.
    /// * adding missing bitstream restrictions such as `num_reorder_frames = 0`
    ///   that significantly reduce decode latency.
    /// * removing garbage after the RBSP trailing bits.
    ///
    /// Retina currently does not support directly making these changes itself, but
    /// callers can use e.g. [`h264_reader`](https://crates.io/crates/h264_reader)
    /// to rewrite the SPS, then use Retina's logic to repackage the parameters into
    /// a [`VideoParameters`]. Pass these to
    /// [`VideoFrameStart::set_parameters`] or
    /// [`VideoPacketizer::set_parameters`].
    ///
    /// Each set is a raw NAL unit, as in [`VideoParameters::parameter_sets`]:
    /// it includes its NAL header, with no start code or length prefix. They
    /// may be in any order. They must be exactly one SPS and one or more PPSs
    /// referring to it, with distinct ids: the sets in effect for a stream
    /// while that SPS is active.
    ///
    /// Returns an error if the sets are invalid.
    #[cfg(feature = "h264")]
    pub fn from_h264_parameter_sets<'a>(
        sets: impl IntoIterator<Item = &'a [u8]>,
    ) -> Result<Self, Error> {
        h26x::Codec::H264.parameters_from_unordered_sets(sets)
    }

    /// Returns parameters for the given H.265 parameter sets.
    ///
    /// As in [`VideoParameters::from_h264_parameter_sets`], plus exactly one
    /// VPS, the one the SPS refers to.
    #[cfg(feature = "h265")]
    pub fn from_h265_parameter_sets<'a>(
        sets: impl IntoIterator<Item = &'a [u8]>,
    ) -> Result<Self, Error> {
        h26x::Codec::H265.parameters_from_unordered_sets(sets)
    }

    /// Returns a codec description in
    /// [RFC-6381](https://tools.ietf.org/html/rfc6381) form, eg `avc1.4D401E`.
    // TODO: use https://github.com/dholroyd/rfc6381-codec crate once published?
    pub fn rfc6381_codec(&self) -> &str {
        &self.0.rfc6381_codec
    }

    /// Returns a builder for an `.mp4` `VideoSampleEntry` box (as defined in
    /// ISO/IEC 14496-12).
    pub fn mp4_sample_entry(&self) -> VideoSampleEntryBuilder<'_> {
        VideoSampleEntryBuilder {
            params: self,
            aspect_ratio_override: None,
        }
    }

    /// Returns the *cropped* dimensions of the video frame in pixels, as `(width, height)`.
    /// These are sometimes called the display dimensions, although they do not take the
    /// pixel aspect ratio into account.
    ///
    /// See also [`coded_pixel_dimensions`](Self::coded_pixel_dimensions).
    pub fn pixel_dimensions(&self) -> (u32, u32) {
        let (width, height) = self.0.all_pixel_dimensions.display;
        (width.into(), height.into())
    }

    /// Returns the *coded* dimensions of the video frame in pixels, as `(width, height)`.
    ///
    /// See [`pixel_dimensions`](Self::pixel_dimensions) for the more commonly
    /// needed *display* dimensions. The coded dimensions are useful to put
    /// inside a [WebCodecs `VideoDecoderConfig`](https://www.w3.org/TR/webcodecs/#dom-videodecoderconfig-codedwidth);
    /// Safari appears to require them.
    ///
    /// # What are coded dimensions?
    ///
    /// Video codecs aren't designed for arbitrary pixels dimensions. H.264 dimensions
    /// for example must be specified in "macroblocks" of 16x16 pixels. So an encoder
    /// will round say a 30x30 input video up to a coded size of 32x32, perhaps with
    /// an extra 2 black pixels in each dimension. A decoder will crop the 32x32 video
    /// back to a display size of 30x30.
    pub fn coded_pixel_dimensions(&self) -> (u32, u32) {
        let (width, height) = self.0.all_pixel_dimensions.coded;
        (width.into(), height.into())
    }

    /// Returns the displayed size of a pixel, if known, as a dimensionless ratio `(h_spacing, v_spacing)`.
    /// This is as specified in [ISO/IEC 14496-12:2015](https://standards.iso.org/ittf/PubliclyAvailableStandards/c068960_ISO_IEC_14496-12_2015.zip])
    /// section 12.1.4.
    ///
    /// It's common for IP cameras to use [anamorphic](https://en.wikipedia.org/wiki/Anamorphic_format) sub streams.
    /// Eg a 16x9 camera may export the same video source as a 1920x1080 "main"
    /// stream and a 704x480 "sub" stream, without cropping. The former has a
    /// pixel aspect ratio of `(1, 1)` while the latter has a pixel aspect ratio
    /// of `(40, 33)`.
    pub fn pixel_aspect_ratio(&self) -> Option<(u32, u32)> {
        self.0.pixel_aspect_ratio
    }

    /// Returns the maximum frame rate in seconds as `(numerator, denominator)`,
    /// if known.
    ///
    /// May not be minimized, and may not be in terms of the clock rate. Eg 15
    /// frames per second might be returned as `(1, 15)` or `(6000, 90000)`. The
    /// standard NTSC framerate (roughly 29.97 fps) might be returned as
    /// `(1001, 30000)`.
    ///
    /// TODO: maybe return in clock rate units instead?
    /// TODO: expose fixed vs max distinction (see H.264 fixed_frame_rate_flag).
    pub fn frame_rate(&self) -> Option<(u32, u32)> {
        self.0.frame_rate
    }

    /// Returns the parameter sets, as raw NAL units.
    ///
    /// For H.264, these are the active SPS and every PPS referring to it; for
    /// H.265, the active VPS and SPS and every PPS referring to it. A stream
    /// may have several PPSs (with distinct ids), each picture choosing one;
    /// a decoder needs them all. Each includes its NAL header, with no start
    /// code or length prefix. They're in the order a packetizer or
    /// depacketizer inserts them in-band: (VPS,) SPS, then PPSs in id order.
    /// Other codecs have none.
    ///
    /// Look at each NAL header to find the type rather than relying on
    /// position. To insert the parameter sets in-band yourself,
    /// [`VideoParameters::extra_data`] with [`h26x::Framing::AnnexB`] returns
    /// them already framed.
    ///
    /// Any data following an SPS's `rbsp_trailing_bits`, or an H.265 PPS's,
    /// is dropped. Some cameras send such data, varying it from one
    /// repetition of a set to the next; dropping it means those repetitions
    /// aren't parameter changes. (An H.264 PPS's syntax gives trailing data
    /// meaning, and an H.265 VPS isn't parsed, so they're kept as is.)
    pub fn parameter_sets(&self) -> impl Iterator<Item = &[u8]> {
        self.0.parameter_sets.iter().map(|r| {
            &self.0.annex_b_parameter_sets[crate::to_usize(r.start)..crate::to_usize(r.end)]
        })
    }

    /// Returns the codec-specific "extra data" to feed to a decoder (such as
    /// FFmpeg) alongside frames in the given format.
    ///
    /// For H.264 and H.265, this depends on [`FrameFormat::h26x_framing`]:
    ///
    /// * [`h26x::Framing::FourByteLength`]: an `AVCDecoderConfigurationRecord` or
    ///   `HEVCDecoderConfigurationRecord`, as in ISO/IEC 14496-15.
    /// * [`h26x::Framing::AnnexB`]: the parameter sets, each preceded by an
    ///   Annex B start code.
    pub fn extra_data(&self, format: FrameFormat) -> &[u8] {
        #[cfg(any(feature = "h264", feature = "h265"))]
        if format.h26x_framing == h26x::Framing::AnnexB {
            return &self.0.annex_b_parameter_sets;
        }
        let _ = format;
        &self.0.decoder_config_record
    }

    /// Returns the RTP payload format for sending a stream with these
    /// parameters, as a [`VideoPacketizer`] would, or `None` if Retina can't
    /// packetize this codec.
    ///
    /// Currently H.264 and H.265 are supported.
    #[cfg(feature = "unstable-send")]
    pub fn payload_format(&self) -> Option<PayloadFormat> {
        packetize::payload_format(self)
    }
}

impl std::fmt::Debug for VideoParameters {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("VideoParameters")
            .field("rfc6381_codec", &self.0.rfc6381_codec)
            .field("pixel_dimensions", &self.0.all_pixel_dimensions.display)
            .field("coded_pixel_dimensions", &self.0.all_pixel_dimensions.coded)
            .field("pixel_aspect_ratio", &self.0.pixel_aspect_ratio)
            .field("frame_rate", &self.0.frame_rate)
            .field(
                "decoder_config_record",
                &crate::hex::LimitedHex::new(&self.0.decoder_config_record, 256),
            )
            .finish()
    }
}

/// The codec of a [`VideoParameters`].
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum VideoCodec {
    #[cfg(feature = "h264")]
    H264,
    #[cfg(feature = "h265")]
    H265,
    Jpeg,
}

impl VideoCodec {
    fn visual_sample_entry_box_type(self) -> [u8; 4] {
        match self {
            #[cfg(feature = "h264")]
            VideoCodec::H264 => *b"avc1",
            #[cfg(feature = "h265")]
            VideoCodec::H265 => *b"hvc1",
            VideoCodec::Jpeg => *b"mp4v",
        }
    }
}

impl VideoParameters {
    /// Returns true if these parameters are for `codec`.
    #[cfg(any(feature = "h264", feature = "h265"))]
    pub(crate) fn is_for(&self, codec: VideoCodec) -> bool {
        self.0.codec == codec
    }
}

pub struct VideoSampleEntryBuilder<'p> {
    params: &'p VideoParameters,
    aspect_ratio_override: Option<(u16, u16)>,
}

impl VideoSampleEntryBuilder<'_> {
    /// Overrides the codec-level pixel aspect ratio via a `pasp` box.
    #[inline]
    pub fn with_aspect_ratio(self, aspect_ratio: (u16, u16)) -> Self {
        Self {
            aspect_ratio_override: Some(aspect_ratio),
            ..self
        }
    }

    /// Builds the `.mp4` `VisualSampleEntry` box, if possible.
    pub fn build(self) -> Result<Vec<u8>, Error> {
        let mut buf = Vec::new();
        write_mp4_box!(
            &mut buf,
            self.params.0.codec.visual_sample_entry_box_type(),
            {
                // SampleEntry, section 8.5.2.2.
                buf.extend_from_slice(&0u32.to_be_bytes()[..]); // pre_defined + reserved
                buf.extend_from_slice(&1u32.to_be_bytes()[..]); // data_reference_index = 1

                // VisualSampleEntry, section 12.1.3.2.
                buf.extend_from_slice(&[0; 16]);
                buf.extend_from_slice(
                    &self.params.0.all_pixel_dimensions.display.0.to_be_bytes()[..],
                );
                buf.extend_from_slice(
                    &self.params.0.all_pixel_dimensions.display.1.to_be_bytes()[..],
                );
                buf.extend_from_slice(&[
                    0x00, 0x48, 0x00, 0x00, // horizresolution
                    0x00, 0x48, 0x00, 0x00, // vertresolution
                    0x00, 0x00, 0x00, 0x00, // reserved
                    0x00, 0x01, // frame count
                    0x00, 0x00, 0x00, 0x00, // compressorname
                    0x00, 0x00, 0x00, 0x00, //
                    0x00, 0x00, 0x00, 0x00, //
                    0x00, 0x00, 0x00, 0x00, //
                    0x00, 0x00, 0x00, 0x00, //
                    0x00, 0x00, 0x00, 0x00, //
                    0x00, 0x00, 0x00, 0x00, //
                    0x00, 0x00, 0x00, 0x00, //
                    0x00, 0x18, 0xff, 0xff, // depth + pre_defined
                ]);

                // Codec-specific portion.
                match self.params.0.codec {
                    #[cfg(feature = "h264")]
                    VideoCodec::H264 => {
                        write_mp4_box!(&mut buf, *b"avcC", {
                            buf.extend_from_slice(&self.params.0.decoder_config_record);
                        });
                    }
                    #[cfg(feature = "h265")]
                    VideoCodec::H265 => {
                        write_mp4_box!(&mut buf, *b"hvcC", {
                            buf.extend_from_slice(&self.params.0.decoder_config_record);
                        });
                    }
                    VideoCodec::Jpeg => {
                        jpeg::append_esds(&mut buf);
                    }
                }

                // pasp box, if requested.
                if let Some(aspect_ratio) = self.aspect_ratio_override {
                    write_mp4_box!(&mut buf, *b"pasp", {
                        buf.extend_from_slice(&u32::from(aspect_ratio.0).to_be_bytes()[..]);
                        buf.extend_from_slice(&u32::from(aspect_ratio.1).to_be_bytes()[..]);
                    });
                }
            }
        );
        Ok(buf)
    }
}

/// Parameters which describe an audio stream.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct AudioParameters {
    rfc6381_codec: Option<String>,
    frame_length: Option<NonZeroU32>,
    clock_rate: u32,
    channels: NonZeroU16,
    extra_data: Vec<u8>,
    codec: AudioParametersCodec,
}

impl std::fmt::Debug for AudioParameters {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("AudioParameters")
            .field("rfc6381_codec", &self.rfc6381_codec)
            .field("frame_length", &self.frame_length)
            .field(
                "extra_data",
                &crate::hex::LimitedHex::new(&self.extra_data, 256),
            )
            .finish()
    }
}

impl AudioParameters {
    /// Returns parameters for the given raw AAC `AudioSpecificConfig` (ISO/IEC
    /// 14496-3 section 1.6.2.1), as carried by transports Retina doesn't
    /// handle itself (such as an FLV AAC sequence header).
    ///
    /// Frames for these parameters are raw access units, as with
    /// [`aac::Framing::Raw`].
    ///
    /// Returns an error if the config is invalid or unsupported.
    pub fn from_aac_config(raw: &[u8]) -> Result<Self, Error> {
        aac::parameters_from_config(raw)
    }

    pub fn rfc6381_codec(&self) -> Option<&str> {
        self.rfc6381_codec.as_deref()
    }

    /// The length of each frame (in clock_rate units), if fixed.
    pub fn frame_length(&self) -> Option<NonZeroU32> {
        self.frame_length
    }

    pub fn clock_rate(&self) -> u32 {
        self.clock_rate
    }

    /// Returns the number of audio channels.
    ///
    /// This can be passed to a [WebCodecs `AudioDecoderConfig.numberOfChannels`](https://www.w3.org/TR/webcodecs/#dom-audiodecoderconfig-numberofchannels).
    pub fn channels(&self) -> NonZeroU16 {
        self.channels
    }

    /// Returns the codec-specific "extra data" to feed to a decoder alongside
    /// frames in the given format.
    ///
    /// For AAC, this depends on [`FrameFormat::aac_framing`]:
    ///
    /// * [`aac::Framing::Raw`]: the `AudioSpecificConfig`, as in ISO/IEC 14496-3.
    /// * [`aac::Framing::Adts`]: empty. ADTS frames are self-describing, and a
    ///   decoder given an `AudioSpecificConfig` would expect raw frames.
    pub fn extra_data(&self, format: FrameFormat) -> &[u8] {
        match (&self.codec, format.aac_framing) {
            (AudioParametersCodec::Aac { .. }, aac::Framing::Adts) => &[],
            _ => &self.extra_data,
        }
    }

    /// Returns a builder for an `.mp4` `AudioSampleEntry` box (as defined in ISO/IEC 14496-12).
    pub fn mp4_sample_entry(&self) -> AudioSampleEntryBuilder<'_> {
        AudioSampleEntryBuilder { params: self }
    }

    /// Returns the RTP payload format for sending a stream with these
    /// parameters, as an [`AudioPacketizer`] would, or `None` if Retina can't
    /// packetize this codec.
    ///
    /// Currently AAC is supported.
    #[cfg(feature = "unstable-send")]
    pub fn payload_format(&self) -> Option<PayloadFormat> {
        packetize::audio_payload_format(self)
    }
}

/// Holds codec-specific data needed from the `AudioParameters`.
#[derive(Clone, PartialEq, Eq, Hash)]
enum AudioParametersCodec {
    Aac { channels_config_id: NonZeroU8 },
    Other,
}

pub struct AudioSampleEntryBuilder<'p> {
    params: &'p AudioParameters,
}

impl AudioSampleEntryBuilder<'_> {
    /// Builds the `.mp4` `AudioSampleEntry` box, if possible.
    ///
    /// Not all codecs can be placed into a `.mp4` file, and even for supported codecs there
    /// may be unsupported edge cases.
    pub fn build(self) -> Result<Vec<u8>, Error> {
        match self.params.codec {
            AudioParametersCodec::Aac { channels_config_id } => aac::make_sample_entry(
                channels_config_id,
                self.params.clock_rate,
                &self.params.extra_data,
            ),
            AudioParametersCodec::Other => {
                Err(Error::unsupported("unsupported audio codec for mp4"))
            }
        }
    }
}

/// Parameters which describe a message stream, for `application` media types.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct MessageParameters(onvif::CompressionType);

/// Returns the loss to report before a packet with the given continuity, if any.
fn packet_loss_reason(continuity: crate::rtp::Continuity) -> Option<LossReason> {
    match continuity {
        crate::rtp::Continuity::Contiguous => None,
        crate::rtp::Continuity::Lost(n) => Some(LossReason::PacketLoss { packets: n.get() }),
        crate::rtp::Continuity::Discontinuity => Some(LossReason::Discontinuity),
    }
}

/// Reports packet loss before a packet is pushed, as all depacketizers do.
///
/// The H.264 and H.265 depacketizers do this themselves, via their analyzers.
fn report_packet_loss<Ctx>(pkt: &ReceivedPacketRef<'_, Ctx>, loss: impl FnOnce(&Loss<'_, Ctx>)) {
    if let Some(reason) = packet_loss_reason(pkt.meta.continuity) {
        loss(&Loss {
            ctx: &pkt.meta.ctx,
            reason,
        });
    }
}

/// Reports corrupt data found in a packet.
fn report_corrupt<Ctx>(
    pkt: &ReceivedPacketRef<'_, Ctx>,
    description: String,
    loss: impl FnOnce(&Loss<'_, Ctx>),
) {
    loss(&Loss {
        ctx: &pkt.meta.ctx,
        reason: LossReason::Corrupt(Corruption::new(description)),
    });
}

/// Skips packets of another payload type, for
/// [`VideoDepacketizer::with_payload_type`] and its audio and message
/// counterparts.
#[derive(Copy, Clone, Debug, Default)]
struct PayloadTypeFilter {
    /// The payload type to depacketize, if set.
    payload_type: Option<u8>,

    /// What was lost before or among the packets skipped since the last one
    /// depacketized, to report with the next.
    skipped: crate::rtp::Continuity,
}

impl PayloadTypeFilter {
    /// Calls `push` with `pkt` unless it should be skipped. A packet
    /// following skipped ones carries their loss.
    fn push<'a, Ctx: Clone>(
        &mut self,
        pkt: &ReceivedPacketRef<'a, Ctx>,
        push: impl FnOnce(&ReceivedPacketRef<'a, Ctx>),
    ) {
        if self
            .payload_type
            .is_some_and(|pt| pkt.meta.payload_type != pt)
        {
            self.skipped = self.skipped.then(pkt.meta.continuity);
            return;
        }
        if self.skipped.is_contiguous() {
            return push(pkt);
        }
        let continuity = std::mem::take(&mut self.skipped).then(pkt.meta.continuity);
        push(&pkt.with_continuity(continuity))
    }
}

/// Turns RTP packets into video frames, delivering them to a [`VideoHandler`].
///
/// This is a sans-I/O interface: it's up to the caller to receive packets
/// (e.g. from a [`crate::client`] session, a network capture, or a file)
/// into a [`crate::buf::MarkBuf`] and supply them via
/// [`VideoDepacketizer::push`].
///
/// `Ctx` is a caller-chosen packet context type; see [`VideoHandler`].
#[derive(Debug)]
pub struct VideoDepacketizer<Ctx> {
    inner: VideoInner<Ctx>,
    filter: PayloadTypeFilter,

    /// For JPEG; the H.264 and H.265 analyzers track their own. Boxed as
    /// it's large and most video streams don't use it.
    decodability: Box<DecodabilityState>,
}

/// State for [`DecodabilityTracker`], kept between calls.
#[derive(Copy, Clone, Debug)]
pub(crate) struct DecodabilityState {
    current: Decodability,

    deps: deps::DepsState,

    /// The decodability state before the in-progress frame, if any, so that
    /// `frame_end` can redo `frame_start`'s update with authoritative values.
    before_frame: Option<Decodability>,
}

impl DecodabilityState {
    /// See [`VideoDepacketizer::with_first_seq`].
    pub(crate) fn set_first_seq(&mut self, first_seq: u64) {
        self.deps = deps::DepsState::with_first_seq(first_seq);
    }
}

impl Default for DecodabilityState {
    fn default() -> Self {
        Self {
            current: Decodability {
                tainted: true,
                rasl_decodable: false,
            },
            deps: deps::DepsState::default(),
            before_frame: None,
        }
    }
}

/// State for computing [`VideoFrameEnd::is_usable`].
#[derive(Copy, Clone, Debug)]
struct Decodability {
    /// True if data has been lost since the last random access point.
    tainted: bool,

    /// True if the last random access point was reached with no data lost
    /// since the one before it, and has no broken link, so its RASL pictures'
    /// references are intact.
    rasl_decodable: bool,
}

impl Decodability {
    /// Updates the state for a frame, returning whether the frame is decodable.
    fn update(
        &mut self,
        is_random_access_point: bool,
        is_rasl: bool,
        breaks_link: bool,
        missing_prefix: bool,
    ) -> bool {
        if missing_prefix {
            // Loss taints until the next *complete* random access point.
            self.tainted = true;
            return false;
        }
        if is_random_access_point {
            self.rasl_decodable = !self.tainted && !breaks_link;
            self.tainted = false;
        }
        !self.tainted && (!is_rasl || self.rasl_decodable)
    }
}

/// Wraps a [`VideoHandler`] to track [`VideoFrameEnd::is_usable`].
pub(crate) struct DecodabilityTracker<'a, H: ?Sized> {
    pub(crate) state: &'a mut DecodabilityState,
    pub(crate) inner: &'a mut H,
}

impl<Ctx, H: VideoHandler<Ctx> + ?Sized> VideoHandler<Ctx> for DecodabilityTracker<'_, H> {
    fn frame_start(&mut self, frame_start: &mut VideoFrameStart<'_, Ctx>) -> Accumulate {
        self.state.before_frame = Some(self.state.current);
        frame_start.is_usable = self.state.current.update(
            frame_start.is_random_access_point,
            frame_start.is_rasl,
            frame_start.breaks_link,
            frame_start.missing_prefix,
        );
        frame_start.deps = self.state.deps.start(&deps::FrameFacts {
            is_random_access_point: frame_start.is_random_access_point,
            is_disposable: frame_start.is_disposable,
            is_rasl: frame_start.is_rasl,
            breaks_link: frame_start.breaks_link,
            missing_prefix: frame_start.missing_prefix,
            temporal_id: frame_start.temporal_id,
            pic_refs: frame_start.pic_refs,
        });
        self.inner.frame_start(frame_start)
    }

    #[inline]
    fn data(&mut self, data: &VideoData<'_>) {
        self.inner.data(data)
    }

    fn frame_end(&mut self, frame_end: &mut VideoFrameEnd<'_, Ctx>) {
        if let Some(before) = self.state.before_frame.take() {
            self.state.current = before;
        }
        frame_end.is_usable = self.state.current.update(
            frame_end.is_random_access_point,
            frame_end.is_rasl,
            frame_end.breaks_link,
            frame_end.missing_prefix,
        );
        frame_end.deps = self.state.deps.end(&deps::FrameFacts {
            is_random_access_point: frame_end.is_random_access_point,
            is_disposable: frame_end.is_disposable,
            is_rasl: frame_end.is_rasl,
            breaks_link: frame_end.breaks_link,
            missing_prefix: frame_end.missing_prefix,
            temporal_id: frame_end.temporal_id,
            pic_refs: frame_end.pic_refs,
        });
        self.inner.frame_end(frame_end)
    }

    fn loss(&mut self, loss: &Loss<'_, Ctx>) {
        // Loss within a frame abandons it.
        self.state.before_frame = None;
        self.state.current.tainted = true;
        self.state.deps.loss();
        self.inner.loss(loss)
    }
}

#[derive(Debug)]
enum VideoInner<Ctx> {
    #[cfg(feature = "h264")]
    H264(Box<h264::Depacketizer<Ctx>>),
    #[cfg(feature = "h265")]
    H265(Box<h265::Depacketizer<Ctx>>),
    Jpeg(Box<jpeg::Depacketizer<Ctx>>),
}

impl<Ctx: Clone> VideoDepacketizer<Ctx> {
    /// Creates a depacketizer for the given video RTP payload format.
    ///
    /// The encoding name is matched case-insensitively. The media type isn't
    /// checked; [`Depacketizer::new`] chooses a depacketizer by it.
    ///
    /// Returns an [`ErrorKind::Unsupported`] error if Retina doesn't handle the
    /// format, or an [`ErrorKind::Invalid`] error if the parameters are
    /// malformed. Either way, the stream can't be depacketized.
    pub fn new(format: &PayloadFormat) -> Result<Self, Error> {
        Self::new_inner(
            &format.encoding_name.to_ascii_lowercase(),
            format.clock_rate,
            format.fmtp.as_deref(),
        )
    }

    #[cfg_attr(not(any(feature = "h264", feature = "h265")), allow(unused_variables))]
    fn new_inner(
        encoding_name: &str,
        clock_rate: u32,
        format_specific_params: Option<&str>,
    ) -> Result<Self, Error> {
        let inner = match encoding_name {
            #[cfg(feature = "h264")]
            "h264" => VideoInner::H264(Box::new(h264::Depacketizer::new(
                clock_rate,
                format_specific_params,
            )?)),
            #[cfg(feature = "h265")]
            "h265" => VideoInner::H265(Box::new(h265::Depacketizer::new(
                clock_rate,
                format_specific_params,
            )?)),
            #[cfg(not(feature = "h264"))]
            "h264" => {
                return Err(Error::unsupported(
                    "H.264 depacketization requires the `h264` feature",
                ));
            }
            #[cfg(not(feature = "h265"))]
            "h265" => {
                return Err(Error::unsupported(
                    "H.265 depacketization requires the `h265` feature",
                ));
            }
            "jpeg" => VideoInner::Jpeg(Box::default()),
            _ => {
                return Err(Error::unsupported(format!(
                    "no video depacketizer for encoding_name {encoding_name}"
                )));
            }
        };
        Ok(Self {
            inner,
            filter: PayloadTypeFilter::default(),
            decodability: Box::default(),
        })
    }

    /// Depacketizes only packets with RTP payload type `payload_type`,
    /// skipping others, such as those of a stream's other formats (e.g. RFC
    /// 3389 comfort noise or RFC 4733 telephone events alongside audio).
    ///
    /// [`crate::client::Stream::new_depacketizer`] sets this to the
    /// default format's payload type. By default, every packet is
    /// depacketized.
    ///
    /// Skipped packets aren't loss; loss reported on them is reported with
    /// the next packet depacketized.
    #[must_use]
    pub fn with_payload_type(mut self, payload_type: u8) -> Self {
        self.filter.payload_type = Some(payload_type);
        self
    }

    pub_if_unstable_frame_deps! {
        /// Numbers frames' [`deps::FrameDeps::seq`] from `first_seq`, rather
        /// than from the default of 1.
        ///
        /// `first_seq` is the lowest seq the depacketizer assigns: its
        /// initial loss placeholder, which frames before the first random
        /// access point reference. Frames are numbered after it.
        ///
        /// Use this when the depacketizer replaces another, as when
        /// reconnecting, so that frames from both share one numbering. Pass
        /// one more than the highest seq the application saw from the
        /// previous depacketizer. Then the new frames can't seem to
        /// reference the old ones, and a [`deps::DecodeTracker`] or
        /// [`deps::CatchupIndex`] can follow the switch with no reset. Frames
        /// before the new depacketizer's first random access point are
        /// undecodable, as they should be.
        ///
        /// # Panics
        ///
        /// If `first_seq` is 0, which means unset.
        #[must_use]
        pub fn with_first_seq(mut self, first_seq: u64) -> Self {
            match &mut self.inner {
                #[cfg(feature = "h264")]
                VideoInner::H264(d) => d.set_first_seq(first_seq),
                #[cfg(feature = "h265")]
                VideoInner::H265(d) => d.set_first_seq(first_seq),
                VideoInner::Jpeg(_) => {}
            }
            self.decodability.set_first_seq(first_seq);
            self
        }
    }

    #[doc(hidden)]
    pub fn check_invariants(&self) {
        match &self.inner {
            #[cfg(feature = "h264")]
            VideoInner::H264(d) => d.check_invariants(),
            #[cfg(feature = "h265")]
            VideoInner::H265(d) => d.check_invariants(),
            VideoInner::Jpeg(_) => {}
        }
    }

    /// Limits the bytes retained for an in-progress frame.
    ///
    /// When a frame grows beyond this, the depacketizer discards it, reports
    /// [`LossReason::TooLarge`] to [`VideoHandler::loss`], and skips the rest
    /// of it, resynchronizing at the next frame boundary.
    ///
    /// This counts RTP payload bytes the depacketizer retains in the
    /// [`crate::buf::MarkBuf`]. That's the whole frame if the handler returns
    /// [`Accumulate::Yes`] from [`VideoHandler::frame_start`]. With
    /// [`Accumulate::No`], it's the data before `frame_start`, plus at most
    /// about a packet after it, so only that part is limited. For H.264 and
    /// H.265, the data before `frame_start` includes parameter sets and SEI.
    /// JPEG calls `frame_start` on a frame's first packet and with
    /// `Accumulate::No` retains nothing, so it isn't limited at all.
    ///
    /// There's no limit by default. A [`crate::buf::MarkBuf`] limit set via
    /// [`crate::buf::MarkBuf::set_max_retained`] bounds memory regardless.
    pub fn set_max_frame_bytes(&mut self, max_frame_bytes: usize) {
        match &mut self.inner {
            #[cfg(feature = "h264")]
            VideoInner::H264(d) => d.set_max_frame_bytes(max_frame_bytes),
            #[cfg(feature = "h265")]
            VideoInner::H265(d) => d.set_max_frame_bytes(max_frame_bytes),
            VideoInner::Jpeg(d) => d.set_max_frame_bytes(max_frame_bytes),
        }
    }

    /// Returns the current parameters, if known.
    ///
    /// These may change as frames arrive; see
    /// [`VideoFrameEnd::has_new_parameters`].
    pub fn parameters(&self) -> Option<&VideoParameters> {
        match &self.inner {
            #[cfg(feature = "h264")]
            VideoInner::H264(d) => d.parameters(),
            #[cfg(feature = "h265")]
            VideoInner::H265(d) => d.parameters(),
            VideoInner::Jpeg(d) => d.parameters(),
        }
    }

    /// Supplies a new packet, delivering any resulting events to `handler`.
    ///
    /// This never fails: lost packets and corrupt data are reported via
    /// [`VideoHandler::loss`], and the depacketizer resynchronizes at the next
    /// frame boundary. It's up to the handler whether to treat this as fatal.
    ///
    /// # Panics
    ///
    /// Panics if a depacketizer which has retained data from one
    /// [`crate::buf::MarkBuf`] is supplied a packet from another.
    pub fn push(&mut self, pkt: &ReceivedPacketRef<'_, Ctx>, handler: &mut impl VideoHandler<Ctx>) {
        self.filter.push(pkt, |pkt| match &mut self.inner {
            // These report loss and track decodability via their analyzers.
            #[cfg(feature = "h264")]
            VideoInner::H264(d) => d.push(pkt, handler),
            #[cfg(feature = "h265")]
            VideoInner::H265(d) => d.push(pkt, handler),
            VideoInner::Jpeg(d) => {
                let handler = &mut DecodabilityTracker {
                    state: &mut self.decodability,
                    inner: handler,
                };
                report_packet_loss(pkt, |l| handler.loss(l));
                d.push(pkt, handler)
            }
        })
    }
}

/// Turns RTP packets into audio frames, delivering them to an [`AudioHandler`].
///
/// See [`VideoDepacketizer`] for an overview.
#[derive(Debug)]
pub struct AudioDepacketizer<Ctx> {
    inner: AudioInner<Ctx>,
    filter: PayloadTypeFilter,
}

#[derive(Debug)]
enum AudioInner<Ctx> {
    Aac(Box<aac::Depacketizer<Ctx>>),
    SimpleAudio(Box<simple_audio::Depacketizer>),
    G723(Box<g723::Depacketizer>),
    Opus(Box<opus::Depacketizer>),
}

impl<Ctx: Clone> AudioDepacketizer<Ctx> {
    /// Creates a depacketizer for the given audio RTP payload format.
    ///
    /// The encoding name is matched case-insensitively. The media type isn't
    /// checked; [`Depacketizer::new`] chooses a depacketizer by it.
    ///
    /// Returns an [`ErrorKind::Unsupported`] error if Retina doesn't handle the
    /// format, or an [`ErrorKind::Invalid`] error if the parameters are
    /// malformed. Either way, the stream can't be depacketized.
    pub fn new(format: &PayloadFormat) -> Result<Self, Error> {
        Self::new_inner(
            &format.encoding_name.to_ascii_lowercase(),
            format.clock_rate,
            format.channels,
            format.fmtp.as_deref(),
        )
    }

    fn new_inner(
        encoding_name: &str,
        clock_rate: u32,
        channels: Option<NonZeroU16>,
        format_specific_params: Option<&str>,
    ) -> Result<Self, Error> {
        let simple = |bits_per_sample| {
            AudioInner::SimpleAudio(Box::new(simple_audio::Depacketizer::new(
                clock_rate,
                bits_per_sample,
                channels,
            )))
        };
        let inner = match encoding_name {
            "mpeg4-generic" => AudioInner::Aac(Box::new(aac::Depacketizer::new(
                clock_rate,
                channels,
                format_specific_params,
            )?)),
            "g726-16" => simple(2),
            "g726-24" => simple(3),
            "dvi4" | "g726-32" => simple(4),
            "g726-40" => simple(5),
            "pcma" | "pcmu" | "u8" | "g722" => simple(8),
            "l16" => simple(16),
            // Dahua cameras when configured with G723 send packets with a
            // non-standard encoding-name "G723.1" and length 40, which doesn't
            // make sense. Don't try to depacketize these.
            "g723" => AudioInner::G723(Box::new(g723::Depacketizer::new(clock_rate)?)),
            "opus" => AudioInner::Opus(Box::new(opus::Depacketizer::new(clock_rate, channels)?)),
            _ => {
                return Err(Error::unsupported(format!(
                    "no audio depacketizer for encoding_name {encoding_name}"
                )));
            }
        };
        Ok(Self {
            inner,
            filter: PayloadTypeFilter::default(),
        })
    }

    /// Depacketizes only packets with RTP payload type `payload_type`; see
    /// [`VideoDepacketizer::with_payload_type`].
    #[must_use]
    pub fn with_payload_type(mut self, payload_type: u8) -> Self {
        self.filter.payload_type = Some(payload_type);
        self
    }

    /// Returns the parameters.
    pub fn parameters(&self) -> &AudioParameters {
        match &self.inner {
            AudioInner::Aac(d) => d.parameters(),
            AudioInner::SimpleAudio(d) => d.parameters(),
            AudioInner::G723(d) => d.parameters(),
            AudioInner::Opus(d) => d.parameters(),
        }
    }

    /// Supplies a new packet, delivering any resulting events to `handler`.
    ///
    /// This never fails: lost packets and corrupt data are reported via
    /// [`AudioHandler::loss`].
    pub fn push(&mut self, pkt: &ReceivedPacketRef<'_, Ctx>, handler: &mut impl AudioHandler<Ctx>) {
        self.filter.push(pkt, |pkt| {
            report_packet_loss(pkt, |l| handler.loss(l));
            match &mut self.inner {
                AudioInner::Aac(d) => d.push(pkt, handler),
                AudioInner::SimpleAudio(d) => d.push(pkt, handler),
                AudioInner::G723(d) => d.push(pkt, handler),
                AudioInner::Opus(d) => d.push(pkt, handler),
            }
        })
    }
}

/// Turns RTP packets into messages (for `application` media types),
/// delivering them to a [`MessageHandler`].
///
/// See [`VideoDepacketizer`] for an overview.
#[derive(Debug)]
pub struct MessageDepacketizer<Ctx> {
    inner: Box<onvif::Depacketizer<Ctx>>,
    filter: PayloadTypeFilter,
}

impl<Ctx: Clone> MessageDepacketizer<Ctx> {
    /// Creates a depacketizer for the given message RTP payload format.
    ///
    /// The encoding name is matched case-insensitively. The media type isn't
    /// checked; [`Depacketizer::new`] chooses a depacketizer by it.
    ///
    /// Returns an [`ErrorKind::Unsupported`] error if Retina doesn't handle the
    /// format.
    pub fn new(format: &PayloadFormat) -> Result<Self, Error> {
        use onvif::CompressionType;
        let encoding_name = format.encoding_name.to_ascii_lowercase();
        let compression_type = match &*encoding_name {
            "vnd.onvif.metadata" => CompressionType::Uncompressed,
            "vnd.onvif.metadata+gzip" => CompressionType::GzipCompressed,
            "vnd.onvif.metadata.exi.onvif" => CompressionType::ExiDefault,
            "vnd.onvif.metadata.exi.ext" => CompressionType::ExiInBand,
            _ => {
                return Err(Error::unsupported(format!(
                    "no message depacketizer for encoding_name {encoding_name}"
                )));
            }
        };
        Ok(Self {
            inner: Box::new(onvif::Depacketizer::new(compression_type)),
            filter: PayloadTypeFilter::default(),
        })
    }

    /// Depacketizes only packets with RTP payload type `payload_type`; see
    /// [`VideoDepacketizer::with_payload_type`].
    #[must_use]
    pub fn with_payload_type(mut self, payload_type: u8) -> Self {
        self.filter.payload_type = Some(payload_type);
        self
    }

    /// Returns the parameters.
    pub fn parameters(&self) -> &MessageParameters {
        self.inner.parameters()
    }

    /// Limits the bytes of an in-progress message.
    ///
    /// When a message grows beyond this, the depacketizer discards it, reports
    /// [`LossReason::TooLarge`] to [`MessageHandler::loss`], and skips the rest
    /// of it, resynchronizing at the next message boundary.
    ///
    /// Unlike video frames, messages are copied out of the
    /// [`crate::buf::MarkBuf`], so its limit doesn't bound them. The default
    /// is 1 MiB.
    pub fn set_max_message_bytes(&mut self, max_message_bytes: usize) {
        self.inner.set_max_message_bytes(max_message_bytes);
    }

    /// Supplies a new packet, delivering any resulting events to `handler`.
    ///
    /// This never fails: lost packets and corrupt data are reported via
    /// [`MessageHandler::loss`].
    pub fn push(
        &mut self,
        pkt: &ReceivedPacketRef<'_, Ctx>,
        handler: &mut impl MessageHandler<Ctx>,
    ) {
        self.filter.push(pkt, |pkt| {
            report_packet_loss(pkt, |l| handler.loss(l));
            self.inner.push(pkt, handler);
        })
    }
}

/// An RTP payload format, as described by an SDP media description: its media
/// type, and its `rtpmap` and `fmtp` attributes.
///
/// A [`Depacketizer`] is created from one (e.g. from a remote SDP via
/// [`crate::client::StreamFormat::format`], or via [`PayloadFormat::new`]),
/// and a [`VideoPacketizer`] describes its output with one (see
/// [`VideoPacketizer::payload_format`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PayloadFormat {
    media: Cow<'static, str>,
    encoding_name: Cow<'static, str>,
    clock_rate: u32,
    channels: Option<NonZeroU16>,
    fmtp: Option<String>,
}

impl PayloadFormat {
    /// Creates a payload format with the given media type (e.g. `video`),
    /// encoding name (e.g. `H264`), and clock rate in Hz.
    pub fn new(
        media: impl Into<Cow<'static, str>>,
        encoding_name: impl Into<Cow<'static, str>>,
        clock_rate: u32,
    ) -> Self {
        Self {
            media: media.into(),
            encoding_name: encoding_name.into(),
            clock_rate,
            channels: None,
            fmtp: None,
        }
    }

    /// Sets the number of channels from the `rtpmap` attribute, for audio.
    #[inline]
    pub fn with_channels(self, channels: NonZeroU16) -> Self {
        Self {
            channels: Some(channels),
            ..self
        }
    }

    /// Sets the format-specific parameters from the `fmtp` attribute.
    #[inline]
    pub fn with_fmtp(self, fmtp: impl Into<String>) -> Self {
        Self {
            fmtp: Some(fmtp.into()),
            ..self
        }
    }

    /// Returns the SDP media type, e.g. `video`.
    #[inline]
    pub fn media(&self) -> &str {
        &self.media
    }

    /// Returns the encoding name from the `rtpmap` attribute, e.g. `H264`.
    #[inline]
    pub fn encoding_name(&self) -> &str {
        &self.encoding_name
    }

    /// Returns the clock rate from the `rtpmap` attribute, in Hz.
    #[inline]
    pub fn clock_rate(&self) -> u32 {
        self.clock_rate
    }

    /// Returns the number of channels from the `rtpmap` attribute, if
    /// specified.
    #[inline]
    pub fn channels(&self) -> Option<NonZeroU16> {
        self.channels
    }

    /// Returns the format-specific parameters from the `fmtp` attribute, if
    /// any.
    #[inline]
    pub fn fmtp(&self) -> Option<&str> {
        self.fmtp.as_deref()
    }
}

/// A video, audio, or message depacketizer, chosen from an SDP media
/// description.
///
/// This is for callers which don't know the media type statically, such as
/// [`crate::client`] sessions; see
/// [`crate::client::Stream::new_depacketizer`]. It delivers events to a
/// handler which implements all of [`VideoHandler`], [`AudioHandler`], and
/// [`MessageHandler`]. The latter two have default implementations of all
/// methods, so a handler which only expects video can implement them with
/// empty `impl` blocks.
#[derive(Debug)]
#[non_exhaustive]
pub enum Depacketizer<Ctx> {
    Video(VideoDepacketizer<Ctx>),
    Audio(AudioDepacketizer<Ctx>),
    Message(MessageDepacketizer<Ctx>),
}

impl<Ctx: Clone> Depacketizer<Ctx> {
    /// Creates a depacketizer for the given RTP payload format.
    ///
    /// The media type and encoding name are matched case-insensitively.
    ///
    /// Returns an [`ErrorKind::Unsupported`] error if Retina doesn't handle the
    /// format, or an [`ErrorKind::Invalid`] error if the parameters are
    /// malformed. Either way, the stream can't be depacketized.
    pub fn new(format: &PayloadFormat) -> Result<Self, Error> {
        let media = format.media.to_ascii_lowercase();
        let encoding_name = format.encoding_name.to_ascii_lowercase();

        // RTP Payload Format Media Types
        // https://www.iana.org/assignments/rtp-parameters/rtp-parameters.xhtml#rtp-parameters-2
        match (&*media, &*encoding_name) {
            // JPEG's registered media type is `video` (RFC 2435), but some
            // servers say `image`.
            ("video", _) | ("image", "jpeg") => VideoDepacketizer::new(format).map(Self::Video),
            ("audio", _) => AudioDepacketizer::new(format).map(Self::Audio),
            ("application", _) => MessageDepacketizer::new(format).map(Self::Message),
            _ => Err(Error::unsupported(format!(
                "no depacketizer for media {media}"
            ))),
        }
    }

    /// Depacketizes only packets with RTP payload type `payload_type`; see
    /// [`VideoDepacketizer::with_payload_type`].
    #[must_use]
    pub fn with_payload_type(self, payload_type: u8) -> Self {
        match self {
            Self::Video(d) => Self::Video(d.with_payload_type(payload_type)),
            Self::Audio(d) => Self::Audio(d.with_payload_type(payload_type)),
            Self::Message(d) => Self::Message(d.with_payload_type(payload_type)),
        }
    }

    #[cfg(test)]
    pub(crate) fn check_invariants(&self) {
        if let Self::Video(d) = self {
            d.check_invariants();
        }
    }

    /// Returns the current codec parameters, if known.
    ///
    /// Video parameters may change as frames arrive; see [`ParametersRef`].
    pub fn parameters(&self) -> Option<ParametersRef<'_>> {
        match self {
            Self::Video(d) => d.parameters().map(ParametersRef::Video),
            Self::Audio(d) => Some(ParametersRef::Audio(d.parameters())),
            Self::Message(d) => Some(ParametersRef::Message(d.parameters())),
        }
    }

    /// Supplies a new packet, delivering any resulting events to `handler`.
    ///
    /// This is test-only: a public equivalent would need a handler bound
    /// naming every media type, which a new variant would break. Callers
    /// match on the variant and use its `push` instead.
    #[cfg(test)]
    pub(crate) fn push(
        &mut self,
        pkt: &ReceivedPacketRef<'_, Ctx>,
        handler: &mut (impl VideoHandler<Ctx> + AudioHandler<Ctx> + MessageHandler<Ctx>),
    ) {
        match self {
            Self::Video(d) => d.push(pkt, handler),
            Self::Audio(d) => d.push(pkt, handler),
            Self::Message(d) => d.push(pkt, handler),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::assert_matches;

    use super::*;
    use crate::buf::MarkBuf;
    #[cfg(feature = "h264")]
    use crate::rtp::ReceivedPacketMeta;
    use events::testutil::{Event, Recorder, hex};

    /// Pushes a packet via the infallible `push`.
    fn push(
        d: &mut Depacketizer<crate::PacketContext>,
        buf: &mut MarkBuf,
        packet: (u16, i64, bool, u16),
        payload: &[u8],
        h: &mut Recorder,
    ) {
        push_pt(d, buf, 96, packet, payload, h)
    }

    /// Like [`push`], with payload type `payload_type`.
    fn push_pt(
        d: &mut Depacketizer<crate::PacketContext>,
        buf: &mut MarkBuf,
        payload_type: u8,
        (sequence_number, timestamp, mark, loss): (u16, i64, bool, u16),
        payload: &[u8],
        h: &mut Recorder,
    ) {
        let meta = crate::rtp::ReceivedPacketMeta {
            ctx: crate::PacketContext::dummy(),
            payload_type,
            timestamp: crate::Timestamp::new(timestamp, NonZeroU32::new(90_000).unwrap(), 0)
                .unwrap(),
            ssrc: 0,
            sequence_number,
            mark,
            continuity: crate::rtp::Continuity::from_loss(loss),
            extensions: Default::default(),
        };
        let pos = buf.end();
        buf.extend(payload);
        buf.advance_unparsed(buf.end());
        d.push(
            &ReceivedPacketRef::new(meta, buf, pos, payload.len() as u16),
            h,
        );
        d.check_invariants();
    }

    #[cfg(feature = "h264")]
    fn h264() -> Depacketizer<crate::PacketContext> {
        Depacketizer::new(&PayloadFormat::new("video", "h264", 90_000).with_fmtp(
            "packetization-mode=1;profile-level-id=4d002a;\
             sprop-parameter-sets=Z00AKpWoHgCJ+WEAAAMAAQAAAwAyhA==,aO48gA==",
        ))
        .unwrap()
    }

    /// The per-type constructors, like [`Depacketizer::new`], match encoding
    /// names case-insensitively, as SDP usually spells them in uppercase.
    #[test]
    fn encoding_name_case() {
        #[cfg(feature = "h264")]
        VideoDepacketizer::<()>::new(&PayloadFormat::new("video", "H264", 90_000)).unwrap();
        VideoDepacketizer::<()>::new(&PayloadFormat::new("video", "JPEG", 90_000)).unwrap();
        AudioDepacketizer::<()>::new(&PayloadFormat::new("audio", "PCMU", 8_000)).unwrap();
        MessageDepacketizer::<()>::new(&PayloadFormat::new("application", "VND.ONVIF.METADATA", 0))
            .unwrap();
    }

    fn assert_corrupt(events: &[Event]) {
        assert!(
            matches!(events, [Event::Loss(LossReason::Corrupt { .. })]),
            "{events:#?}"
        );
    }

    #[cfg(feature = "h264")]
    fn idr_frame() -> Vec<Event> {
        vec![
            Event::FrameStart {
                is_random_access_point: true,
                is_disposable: false,
                has_new_parameters: false,
            },
            Event::Data(Position::Complete, hex(b"\x65slice")),
            Event::FrameEnd {
                is_random_access_point: true,
                is_disposable: false,
                has_new_parameters: false,
                data: Some(hex(b"\x00\x00\x00\x06\x65slice")),
            },
        ]
    }

    #[test]
    #[should_panic(expected = "holding data from one MarkBuf")]
    #[cfg(feature = "h264")]
    fn different_buf() {
        let mut d = h264();
        let mut buf1 = MarkBuf::new(65536);
        let mut buf2 = MarkBuf::new(65536);
        let mut h = Recorder::new(Accumulate::Yes);
        push(
            &mut d,
            &mut buf1,
            (0, 0, false, 0),
            b"\x7c\x85start",
            &mut h,
        );
        push(&mut d, &mut buf2, (1, 0, true, 0), b"\x7c\x45end", &mut h);
    }

    #[test]
    #[cfg(feature = "h264")]
    fn is_usable() {
        /// Records `(is_usable at start, is_usable at end)` per frame.
        #[derive(Default)]
        struct H(Vec<(bool, bool)>, Option<bool>);
        impl AudioHandler<crate::PacketContext> for H {}
        impl MessageHandler<crate::PacketContext> for H {}
        impl VideoHandler<crate::PacketContext> for H {
            fn frame_start(
                &mut self,
                fs: &mut VideoFrameStart<'_, crate::PacketContext>,
            ) -> Accumulate {
                self.1 = Some(fs.is_usable());
                Accumulate::No
            }
            fn frame_end(&mut self, fe: &mut VideoFrameEnd<'_, crate::PacketContext>) {
                self.0.push((self.1.take().unwrap(), fe.is_usable()));
            }
        }

        crate::testutil::init_logging();
        let mut d = h264();
        let mut buf = MarkBuf::new(65536);
        let mut h = H::default();
        let mut push = |seq: u16, ts: i64, loss: u16, payload: &[u8], h: &mut H| {
            let meta = crate::rtp::ReceivedPacketMeta {
                ctx: crate::PacketContext::dummy(),
                payload_type: 96,
                timestamp: crate::Timestamp::new(ts, NonZeroU32::new(90_000).unwrap(), 0).unwrap(),
                ssrc: 0,
                sequence_number: seq,
                mark: true,
                continuity: crate::rtp::Continuity::from_loss(loss),
                extensions: Default::default(),
            };
            let pos = buf.end();
            buf.extend(payload);
            buf.advance_unparsed(buf.end());
            d.push(
                &ReceivedPacketRef::new(meta, &buf, pos, payload.len() as u16),
                h,
            );
        };
        push(0, 0, 0, b"\x41p", &mut h); // before the first IDR.
        push(1, 1, 0, b"\x65idr", &mut h);
        push(2, 2, 0, b"\x41p", &mut h);
        push(4, 3, 1, b"\x41p", &mut h); // after loss.
        push(5, 4, 0, b"\x41p", &mut h);
        push(6, 5, 0, b"\x65idr", &mut h);
        push(7, 6, 0, b"\xe5corrupt", &mut h);
        push(8, 7, 0, b"\x41p", &mut h); // after corruption.
        push(9, 8, 0, b"\x65idr", &mut h);
        assert_eq!(
            h.0,
            [
                (false, false),
                (true, true),
                (true, true),
                (false, false),
                (false, false),
                (true, true),
                (false, false),
                (true, true),
            ]
        );
    }

    /// A random access point preceded by loss is decodable only if it starts a picture.
    #[test]
    #[cfg(feature = "h264")]
    fn is_usable_missing_prefix() {
        /// Records `(is_usable at start, is_usable at end)` per frame.
        #[derive(Default)]
        struct H(Vec<(bool, bool)>, Option<bool>);
        impl AudioHandler<crate::PacketContext> for H {}
        impl MessageHandler<crate::PacketContext> for H {}
        impl VideoHandler<crate::PacketContext> for H {
            fn frame_start(
                &mut self,
                fs: &mut VideoFrameStart<'_, crate::PacketContext>,
            ) -> Accumulate {
                self.1 = Some(fs.is_usable());
                Accumulate::No
            }
            fn frame_end(&mut self, fe: &mut VideoFrameEnd<'_, crate::PacketContext>) {
                self.0.push((self.1.take().unwrap(), fe.is_usable()));
            }
        }

        crate::testutil::init_logging();
        let mut d = h264();
        let mut buf = MarkBuf::new(65536);
        let mut h = H::default();
        let mut push = |seq: u16, ts: i64, loss: u16, payload: &[u8], h: &mut H| {
            let meta = crate::rtp::ReceivedPacketMeta {
                ctx: crate::PacketContext::dummy(),
                payload_type: 96,
                timestamp: crate::Timestamp::new(ts, NonZeroU32::new(90_000).unwrap(), 0).unwrap(),
                ssrc: 0,
                sequence_number: seq,
                mark: true,
                continuity: crate::rtp::Continuity::from_loss(loss),
                extensions: Default::default(),
            };
            let pos = buf.end();
            buf.extend(payload);
            buf.advance_unparsed(buf.end());
            d.push(
                &ReceivedPacketRef::new(meta, &buf, pos, payload.len() as u16),
                h,
            );
        };

        // Slice bodies starting with bit 1 have `first_mb_in_slice == 0`.
        push(0, 0, 0, b"\x65\x88idr", &mut h);
        push(1, 1, 0, b"\x41\x88p", &mut h);
        push(3, 2, 1, b"\x65\x40idr, missing first slice", &mut h);
        push(4, 3, 0, b"\x41\x88p", &mut h);
        push(6, 4, 1, b"\x65\x88idr, complete", &mut h);
        push(7, 5, 0, b"\x41\x88p", &mut h);
        assert_eq!(
            h.0,
            [
                (true, true),
                (true, true),
                (false, false),
                (false, false),
                (true, true),
                (true, true),
            ]
        );
    }

    /// The first frame is decodable only if it starts a picture: the stream
    /// may have begun mid-picture, as when its first packets were lost.
    #[test]
    #[cfg(feature = "h264")]
    fn is_usable_missing_prefix_at_start() {
        #[derive(Default)]
        struct H(Vec<bool>);
        impl AudioHandler<crate::PacketContext> for H {}
        impl MessageHandler<crate::PacketContext> for H {}
        impl VideoHandler<crate::PacketContext> for H {
            fn frame_start(
                &mut self,
                _: &mut VideoFrameStart<'_, crate::PacketContext>,
            ) -> Accumulate {
                Accumulate::No
            }
            fn frame_end(&mut self, fe: &mut VideoFrameEnd<'_, crate::PacketContext>) {
                self.0.push(fe.is_usable());
            }
        }

        crate::testutil::init_logging();
        let mut d = h264();
        let mut buf = MarkBuf::new(65536);
        let mut h = H::default();
        for (seq, payload) in [
            &b"\x65\x40idr, missing first slice"[..],
            b"\x41\x88p",
            b"\x65\x88idr, complete",
            b"\x41\x88p",
        ]
        .into_iter()
        .enumerate()
        {
            let meta = crate::rtp::ReceivedPacketMeta {
                ctx: crate::PacketContext::dummy(),
                payload_type: 96,
                timestamp: crate::Timestamp::new(seq as i64, NonZeroU32::new(90_000).unwrap(), 0)
                    .unwrap(),
                ssrc: 0,
                sequence_number: seq as u16,
                mark: true,
                continuity: crate::rtp::Continuity::Contiguous,
                extensions: Default::default(),
            };
            let pos = buf.end();
            buf.extend(payload);
            buf.advance_unparsed(buf.end());
            d.push(
                &ReceivedPacketRef::new(meta, &buf, pos, payload.len() as u16),
                &mut h,
            );
        }
        assert_eq!(h.0, [false, false, true, true]);
    }

    /// As `is_usable_missing_prefix`, for H.265.
    #[test]
    #[cfg(feature = "h265")]
    fn is_usable_missing_prefix_h265() {
        /// Records `(is_usable at start, is_usable at end)` per frame.
        #[derive(Default)]
        struct H(Vec<(bool, bool)>, Option<bool>);
        impl AudioHandler<crate::PacketContext> for H {}
        impl MessageHandler<crate::PacketContext> for H {}
        impl VideoHandler<crate::PacketContext> for H {
            fn frame_start(
                &mut self,
                fs: &mut VideoFrameStart<'_, crate::PacketContext>,
            ) -> Accumulate {
                self.1 = Some(fs.is_usable());
                Accumulate::No
            }
            fn frame_end(&mut self, fe: &mut VideoFrameEnd<'_, crate::PacketContext>) {
                self.0.push((self.1.take().unwrap(), fe.is_usable()));
            }
        }

        crate::testutil::init_logging();
        let mut d = Depacketizer::new(
            &PayloadFormat::new("video", "h265", 90_000).with_fmtp(
                "sprop-vps=QAEMAf//AWAAAAMAsAAAAwAAAwBarAwAAAMABAAAAwAyqA==;\
             sprop-sps=QgEBAWAAAAMAsAAAAwAAAwBaoAWCAeFja5JFL83BQYFBAAADAAEAAAMADKE=;\
             sprop-pps=RAHA8saNA7NA"
                    .to_owned(),
            ),
        )
        .unwrap();
        let mut buf = MarkBuf::new(65536);
        let mut h = H::default();
        let mut push = |seq: u16, ts: i64, loss: u16, payload: &[u8], h: &mut H| {
            let meta = crate::rtp::ReceivedPacketMeta {
                ctx: crate::PacketContext::dummy(),
                payload_type: 96,
                timestamp: crate::Timestamp::new(ts, NonZeroU32::new(90_000).unwrap(), 0).unwrap(),
                ssrc: 0,
                sequence_number: seq,
                mark: true,
                continuity: crate::rtp::Continuity::from_loss(loss),
                extensions: Default::default(),
            };
            let pos = buf.end();
            buf.extend(payload);
            buf.advance_unparsed(buf.end());
            d.push(
                &ReceivedPacketRef::new(meta, &buf, pos, payload.len() as u16),
                h,
            );
        };

        // As in `is_usable_rasl`. The partial CRA's slice segment has
        // `first_slice_segment_in_pic_flag` 0.
        const CRA: &[u8] = b"\x2a\x01\xac\x00\x01\xe0cra";
        const PARTIAL_CRA: &[u8] = b"\x2a\x01\x2c\x00\x01\xe0cra, missing first slice";
        const TRAIL: &[u8] = b"\x02\x01\xd8\x00\x03\xc0trail";
        push(0, 0, 0, CRA, &mut h);
        push(1, 1, 0, TRAIL, &mut h);
        push(3, 2, 1, PARTIAL_CRA, &mut h);
        push(4, 3, 0, TRAIL, &mut h);
        push(6, 4, 1, CRA, &mut h);
        push(7, 5, 0, TRAIL, &mut h);
        assert_eq!(
            h.0,
            [
                (true, true),
                (true, true),
                (false, false),
                (false, false),
                (true, true),
                (true, true),
            ]
        );
    }

    /// As `is_usable_rasl`, with the RASL picture's frame starting while its
    /// NAL is still in progress.
    #[test]
    #[cfg(feature = "h265")]
    fn is_usable_streaming_rasl() {
        /// Records `(is_usable at start, is_usable at end)` per frame.
        #[derive(Default)]
        struct H(Vec<(bool, bool)>, Option<bool>);
        impl AudioHandler<crate::PacketContext> for H {}
        impl MessageHandler<crate::PacketContext> for H {}
        impl VideoHandler<crate::PacketContext> for H {
            fn frame_start(
                &mut self,
                fs: &mut VideoFrameStart<'_, crate::PacketContext>,
            ) -> Accumulate {
                self.1 = Some(fs.is_usable());
                Accumulate::No
            }
            fn frame_end(&mut self, fe: &mut VideoFrameEnd<'_, crate::PacketContext>) {
                self.0.push((self.1.take().unwrap(), fe.is_usable()));
            }
        }

        crate::testutil::init_logging();
        let mut d = Depacketizer::new(
            &PayloadFormat::new("video", "h265", 90_000).with_fmtp(
                "sprop-vps=QAEMAf//AWAAAAMAsAAAAwAAAwBarAwAAAMABAAAAwAyqA==;\
             sprop-sps=QgEBAWAAAAMAsAAAAwAAAwBaoAWCAeFja5JFL83BQYFBAAADAAEAAAMADKE=;\
             sprop-pps=RAHA8saNA7NA"
                    .to_owned(),
            ),
        )
        .unwrap();
        let mut buf = MarkBuf::new(65536);
        let mut h = H::default();
        let mut push = |seq: u16, ts: i64, loss: u16, mark: bool, payload: &[u8], h: &mut H| {
            let meta = crate::rtp::ReceivedPacketMeta {
                ctx: crate::PacketContext::dummy(),
                payload_type: 96,
                timestamp: crate::Timestamp::new(ts, NonZeroU32::new(90_000).unwrap(), 0).unwrap(),
                ssrc: 0,
                sequence_number: seq,
                mark,
                continuity: crate::rtp::Continuity::from_loss(loss),
                extensions: Default::default(),
            };
            let pos = buf.end();
            buf.extend(payload);
            buf.advance_unparsed(buf.end());
            d.push(
                &ReceivedPacketRef::new(meta, &buf, pos, payload.len() as u16),
                h,
            );
        };

        // As in `is_usable_rasl`, but the RASL picture is fragmented, so
        // its frame starts while its NAL is in progress.
        const CRA: &[u8] = b"\x2a\x01\xac\x00\x01\xe0cra";
        const TRAIL: &[u8] = b"\x02\x01\xd8\x00\x03\xc0trail";
        const RASL_START: &[u8] = b"\x62\x01\x88\xd8\x00\x03\xc0ra"; // FU of RASL_N.
        const RASL_END: &[u8] = b"\x62\x01\x48sl";
        push(0, 0, 0, true, CRA, &mut h); // decoding starts here.
        push(1, 1, 0, true, TRAIL, &mut h);
        push(2, 2, 0, true, CRA, &mut h); // reached cleanly.
        push(3, 3, 0, false, RASL_START, &mut h);
        push(4, 3, 0, true, RASL_END, &mut h);
        push(6, 4, 1, true, TRAIL, &mut h); // after loss.
        push(7, 5, 0, true, CRA, &mut h); // reached after loss.
        push(8, 6, 0, false, RASL_START, &mut h);
        push(9, 6, 0, true, RASL_END, &mut h);
        assert_eq!(
            h.0,
            [
                (true, true),
                (true, true),
                (true, true),
                (true, true),
                (false, false),
                (true, true),
                (false, false),
            ]
        );
    }

    /// H.265 RASL pictures are decodable only if their IRAP picture is a CRA
    /// reached without loss, and not one that starts a sequence.
    #[test]
    #[cfg(feature = "h265")]
    fn is_usable_rasl() {
        /// Records `(is_usable at start, is_usable at end)` per frame.
        #[derive(Default)]
        struct H(Vec<(bool, bool)>, Option<bool>);
        impl AudioHandler<crate::PacketContext> for H {}
        impl MessageHandler<crate::PacketContext> for H {}
        impl VideoHandler<crate::PacketContext> for H {
            fn frame_start(
                &mut self,
                fs: &mut VideoFrameStart<'_, crate::PacketContext>,
            ) -> Accumulate {
                self.1 = Some(fs.is_usable());
                Accumulate::No
            }
            fn frame_end(&mut self, fe: &mut VideoFrameEnd<'_, crate::PacketContext>) {
                self.0.push((self.1.take().unwrap(), fe.is_usable()));
            }
        }

        crate::testutil::init_logging();
        let mut d = Depacketizer::new(
            &PayloadFormat::new("video", "h265", 90_000).with_fmtp(
                "sprop-vps=QAEMAf//AWAAAAMAsAAAAwAAAwBarAwAAAMABAAAAwAyqA==;\
             sprop-sps=QgEBAWAAAAMAsAAAAwAAAwBaoAWCAeFja5JFL83BQYFBAAADAAEAAAMADKE=;\
             sprop-pps=RAHA8saNA7NA"
                    .to_owned(),
            ),
        )
        .unwrap();
        let mut buf = MarkBuf::new(65536);
        let mut h = H::default();
        let mut push = |seq: u16, ts: i64, loss: u16, payload: &[u8], h: &mut H| {
            let meta = crate::rtp::ReceivedPacketMeta {
                ctx: crate::PacketContext::dummy(),
                payload_type: 96,
                timestamp: crate::Timestamp::new(ts, NonZeroU32::new(90_000).unwrap(), 0).unwrap(),
                ssrc: 0,
                sequence_number: seq,
                mark: true,
                continuity: crate::rtp::Continuity::from_loss(loss),
                extensions: Default::default(),
            };
            let pos = buf.end();
            buf.extend(payload);
            buf.advance_unparsed(buf.end());
            d.push(
                &ReceivedPacketRef::new(meta, &buf, pos, payload.len() as u16),
                h,
            );
        };

        // NAL headers: CRA_NUT (21), RASL_N (8), RADL_N (6), TRAIL_R (1).
        // Slice segment headers valid for the SPS and PPS above (16-bit POC
        // LSBs, no candidate short-term RPSs, long-term references), through
        // their references: an I slice of PPS 0 with empty RPSs.
        const CRA: &[u8] = b"\x2a\x01\xac\x00\x01\xe0cra";
        const BLA: &[u8] = b"\x20\x01\xac\x00\x01\xe0bla"; // BLA_W_LP (16).
        const EOS: &[u8] = b"\x48\x01"; // EOS_NUT (36).
        const RASL: &[u8] = b"\x10\x01\xd8\x00\x03\xc0rasl";
        const RADL: &[u8] = b"\x0c\x01\xd8\x00\x03\xc0radl";
        const TRAIL: &[u8] = b"\x02\x01\xd8\x00\x03\xc0trail";
        push(0, 0, 0, CRA, &mut h); // decoding starts here.
        push(1, 1, 0, RASL, &mut h);
        push(2, 2, 0, RADL, &mut h);
        push(3, 3, 0, TRAIL, &mut h);
        push(4, 4, 0, CRA, &mut h); // reached cleanly.
        push(5, 5, 0, RASL, &mut h);
        push(6, 6, 0, TRAIL, &mut h);
        push(8, 7, 1, TRAIL, &mut h); // after loss.
        push(9, 8, 0, CRA, &mut h); // reached after loss.
        push(10, 9, 0, RASL, &mut h);
        push(11, 10, 0, RADL, &mut h);
        push(12, 11, 0, TRAIL, &mut h);

        // A BLA picture's RASL pictures are never usable, nor are those of a
        // CRA picture after an end of sequence NAL unit.
        push(13, 12, 0, BLA, &mut h);
        push(14, 13, 0, RASL, &mut h);
        push(15, 14, 0, RADL, &mut h);
        push(16, 15, 0, CRA, &mut h);
        push(17, 16, 0, RASL, &mut h);
        push(18, 16, 0, EOS, &mut h);
        push(19, 17, 0, CRA, &mut h);
        push(20, 18, 0, RASL, &mut h);
        push(21, 19, 0, TRAIL, &mut h);
        assert_eq!(
            h.0,
            [
                (true, true),
                (false, false),
                (true, true),
                (true, true),
                (true, true),
                (true, true),
                (true, true),
                (false, false),
                (true, true),
                (false, false),
                (true, true),
                (true, true),
                (true, true), // BLA.
                (false, false),
                (true, true),
                (true, true), // CRA, reached cleanly.
                (true, true),
                (true, true), // CRA after an end of sequence.
                (false, false),
                (true, true),
            ]
        );
    }

    /// JPEG frames with lost or misplaced fragments are discarded.
    #[test]
    fn jpeg_discards_incomplete_frames() {
        crate::testutil::init_logging();
        let mut d = Depacketizer::new(&PayloadFormat::new("video", "jpeg", 90_000)).unwrap();
        let mut buf = MarkBuf::new(65536);
        let mut h = Recorder::new(Accumulate::No);

        /// Returns a RTP/JPEG packet: type 1, Q 50, 8x8, then the given scan data.
        fn pkt(frag_offset: u32, data: &[u8]) -> Vec<u8> {
            let mut p = vec![0];
            p.extend_from_slice(&frag_offset.to_be_bytes()[1..]);
            p.extend_from_slice(&[1, 50, 1, 1]);
            p.extend_from_slice(data);
            p
        }
        let kinds = |events: Vec<Event>| -> Vec<&'static str> {
            events
                .into_iter()
                .map(|e| match e {
                    Event::FrameStart { .. } => "start",
                    Event::Data(..) => "data",
                    Event::FrameEnd { .. } => "end",
                    Event::Loss(LossReason::PacketLoss { .. }) => "packet loss",
                    Event::Loss(LossReason::Corrupt { .. }) => "corrupt",
                    e => panic!("unexpected {e:?}"),
                })
                .collect()
        };

        // Complete.
        push(&mut d, &mut buf, (0, 0, false, 0), &pkt(0, b"abcd"), &mut h);
        assert_eq!(kinds(h.take()), ["start", "data"]);
        push(&mut d, &mut buf, (1, 0, true, 0), &pkt(4, b"efgh"), &mut h);
        assert_eq!(kinds(h.take()), ["data", "end"]);

        // Interior loss.
        push(&mut d, &mut buf, (2, 1, false, 0), &pkt(0, b"abcd"), &mut h);
        push(&mut d, &mut buf, (4, 1, true, 1), &pkt(8, b"ijkl"), &mut h);
        assert_eq!(kinds(h.take()), ["start", "data", "packet loss"]);

        // Misplaced fragment without loss.
        push(&mut d, &mut buf, (5, 2, false, 0), &pkt(0, b"abcd"), &mut h);
        push(&mut d, &mut buf, (6, 2, true, 0), &pkt(5, b"efgh"), &mut h);
        assert_eq!(kinds(h.take()), ["start", "data", "corrupt"]);

        // Recovers.
        push(&mut d, &mut buf, (7, 3, true, 0), &pkt(0, b"abcd"), &mut h);
        assert_eq!(kinds(h.take()), ["start", "data", "end"]);
    }

    #[test]
    #[cfg(feature = "h264")]
    fn forbidden_bit_corrupt() {
        crate::testutil::init_logging();
        let mut d = h264();
        let mut buf = MarkBuf::new(65536);
        let mut h = Recorder::new(Accumulate::Yes);
        push(&mut d, &mut buf, (0, 0, true, 0), b"\xe5slice", &mut h);
        assert_corrupt(&h.take());
        push(&mut d, &mut buf, (1, 1, true, 0), b"\x65slice", &mut h);
        assert_eq!(h.take(), idr_frame());
    }

    #[test]
    #[cfg(feature = "h264")]
    fn empty_payload_corrupt() {
        crate::testutil::init_logging();
        let mut d = h264();
        let mut buf = MarkBuf::new(65536);
        let mut h = Recorder::new(Accumulate::Yes);
        push(&mut d, &mut buf, (0, 0, true, 0), b"", &mut h);
        assert_corrupt(&h.take());
        push(&mut d, &mut buf, (1, 1, true, 0), b"\x65slice", &mut h);
        assert_eq!(h.take(), idr_frame());
    }

    /// Corruption after `frame_start` abandons the frame; the next frame recovers.
    #[test]
    #[cfg(feature = "h264")]
    fn recovery_after_corrupt() {
        crate::testutil::init_logging();
        let mut d = h264();
        let mut buf = MarkBuf::new(65536);
        let mut h = Recorder::new(Accumulate::Yes);
        push(&mut d, &mut buf, (0, 0, false, 0), b"\x7c\x85start", &mut h);
        assert_eq!(h.take().len(), 2); // FrameStart, Data(Start).

        // A STAP-A isn't allowed while a FU-A is in progress.
        push(
            &mut d,
            &mut buf,
            (1, 0, false, 0),
            b"\x18\x00\x02\x06x",
            &mut h,
        );
        assert_corrupt(&h.take());

        // The rest of the access unit is ignored until the next one starts.
        push(&mut d, &mut buf, (2, 1, true, 0), b"\x65slice", &mut h);
        assert_eq!(h.take(), idr_frame());
    }

    #[test]
    #[cfg(feature = "h264")]
    fn loss_within_frame() {
        crate::testutil::init_logging();
        let mut d = h264();
        let mut buf = MarkBuf::new(65536);
        let mut h = Recorder::new(Accumulate::Yes);
        push(&mut d, &mut buf, (0, 0, false, 0), b"\x7c\x85start", &mut h);
        h.take();
        push(&mut d, &mut buf, (3, 0, true, 2), b"\x7c\x45end", &mut h);
        assert_eq!(
            h.take(),
            vec![Event::Loss(LossReason::PacketLoss { packets: 2 })]
        );
        push(&mut d, &mut buf, (4, 1, true, 0), b"\x65slice", &mut h);
        assert_eq!(h.take(), idr_frame());
    }

    #[cfg(any(feature = "h264", feature = "h265"))]
    fn with_max_frame_bytes(
        mut d: Depacketizer<crate::PacketContext>,
        max_frame_bytes: usize,
    ) -> Depacketizer<crate::PacketContext> {
        let Depacketizer::Video(v) = &mut d else {
            panic!("expected a video depacketizer");
        };
        v.set_max_frame_bytes(max_frame_bytes);
        d
    }

    /// A frame which grows past the limit is abandoned, and the rest of it is
    /// skipped.
    #[test]
    #[cfg(feature = "h264")]
    fn h264_too_large() {
        crate::testutil::init_logging();
        let mut d = with_max_frame_bytes(h264(), 16);
        let mut buf = MarkBuf::new(65536);
        let mut h = Recorder::new(Accumulate::Yes);
        push(&mut d, &mut buf, (0, 0, false, 0), b"\x7c\x85start", &mut h);
        h.take();
        push(
            &mut d,
            &mut buf,
            (1, 0, false, 0),
            b"\x7c\x05middle!!",
            &mut h,
        );
        assert_eq!(
            h.take(),
            vec![Event::Loss(LossReason::TooLarge { limit: 16 })]
        );
        push(&mut d, &mut buf, (2, 0, true, 0), b"\x7c\x45end", &mut h);
        assert_eq!(h.take(), vec![]);
        push(&mut d, &mut buf, (3, 1, true, 0), b"\x65slice", &mut h);
        assert_eq!(h.take(), idr_frame());
    }

    /// In-band parameter sets, which have a non-zero `nal_ref_idc`, don't make
    /// a non-reference picture non-disposable.
    #[test]
    #[cfg(feature = "h264")]
    fn h264_disposable_with_parameter_sets() {
        crate::testutil::init_logging();
        for (slice, want) in [(&b"\x01slice"[..], true), (&b"\x21slice"[..], false)] {
            let mut d = h264();
            let mut buf = MarkBuf::new(65536);
            let mut h = Recorder::new(Accumulate::Yes);
            push(&mut d, &mut buf, (0, 0, false, 0), b"\x67\x4d\x00\x2a\x95\xa8\x1e\x00\x89\xf9\x61\x00\x00\x03\x00\x01\x00\x00\x03\x00\x32\x84", &mut h);
            push(
                &mut d,
                &mut buf,
                (1, 0, false, 0),
                b"\x68\xee\x3c\x80",
                &mut h,
            );
            push(&mut d, &mut buf, (2, 0, true, 0), slice, &mut h);
            let events = h.take();
            let flags: Vec<bool> = events
                .iter()
                .filter_map(|e| match e {
                    Event::FrameStart { is_disposable, .. }
                    | Event::FrameEnd { is_disposable, .. } => Some(*is_disposable),
                    _ => None,
                })
                .collect();
            assert_eq!(flags, [want, want], "{events:#?}");
        }
    }

    /// Under `Accumulate::No`, the limit covers data before `frame_start`...
    #[test]
    #[cfg(feature = "h264")]
    fn h264_too_large_before_frame_start() {
        crate::testutil::init_logging();
        let mut d = with_max_frame_bytes(h264(), 16);
        let mut buf = MarkBuf::new(65536);
        let mut h = Recorder::new(Accumulate::No);
        push(&mut d, &mut buf, (0, 0, false, 0), b"\x06sei-data", &mut h);
        assert_eq!(h.take(), vec![]);
        push(&mut d, &mut buf, (1, 0, false, 0), b"\x06sei-data", &mut h);
        assert_eq!(
            h.take(),
            vec![Event::Loss(LossReason::TooLarge { limit: 16 })]
        );
    }

    /// ...but not data after it, which isn't retained.
    #[test]
    #[cfg(feature = "h264")]
    fn h264_streaming_unlimited_after_frame_start() {
        crate::testutil::init_logging();
        let mut d = with_max_frame_bytes(h264(), 16);
        let mut buf = MarkBuf::new(65536);
        let mut h = Recorder::new(Accumulate::No);
        push(&mut d, &mut buf, (0, 0, false, 0), b"\x7c\x85start", &mut h);
        for seq in 1..10 {
            push(
                &mut d,
                &mut buf,
                (seq, 0, false, 0),
                b"\x7c\x05middle!!",
                &mut h,
            );
        }
        push(&mut d, &mut buf, (10, 0, true, 0), b"\x7c\x45end", &mut h);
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

    #[test]
    #[cfg(feature = "h265")]
    fn h265_too_large() {
        crate::testutil::init_logging();
        let mut d = with_max_frame_bytes(
            Depacketizer::new(&PayloadFormat::new("video", "h265", 90_000)).unwrap(),
            20,
        );
        let mut buf = MarkBuf::new(65536);
        let mut h = Recorder::new(Accumulate::Yes);
        // Prefix SEI NALs (type 39).
        push(
            &mut d,
            &mut buf,
            (0, 0, false, 0),
            b"\x4e\x01sei-data",
            &mut h,
        );
        assert_eq!(h.take(), vec![]);
        push(
            &mut d,
            &mut buf,
            (1, 0, false, 0),
            b"\x4e\x01sei-data-2",
            &mut h,
        );
        assert_eq!(
            h.take(),
            vec![Event::Loss(LossReason::TooLarge { limit: 20 })]
        );
    }

    /// The case `MarkBuf::set_max_retained` is for: a stream with a small
    /// in-progress frame stops receiving packets while another stream shares
    /// its buffer. The buffer discards the frame's data rather than growing
    /// without bound, and the depacketizer abandons the frame rather than
    /// reading discarded data.
    /// As `h264_evicted`, for H.265.
    #[test]
    #[cfg(feature = "h265")]
    fn h265_evicted() {
        crate::testutil::init_logging();
        let mut d = Depacketizer::new(&PayloadFormat::new("video", "h265", 90_000)).unwrap();
        let mut buf = MarkBuf::new(64);
        buf.set_max_retained(256);
        let mut h = Recorder::new(Accumulate::Yes);
        // FU start and end of an IDR_W_RADL.
        push(
            &mut d,
            &mut buf,
            (0, 0, false, 0),
            b"\x62\x01\x93start",
            &mut h,
        );
        h.take();
        for _ in 0..16 {
            buf.extend(&[0u8; 32]);
            buf.advance_unparsed(buf.end());
        }
        assert!(buf.capacity() <= 1024, "{}", buf.capacity());
        push(
            &mut d,
            &mut buf,
            (1, 0, true, 0),
            b"\x62\x01\x53end",
            &mut h,
        );
        assert_eq!(h.take(), vec![Event::Loss(LossReason::Evicted)]);
    }

    #[test]
    #[cfg(feature = "h264")]
    fn h264_evicted() {
        crate::testutil::init_logging();
        let mut d = h264();
        let mut buf = MarkBuf::new(64);
        buf.set_max_retained(256);
        let mut h = Recorder::new(Accumulate::Yes);
        push(&mut d, &mut buf, (0, 0, false, 0), b"\x7c\x85start", &mut h);
        h.take();

        // Another stream's packets.
        for _ in 0..16 {
            buf.extend(&[0u8; 32]);
            buf.advance_unparsed(buf.end());
        }
        assert!(buf.capacity() <= 1024, "{}", buf.capacity());

        push(&mut d, &mut buf, (1, 0, true, 0), b"\x7c\x45end", &mut h);
        assert_eq!(h.take(), vec![Event::Loss(LossReason::Evicted)]);
        push(&mut d, &mut buf, (2, 1, true, 0), b"\x65slice", &mut h);
        assert_eq!(h.take(), idr_frame());
    }

    #[test]
    #[cfg(feature = "h264")]
    fn loss_across_frames() {
        crate::testutil::init_logging();
        let mut d = h264();
        let mut buf = MarkBuf::new(65536);
        let mut h = Recorder::new(Accumulate::Yes);
        push(&mut d, &mut buf, (0, 0, true, 0), b"\x65slice", &mut h);
        assert_eq!(h.take(), idr_frame());
        push(&mut d, &mut buf, (2, 1, true, 1), b"\x41slice", &mut h);
        assert_eq!(
            h.take(),
            vec![
                Event::Loss(LossReason::PacketLoss { packets: 1 }),
                Event::FrameStart {
                    is_random_access_point: false,
                    is_disposable: false,
                    has_new_parameters: false,
                },
                Event::Data(Position::Complete, hex(b"\x41slice")),
                Event::FrameEnd {
                    is_random_access_point: false,
                    is_disposable: false,
                    has_new_parameters: false,
                    data: Some(hex(b"\x00\x00\x00\x06\x41slice")),
                },
            ]
        );
    }

    #[test]
    fn audio_events() {
        crate::testutil::init_logging();
        let mut d = Depacketizer::new(&PayloadFormat::new("audio", "pcmu", 8_000)).unwrap();
        let mut buf = MarkBuf::new(65536);
        let mut h = Recorder::new(Accumulate::Yes);
        push(&mut d, &mut buf, (0, 0, true, 0), b"abcd", &mut h);
        push(&mut d, &mut buf, (3, 4, true, 2), b"efgh", &mut h);
        assert_eq!(
            h.take(),
            vec![
                Event::AudioFrame(hex(b"abcd")),
                Event::Loss(LossReason::PacketLoss { packets: 2 }),
                Event::AudioFrame(hex(b"efgh")),
            ]
        );
    }

    /// With a payload type set, packets of other payload types (here comfort
    /// noise, payload type 13) are skipped, and loss reported on a skipped
    /// packet is reported with the next one depacketized.
    #[test]
    fn payload_type_filter() {
        crate::testutil::init_logging();
        let mut d = Depacketizer::new(&PayloadFormat::new("audio", "pcmu", 8_000))
            .unwrap()
            .with_payload_type(0);
        let mut buf = MarkBuf::new(65536);
        let mut h = Recorder::new(Accumulate::Yes);

        // Skipped packets aren't counted as loss, but loss before them is
        // reported.
        push_pt(&mut d, &mut buf, 13, (0, 0, true, 0), b"cn", &mut h);
        push_pt(&mut d, &mut buf, 0, (1, 2, true, 0), b"abcd", &mut h);
        assert_eq!(h.take(), vec![Event::AudioFrame(hex(b"abcd"))]);
        push_pt(&mut d, &mut buf, 13, (2, 6, true, 0), b"cn", &mut h);
        assert_eq!(h.take(), vec![]);
        push_pt(&mut d, &mut buf, 0, (3, 10, true, 0), b"efgh", &mut h);
        push_pt(&mut d, &mut buf, 13, (6, 14, true, 2), b"cn", &mut h);
        push_pt(&mut d, &mut buf, 13, (8, 16, true, 1), b"cn", &mut h);
        assert_eq!(h.take(), vec![Event::AudioFrame(hex(b"efgh"))]);
        push_pt(&mut d, &mut buf, 0, (9, 18, true, 0), b"ijkl", &mut h);
        assert_eq!(
            h.take(),
            vec![
                Event::Loss(LossReason::PacketLoss { packets: 3 }),
                Event::AudioFrame(hex(b"ijkl")),
            ]
        );
    }

    #[test]
    fn aac_corrupt() {
        crate::testutil::init_logging();
        let mut d = Depacketizer::new(
            &PayloadFormat::new("audio", "mpeg4-generic", 12_000)
                .with_channels(NonZeroU16::new(2).unwrap())
                .with_fmtp(
                    "profile-level-id=1;mode=AAC-hbr;sizelength=13;indexlength=3;\
                     indexdeltalength=3;config=1490",
                ),
        )
        .unwrap();
        let mut buf = MarkBuf::new(65536);
        let mut h = Recorder::new(Accumulate::Yes);
        push(&mut d, &mut buf, (0, 0, true, 0), b"\x00", &mut h);
        assert_corrupt(&h.take());

        // One AU header (size 4), then the AU.
        push(
            &mut d,
            &mut buf,
            (1, 1024, true, 0),
            b"\x00\x10\x00\x20abcd",
            &mut h,
        );
        assert_eq!(h.take(), vec![Event::AudioFrame(hex(b"abcd"))]);
    }

    #[test]
    fn message_events() {
        crate::testutil::init_logging();
        let mut d = Depacketizer::new(&PayloadFormat::new(
            "application",
            "vnd.onvif.metadata",
            90_000,
        ))
        .unwrap();
        let mut buf = MarkBuf::new(65536);
        let mut h = Recorder::new(Accumulate::Yes);
        push(&mut d, &mut buf, (0, 0, false, 0), b"<a>", &mut h);
        push(&mut d, &mut buf, (1, 0, true, 0), b"</a>", &mut h);
        assert_eq!(h.take(), vec![Event::MessageFrame(hex(b"<a></a>"))]);
    }

    #[test]
    fn onvif_gzip_encoding_name() {
        let d = MessageDepacketizer::<crate::PacketContext>::new(&PayloadFormat::new(
            "application",
            "vnd.onvif.metadata+gzip",
            0,
        ))
        .unwrap();
        assert_eq!(d.parameters().0, onvif::CompressionType::GzipCompressed);
    }

    /// A timestamp change mid-message discards the old message, but the new
    /// packet starts a new one.
    #[test]
    fn message_timestamp_change() {
        crate::testutil::init_logging();
        let mut d = Depacketizer::new(&PayloadFormat::new(
            "application",
            "vnd.onvif.metadata",
            90_000,
        ))
        .unwrap();
        let mut buf = MarkBuf::new(65536);
        let mut h = Recorder::new(Accumulate::Yes);
        push(&mut d, &mut buf, (0, 0, false, 0), b"<a>", &mut h);
        assert_eq!(h.take(), vec![]);
        push(&mut d, &mut buf, (1, 1, true, 0), b"<b/>", &mut h);
        let events = h.take();
        assert!(
            matches!(
                &events[..],
                [Event::Loss(LossReason::Corrupt { .. }), Event::MessageFrame(m)] if *m == hex(b"<b/>")
            ),
            "{events:#?}"
        );
    }

    /// A message which grows past the limit is abandoned, and the rest of it
    /// is skipped.
    #[test]
    fn message_too_large() {
        crate::testutil::init_logging();
        let mut d = Depacketizer::new(&PayloadFormat::new(
            "application",
            "vnd.onvif.metadata",
            90_000,
        ))
        .unwrap();
        let Depacketizer::Message(m) = &mut d else {
            panic!("expected a message depacketizer");
        };
        m.set_max_message_bytes(8);
        let mut buf = MarkBuf::new(65536);
        let mut h = Recorder::new(Accumulate::Yes);
        push(&mut d, &mut buf, (0, 0, false, 0), b"<abc>", &mut h);
        assert_eq!(h.take(), vec![]);
        push(&mut d, &mut buf, (1, 0, false, 0), b"<def>", &mut h);
        assert_eq!(
            h.take(),
            vec![Event::Loss(LossReason::TooLarge { limit: 8 })]
        );
        push(&mut d, &mut buf, (2, 0, true, 0), b"</a>", &mut h);
        assert_eq!(h.take(), vec![]);
        push(&mut d, &mut buf, (3, 1, false, 0), b"<a>", &mut h);
        push(&mut d, &mut buf, (4, 1, true, 0), b"</a>", &mut h);
        assert_eq!(h.take(), vec![Event::MessageFrame(hex(b"<a></a>"))]);

        // A single packet over the limit.
        push(&mut d, &mut buf, (5, 2, true, 0), b"<abcdef/>", &mut h);
        assert_eq!(
            h.take(),
            vec![Event::Loss(LossReason::TooLarge { limit: 8 })]
        );
    }

    /// Parses the RTP packets of one channel of an RTSP interleaved dump into
    /// `buf`, calling `f` with each.
    #[cfg(feature = "h264")]
    fn replay(
        dump: &[u8],
        channel: u8,
        clock_rate: u32,
        mut f: impl FnMut(&MarkBuf, ReceivedPacketMeta<crate::PacketContext>, u64, u16),
    ) {
        let mut buf = MarkBuf::new(4096);
        let mut prev: Option<(u16, u32, i64)> = None;
        let mut remaining = dump;
        while !remaining.is_empty() {
            assert_eq!(remaining[0], b'$');
            let len = u16::from_be_bytes([remaining[2], remaining[3]]);
            let (frame, rest) = remaining.split_at(4 + usize::from(len));
            remaining = rest;
            if frame[1] != channel {
                continue;
            }
            let pos = buf.end();
            buf.extend(&frame[4..]);
            buf.advance_unparsed(buf.end());
            let crate::rtp::ValidatedPacket {
                header, payload, ..
            } = crate::rtp::PacketHeader::validate(buf.split(pos, len.into())).unwrap();
            let raw = header.timestamp();
            let extended = match prev {
                None => i64::from(raw),
                Some((_, prev_raw, prev_extended)) => {
                    prev_extended + i64::from(raw.wrapping_sub(prev_raw) as i32)
                }
            };
            let loss = prev.map_or(0, |(s, _, _)| {
                header.sequence_number().wrapping_sub(s).wrapping_sub(1)
            });
            prev = Some((header.sequence_number(), raw, extended));
            let meta = ReceivedPacketMeta {
                ctx: crate::PacketContext::dummy(),
                payload_type: 96,
                timestamp: crate::Timestamp::new(extended, NonZeroU32::new(clock_rate).unwrap(), 0)
                    .unwrap(),
                sequence_number: header.sequence_number(),
                ssrc: header.ssrc(),
                mark: header.mark(),
                continuity: crate::rtp::Continuity::from_loss(loss),
                extensions: Default::default(),
            };
            f(
                &buf,
                meta,
                pos + u64::from(payload.start),
                payload.end - payload.start,
            );
        }
    }

    #[cfg(feature = "h264")]
    const BUNNY: &[u8] = include_bytes!("../../benches/bunny.rtsp");
    #[cfg(feature = "h264")]
    const BUNNY_H264_FMTP: &str = "packetization-mode=1;profile-level-id=42C01E;\
                                   sprop-parameter-sets=Z0LAHtkDxWhAAAADAEAAAAwDxYuS,aMuMsg==";
    #[cfg(feature = "h264")]
    const BUNNY_AAC_FMTP: &str = "profile-level-id=1;mode=AAC-hbr;sizelength=13;indexlength=3;\
                                  indexdeltalength=3;config=1490";

    /// The test harness's `Collector` and the `Recorder` produce identical
    /// frames; streamed data matches accumulated data.
    #[test]
    #[cfg(feature = "h264")]
    fn bunny_collector_vs_recorder() {
        crate::testutil::init_logging();
        for (channel, media, encoding, clock_rate, fmtp) in [
            (2, "video", "h264", 90_000, BUNNY_H264_FMTP),
            (0, "audio", "mpeg4-generic", 12_000, BUNNY_AAC_FMTP),
        ] {
            let new = || {
                Depacketizer::new(
                    &PayloadFormat::new(media, encoding, clock_rate)
                        .with_channels(NonZeroU16::new(2).unwrap())
                        .with_fmtp(fmtp),
                )
                .unwrap()
            };

            // The test harness.
            let mut d = new();
            let mut collected = Vec::new();
            let mut pending = testutil::Pending::default();
            replay(BUNNY, channel, clock_rate, |buf, meta, pos, len| {
                d.push(
                    &ReceivedPacketRef::new(meta, buf, pos, len),
                    &mut testutil::Collector::new(&mut pending, FrameFormat::TEST),
                );
                while let Some(item) = pending.pull() {
                    collected.push(match item.unwrap() {
                        testutil::Item::Video(f) => f.into_data(),
                        testutil::Item::Audio(f) => f.data().to_vec(),
                        _ => unreachable!(),
                    });
                }
            });
            assert!(collected.len() > 100);

            // Handler, accumulating in the default format and in `MP4` (which
            // checks streamed data against the accumulated frame).
            for format in [FrameFormat::TEST, FrameFormat::MP4] {
                let mut d = new();
                let mut h = Recorder::new(Accumulate::Yes);
                h.format = format;
                replay(BUNNY, channel, clock_rate, |buf, meta, pos, len| {
                    d.push(&ReceivedPacketRef::new(meta, buf, pos, len), &mut h);
                });
                let frames: Vec<Vec<u8>> = h
                    .take()
                    .into_iter()
                    .filter_map(|e| match e {
                        Event::FrameEnd { data, .. } => Some(data.unwrap().0),
                        Event::AudioFrame(d) => Some(d.0),
                        Event::FrameStart { .. } | Event::Data(..) => None,
                        e => panic!("unexpected event {e:?}"),
                    })
                    .collect();
                assert_eq!(frames.len(), collected.len());
                if format == FrameFormat::TEST {
                    for (i, (a, b)) in frames.iter().zip(&collected).enumerate() {
                        assert!(a == b, "frame {i} differs");
                    }
                }
            }

            // Handler, streaming.
            let mut d = new();
            let mut h = Recorder::new(Accumulate::No);
            replay(BUNNY, channel, clock_rate, |buf, meta, pos, len| {
                d.push(&ReceivedPacketRef::new(meta, buf, pos, len), &mut h);
            });
            let ends = h
                .take()
                .iter()
                .filter(|e| matches!(e, Event::FrameEnd { data: None, .. } | Event::AudioFrame(_)))
                .count();
            assert_eq!(ends, collected.len());
        }
    }

    /// As in 0.4.x, JPEG is accepted with media type `image` as well as `video`.
    #[test]
    fn jpeg_image_media_type() {
        let d =
            Depacketizer::<crate::PacketContext>::new(&PayloadFormat::new("image", "jpeg", 90_000));
        assert!(matches!(d, Ok(Depacketizer::Video(_))));
    }

    // See with: cargo test -- --nocapture codec::tests::print_sizes
    #[test]
    fn print_sizes() {
        crate::testutil::init_logging();
        for (name, size) in &[
            (
                "Depacketizer<crate::PacketContext>",
                std::mem::size_of::<Depacketizer<crate::PacketContext>>(),
            ),
            (
                "aac::Depacketizer",
                std::mem::size_of::<aac::Depacketizer<crate::PacketContext>>(),
            ),
            (
                "g723::Depacketizer",
                std::mem::size_of::<g723::Depacketizer>(),
            ),
            #[cfg(feature = "h264")]
            (
                "h264::Depacketizer",
                std::mem::size_of::<h264::Depacketizer<crate::PacketContext>>(),
            ),
            #[cfg(feature = "h265")]
            (
                "h265::Depacketizer",
                std::mem::size_of::<h265::Depacketizer<crate::PacketContext>>(),
            ),
            (
                "onvif::Depacketizer",
                std::mem::size_of::<onvif::Depacketizer<crate::PacketContext>>(),
            ),
            (
                "simple_audio::Depacketizer",
                std::mem::size_of::<simple_audio::Depacketizer>(),
            ),
            ("VideoParameters", std::mem::size_of::<VideoParameters>()),
            ("AudioParameters", std::mem::size_of::<AudioParameters>()),
            (
                "MessageParameters",
                std::mem::size_of::<MessageParameters>(),
            ),
        ] {
            tracing::info!("{name:-40} {size:4}");
        }
    }

    #[test]
    fn parse_fmtp() {
        crate::testutil::init_logging();

        assert_matches!(FmtpParser::new("").collect::<Vec<_>>().as_slice(), &[]);
        assert_matches!(FmtpParser::new(";").collect::<Vec<_>>().as_slice(), &[]);
        assert_matches!(FmtpParser::new(";;").collect::<Vec<_>>().as_slice(), &[]);
        assert_matches!(
            FmtpParser::new("a=b").collect::<Vec<_>>().as_slice(),
            &[("a", "b")]
        );
        assert_matches!(
            FmtpParser::new("a=").collect::<Vec<_>>().as_slice(),
            &[("a", "")]
        );
        assert_matches!(
            FmtpParser::new("a==").collect::<Vec<_>>().as_slice(),
            &[("a", "=")]
        );
        assert_matches!(
            FmtpParser::new("=a").collect::<Vec<_>>().as_slice(),
            &[("", "a")]
        );
        assert_matches!(
            FmtpParser::new("==a").collect::<Vec<_>>().as_slice(),
            &[("", "=a")]
        );
        assert_matches!(
            FmtpParser::new("=").collect::<Vec<_>>().as_slice(),
            &[("", "")]
        );
        assert_matches!(
            FmtpParser::new("a").collect::<Vec<_>>().as_slice(),
            &[("a", "")]
        );
        assert_matches!(
            FmtpParser::new("a=b=").collect::<Vec<_>>().as_slice(),
            &[("a", "b=")]
        );
        assert_matches!(
            FmtpParser::new("a=b;c=d").collect::<Vec<_>>().as_slice(),
            &[("a", "b"), ("c", "d")]
        );
        assert_matches!(
            FmtpParser::new(";;a=b;cd;e=f==;;")
                .collect::<Vec<_>>()
                .as_slice(),
            &[("a", "b"), ("cd", ""), ("e", "f==")]
        );
    }

    /// Checks that `VideoFrameEnd::is_usable` agrees with tier 0
    /// `FrameDeps` checked by a `DecodeTracker` that's delivered every frame,
    /// over random sequences of frames and losses.
    #[test]
    fn is_usable_matches_tracker() {
        let mut seed = 0x2545_f491_4f6c_dd1du64;
        let mut rand = move |n: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % n
        };
        for _ in 0..2000 {
            let mut old = DecodabilityState::default().current;
            let mut deps = deps::DepsState::default();
            let mut tracker = deps::DecodeTracker::default();
            let mut history = Vec::new();
            let mut leading = false; // RASL pictures may follow.

            // A frame may be missing its start only after reported loss, or
            // at the stream's start (when the depacketizer joined mid-NAL).
            let mut after_loss = true;
            for _ in 0..40 {
                if rand(20) == 0 {
                    history.push("loss".to_owned());
                    old.tainted = true;
                    deps.loss();
                    after_loss = true;
                    continue;
                }
                let rap = rand(8) == 0;
                let rasl = !rap && leading && rand(2) == 0;
                let breaks_link = rap && rand(2) == 0;
                let disposable = !rap && rand(3) == 0;
                let missing_prefix = std::mem::take(&mut after_loss) && rand(3) == 0;
                leading = rap || (leading && rasl);
                let want = old.update(rap, rasl, breaks_link, missing_prefix);
                let d = deps.end(&deps::FrameFacts {
                    is_random_access_point: rap,
                    is_disposable: disposable,
                    is_rasl: rasl,
                    breaks_link,
                    missing_prefix,
                    temporal_id: 0,
                    pic_refs: None,
                });
                let got = tracker.can_use(&d);
                history.push(format!(
                    "rap={rap} rasl={rasl} breaks_link={breaks_link} disp={disposable} \
                     missing_prefix={missing_prefix} \
                     is_usable={want} tracker={got} {d:?}"
                ));
                assert_eq!(want, got, "{history:#?}");
                tracker.delivered(&d);
            }
        }
    }
}
