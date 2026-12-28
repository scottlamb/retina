// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! H.265 NAL unit parsing.
//!
//! This is an internal module, `pub` only for the benefit of fuzz testing.
//!
//! Relevant specifications:
//!
//! * [ITU-T H.265 "High efficiency video coding"](https://www.itu.int/rec/T-REC-H.265) is the
//!   main H.265 specification, including all the RBSP layouts described here.
//! * [ISO/IEC 14496-15 "Carriage of network abstraction layer (NAL) unit structured video in the ISO base media file format"](https://www.iso.org/standard/68933.html)
//!   defines the format of the RFC 6381 codec ID. I have been unable to
//!   find a legal, free copy of the finalized document. There is
//!   [this working draft](https://web.archive.org/web/20240522021156/https://mpeg.chiariglione.org/standards/mpeg-4/carriage-nal-unit-structured-video-iso-base-media-file-format/wd-isoiec-14496).
//!   and [ISO/IEC 14496-15:2013/DCOR 1](https://mpeg.chiariglione.org/standards/mpeg-4/avc-file-format/text-isoiec-14496-152013dcor-1.html)
//!   which contains an important correction.

use h264_reader::rbsp::{BitRead, BitReaderError};

use crate::{codec::AllPixelDimensions, to_usize};

/// Whether a unit type is VCL or non-VCL, as defined in T.REC H.265 Table 7-1.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum UnitTypeClass {
    Vcl {
        /// True iff this is part of an intra random access point (IRAP)
        /// picture: `nal_unit_type` in `BLA_W_LP..=RSV_IRAP_VCL23`.
        irap: bool,
    },
    NonVcl,
}

/// NAL unit type, as in T.REC H.265 Table 7-1.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub enum UnitType {
    TrailN = 0,
    TrailR = 1,
    TsaN = 2,
    TsaR = 3,
    StsaN = 4,
    StsaR = 5,
    RadlN = 6,
    RadlR = 7,
    RaslN = 8,
    RaslR = 9,
    RsvVclN10 = 10,
    RsvVclR11 = 11,
    RsvVclN12 = 12,
    RsvVclR13 = 13,
    RsvVclN14 = 14,
    RsvVclR15 = 15,
    BlaWLp = 16,
    BlaWRadl = 17,
    BlaNLp = 18,
    IdrWRadl = 19,
    IdrNLp = 20,
    CraNut = 21,
    RsvIrapVcl22 = 22,
    RsvIrapVcl23 = 23,
    RsvVcl24 = 24,
    RsvVcl25 = 25,
    RsvVcl26 = 26,
    RsvVcl27 = 27,
    RsvVcl28 = 28,
    RsvVcl29 = 29,
    RsvVcl30 = 30,
    RsvVcl31 = 31,
    VpsNut = 32,
    SpsNut = 33,
    PpsNut = 34,

    /// Access unit delimiter.
    AudNut = 35,

    /// End of sequence.
    EosNut = 36,

    /// End of bitstream.
    EobNut = 37,
    FdNut = 38,
    PrefixSeiNut = 39,
    SuffixSeiNut = 40,
    RsvNvcl41 = 41,
    RsvNvcl42 = 42,
    RsvNvcl43 = 43,
    RsvNvcl44 = 44,
    RsvNvcl45 = 45,
    RsvNvcl46 = 46,
    RsvNvcl47 = 47,
    Unspec48 = 48,
    Unspec49 = 49,
    Unspec50 = 50,
    Unspec51 = 51,
    Unspec52 = 52,
    Unspec53 = 53,
    Unspec54 = 54,
    Unspec55 = 55,
    Unspec56 = 56,
    Unspec57 = 57,
    Unspec58 = 58,
    Unspec59 = 59,
    Unspec60 = 60,
    Unspec61 = 61,
    Unspec62 = 62,
    Unspec63 = 63,
}

impl UnitType {
    /// Returns true iff this is a VCL NAL unit of a sub-layer non-reference
    /// picture: `TRAIL_N`, `TSA_N`, `STSA_N`, `RADL_N`, `RASL_N`, or a reserved
    /// `RSV_VCL_N*` type.
    pub fn is_sub_layer_non_reference(self) -> bool {
        (self as u8) < 16 && (self as u8).is_multiple_of(2)
    }

    pub fn unit_type_class(self) -> UnitTypeClass {
        match self {
            UnitType::TrailN
            | UnitType::TrailR
            | UnitType::TsaN
            | UnitType::TsaR
            | UnitType::StsaN
            | UnitType::StsaR
            | UnitType::RadlN
            | UnitType::RadlR
            | UnitType::RaslN
            | UnitType::RaslR
            | UnitType::RsvVclN10
            | UnitType::RsvVclR11
            | UnitType::RsvVclN12
            | UnitType::RsvVclR13
            | UnitType::RsvVclN14
            | UnitType::RsvVclR15
            | UnitType::RsvVcl24
            | UnitType::RsvVcl25
            | UnitType::RsvVcl26
            | UnitType::RsvVcl27
            | UnitType::RsvVcl28
            | UnitType::RsvVcl29
            | UnitType::RsvVcl30
            | UnitType::RsvVcl31 => UnitTypeClass::Vcl { irap: false },
            // H.265 section 7.4.2.2 / Table 7-1: nal_unit_type values in the
            // range BLA_W_LP..=RSV_IRAP_VCL23 are intra random access point
            // (IRAP) pictures. This includes CRA and BLA, not just IDR.
            UnitType::BlaWLp
            | UnitType::BlaWRadl
            | UnitType::BlaNLp
            | UnitType::IdrWRadl
            | UnitType::IdrNLp
            | UnitType::CraNut
            | UnitType::RsvIrapVcl22
            | UnitType::RsvIrapVcl23 => UnitTypeClass::Vcl { irap: true },
            _ => UnitTypeClass::NonVcl,
        }
    }
}

impl TryFrom<u8> for UnitType {
    type Error = Error;

    fn try_from(value: u8) -> Result<Self, Self::Error> {
        if value > 63 {
            return Err(Error(format!("NAL 0x{:02X} is out of range", value)));
        }

        // SAFETY: `UnitType` is `repr(u8)` and C-like; `value` is in range.
        Ok(unsafe { std::mem::transmute::<u8, UnitType>(value) })
    }
}

impl From<UnitType> for u8 {
    fn from(t: UnitType) -> u8 {
        // SAFETY: `UnitType` is `repr(u8)` and C-like.
        unsafe { std::mem::transmute(t) }
    }
}

/// `nal_unit_header` as in T.REC H.265 section 7.3.1.2.
///
/// ```text
/// 0                   1
/// 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6
/// +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
/// |F|ttttttttttttt|lllllllll|TTTTT|
/// +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
///
/// F: forbidden_zero_bit, must be 0.
/// t: unit_type, in [0, 63].
/// l: nuh_layer_id, in [0, 63].
/// T: nuh_temporal_id_plus1, in [1, 7].
/// ```

#[derive(Copy, Clone, Eq, PartialEq)]
pub struct Header([u8; 2]);

impl std::fmt::Debug for Header {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Header")
            .field("unit_type", &self.unit_type())
            .field("nuh_layer_id", &self.nuh_layer_id())
            .field("nuh_temporal_id_plus1", &self.nuh_temporal_id_plus1())
            .finish()
    }
}

impl TryFrom<[u8; 2]> for Header {
    type Error = Error;

    fn try_from(value: [u8; 2]) -> Result<Self, Self::Error> {
        if (value[0] & 0b1000_0000) != 0 {
            return Err(Error(format!(
                "forbidden zero bit is set in NAL header 0x{:02X}{:02X}",
                value[0], value[1]
            )));
        }
        if (value[1] & 0b111) == 0 {
            return Err(Error(format!(
                "zero temporal_id_plus1 in NAL header 0x{:02X}{:02X}",
                value[0], value[1]
            )));
        }
        Ok(Self(value))
    }
}

impl std::ops::Deref for Header {
    type Target = [u8; 2];

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl Header {
    /// Returns a new header of the given unit type.
    pub fn with_unit_type(self, t: UnitType) -> Self {
        let mut out = self.0;
        out[0] = (out[0] & 0b1000_0001) | (u8::from(t) << 1);
        Self(out)
    }

    /// The NAL unit type.
    pub fn unit_type(self) -> UnitType {
        UnitType::try_from(self.0[0] >> 1).expect("6-bit value must be valid NAL type")
    }

    /// The `nuh_layer_id`, as a 6-bit value.
    pub fn nuh_layer_id(self) -> u8 {
        (self.0[0] & 0b1) << 5 | (self.0[1] >> 3)
    }

    /// The `num_temporal_id_plus1`, as a non-zero 3-bit value.
    pub fn nuh_temporal_id_plus1(self) -> u8 {
        self.0[1] & 0b111
    }
}

/// Splits a NAL unit into the header and a `BitReader` that can be used with
/// the respective NAL type's `from_bits` method.
pub fn split(nal: &[u8]) -> Result<(Header, impl BitRead + '_), Error> {
    let Some((hdr_bytes, rest)) = nal.split_first_chunk::<2>() else {
        return Err(Error("NAL unit too short".to_owned()));
    };
    let header = Header::try_from(*hdr_bytes)?;
    let bytes = h264_reader::rbsp::ByteReader::without_skip(rest);
    let bits = h264_reader::rbsp::BitReader::new(bytes);
    Ok((header, bits))
}

#[derive(Clone, Debug, derive_more::Display, derive_more::Error)]
#[display("{_0}")]
pub struct Error(#[error(not(source))] pub(crate) String);

impl From<BitReaderError> for Error {
    fn from(e: BitReaderError) -> Self {
        Error(format!("{:?}", e))
    }
}

// T.REC H.265 section 7.3.2.2
#[derive(Debug)]
#[allow(dead_code)]
pub struct Sps {
    sps_max_sub_layers_minus1: u8,
    sps_temporal_id_nesting_flag: bool,
    profile_tier_level: ProfileTierLevel,
    chroma_format_idc: u8,
    pic_width_in_luma_samples: u32,
    pic_height_in_luma_samples: u32,
    conformance_window: Option<ConformanceWindow>,
    bit_depth_luma_minus8: u8,
    bit_depth_chroma_minus8: u8,
    short_term_pic_ref_sets: Vec<ShortTermRefPicSet>,
    vui: Option<VuiParameters>,
    separate_colour_plane_flag: bool,
    log2_max_pic_order_cnt_lsb: u8,

    /// `(lt_ref_pic_poc_lsb_sps, used_by_curr_pic_lt_sps_flag)` for each
    /// candidate long-term reference picture, if `long_term_ref_pics_present_flag`.
    long_term_ref_pics_sps: Option<Vec<(u32, bool)>>,
}

impl Sps {
    pub fn from_bits<R: BitRead>(mut r: R) -> Result<Self, Error> {
        // See T.REC H.265 section 7.3.2.2.1, seq_parameter_set_rbsp.
        r.skip(4, "sps_video_parameter_set_id")?;
        let sps_max_sub_layers_minus1: u8 = r.read::<3, _>("sps_max_sub_layers_minus1")?;
        if sps_max_sub_layers_minus1 > 6 {
            return Err(Error(
                "sps_max_sub_layers_minus1 must be in [0, 6]".to_owned(),
            ));
        }
        let sps_temporal_id_nesting_flag = r.read_bit("sps_temporal_id_nesting_flag")?;
        let profile_tier_level =
            ProfileTierLevel::from_bits(&mut r, true, sps_max_sub_layers_minus1)?;
        let _ = r.read_ue("sps_seq_parameter_set_id")?;
        let chroma_format_idc = r.read_ue("chroma_format_idc")?;
        if chroma_format_idc > 3 {
            return Err(Error("chroma_format_idc must be in [0, 3]".to_owned()));
        }
        let chroma_format_idc = chroma_format_idc as u8;
        let separate_colour_plane_flag =
            chroma_format_idc == 3 && r.read_bit("separate_colour_plane_flag")?;
        let pic_width_in_luma_samples = r.read_ue("pic_width_in_luma_samples")?;
        let pic_height_in_luma_samples = r.read_ue("pic_height_in_luma_samples")?;
        let conformance_window = if r.read_bit("conformance_window_flag")? {
            Some(ConformanceWindow::from_bits(&mut r)?)
        } else {
            None
        };
        let bit_depth_luma_minus8 = r.read_ue("bit_depth_luma_minus8")?;
        if bit_depth_luma_minus8 > 8 {
            return Err(Error("bit_depth_luma_minus8 must be in [0, 8]".to_owned()));
        }
        let bit_depth_luma_minus8 = bit_depth_luma_minus8 as u8;
        let bit_depth_chroma_minus8 = r.read_ue("bit_depth_chroma_minus8")?;
        if bit_depth_chroma_minus8 > 8 {
            return Err(Error(
                "bit_depth_chroma_minus8 must be in [0, 8]".to_owned(),
            ));
        }
        let bit_depth_chroma_minus8 = bit_depth_chroma_minus8 as u8;
        let log2_max_pic_order_cnt_lsb_minus4 = r.read_ue("log2_max_pic_order_cnt_lsb_minus4")?;
        if log2_max_pic_order_cnt_lsb_minus4 > 12 {
            return Err(Error(
                "log2_max_pic_order_cnt_lsb_minus4 must be in [0, 12]".to_owned(),
            ));
        }
        let sps_sub_layer_ordering_info_present_flag =
            r.read_bit("sps_sub_layer_ordering_info_present_flag")?;
        {
            let start = if sps_sub_layer_ordering_info_present_flag {
                0
            } else {
                sps_max_sub_layers_minus1
            };
            for _ in start..=sps_max_sub_layers_minus1 {
                let sps_max_dec_pic_buffering_minus1 =
                    r.read_ue("sps_max_dec_pic_buffering_minus1")?;
                if sps_max_dec_pic_buffering_minus1 > 15 {
                    // `MaxDpbSize` must be at most 16, except in Level 8.5
                    // ("a suitable label for bitstreams that can exceed the
                    // limits of all other specified levels"), which we won't
                    // consider. H.265 section A.4.2 specifies bounds tighter
                    // than 16 in some cases.
                    return Err(Error(
                        "sps_max_dec_pic_buffering_minus1 must be in [0, 15]".to_owned(),
                    ));
                }
                let _sps_max_num_reorder_pics = r.read_ue("sps_max_num_reorder_pics")?;
                let _sps_max_latency_increase_plus1 =
                    r.read_ue("sps_max_latency_increase_plus1")?;
            }
        }
        let _ = r.read_ue("log2_min_luma_coding_block_size_minus3")?;
        let _ = r.read_ue("log2_diff_max_min_luma_coding_block_size")?;
        let _ = r.read_ue("log2_min_luma_transform_block_size_minus2")?;
        let _ = r.read_ue("log2_diff_max_min_luma_transform_block_size")?;
        let _ = r.read_ue("max_transform_hierarchy_depth_inter")?;
        let _ = r.read_ue("max_transform_hierarchy_depth_intra")?;
        let scaling_list_enabled_flag = r.read_bit("scaling_list_enabled_flag")?;
        if scaling_list_enabled_flag {
            let sps_scaling_list_data_present_flag =
                r.read_bit("sps_scaling_list_data_present_flag")?;
            if sps_scaling_list_data_present_flag {
                let _scaling_list_data = ScalingListData::from_bits(&mut r)?;
            }
        }
        let _ = r.read_bit("amp_enabled_flag")?;
        let _ = r.read_bit("sample_adaptive_offset_enabled_flag")?;
        let pcm_enabled_flag = r.read_bit("pcm_enabled_flag")?;
        if pcm_enabled_flag {
            r.skip(4, "pcm_sample_bit_depth_luma_minus1")?;
            r.skip(4, "pcm_sample_bit_depth_chroma_minus1")?;
            let _log2_min_pcm_luma_coding_block_size_minus3 =
                r.read_ue("log2_min_pcm_luma_coding_block_size_minus3")?;
            let _log2_diff_max_min_pcm_luma_coding_block_size =
                r.read_ue("log2_diff_max_min_pcm_luma_coding_block_size")?;
            let _pcm_loop_filter_disabled_flag = r.read_bit("pcm_loop_filter_disabled_flag")?;
        }
        let num_short_term_ref_pic_sets = r.read_ue("num_short_term_ref_pic_sets")?;
        if num_short_term_ref_pic_sets > 64 {
            return Err(Error(
                "num_short_term_ref_pic_sets must be in [0, 64]".to_owned(),
            ));
        }
        let mut short_term_pic_ref_sets = Vec::with_capacity(to_usize(num_short_term_ref_pic_sets));
        for _ in 0..num_short_term_ref_pic_sets as usize {
            let next =
                ShortTermRefPicSet::from_bits::<_, Error>(&mut r, &short_term_pic_ref_sets, false)?;
            short_term_pic_ref_sets.push(next);
        }
        let long_term_ref_pics_present_flag = r.read_bit("long_term_ref_pics_present_flag")?;
        let long_term_ref_pics_sps = if long_term_ref_pics_present_flag {
            let num_long_term_ref_pics_sps = r.read_ue("num_long_term_ref_pics_sps")?;
            if num_long_term_ref_pics_sps > 32 {
                return Err(Error(
                    "num_long_term_ref_pics_sps must be in [0, 32]".to_owned(),
                ));
            }
            let mut v = Vec::with_capacity(to_usize(num_long_term_ref_pics_sps));
            for _i in 0..num_long_term_ref_pics_sps {
                let lsb = r.read_var(
                    log2_max_pic_order_cnt_lsb_minus4 + 4,
                    "lt_ref_pic_poc_lsb_sps",
                )?;
                let used = r.read_bit("used_by_curr_pic_lt_sps_flag")?;
                v.push((lsb, used));
            }
            Some(v)
        } else {
            None
        };
        let _ = r.read_bit("sps_temporal_mvp_enabled_flag")?;
        let _ = r.read_bit("strong_intra_smoothing_enabled_flag")?;
        let vui = if r.read_bit("vui_parameters_present_flag")? {
            Some(VuiParameters::from_bits(&mut r, sps_max_sub_layers_minus1)?)
        } else {
            None
        };
        let sps_extension_flag = r.read_bit("sps_extension_flag")?;
        if sps_extension_flag {
            let sps_range_extension_flag = r.read_bit("sps_range_extension_flag")?;
            let sps_multilayer_extension_flag = r.read_bit("sps_multilayer_extension_flag")?;
            let sps_3d_extension_flag = r.read_bit("sps_3d_extension_flag")?;
            let sps_scc_extension_flag = r.read_bit("sps_scc_extension_flag")?;
            let sps_extension_4bits: u8 = r.read::<4, _>("sps_extension_4bits")?;
            if sps_range_extension_flag {
                // H.265 section 7.3.2.2.2, `sps_range_extension`.
                r.skip(9, "sps_range_extension")?;
            }
            if sps_multilayer_extension_flag {
                // H.265 section F.7.3.2.2.4, `sps_multilayer_extension`.
                r.skip(1, "inter_view_mv_vert_constraint_flag")?;
            }
            if sps_3d_extension_flag {
                // H.265 section I.7.3.2.2.5, `sps_3d_extension`.
                // d == 0
                r.skip(1, "iv_di_mc_enabled_flag")?;
                r.skip(1, "iv_mv_scal_enabled_flag")?;
                let _ = r.read_ue("log2_ivmc_sub_pb_size_minus3")?;
                r.skip(1, "iv_res_pred_enabled_flag")?;
                r.skip(1, "depth_ref_enabled_flag")?;
                r.skip(1, "vsp_mc_enabled_flag")?;
                r.skip(1, "dbbp_enabled_flag")?;

                // d == 1
                r.skip(1, "iv_di_mc_enabled_flag")?;
                r.skip(1, "iv_mv_scal_enabled_flag")?;
                r.skip(1, "tex_mc_enabled_flag")?;
                let _ = r.read_ue("log2_texmc_sub_pb_size_minus3")?;
                r.skip(1, "intra_contour_enabled_flag")?;
                r.skip(1, "intra_dc_only_wedge_enabled_flag")?;
                r.skip(1, "cqt_cu_part_pred_enabled_flag")?;
                r.skip(1, "inter_dc_only_enabled_flag")?;
                r.skip(1, "skip_intra_enabled_flag")?;
            }
            if sps_scc_extension_flag {
                // H.265 section 7.3.2.2.3, `sps_scc_extension`.
                r.skip(1, "sps_curr_pic_ref_enabled_flag")?;
                if r.read_bit("palette_mode_enabled_flag")? {
                    let _ = r.read_ue("palette_max_size")?;
                    let _ = r.read_ue("delta_palette_max_predictor_size")?;
                    if r.read_bit("sps_palette_predictor_initializers_present_flag")? {
                        let num_minus1 =
                            r.read_ue("sps_num_palette_predictor_initializers_minus1")?;
                        let num_comps = if chroma_format_idc == 0 { 1 } else { 3 };
                        for comp in 0..num_comps {
                            let bit_depth = 8 + u32::from(if comp == 0 {
                                bit_depth_luma_minus8
                            } else {
                                bit_depth_chroma_minus8
                            });
                            for _ in 0..=num_minus1 {
                                r.skip(bit_depth, "sps_palette_predictor_initializer")?;
                            }
                        }
                    }
                }
                r.skip(2, "motion_vector_resolution_control_idc")?;
                r.skip(1, "intra_boundary_filtering_disabled_flag")?;
            }
            if sps_extension_4bits != 0 {
                return Err(Error("sps_extension_4bits unimplemented".to_owned()));
            }
        }
        r.finish_rbsp()?;
        Ok(Self {
            sps_max_sub_layers_minus1,
            sps_temporal_id_nesting_flag,
            profile_tier_level,
            chroma_format_idc,
            pic_width_in_luma_samples,
            pic_height_in_luma_samples,
            conformance_window,
            bit_depth_luma_minus8,
            bit_depth_chroma_minus8,
            short_term_pic_ref_sets,
            vui,
            separate_colour_plane_flag,
            log2_max_pic_order_cnt_lsb: (log2_max_pic_order_cnt_lsb_minus4 + 4) as u8,
            long_term_ref_pics_sps,
        })
    }

    pub(crate) fn profile(&self) -> &Profile {
        self.profile_tier_level
            .profile
            .as_ref()
            .expect("profile must be set on sps")
    }

    pub(crate) fn general_level_idc(&self) -> u8 {
        self.profile_tier_level.general_level_idc
    }

    /// The maximum sub layers, in the range [1, 7].
    pub fn max_sub_layers(&self) -> u8 {
        self.sps_max_sub_layers_minus1 + 1
    }

    pub fn temporal_id_nesting_flag(&self) -> bool {
        self.sps_temporal_id_nesting_flag
    }

    pub fn vui(&self) -> Option<&VuiParameters> {
        self.vui.as_ref()
    }

    /// Returns the pixel dimensions, unless the conformance cropping window is
    /// larger than the picture.
    pub fn all_pixel_dimensions(&self) -> Result<AllPixelDimensions, Error> {
        let coded_width: u16 = self
            .pic_width_in_luma_samples
            .try_into()
            .map_err(|_| Error("bad pic_width_in_luma_samples".to_owned()))?;
        let coded_height: u16 = self
            .pic_height_in_luma_samples
            .try_into()
            .map_err(|_| Error("bad pic_height_in_luma_samples".to_owned()))?;
        let mut display_width = coded_width;
        let mut display_height = coded_height;
        if let Some(ref c) = self.conformance_window {
            // Subtract out the conformance window, which is specified in
            // *chroma* samples.
            let width_shift = u32::from(self.chroma_format_idc == 1 || self.chroma_format_idc == 2);
            let height_shift = u32::from(self.chroma_format_idc == 1);
            let sub_width = c
                .left_offset
                .checked_add(c.right_offset)
                .and_then(|x| x.checked_shl(width_shift))
                .and_then(|x| x.try_into().ok())
                .ok_or_else(|| Error("bad conformance window".to_owned()))?;
            let sub_height = c
                .top_offset
                .checked_add(c.bottom_offset)
                .and_then(|x| x.checked_shl(height_shift))
                .and_then(|x| x.try_into().ok())
                .ok_or_else(|| Error("bad conformance window".to_owned()))?;
            display_width = display_width
                .checked_sub(sub_width)
                .ok_or_else(|| Error("bad conformance window".to_owned()))?;
            display_height = display_height
                .checked_sub(sub_height)
                .ok_or_else(|| Error("bad conformance window".to_owned()))?;
        }
        Ok(AllPixelDimensions {
            display: (display_width, display_height),
            coded: (coded_width, coded_height),
        })
    }

    pub fn rfc6381_codec(&self) -> String {
        let profile = self.profile();

        // See ISO/IEC 14496-15, or the working draft mentioned in the
        // module-level doc comment, Section E.3.

        // > When the first element of a value is a code indicating a codec from
        // > the High Efficiency Video Coding specification (ISO/IEC 23008-2),
        // > as documented in clause 8 (such as 'hev1', 'hev2', 'hvc1', 'hvc2',
        // > 'shv1' or 'shc1'), the elements following are a series of values
        // > from the HEVC or SHVC decoder configuration record, separated by
        // > period characters (“.”). In all numeric encodings, leading zeroes
        // > may be omitted,

        // > 1. the general_profile_space, encoded as no character
        // >    (general_profile_space == 0), or ‘A’, ‘B’, ‘C’ for
        // >    general_profile_space 1, 2, 3, followed by the general_profile_idc
        // >    encoded as a decimal number;
        let general_profile_space = match profile.general_profile_space() {
            0 => "",
            1 => "A",
            2 => "B",
            3 => "C",
            _ => unreachable!("profile_space is 2 bits"),
        };
        let general_profile_idc = profile.general_profile_idc();

        // > 2. the 32 bits of the general_profile_compatibility_flags, but in
        //   reverse bit order, i.e. with
        //   general_profile_compatibility_flag[ 31 ] as the most significant
        //   bit, followed by general_profile_compatibility_flag[ 30 ], and down
        //   to general_profile_compatibility_flag[ 0 ] as the least significant
        //   bit, where general_profile_compatibility_flag[ i ] for i in the
        //   range of 0 to 31, inclusive, are specified in ISO/IEC 23008-2,
        //   encoded in hexadecimal (leading zeroes may be omitted);
        //
        // Note: the above is corrected text from ISO/IEC 14496-15:2013/DCOR
        // 1. Earlier copies did not specify that the bits should be reversed!
        let general_profile_compatibility_flags =
            profile.general_profile_compatibility_flags().reverse_bits();

        // > 3. the general_tier_flag, encoded as ‘L’ (general_tier_flag==0) or
        // >    ‘H’ (general_tier_flag==1), followed by the general_level_idc,
        // >    encoded as a decimal number;
        let general_tier_flag = match profile.general_tier_flag() {
            true => "H",
            false => "L",
        };
        let general_level_idc = self.profile_tier_level.general_level_idc;
        let mut out = format!(
            "hvc1.{general_profile_space}{general_profile_idc}.{general_profile_compatibility_flags:X}.{general_tier_flag}{general_level_idc}"
        );

        // > 4. each of the 6 bytes of the constraint flags, starting from the
        //      byte containing the general_progressive_source_flag, each encoded
        //      encoded as a hexadecimal number, and the encoding of each byte
        //      separated by a period; trailing bytes that are zero may be
        //      omitted.
        let mut general_constraint_indicator_flags =
            &profile.general_constraint_indicator_flags()[..];
        while let [head @ .., 0] = general_constraint_indicator_flags {
            if head.is_empty() {
                // don't omit the leading byte, even if 0.
                break;
            }
            general_constraint_indicator_flags = head;
        }
        use std::fmt::Write as _;
        for b in general_constraint_indicator_flags {
            write!(&mut out, ".{b:02X}").expect("write to String should succeed");
        }
        out
    }

    pub(crate) fn chroma_format_idc(&self) -> u8 {
        self.chroma_format_idc
    }

    pub(crate) fn bit_depth_luma_minus8(&self) -> u8 {
        self.bit_depth_luma_minus8
    }

    pub(crate) fn bit_depth_chroma_minus8(&self) -> u8 {
        self.bit_depth_chroma_minus8
    }
}

/// Conformance cropping window, in luma samples.
#[derive(Debug)]
pub struct ConformanceWindow {
    pub left_offset: u32,
    pub right_offset: u32,
    pub top_offset: u32,
    pub bottom_offset: u32,
}

impl ConformanceWindow {
    pub fn from_bits<R: BitRead>(r: &mut R) -> Result<Self, BitReaderError> {
        let left_offset = r.read_ue("left_offset")?;
        let right_offset = r.read_ue("right_offset")?;
        let top_offset = r.read_ue("top_offset")?;
        let bottom_offset = r.read_ue("bottom_offset")?;
        Ok(Self {
            left_offset,
            right_offset,
            top_offset,
            bottom_offset,
        })
    }
}

/// H.265 section 7.3.3, `profile_tier_level`, `if( profilePresentFlag )` block.
#[derive(Debug)]
pub struct Profile(pub [u8; 11]);

impl Profile {
    pub fn from_bits<R: BitRead>(r: &mut R) -> Result<Self, BitReaderError> {
        Ok(Profile(r.read_to("profile")?))
    }

    #[inline]
    pub fn general_profile_space(&self) -> u8 {
        self.0[0] >> 6
    }

    /// Returns the `general_profile_compatibility_flags` as defined in ISO/IEC 14496-15 section 8.3.3.1.3:
    /// "`general_profile_compatibility_flag[ i ]`` for i from 0 to 31, inclusive".
    #[inline]
    pub fn general_profile_compatibility_flags(&self) -> u32 {
        u32::from_be_bytes([self.0[1], self.0[2], self.0[3], self.0[4]])
    }

    /// Returns the `general_constraint_indicator_flags` as defined in ISO/IEC 14496-15 section 8.3.3.1.3:
    /// "the 6 bytes starting with the byte containing the `general_progressive_source_flag`".
    #[inline]
    pub fn general_constraint_indicator_flags(&self) -> &[u8; 6] {
        self.0[5..11].try_into().expect("6 bytes")
    }

    #[inline]
    pub fn general_tier_flag(&self) -> bool {
        (self.0[0] & 0b0010_0000) != 0
    }

    #[inline]
    pub fn general_profile_idc(&self) -> u8 {
        self.0[0] & 0b0001_1111
    }
}

/// H.265 section 7.3.3.
#[derive(Debug)]
pub struct ProfileTierLevel {
    profile: Option<Profile>,
    general_level_idc: u8,
}

impl ProfileTierLevel {
    pub fn from_bits<R: BitRead>(
        r: &mut R,
        profile_present_flag: bool,
        sps_max_sub_layers_minus1: u8,
    ) -> Result<Self, BitReaderError> {
        // See H.265 section 7.3.3, profile_tier_level( 1, sps_max_sub_layers_minus1 ).
        let profile = if profile_present_flag {
            Some(Profile::from_bits(r)?)
        } else {
            None
        };
        let general_level_idc: u8 = r.read::<8, _>("general_level_idc")?;
        if sps_max_sub_layers_minus1 > 0 {
            let sub_layer_present_flags: u16 = r.read_to("sub_layer_present_flags")?;
            for i in 0..sps_max_sub_layers_minus1 {
                let sub_layer_profile_present_flag =
                    sub_layer_present_flags & (1 << (15 - 2 * i)) != 0;
                let sub_layer_level_present_flag =
                    sub_layer_present_flags & (1 << (14 - 2 * i)) != 0;
                if sub_layer_profile_present_flag {
                    r.skip(2, "sub_layer_profile_space")?;
                    r.skip(1, "sub_layer_tier_flag")?;
                    r.skip(5, "sub_layer_profile_idc")?;
                    r.skip(32, "sub_layer_profile_compatibility_flags")?;
                    r.skip(1, "sub_layer_progressive_source_flag")?;
                    r.skip(1, "sub_layer_interlaced_source_flag")?;
                    r.skip(1, "sub_layer_non_packed_constraint_flag")?;
                    r.skip(1, "sub_layer_frame_only_constraint_flag")?;
                    r.skip(44, "sub_layer_reserved_and_inbld")?;
                }
                if sub_layer_level_present_flag {
                    r.skip(8, "sub_layer_level_idc")?;
                }
            }
        }
        Ok(Self {
            profile,
            general_level_idc,
        })
    }
}

// H.265 section 7.3.2.3.
#[derive(Debug)]
pub struct Pps {
    tiles_enabled_flag: bool,
    entropy_coding_sync_enabled_flag: bool,
    output_flag_present_flag: bool,
    num_extra_slice_header_bits: u8,
}

impl Pps {
    pub fn from_bits<R: BitRead>(mut r: R) -> Result<Self, Error> {
        let _pps_pic_parameter_set_id = r.read_ue("pps_pic_parameter_set_id")?;
        let _pps_seq_parameter_set_id = r.read_ue("pps_seq_parameter_set_id")?;
        let _dependent_slice_segments_enabled_flag =
            r.read_bit("dependent_slice_segments_enabled_flag")?;
        let output_flag_present_flag = r.read_bit("output_flag_present_flag")?;
        let num_extra_slice_header_bits: u8 = r.read::<3, _>("num_extra_slice_header_bits")?;
        let _sign_data_hiding_enabled_flag = r.read_bit("sign_data_hiding_enabled_flag")?;
        let _cabac_init_present_flag = r.read_bit("cabac_init_present_flag")?;
        let _num_ref_idx_l0_default_active_minus1 =
            r.read_ue("num_ref_idx_l0_default_active_minus1")?;
        let _num_ref_idx_l1_default_active_minus1 =
            r.read_ue("num_ref_idx_l1_default_active_minus1")?;
        let _init_qp_minus26 = r.read_se("init_qp_minus26")?;
        let _constrained_intra_pred_flag = r.read_bit("constrained_intra_pred_flag")?;
        let _transform_skip_enabled_flag = r.read_bit("transform_skip_enabled_flag")?;
        let cu_qp_delta_enabled_flag = r.read_bit("cu_qp_delta_enabled_flag")?;
        if cu_qp_delta_enabled_flag {
            let _diff_cu_qp_delta_depth = r.read_ue("diff_cu_qp_delta_depth")?;
        }
        let _pps_cb_qp_offset = r.read_se("pps_cb_qp_offset")?;
        let _pps_cr_qp_offset = r.read_se("pps_cr_qp_offset")?;
        let _pps_slice_chroma_qp_offsets_present_flag =
            r.read_bit("pps_slice_chroma_qp_offsets_present_flag")?;
        let _weighted_pred_flag = r.read_bit("weighted_pred_flag")?;
        let _weighted_bipred_flag = r.read_bit("weighted_bipred_flag")?;
        let _transquant_bypass_enabled_flag = r.read_bit("transquant_bypass_enabled_flag")?;
        let tiles_enabled_flag = r.read_bit("tiles_enabled_flag")?;
        let entropy_coding_sync_enabled_flag = r.read_bit("entropy_coding_sync_enabled_flag")?;
        if tiles_enabled_flag {
            let _num_tile_columns_minus1 = r.read_ue("num_tile_columns_minus1")?;
            let _num_tile_rows_minus1 = r.read_ue("num_tile_rows_minus1")?;
            let uniform_spacing_flag = r.read_bit("uniform_spacing_flag")?;
            if !uniform_spacing_flag {
                for _i in 0.._num_tile_columns_minus1 {
                    let _column_width_minus1 = r.read_ue("column_width_minus1")?;
                }
                for _i in 0.._num_tile_rows_minus1 {
                    let _row_height_minus1 = r.read_ue("row_height_minus1")?;
                }
            }
            let _loop_filter_across_tiles_enabled_flag =
                r.read_bit("loop_filter_across_tiles_enabled_flag")?;
        }
        let _pps_loop_filter_across_slices_enabled_flag =
            r.read_bit("pps_loop_filter_across_slices_enabled_flag")?;
        let deblocking_filter_control_present_flag =
            r.read_bit("deblocking_filter_control_present_flag")?;
        if deblocking_filter_control_present_flag {
            let _deblocking_filter_override_enabled_flag =
                r.read_bit("deblocking_filter_override_enabled_flag")?;
            let pps_deblocking_filter_disabled_flag =
                r.read_bit("pps_deblocking_filter_disabled_flag")?;
            if !pps_deblocking_filter_disabled_flag {
                let _pps_beta_offset_div2 = r.read_se("pps_beta_offset_div2")?;
                let _pps_tc_offset_div2 = r.read_se("pps_tc_offset_div2")?;
            }
        }
        let pps_scaling_list_data_present_flag =
            r.read_bit("pps_scaling_list_data_present_flag")?;
        if pps_scaling_list_data_present_flag {
            let _scaling_list_data = ScalingListData::from_bits(&mut r)?;
        }
        let _lists_modification_present_flag = r.read_bit("lists_modification_present_flag")?;
        let _log2_parallel_merge_level_minus2 = r.read_ue("log2_parallel_merge_level_minus2")?;
        let _slice_segment_header_extension_present_flag =
            r.read_bit("slice_segment_header_extension_present_flag")?;
        let pps_extension_present_flag = r.read_bit("pps_extension_present_flag")?;
        if pps_extension_present_flag {
            let pps_range_extension_flag = r.read_bit("pps_range_extension_flag")?;
            let pps_multilayer_extension_flag = r.read_bit("pps_multilayer_extension_flag")?;
            let pps_3d_extension_flag = r.read_bit("pps_3d_extension_flag")?;
            let pps_scc_extension_flag = r.read_bit("pps_scc_extension_flag")?;
            let pps_extension_4bits: u8 = r.read::<4, _>("pps_extension_4bits")?;
            if pps_range_extension_flag {
                return Err(Error("pps_range_extension_flag unimplemented".to_owned()));
            }
            if pps_multilayer_extension_flag {
                return Err(Error(
                    "pps_multilayer_extension_flag unimplemented".to_owned(),
                ));
            }
            if pps_3d_extension_flag {
                return Err(Error("pps_3d_extension_flag unimplemented".to_owned()));
            }
            if pps_scc_extension_flag {
                return Err(Error("pps_scc_extension_flag unimplemented".to_owned()));
            }
            if pps_extension_4bits != 0 {
                return Err(Error("pps_extension_4bits unimplemented".to_owned()));
            }
        }
        r.finish_rbsp()?;
        Ok(Self {
            tiles_enabled_flag,
            entropy_coding_sync_enabled_flag,
            output_flag_present_flag,
            num_extra_slice_header_bits,
        })
    }

    pub(crate) fn entropy_coding_sync_enabled_flag(&self) -> bool {
        self.entropy_coding_sync_enabled_flag
    }

    pub(crate) fn tiles_enabled_flag(&self) -> bool {
        self.tiles_enabled_flag
    }
}

/// The SPS and PPS fields needed to parse a slice segment header's
/// references.
#[derive(Clone, Debug)]
pub(crate) struct SliceParams {
    separate_colour_plane_flag: bool,
    log2_max_pic_order_cnt_lsb: u8,
    short_term_ref_pic_sets: Vec<ShortTermRefPicSet>,
    long_term_ref_pics_sps: Option<Vec<(u32, bool)>>,
    output_flag_present_flag: bool,
    num_extra_slice_header_bits: u8,
}

/// The most long-term reference pictures a slice may list. H.265 limits
/// `num_long_term_sps + num_long_term_pics` by the DPB size, at most 16.
const MAX_LONG_TERM_REF_PICS: usize = 16;

/// A long-term reference picture listed in a slice segment header.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct LongTermRef {
    /// `PocLsbLt`.
    pub(crate) poc_lsb: u32,

    /// `UsedByCurrPicLt`.
    pub(crate) used: bool,

    /// `DeltaPocMsbCycleLt`, if `delta_poc_msb_present_flag`.
    pub(crate) delta_poc_msb_cycle: Option<u32>,
}

/// A picture's references, from its first slice segment header (H.265
/// section 7.3.6.1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct SliceRefs {
    /// `slice_pic_order_cnt_lsb`, or 0 for an IDR picture.
    pub(crate) pic_order_cnt_lsb: u32,

    /// The short-term RPS; empty for an IDR picture.
    pub(crate) short_term: ShortTermRefPicSet,
    num_long_term: u8,
    long_term: [LongTermRef; MAX_LONG_TERM_REF_PICS],
}

impl SliceRefs {
    pub(crate) fn long_term(&self) -> &[LongTermRef] {
        &self.long_term[..to_usize(self.num_long_term)]
    }

    #[cfg(test)]
    pub(crate) fn for_test(
        pic_order_cnt_lsb: u32,
        short_term: ShortTermRefPicSet,
        long_term: &[LongTermRef],
    ) -> Self {
        let mut out = Self {
            pic_order_cnt_lsb,
            short_term,
            num_long_term: long_term.len() as u8,
            long_term: [LongTermRef::default(); MAX_LONG_TERM_REF_PICS],
        };
        out.long_term[..long_term.len()].copy_from_slice(long_term);
        out
    }
}

/// An error parsing a slice segment header.
#[derive(Debug)]
pub(crate) enum SliceError {
    /// The NAL unit is incomplete, and the header continues past what has
    /// arrived: [`std::io::ErrorKind::WouldBlock`] from the reader.
    Incomplete,

    Invalid(Error),
}

impl From<BitReaderError> for SliceError {
    fn from(e: BitReaderError) -> Self {
        match &e {
            BitReaderError::ReaderError(_, io) if io.kind() == std::io::ErrorKind::WouldBlock => {
                SliceError::Incomplete
            }
            _ => SliceError::Invalid(e.into()),
        }
    }
}

impl From<Error> for SliceError {
    fn from(e: Error) -> Self {
        SliceError::Invalid(e)
    }
}

/// Reads a slice segment header's `slice_pic_parameter_set_id`, or returns
/// `None` if it isn't its picture's first slice segment. Continue with
/// [`SliceParams::parse_refs`].
pub(crate) fn slice_pps_id<R: BitRead>(hdr: Header, r: &mut R) -> Result<Option<u32>, SliceError> {
    if !r.read_bit("first_slice_segment_in_pic_flag")? {
        return Ok(None);
    }
    if (16..=23).contains(&u8::from(hdr.unit_type())) {
        r.skip(1, "no_output_of_prior_pics_flag")?;
    }
    let id = r.read_ue("slice_pic_parameter_set_id")?;
    if id > 63 {
        return Err(Error("slice_pic_parameter_set_id must be in [0, 63]".to_owned()).into());
    }
    Ok(Some(id))
}

/// Returns a parameter set's key and the id of the set it refers to (an
/// SPS's VPS, a PPS's SPS; 0 for a VPS), from its header and RBSP.
pub(crate) fn set_key<R: BitRead>(
    hdr: Header,
    mut r: R,
) -> Result<(crate::codec::h26x::SetKey, u32), Error> {
    use crate::codec::h26x::{SetKey, SetKind};
    Ok(match hdr.unit_type() {
        UnitType::VpsNut => (
            SetKey {
                kind: SetKind::Vps,
                id: r.read::<4, u32>("vps_video_parameter_set_id")?,
            },
            0,
        ),
        UnitType::SpsNut => {
            let vps_id = r.read::<4, u32>("sps_video_parameter_set_id")?;
            let max_sub_layers_minus1: u8 = r.read::<3, _>("sps_max_sub_layers_minus1")?;
            if max_sub_layers_minus1 > 6 {
                return Err(Error(
                    "sps_max_sub_layers_minus1 must be in [0, 6]".to_owned(),
                ));
            }
            r.skip(1, "sps_temporal_id_nesting_flag")?;
            ProfileTierLevel::from_bits(&mut r, true, max_sub_layers_minus1)?;
            let id = r.read_ue("sps_seq_parameter_set_id")?;
            if id > 15 {
                return Err(Error(
                    "sps_seq_parameter_set_id must be in [0, 15]".to_owned(),
                ));
            }
            (
                SetKey {
                    kind: SetKind::Sps,
                    id,
                },
                vps_id,
            )
        }
        UnitType::PpsNut => {
            let id = r.read_ue("pps_pic_parameter_set_id")?;
            let sps_id = r.read_ue("pps_seq_parameter_set_id")?;
            if id > 63 || sps_id > 15 {
                return Err(Error("PPS ids out of range".to_owned()));
            }
            (
                SetKey {
                    kind: SetKind::Pps,
                    id,
                },
                sps_id,
            )
        }
        t => return Err(Error(format!("{t:?} isn't a parameter set"))),
    })
}

/// Returns `Ceil(Log2(n))`.
fn ceil_log2(n: usize) -> u32 {
    usize::BITS - (n.max(1) - 1).leading_zeros()
}

impl SliceParams {
    #[cfg(test)]
    pub(crate) fn for_test(log2_max_pic_order_cnt_lsb: u8) -> Self {
        Self {
            separate_colour_plane_flag: false,
            log2_max_pic_order_cnt_lsb,
            short_term_ref_pic_sets: Vec::new(),
            long_term_ref_pics_sps: None,
            output_flag_present_flag: false,
            num_extra_slice_header_bits: 0,
        }
    }

    pub(crate) fn new(sps: &Sps, pps: &Pps) -> Self {
        Self {
            separate_colour_plane_flag: sps.separate_colour_plane_flag,
            log2_max_pic_order_cnt_lsb: sps.log2_max_pic_order_cnt_lsb,
            short_term_ref_pic_sets: sps.short_term_pic_ref_sets.clone(),
            long_term_ref_pics_sps: sps.long_term_ref_pics_sps.clone(),
            output_flag_present_flag: pps.output_flag_present_flag,
            num_extra_slice_header_bits: pps.num_extra_slice_header_bits,
        }
    }

    /// Returns `MaxPicOrderCntLsb`.
    pub(crate) fn max_pic_order_cnt_lsb(&self) -> u32 {
        1 << self.log2_max_pic_order_cnt_lsb
    }

    /// Parses the rest of a first slice segment header, after
    /// [`slice_pps_id`], through its long-term references.
    pub(crate) fn parse_refs<R: BitRead>(
        &self,
        hdr: Header,
        mut r: R,
    ) -> Result<SliceRefs, SliceError> {
        // The first slice segment has no `dependent_slice_segment_flag` or
        // `slice_segment_address`.
        r.skip(
            u32::from(self.num_extra_slice_header_bits),
            "slice_reserved_flag",
        )?;
        let _ = r.read_ue("slice_type")?;
        if self.output_flag_present_flag {
            r.skip(1, "pic_output_flag")?;
        }
        if self.separate_colour_plane_flag {
            r.skip(2, "colour_plane_id")?;
        }
        let mut out = SliceRefs {
            pic_order_cnt_lsb: 0,
            short_term: ShortTermRefPicSet::explicit_empty(),
            num_long_term: 0,
            long_term: [LongTermRef::default(); MAX_LONG_TERM_REF_PICS],
        };
        if matches!(hdr.unit_type(), UnitType::IdrWRadl | UnitType::IdrNLp) {
            return Ok(out);
        }
        let log2_max_lsb = u32::from(self.log2_max_pic_order_cnt_lsb);
        out.pic_order_cnt_lsb = r.read_var(log2_max_lsb, "slice_pic_order_cnt_lsb")?;
        let candidates = &self.short_term_ref_pic_sets[..];
        out.short_term = if !r.read_bit("short_term_ref_pic_set_sps_flag")? {
            ShortTermRefPicSet::from_bits::<_, SliceError>(&mut r, candidates, true)?
        } else {
            let idx: usize = if candidates.len() > 1 {
                r.read_var::<u32>(ceil_log2(candidates.len()), "short_term_ref_pic_set_idx")?
                    as usize
            } else {
                0
            };
            candidates
                .get(idx)
                .cloned()
                .ok_or_else(|| Error("short_term_ref_pic_set_idx out of range".to_owned()))?
        };
        if let Some(lt_sps) = self.long_term_ref_pics_sps.as_deref() {
            let num_long_term_sps = if lt_sps.is_empty() {
                0
            } else {
                to_usize(r.read_ue("num_long_term_sps")?)
            };
            if num_long_term_sps > lt_sps.len() {
                return Err(Error("num_long_term_sps out of range".to_owned()).into());
            }
            let num_long_term_pics = to_usize(r.read_ue("num_long_term_pics")?);
            let total = num_long_term_sps.saturating_add(num_long_term_pics);
            if total > MAX_LONG_TERM_REF_PICS {
                return Err(Error("too many long-term reference pictures".to_owned()).into());
            }
            let mut cycle = 0u32;
            for (i, out) in out.long_term[..total].iter_mut().enumerate() {
                let (poc_lsb, used) = if i < num_long_term_sps {
                    let idx: usize = if lt_sps.len() > 1 {
                        r.read_var::<u32>(ceil_log2(lt_sps.len()), "lt_idx_sps")? as usize
                    } else {
                        0
                    };
                    *lt_sps
                        .get(idx)
                        .ok_or_else(|| Error("lt_idx_sps out of range".to_owned()))?
                } else {
                    (
                        r.read_var(log2_max_lsb, "poc_lsb_lt")?,
                        r.read_bit("used_by_curr_pic_lt_flag")?,
                    )
                };
                let present = r.read_bit("delta_poc_msb_present_flag")?;
                let delta = if present {
                    r.read_ue("delta_poc_msb_cycle_lt")?
                } else {
                    0
                };
                // H.265 (7-52).
                cycle = if i == 0 || i == num_long_term_sps {
                    delta
                } else {
                    cycle.saturating_add(delta)
                };
                *out = LongTermRef {
                    poc_lsb,
                    used,
                    delta_poc_msb_cycle: present.then_some(cycle),
                };
            }
            out.num_long_term = total as u8;
        }
        Ok(out)
    }
}

/// T.REC H.265 section 7.3.4, `scaling_list_data`.
#[derive(Debug)]
pub struct ScalingListData {}

impl ScalingListData {
    pub fn from_bits<R: BitRead>(r: &mut R) -> Result<Self, Error> {
        for size_id in 0..4 {
            let num_matrices = if size_id == 3 { 2 } else { 6 };
            for _ in 0..num_matrices {
                if !r.read_bit("scaling_list_pred_mode_flag")? {
                    let _ = r.read_ue("scaling_list_pred_matrix_id_delta")?;
                } else {
                    let coef_num = std::cmp::min(64, 1 << (4 + (size_id << 1)));
                    if size_id > 1 {
                        let _ = r.read_se("scaling_list_dc_coef_minus8")?;
                    }
                    for _ in 0..coef_num {
                        let _ = r.read_se("scaling_list_delta_coef")?;
                    }
                }
            }
        }
        Ok(Self {})
    }
}

const MAX_SHORT_TERM_REF_PICS: usize = 16;

/// Represents a `st_ref_pic_set` as in T.REC H.265 section 7.3.7: either a
/// "candidate short-term RPS" embedded in the SPS, or one embedded in the
/// `slice_segment_header`.
#[derive(Clone, Eq, PartialEq)]
pub struct ShortTermRefPicSet {
    // delta_poc[0..num_negative_pics] represents DeltaPocS0.
    // delta_poc[num_negative_pics..num_negative_pics + num_positive_pics] represents DeltaPocS1.
    // DeltaPOCS0 values are always negative; DeltaPOCS1 values are always positive.
    delta_poc: [i32; MAX_SHORT_TERM_REF_PICS],

    /// Bit `i` is `UsedByCurrPicS0` or `UsedByCurrPicS1` for `delta_poc[i]`.
    used: u16,

    // num_negative_pics + num_positive_pics <= MAX_SHORT_TERM_REF_PICS
    num_negative_pics: u8,
    num_positive_pics: u8,
}

impl ShortTermRefPicSet {
    /// Parses `st_ref_pic_set(candidates.len())`.
    ///
    /// `candidates` are the SPS's sets parsed so far, or all of them if
    /// `in_slice_header`.
    ///
    /// Generic over the error type so a slice segment header's parse can tell
    /// an incomplete NAL from an invalid one; see [`SliceError`].
    pub fn from_bits<R: BitRead, E: From<BitReaderError> + From<Error>>(
        r: &mut R,
        candidates: &[ShortTermRefPicSet],
        in_slice_header: bool,
    ) -> Result<Self, E> {
        let inter_ref_pic_set_prediction_flag =
            !candidates.is_empty() && r.read_bit("inter_ref_pic_set_prediction_flag")?;
        if !inter_ref_pic_set_prediction_flag {
            return Self::explicit_from_bits(r);
        }
        let delta_idx_minus1 = if in_slice_header {
            r.read_ue("delta_idx_minus1")?
        } else {
            0
        };
        let ref_rps = usize::try_from(delta_idx_minus1)
            .ok()
            .and_then(|d| candidates.len().checked_sub(d + 1))
            .map(|i| &candidates[i])
            .ok_or_else(|| E::from(Error("delta_idx_minus1 out of range".to_owned())))?;
        let num_ref_rps_delta_pocs =
            to_usize(ref_rps.num_negative_pics + ref_rps.num_positive_pics);
        let delta_rps_sign = r.read_bit("delta_rps_sign")?;
        let abs_delta_rps_minus1 = r.read_ue("abs_delta_rps_minus1")?;
        if abs_delta_rps_minus1 >= 1 << 15 {
            return Err(Error("abs_delta_rps_minus1 must be in [0, 2^15 - 1]".to_owned()).into());
        }
        let delta_rps = (1 - 2 * i32::from(delta_rps_sign)) * (abs_delta_rps_minus1 as i32 + 1);

        // "When use_delta_flag[ j ] is not present, its value is inferred to be equal to 1."
        let mut used_by_curr_pic_flag = [false; { MAX_SHORT_TERM_REF_PICS + 1 }];
        let mut use_delta_flag = [true; { MAX_SHORT_TERM_REF_PICS + 1 }];
        for j in 0..=num_ref_rps_delta_pocs {
            used_by_curr_pic_flag[j] = r.read_bit("used_by_curr_pic_flag")?;
            if !used_by_curr_pic_flag[j] {
                use_delta_flag[j] = r.read_bit("use_delta_flag")?;
            }
        }

        // See H.265 (7-61) and (7-62).
        let mut out = Self {
            delta_poc: [0; MAX_SHORT_TERM_REF_PICS],
            used: 0,
            num_negative_pics: 0,
            num_positive_pics: 0,
        };
        let mut n = 0;
        let push = |out: &mut Self, n: &mut usize, dpoc: i32, used: bool| -> Result<(), Error> {
            if *n == MAX_SHORT_TERM_REF_PICS {
                return Err(Error(format!(
                    "NumDeltaPocs must be at most {MAX_SHORT_TERM_REF_PICS}"
                )));
            }
            out.delta_poc[*n] = dpoc;
            if used {
                out.used |= 1 << *n;
            }
            *n += 1;
            Ok(())
        };
        let (ref_s0, ref_s1) = ref_rps.delta_pocs();
        let ref_neg = to_usize(ref_rps.num_negative_pics);
        for (j, &d) in ref_s1.iter().enumerate().rev() {
            let dpoc = d + delta_rps;
            if dpoc < 0 && use_delta_flag[ref_neg + j] {
                push(&mut out, &mut n, dpoc, used_by_curr_pic_flag[ref_neg + j])?;
            }
        }
        if delta_rps < 0 && use_delta_flag[num_ref_rps_delta_pocs] {
            push(
                &mut out,
                &mut n,
                delta_rps,
                used_by_curr_pic_flag[num_ref_rps_delta_pocs],
            )?;
        }
        for (j, &d) in ref_s0.iter().enumerate() {
            let dpoc = d + delta_rps;
            if dpoc < 0 && use_delta_flag[j] {
                push(&mut out, &mut n, dpoc, used_by_curr_pic_flag[j])?;
            }
        }
        let num_negative_pics = n;
        for (j, &d) in ref_s0.iter().enumerate().rev() {
            let dpoc = d + delta_rps;
            if dpoc > 0 && use_delta_flag[j] {
                push(&mut out, &mut n, dpoc, used_by_curr_pic_flag[j])?;
            }
        }
        if delta_rps > 0 && use_delta_flag[num_ref_rps_delta_pocs] {
            push(
                &mut out,
                &mut n,
                delta_rps,
                used_by_curr_pic_flag[num_ref_rps_delta_pocs],
            )?;
        }
        for (j, &d) in ref_s1.iter().enumerate() {
            let dpoc = d + delta_rps;
            if dpoc > 0 && use_delta_flag[ref_neg + j] {
                push(&mut out, &mut n, dpoc, used_by_curr_pic_flag[ref_neg + j])?;
            }
        }
        out.num_negative_pics = num_negative_pics as u8;
        out.num_positive_pics = (n - num_negative_pics) as u8;
        Ok(out)
    }

    fn explicit_empty() -> Self {
        Self {
            delta_poc: [0; MAX_SHORT_TERM_REF_PICS],
            used: 0,
            num_negative_pics: 0,
            num_positive_pics: 0,
        }
    }

    fn explicit_from_bits<R: BitRead, E: From<BitReaderError> + From<Error>>(
        r: &mut R,
    ) -> Result<Self, E> {
        let num_negative_pics = r.read_ue("num_negative_pics")?;
        let num_positive_pics = r.read_ue("num_positive_pics")?;
        let num_delta_pocs = num_negative_pics.saturating_add(num_positive_pics);
        if to_usize(num_delta_pocs) > MAX_SHORT_TERM_REF_PICS {
            return Err(Error(format!(
                "NumDeltaPocs must be in [0, {MAX_SHORT_TERM_REF_PICS}]"
            ))
            .into());
        }
        let mut out = Self {
            delta_poc: [0; MAX_SHORT_TERM_REF_PICS],
            used: 0,
            num_negative_pics: num_negative_pics as u8,
            num_positive_pics: num_positive_pics as u8,
        };
        let read_delta_poc = |r: &mut R, label: &'static str| -> Result<i32, E> {
            let v = r.read_ue(label)?;
            if v >= 1 << 15 {
                return Err(Error(format!("{label} must be in [0, 2^15 - 1]")).into());
            }
            Ok(v as i32 + 1)
        };
        let mut dpoc = 0;
        for i in 0..to_usize(num_negative_pics) {
            dpoc -= read_delta_poc(r, "delta_poc_s0_minus1")?; // apply H.265 (7-67) / (7-69)
            out.delta_poc[i] = dpoc;
            if r.read_bit("used_by_curr_pic_s0_flag")? {
                out.used |= 1 << i;
            }
        }
        dpoc = 0;
        for i in to_usize(num_negative_pics)..to_usize(num_delta_pocs) {
            dpoc += read_delta_poc(r, "delta_poc_s1_minus1")?; // apply H.265 (7-68) / (7-70)
            out.delta_poc[i] = dpoc;
            if r.read_bit("used_by_curr_pic_s1_flag")? {
                out.used |= 1 << i;
            }
        }
        Ok(out)
    }

    /// Returns `(DeltaPocS0, DeltaPocS1)`.
    fn delta_pocs(&self) -> (&[i32], &[i32]) {
        let (s0, s1) = self.delta_poc.split_at(to_usize(self.num_negative_pics));
        let s1 = &s1[0..to_usize(self.num_positive_pics)];
        (s0, s1)
    }

    /// Returns each entry's `(DeltaPoc, UsedByCurrPic)`, S0 then S1.
    pub(crate) fn entries(&self) -> impl Iterator<Item = (i32, bool)> + '_ {
        let n = to_usize(self.num_negative_pics + self.num_positive_pics);
        self.delta_poc[..n]
            .iter()
            .enumerate()
            .map(|(i, &d)| (d, self.used & (1 << i) != 0))
    }

    #[cfg(test)]
    pub(crate) fn from_delta_pocs(s0: &[(i32, bool)], s1: &[(i32, bool)]) -> Self {
        debug_assert!(s0.len() + s1.len() <= MAX_SHORT_TERM_REF_PICS);
        let mut delta_poc = [0; MAX_SHORT_TERM_REF_PICS];
        let mut used = 0;
        for (i, &(d, u)) in s0.iter().chain(s1).enumerate() {
            delta_poc[i] = d;
            if u {
                used |= 1 << i;
            }
        }
        Self {
            delta_poc,
            used,
            num_negative_pics: s0.len() as u8,
            num_positive_pics: s1.len() as u8,
        }
    }
}

impl std::fmt::Debug for ShortTermRefPicSet {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let (s0, s1) = self.delta_pocs();
        f.debug_struct("ShortTermRefPicSet")
            .field("delta_poc_s0", &s0)
            .field("delta_poc_s1", &s1)
            .field("used", &format_args!("{:#b}", self.used))
            .finish()
    }
}

/// Aspect ratio information.
// This is copied from `h264_reader`; the H.264 and H.265 formats are
// apparently identical. Licenses are compatible. Copying seems safer in case
// the formats diverge in future specifications, and in any case
// `h264_reader::nal::sps::AspectRatioInfo::read` is private at present.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub enum AspectRatioInfo {
    #[default]
    Unspecified,
    Ratio1_1,
    Ratio12_11,
    Ratio10_11,
    Ratio16_11,
    Ratio40_33,
    Ratio24_11,
    Ratio20_11,
    Ratio32_11,
    Ratio80_33,
    Ratio18_11,
    Ratio15_11,
    Ratio64_33,
    Ratio160_99,
    Ratio4_3,
    Ratio3_2,
    Ratio2_1,
    Reserved(u8),
    Extended(u16, u16),
}
impl AspectRatioInfo {
    fn from_bits<R: BitRead>(r: &mut R) -> Result<Option<AspectRatioInfo>, BitReaderError> {
        let aspect_ratio_info_present_flag = r.read_bit("aspect_ratio_info_present_flag")?;
        Ok(if aspect_ratio_info_present_flag {
            let aspect_ratio_idc = r.read::<8, _>("aspect_ratio_idc")?;
            Some(match aspect_ratio_idc {
                0 => AspectRatioInfo::Unspecified,
                1 => AspectRatioInfo::Ratio1_1,
                2 => AspectRatioInfo::Ratio12_11,
                3 => AspectRatioInfo::Ratio10_11,
                4 => AspectRatioInfo::Ratio16_11,
                5 => AspectRatioInfo::Ratio40_33,
                6 => AspectRatioInfo::Ratio24_11,
                7 => AspectRatioInfo::Ratio20_11,
                8 => AspectRatioInfo::Ratio32_11,
                9 => AspectRatioInfo::Ratio80_33,
                10 => AspectRatioInfo::Ratio18_11,
                11 => AspectRatioInfo::Ratio15_11,
                12 => AspectRatioInfo::Ratio64_33,
                13 => AspectRatioInfo::Ratio160_99,
                14 => AspectRatioInfo::Ratio4_3,
                15 => AspectRatioInfo::Ratio3_2,
                16 => AspectRatioInfo::Ratio2_1,
                255 => AspectRatioInfo::Extended(
                    r.read::<16, _>("sar_width")?,
                    r.read::<16, _>("sar_height")?,
                ),
                _ => AspectRatioInfo::Reserved(aspect_ratio_idc),
            })
        } else {
            None
        })
    }

    /// Returns the aspect ratio as `(width, height)`, if specified.
    pub fn get(self) -> Option<(u16, u16)> {
        match self {
            AspectRatioInfo::Unspecified => None,
            AspectRatioInfo::Ratio1_1 => Some((1, 1)),
            AspectRatioInfo::Ratio12_11 => Some((12, 11)),
            AspectRatioInfo::Ratio10_11 => Some((10, 11)),
            AspectRatioInfo::Ratio16_11 => Some((16, 11)),
            AspectRatioInfo::Ratio40_33 => Some((40, 33)),
            AspectRatioInfo::Ratio24_11 => Some((24, 11)),
            AspectRatioInfo::Ratio20_11 => Some((20, 11)),
            AspectRatioInfo::Ratio32_11 => Some((32, 11)),
            AspectRatioInfo::Ratio80_33 => Some((80, 33)),
            AspectRatioInfo::Ratio18_11 => Some((18, 11)),
            AspectRatioInfo::Ratio15_11 => Some((15, 11)),
            AspectRatioInfo::Ratio64_33 => Some((64, 33)),
            AspectRatioInfo::Ratio160_99 => Some((160, 99)),
            AspectRatioInfo::Ratio4_3 => Some((4, 3)),
            AspectRatioInfo::Ratio3_2 => Some((3, 2)),
            AspectRatioInfo::Ratio2_1 => Some((2, 1)),
            AspectRatioInfo::Reserved(_) => None,
            AspectRatioInfo::Extended(width, height) => {
                // ISO/IEC 14496-10 section E.2.1: "When ... sar_width is equal to 0 or sar_height
                // is equal to 0, the sample aspect ratio shall be considered unspecified by this
                // Recommendation | International Standard."
                if width == 0 || height == 0 {
                    None
                } else {
                    Some((width, height))
                }
            }
        }
    }
}

/// T.REC H.265 section E.2.1 `vui_parameters`.
#[derive(Debug)]
pub struct VuiParameters {
    aspect_ratio: Option<AspectRatioInfo>,
    timing_info: Option<VuiTimingInfo>,
    bitstream_restriction: Option<BitstreamRestriction>,
}

impl VuiParameters {
    pub fn from_bits<R: BitRead>(r: &mut R, sps_max_sub_layers_minus1: u8) -> Result<Self, Error> {
        // See T.REC H.265 section E.2.1, vui_parameters.
        let aspect_ratio = AspectRatioInfo::from_bits(r)?;
        let overscan_info_present_flag = r.read_bit("overscan_info_present_flag")?;
        if overscan_info_present_flag {
            let _overscan_appropriate_flag = r.read_bit("overscan_appropriate_flag")?;
        }
        let video_signal_type_present_flag = r.read_bit("video_signal_type_present_flag")?;
        if video_signal_type_present_flag {
            r.skip(3, "video_format")?;
            let _video_full_range_flag = r.read_bit("video_full_range_flag")?;
            let colour_description_present_flag = r.read_bit("colour_description_present_flag")?;
            if colour_description_present_flag {
                r.skip(8, "colour_primaries")?;
                r.skip(8, "transfer_characteristics")?;
                r.skip(8, "matrix_coeffs")?;
            }
        }
        let chroma_loc_info_present_flag = r.read_bit("chroma_loc_info_present_flag")?;
        if chroma_loc_info_present_flag {
            let _chroma_sample_loc_type_top_field =
                r.read_ue("chroma_sample_loc_type_top_field")?;
            let _chroma_sample_loc_type_bottom_field =
                r.read_ue("chroma_sample_loc_type_bottom_field")?;
        }
        let _neutral_chroma_indication_flag = r.read_bit("neutral_chroma_indication_flag")?;
        let _field_seq_flag = r.read_bit("field_seq_flag")?;
        let _frame_field_info_present_flag = r.read_bit("frame_field_info_present_flag")?;
        let default_display_window_flag = r.read_bit("default_display_window_flag")?;
        if default_display_window_flag {
            let _def_disp_win_left_offset = r.read_ue("def_disp_win_left_offset")?;
            let _def_disp_win_right_offset = r.read_ue("def_disp_win_right_offset")?;
            let _def_disp_win_top_offset = r.read_ue("def_disp_win_top_offset")?;
            let _def_disp_win_bottom_offset = r.read_ue("def_disp_win_bottom_offset")?;
        }
        let timing_info = if r.read_bit("vui_timing_info_present_flag")? {
            Some(VuiTimingInfo::from_bits(r, sps_max_sub_layers_minus1)?)
        } else {
            None
        };
        let bitstream_restriction = if r.read_bit("bitstream_restriction_flag")? {
            Some(BitstreamRestriction::from_bits(r)?)
        } else {
            None
        };
        Ok(Self {
            aspect_ratio,
            timing_info,
            bitstream_restriction,
        })
    }

    pub fn aspect_ratio(&self) -> Option<AspectRatioInfo> {
        self.aspect_ratio
    }

    pub fn timing_info(&self) -> Option<&VuiTimingInfo> {
        self.timing_info.as_ref()
    }

    pub fn min_spatial_segmentation_idc(&self) -> Option<u16> {
        self.bitstream_restriction
            .as_ref()
            .map(|b| b.min_spatial_segmentation_idc)
    }
}

#[derive(Debug)]
struct BitstreamRestriction {
    min_spatial_segmentation_idc: u16,
}

impl BitstreamRestriction {
    fn from_bits<R: BitRead>(r: &mut R) -> Result<Self, Error> {
        let _tiles_fixed_structure_flag = r.read_bit("tiles_fixed_structure_flag")?;
        let _motion_vectors_over_pic_boundaries_flag =
            r.read_bit("motion_vectors_over_pic_boundaries_flag")?;
        let _restricted_ref_pic_lists_flag = r.read_bit("restricted_ref_pic_lists_flag")?;
        let min_spatial_segmentation_idc = r.read_ue("min_spatial_segmentation_idc")?;
        if min_spatial_segmentation_idc >= 4096 {
            return Err(Error(
                "min_spatial_segmentation_idc must be less than 4096".into(),
            ));
        }
        let min_spatial_segmentation_idc = min_spatial_segmentation_idc as u16;
        let _max_bytes_per_pic_denom = r.read_ue("max_bytes_per_pic_denom")?;
        let _max_bits_per_min_cu_denom = r.read_ue("max_bits_per_min_cu_denom")?;
        let _log2_max_mv_length_horizontal = r.read_ue("log2_max_mv_length_horizontal")?;
        let _log2_max_mv_length_vertical = r.read_ue("log2_max_mv_length_vertical")?;
        Ok(Self {
            min_spatial_segmentation_idc,
        })
    }
}

/// T.REC H.265 section E.2.1 `vui_parameters`, `if( vui_timing_info_present_flag )` block.
#[derive(Debug)]
pub struct VuiTimingInfo {
    num_units_in_tick: u32,
    time_scale: u32,
}

impl VuiTimingInfo {
    pub fn from_bits<R: BitRead>(r: &mut R, sps_max_sub_layers_minus1: u8) -> Result<Self, Error> {
        let num_units_in_tick = r.read::<32, _>("vui_num_units_in_tick")?;
        let time_scale = r.read::<32, _>("vui_time_scale")?;
        if r.read_bit("vui_poc_proportional_to_timing_flag")? {
            let _ = r.read_ue("vui_num_ticks_poc_diff_one_minus1")?;
        }
        let hrd_parameters_present_flag = r.read_bit("vui_hrd_parameters_present_flag")?;
        if hrd_parameters_present_flag {
            let mut subpic_params_present = false;
            let nal_params_present = r.read_bit("nal_params_present")?;
            let vcl_params_present = r.read_bit("vcl_params_present")?;

            if nal_params_present || vcl_params_present {
                subpic_params_present = r.read_bit("subpic_params_present")?;

                if subpic_params_present {
                    r.skip(8, "tick_divisor_minus2")?;
                    r.skip(5, "du_cpb_removal_delay_increment_length_minus1")?;
                    r.skip(1, "sub_pic_cpb_params_in_pic_timing_sei_flag")?;
                    r.skip(5, "dpb_output_delay_du_length_minus1")?;
                }

                r.skip(4, "bit_rate_scale")?;
                r.skip(4, "cpb_size_scale")?;

                if subpic_params_present {
                    r.skip(4, "cpb_size_du_scale")?;
                }

                r.skip(5, "initial_cpb_removal_delay_length_minus1")?;
                r.skip(5, "au_cpb_removal_delay_length_minus1")?;
                r.skip(5, "dpb_output_delay_length_minus1")?;
            }

            for _ in 0..=sps_max_sub_layers_minus1 {
                let mut low_delay = false;
                let mut nb_cpb = 1;
                let mut fixed_rate = r.read_bit("fixed_pic_rate_general_flag")?;

                if !fixed_rate {
                    fixed_rate = r.read_bit("fixed_pic_rate_within_cvs_flag")?;
                }

                if fixed_rate {
                    r.read_ue("elemental_duration_in_tc_minus1")?;
                } else {
                    low_delay = r.read_bit("low_delay")?;
                }

                if !low_delay {
                    nb_cpb = r.read_ue("nb_cpb")? + 1;
                }

                if nal_params_present {
                    for _ in 0..nb_cpb {
                        let _bit_rate_value_minus1 = r.read_ue("bit_rate_value_minus1")?;
                        let _cpb_size_value_minus1 = r.read_ue("cpb_size_value_minus1")?;

                        if subpic_params_present {
                            let _cpb_size_du_value_minus1 =
                                r.read_ue("cpb_size_du_value_minus1")?;
                            let _bit_rate_du_value_minus1 =
                                r.read_ue("bit_rate_du_value_minus1")?;
                        }

                        let _ = r.read_bit("cbr_flag")?;
                    }
                }

                if vcl_params_present {
                    for _ in 0..nb_cpb {
                        let _bit_rate_value_minus1 = r.read_ue("bit_rate_value_minus1")?;
                        let _cpb_size_value_minus1 = r.read_ue("cpb_size_value_minus1")?;

                        if subpic_params_present {
                            let _cpb_size_du_value_minus1 =
                                r.read_ue("cpb_size_du_value_minus1")?;
                            let _bit_rate_du_value_minus1 =
                                r.read_ue("bit_rate_du_value_minus1")?;
                        }

                        r.skip(1, "cbr_flag")?;
                    }
                }
            }
        }
        Ok(Self {
            num_units_in_tick,
            time_scale,
        })
    }

    pub fn num_units_in_tick(&self) -> u32 {
        self.num_units_in_tick
    }

    pub fn time_scale(&self) -> u32 {
        self.time_scale
    }
}

#[cfg(test)]
mod tests {
    use crate::testutil::init_logging;

    use super::*;

    struct LoggingBitReader<R>(R);

    impl<R: h264_reader::rbsp::BitRead> h264_reader::rbsp::BitRead for LoggingBitReader<R> {
        fn read_ue(&mut self, name: &'static str) -> Result<u32, BitReaderError> {
            let res = self.0.read_ue(name)?;
            tracing::debug!("read_ue: {} -> {}", name, res);
            Ok(res)
        }

        fn read_se(&mut self, name: &'static str) -> Result<i32, BitReaderError> {
            let res = self.0.read_se(name)?;
            tracing::debug!("read_se: {} -> {}", name, res);
            Ok(res)
        }

        fn read_bit(&mut self, name: &'static str) -> Result<bool, BitReaderError> {
            let res = self.0.read_bit(name)?;
            tracing::debug!("read_bit: {} -> {}", name, res);
            Ok(res)
        }

        fn read<const BITS: u32, I: h264_reader::rbsp::Integer>(
            &mut self,
            name: &'static str,
        ) -> Result<I, BitReaderError> {
            let res = self.0.read::<BITS, I>(name)?;
            tracing::debug!("read: {}({}) -> {:?}", name, BITS, res);
            Ok(res)
        }

        fn read_var<I: h264_reader::rbsp::Integer>(
            &mut self,
            bit_count: u32,
            name: &'static str,
        ) -> Result<I, BitReaderError> {
            let res = self.0.read_var(bit_count, name)?;
            tracing::debug!("read_var: {}({}) -> {:?}", name, bit_count, res);
            Ok(res)
        }

        fn read_to<V: h264_reader::rbsp::Primitive>(
            &mut self,
            name: &'static str,
        ) -> Result<V, BitReaderError> {
            let res = self.0.read_to(name)?;
            tracing::debug!("read_to: {}({})", name, std::mem::size_of::<V>() * 8);
            Ok(res)
        }

        fn skip(&mut self, bit_count: u32, name: &'static str) -> Result<(), BitReaderError> {
            self.0.skip(bit_count, name)?;
            tracing::debug!("skip: {}({})", name, bit_count);
            Ok(())
        }

        fn byte_aligned(&self) -> bool {
            self.0.byte_aligned()
        }

        fn has_more_rbsp_data(&mut self, name: &'static str) -> Result<bool, BitReaderError> {
            let res = self.0.has_more_rbsp_data(name)?;
            tracing::debug!("has_more_rbsp_data: {} -> {}", name, res);
            Ok(res)
        }

        fn finish_rbsp(self) -> Result<(), BitReaderError> {
            self.0.finish_rbsp()?;
            tracing::debug!("finish_rbsp");
            Ok(())
        }

        fn finish_sei_payload(self) -> Result<(), BitReaderError> {
            self.0.finish_sei_payload()?;
            tracing::debug!("finish_sei_payload");
            Ok(())
        }
    }

    #[test]
    fn parse_sps() {
        init_logging();
        let data = &b"\x42\x01\x01\x01\x60\x00\x00\x03\x00\xb0\x00\x00\x03\x00\x00\x03\x00\x5a\xa0\x05\x82\x01\xe1\x63\x6b\x92\x45\x2f\xcd\xc1\x41\x81\x41\x00\x00\x03\x00\x01\x00\x00\x03\x00\x0c\xa1"[..];
        let (h, bits) = split(data).unwrap();
        assert_eq!(h.unit_type(), UnitType::SpsNut);
        let bits = LoggingBitReader(bits);
        let sps = dbg!(Sps::from_bits(bits).unwrap());
        let rfc6381_codec = sps.rfc6381_codec();
        assert_eq!(rfc6381_codec, "hvc1.1.6.L90.B0");
        assert_eq!(sps.all_pixel_dimensions().unwrap().display, (704, 480));
        let vui = sps.vui().unwrap();
        let timing = vui.timing_info().unwrap();
        assert_eq!(timing.num_units_in_tick(), 1);
        assert_eq!(timing.time_scale(), 12);
    }

    /// An out-of-range `log2_max_pic_order_cnt_lsb_minus4` is rejected rather
    /// than overflowing when computing the `lt_ref_pic_poc_lsb_sps` length.
    /// Found by the `h265_nal` fuzz target.
    #[test]
    fn parse_sps_log2_max_pic_order_cnt_lsb_out_of_range() {
        init_logging();
        let data = &b"\x42\xcb\x00\x23\x11\xff\xfe\xff\x2c\xff\xff\xff\x05\xc1\xff\xff\
                      \x1f\x80\x00\x00\x03\x00\xff\xff\xff\xff\xff\x41\x00\x42\xcb\x00\
                      \x23\x11\xff\xfe\xff\x2c\xff\xff\xff\x05\xc1\xff\xff\x1f\x80\x00\
                      \x00\x03\x00\x00"[..];
        let (h, bits) = split(data).unwrap();
        assert_eq!(h.unit_type(), UnitType::SpsNut);
        let e = Sps::from_bits(LoggingBitReader(bits)).unwrap_err();
        assert!(
            e.to_string().contains("log2_max_pic_order_cnt_lsb_minus4"),
            "{e}"
        );
    }

    /// A `scaling_list_delta_coef` read error fails the parse rather than being
    /// ignored, which would leave the parse at a position that doesn't
    /// correspond to the bits read. Found by the `depacketize_h265` fuzz target.
    #[test]
    fn parse_pps_scaling_list_error() {
        init_logging();
        let data = &b"\x44\x02\xc6\x41\x45\x57\x57\x57\x53\x53\x53\x53\x53\xb1\xb1\x57\
                      \x57\x01\x01\x00\x60\x00\x03\x00\x04\x00\x00\x03\x00\x00\x03\x00\
                      \x5a\xa0\x05\x82\xfe\xe1\x63\x6b\x92\x13\x53\x53\x53\x52\x53\x53\
                      \x53\x53\x5d\x53\x53\x53\x53\x53\x53\x53\x53\x53\x53\x51\x53\x53\
                      \x53\x53\x53\xad\x45\x53\x57\xa2\x57\x57\x18\x57\x57\x57\x5b\x57\
                      \xb3\xa8\x57\x57\x57\x57\x57\x57\x00\x57\x18\x57\x57\x57\x5b"[..];
        let (h, bits) = split(data).unwrap();
        assert_eq!(h.unit_type(), UnitType::PpsNut);
        let e = Pps::from_bits(LoggingBitReader(bits)).unwrap_err();
        assert!(e.to_string().contains("scaling_list_delta_coef"), "{e}");
    }

    #[test]
    fn parse_sps_with_inter_ref_pic_set_prediction_flag() {
        init_logging();
        let data = &b"\x42\x01\x01\x01\x60\x00\x00\x03\x00\x00\x03\x00\x00\x03\x00\x00\x03\x00\xba\xa0\x01\x20\x20\x05\x11\xfe\x5a\xee\x44\x88\x8b\xf2\xdc\xd4\x04\x04\x04\x02"[..];
        let (h, bits) = split(data).unwrap();
        assert_eq!(h.unit_type(), UnitType::SpsNut);
        let bits = LoggingBitReader(bits);
        let sps = Sps::from_bits(bits).unwrap();
        assert_eq!(sps.all_pixel_dimensions().unwrap().display, (2304, 1296));
        assert_eq!(
            &sps.short_term_pic_ref_sets,
            &[
                ShortTermRefPicSet::from_delta_pocs(&[(-1, true)], &[]),
                ShortTermRefPicSet::from_delta_pocs(&[(-1, true)], &[]),
                ShortTermRefPicSet::from_delta_pocs(&[], &[]),
            ]
        );
    }

    #[test]
    fn parse_sps_max_sub_layers_minus1_nonzero() {
        init_logging();
        let data = &[
            0x42, 0x01, 0x04, 0x21, 0x60, 0x00, 0x00, 0x03, 0x00, 0x00, 0x03, 0x00, 0x00, 0x03,
            0x00, 0x00, 0x03, 0x00, 0x7b, 0x00, 0x00, 0xa0, 0x03, 0xc0, 0x80, 0x11, 0x07, 0xcb,
            0xeb, 0x5a, 0xd3, 0x92, 0x89, 0xae, 0x55, 0x64, 0x00,
        ];
        let (h, bits) = split(data).unwrap();
        assert_eq!(h.unit_type(), UnitType::SpsNut);
        let bits = LoggingBitReader(bits);
        let sps = dbg!(Sps::from_bits(bits).unwrap());
        let rfc6381_codec = sps.rfc6381_codec();
        assert_eq!(rfc6381_codec, "hvc1.1.6.H123.00");
        assert_eq!(sps.all_pixel_dimensions().unwrap().display, (1920, 1080));
    }

    /// Sub-layer profile and level info is skipped according to its own flags.
    #[test]
    fn profile_tier_level_sub_layers() {
        init_logging();

        // A profile with profile_idc 1, then arbitrary non-zero bytes so the
        // data needs no emulation prevention.
        const PROFILE: [u8; 11] = [
            0x01, 0x60, 0x11, 0x22, 0x33, 0x90, 0x44, 0x55, 0x66, 0x77, 0x88,
        ];
        for sub_layer_present in [
            [(false, false), (false, false), (false, false)],
            [(true, false), (false, false), (false, false)],
            [(false, false), (false, true), (false, false)],
            [(true, false), (false, true), (true, true)],
        ] {
            let mut data = Vec::new();
            data.extend_from_slice(&PROFILE);
            data.push(93); // general_level_idc

            // (sub_layer_profile_present_flag, sub_layer_level_present_flag)
            // pairs, padded to 8 pairs with reserved_zero_2bits.
            let mut flags = 0u16;
            for (i, &(profile, level)) in sub_layer_present.iter().enumerate() {
                flags |= u16::from(profile) << (15 - 2 * i);
                flags |= u16::from(level) << (14 - 2 * i);
            }
            data.extend_from_slice(&flags.to_be_bytes());
            for &(profile, level) in &sub_layer_present {
                if profile {
                    data.extend_from_slice(&PROFILE);
                }
                if level {
                    data.push(90); // sub_layer_level_idc
                }
            }
            data.push(0xab); // sentinel following the PTL.

            let mut r = LoggingBitReader(h264_reader::rbsp::BitReader::new(
                h264_reader::rbsp::ByteReader::without_skip(&data[..]),
            ));
            let ptl = ProfileTierLevel::from_bits(&mut r, true, 3)
                .unwrap_or_else(|e| panic!("{sub_layer_present:?}: {e:?}"));
            assert_eq!(ptl.general_level_idc, 93);
            assert_eq!(ptl.profile.unwrap().general_profile_idc(), 1);
            assert_eq!(
                r.read::<8, u8>("sentinel").ok(),
                Some(0xab),
                "{sub_layer_present:?}"
            );
        }
    }

    /// SPS fields for [`build_sps`].
    #[derive(Clone, Copy)]
    struct SpsFields {
        sps_max_sub_layers_minus1: u32,
        chroma_format_idc: u64,
        bit_depth_luma_minus8: u64,
        bit_depth_chroma_minus8: u64,
        log2_max_pic_order_cnt_lsb_minus4: u64,
        sps_max_dec_pic_buffering_minus1: u64,
        num_short_term_ref_pic_sets: u64,
        num_long_term_ref_pics_sps: u64,
        pic_size: (u64, u64),
        sps_video_parameter_set_id: u64,
        sps_seq_parameter_set_id: u64,
        general_profile_space: u64,
        general_profile_idc: u64,

        /// `(sub_layer_profile_present_flag, sub_layer_level_present_flag)`
        /// for each sub-layer below the highest.
        sub_layer_present: [(bool, bool); 7],

        /// If set, the conformance window's left, right, top and bottom offsets.
        conformance_window: Option<[u64; 4]>,

        /// If set, an SCC extension with `n` palette predictor initializers.
        scc_palette_initializers: Option<u64>,

        vui: Option<VuiFields>,
    }

    /// VUI fields for [`build_sps`]. Fields the parser skips are written
    /// with non-zero values, so misparsing is likely to fail.
    #[derive(Clone, Copy, Default)]
    struct VuiFields {
        /// `aspect_ratio_idc`, `sar_width`, `sar_height`.
        aspect_ratio: Option<(u64, u64, u64)>,
        overscan_info_present_flag: bool,

        /// `colour_description_present_flag`, if `video_signal_type_present_flag`.
        video_signal_type: Option<bool>,
        chroma_loc_info_present_flag: bool,
        default_display_window_flag: bool,

        /// `vui_num_units_in_tick`, `vui_time_scale`,
        /// `vui_poc_proportional_to_timing_flag`.
        timing_info: Option<(u64, u64, bool)>,
        hrd: Option<HrdFields>,

        /// `min_spatial_segmentation_idc`, if `bitstream_restriction_flag`.
        bitstream_restriction: Option<u64>,
    }

    #[derive(Clone, Copy, Default)]
    struct HrdFields {
        nal_hrd_parameters_present_flag: bool,
        vcl_hrd_parameters_present_flag: bool,
        sub_pic_hrd_params_present_flag: bool,

        /// `(fixed_pic_rate_general_flag, fixed_pic_rate_within_cvs_flag,
        /// low_delay_hrd_flag, cpb_cnt_minus1)` for each sub-layer.
        sub_layers: [(bool, bool, bool, u64); 7],
    }

    fn build_vui(b: &mut Bits, v: &VuiFields, sps_max_sub_layers_minus1: u32) {
        b.u(1, u64::from(v.aspect_ratio.is_some()));
        if let Some((idc, w, h)) = v.aspect_ratio {
            b.u(8, idc);
            if idc == 255 {
                b.u(16, w).u(16, h);
            }
        }
        b.u(1, u64::from(v.overscan_info_present_flag));
        if v.overscan_info_present_flag {
            b.u(1, 1);
        }
        b.u(1, u64::from(v.video_signal_type.is_some()));
        if let Some(colour) = v.video_signal_type {
            b.u(3, 5).u(1, 1).u(1, u64::from(colour));
            if colour {
                b.u(8, 1).u(8, 1).u(8, 1);
            }
        }
        b.u(1, u64::from(v.chroma_loc_info_present_flag));
        if v.chroma_loc_info_present_flag {
            b.ue(2).ue(3);
        }
        b.u(1, 1).u(1, 0).u(1, 1); // ...frame_field_info_present_flag.
        b.u(1, u64::from(v.default_display_window_flag));
        if v.default_display_window_flag {
            b.ue(1).ue(2).ue(3).ue(4);
        }
        b.u(1, u64::from(v.timing_info.is_some()));
        if let Some((units, scale, poc)) = v.timing_info {
            b.u(32, units).u(32, scale).u(1, u64::from(poc));
            if poc {
                b.ue(6);
            }
            b.u(1, u64::from(v.hrd.is_some()));
            if let Some(h) = v.hrd {
                let (nal, vcl, sub_pic) = (
                    h.nal_hrd_parameters_present_flag,
                    h.vcl_hrd_parameters_present_flag,
                    h.sub_pic_hrd_params_present_flag,
                );
                b.u(1, u64::from(nal)).u(1, u64::from(vcl));
                if nal || vcl {
                    b.u(1, u64::from(sub_pic));
                    if sub_pic {
                        b.u(8, 0xa5).u(5, 0x15).u(1, 1).u(5, 0x0b);
                    }
                    b.u(4, 0x9).u(4, 0x6);
                    if sub_pic {
                        b.u(4, 0xc);
                    }
                    b.u(5, 0x17).u(5, 0x1d).u(5, 0x13);
                }
                let sub_layers = &h.sub_layers[..=sps_max_sub_layers_minus1 as usize];
                for &(general, within_cvs, low_delay, cpb_cnt_minus1) in sub_layers {
                    b.u(1, u64::from(general));
                    if !general {
                        b.u(1, u64::from(within_cvs));
                    }
                    if general || within_cvs {
                        b.ue(4);
                    } else {
                        b.u(1, u64::from(low_delay));
                    }
                    if !low_delay {
                        b.ue(cpb_cnt_minus1);
                    }
                    let cpb_cnt = if low_delay { 1 } else { cpb_cnt_minus1 + 1 };
                    for present in [nal, vcl] {
                        if present {
                            for i in 0..cpb_cnt {
                                b.ue(10 + i).ue(20 + i);
                                if sub_pic {
                                    b.ue(30 + i).ue(40 + i);
                                }
                                b.u(1, 1);
                            }
                        }
                    }
                }
            }
        }
        b.u(1, u64::from(v.bitstream_restriction.is_some()));
        if let Some(idc) = v.bitstream_restriction {
            b.u(1, 1).u(1, 0).u(1, 1).ue(idc).ue(2).ue(1).ue(15).ue(7);
        }
    }

    impl Default for SpsFields {
        fn default() -> Self {
            Self {
                sps_max_sub_layers_minus1: 0,
                chroma_format_idc: 1,
                bit_depth_luma_minus8: 0,
                bit_depth_chroma_minus8: 0,
                log2_max_pic_order_cnt_lsb_minus4: 4,
                sps_max_dec_pic_buffering_minus1: 4,
                num_short_term_ref_pic_sets: 0,
                num_long_term_ref_pics_sps: 0,
                pic_size: (64, 64),
                sps_video_parameter_set_id: 0,
                sps_seq_parameter_set_id: 0,
                general_profile_space: 0,
                general_profile_idc: 1,
                sub_layer_present: [(false, false); 7],
                conformance_window: None,
                scc_palette_initializers: None,
                vui: None,
            }
        }
    }

    /// An RBSP under construction, for building test NALs.
    #[derive(Default)]
    struct Bits(Vec<bool>);

    impl Bits {
        fn u(&mut self, n: u32, v: u64) -> &mut Self {
            self.0.extend((0..n).rev().map(|i| (v >> i) & 1 == 1));
            self
        }

        fn ue(&mut self, v: u64) -> &mut Self {
            let n = 64 - (v + 1).leading_zeros();
            self.u(n - 1, 0).u(n, v + 1)
        }

        fn se(&mut self, v: i64) -> &mut Self {
            self.ue(if v > 0 {
                2 * v as u64 - 1
            } else {
                2 * v.unsigned_abs()
            })
        }

        /// Adds the RBSP trailing bits and returns a NAL with the given header
        /// and emulation prevention.
        fn nal(mut self, header: [u8; 2]) -> Vec<u8> {
            self.u(1, 1);
            while !self.0.len().is_multiple_of(8) {
                self.u(1, 0);
            }
            let mut out = header.to_vec();
            for byte in self
                .0
                .chunks(8)
                .map(|c| c.iter().fold(0u8, |a, &bit| a << 1 | u8::from(bit)))
            {
                if byte <= 3 && out.ends_with(&[0, 0]) {
                    out.push(3);
                }
                out.push(byte);
            }
            out
        }
    }

    /// Builds an SPS NAL from syntax elements (see T.REC H.265 section
    /// 7.3.2.2.1).
    fn build_sps(f: SpsFields) -> Vec<u8> {
        let mut b = Bits::default();
        b.u(4, f.sps_video_parameter_set_id)
            .u(3, u64::from(f.sps_max_sub_layers_minus1))
            .u(1, u64::from(f.sps_max_sub_layers_minus1 == 0)); // sps_temporal_id_nesting_flag
        // profile_tier_level: Main profile, level 3.1, no sub-layer info.
        b.u(2, f.general_profile_space)
            .u(1, 0)
            .u(5, f.general_profile_idc)
            .u(32, 0x6000_0000)
            .u(4, 0b1001)
            .u(44, 0)
            .u(8, 93);
        let sub_layers = &f.sub_layer_present[..f.sps_max_sub_layers_minus1 as usize];
        for &(profile, level) in sub_layers {
            b.u(1, u64::from(profile)).u(1, u64::from(level));
        }
        if f.sps_max_sub_layers_minus1 > 0 {
            for _ in f.sps_max_sub_layers_minus1..8 {
                b.u(2, 0);
            }
        }
        for &(profile, level) in sub_layers {
            if profile {
                b.u(2, 0)
                    .u(1, 0)
                    .u(5, 1)
                    .u(32, 0x6000_0000)
                    .u(4, 0b1001)
                    .u(44, 0);
            }
            if level {
                b.u(8, 90);
            }
        }
        b.ue(f.sps_seq_parameter_set_id).ue(f.chroma_format_idc);
        if f.chroma_format_idc == 3 {
            b.u(1, 0); // separate_colour_plane_flag.
        }
        b.ue(f.pic_size.0).ue(f.pic_size.1);
        match f.conformance_window {
            None => {
                b.u(1, 0);
            }
            Some(w) => {
                b.u(1, 1);
                for o in w {
                    b.ue(o);
                }
            }
        }
        b.ue(f.bit_depth_luma_minus8).ue(f.bit_depth_chroma_minus8);
        b.ue(f.log2_max_pic_order_cnt_lsb_minus4);
        // Sub-layer ordering info for the highest sub-layer only.
        b.u(1, 0).ue(f.sps_max_dec_pic_buffering_minus1).ue(0).ue(0);
        b.ue(0).ue(3).ue(0).ue(3).ue(0).ue(0); // coding and transform block sizes.
        b.u(1, 0).u(1, 0).u(1, 0).u(1, 0); // scaling list, amp, SAO, PCM.
        b.ue(f.num_short_term_ref_pic_sets);
        for i in 0..f.num_short_term_ref_pic_sets {
            if i > 0 {
                b.u(1, 0); // inter_ref_pic_set_prediction_flag.
            }
            b.ue(0).ue(0); // no negative or positive pictures.
        }
        b.u(1, 1).ue(f.num_long_term_ref_pics_sps);
        for _ in 0..f.num_long_term_ref_pics_sps {
            b.u(f.log2_max_pic_order_cnt_lsb_minus4 as u32 + 4, 0)
                .u(1, 0);
        }
        b.u(1, 0).u(1, 0); // sps_temporal_mvp_enabled_flag, strong_intra_smoothing_enabled_flag.
        b.u(1, u64::from(f.vui.is_some()));
        if let Some(v) = &f.vui {
            build_vui(&mut b, v, f.sps_max_sub_layers_minus1);
        }
        match f.scc_palette_initializers {
            None => {
                b.u(1, 0); // sps_extension_present_flag.
            }
            Some(n) => {
                b.u(1, 1).u(1, 0).u(1, 0).u(1, 0).u(1, 1).u(4, 0); // only sps_scc_extension.
                b.u(1, 0).u(1, 1).ue(n).ue(0).u(1, 1).ue(n - 1);
                let num_comps = if f.chroma_format_idc == 0 { 1 } else { 3 };
                for comp in 0..num_comps {
                    let bit_depth = 8 + if comp == 0 {
                        f.bit_depth_luma_minus8
                    } else {
                        f.bit_depth_chroma_minus8
                    };
                    for _ in 0..n {
                        b.u(bit_depth as u32, 0);
                    }
                }
                b.u(2, 0).u(1, 0);
            }
        }
        b.nal([0x42, 0x01])
    }

    /// PPS fields for [`build_pps`].
    #[derive(Clone, Copy, Default)]
    struct PpsFields {
        /// `(pps_pic_parameter_set_id, pps_seq_parameter_set_id)`.
        ids: (u64, u64),
        output_flag_present_flag: bool,
        num_extra_slice_header_bits: u64,
        cu_qp_delta_enabled_flag: bool,

        /// `(num_tile_columns_minus1, num_tile_rows_minus1, uniform_spacing_flag)`.
        tiles: Option<(u64, u64, bool)>,
        entropy_coding_sync_enabled_flag: bool,

        /// `pps_deblocking_filter_disabled_flag`, if
        /// `deblocking_filter_control_present_flag`.
        deblocking: Option<bool>,

        /// The 8 extension flag bits, if `pps_extension_present_flag`.
        extension: Option<u64>,

        /// Writes `scaling_list_data` with a mix of prediction modes.
        scaling_list: bool,
    }

    /// Builds a PPS NAL from syntax elements (see T.REC H.265 section
    /// 7.3.2.3.1).
    fn build_pps(f: PpsFields) -> Vec<u8> {
        let mut b = Bits::default();
        b.ue(f.ids.0).ue(f.ids.1).u(1, 0); // ...dependent_slice_segments_enabled_flag.
        b.u(1, u64::from(f.output_flag_present_flag))
            .u(3, f.num_extra_slice_header_bits);
        b.u(1, 1).u(1, 1).ue(2).ue(3).se(-3).u(1, 1).u(1, 1);
        b.u(1, u64::from(f.cu_qp_delta_enabled_flag));
        if f.cu_qp_delta_enabled_flag {
            b.ue(2); // diff_cu_qp_delta_depth.
        }
        b.se(2).se(-1).u(1, 1).u(1, 1).u(1, 1).u(1, 1);
        b.u(1, u64::from(f.tiles.is_some()))
            .u(1, u64::from(f.entropy_coding_sync_enabled_flag));
        if let Some((cols, rows, uniform)) = f.tiles {
            b.ue(cols).ue(rows).u(1, u64::from(uniform));
            if !uniform {
                for i in 0..cols {
                    b.ue(3 + i); // column_width_minus1.
                }
                for i in 0..rows {
                    b.ue(5 + i); // row_height_minus1.
                }
            }
            b.u(1, 1); // loop_filter_across_tiles_enabled_flag.
        }
        b.u(1, 1); // pps_loop_filter_across_slices_enabled_flag.
        b.u(1, u64::from(f.deblocking.is_some()));
        if let Some(disabled) = f.deblocking {
            b.u(1, 1).u(1, u64::from(disabled));
            if !disabled {
                b.se(-2).se(3);
            }
        }
        b.u(1, u64::from(f.scaling_list));
        if f.scaling_list {
            // H.265 section 7.3.4.
            for size_id in 0..4 {
                for matrix_id in 0..if size_id == 3 { 2 } else { 6 } {
                    let pred_mode = (size_id + matrix_id) % 2 == 1;
                    b.u(1, u64::from(pred_mode));
                    if !pred_mode {
                        b.ue(matrix_id); // scaling_list_pred_matrix_id_delta.
                        continue;
                    }
                    if size_id > 1 {
                        b.se(-5); // scaling_list_dc_coef_minus8.
                    }
                    for i in 0..if size_id == 0 { 16 } else { 64 } {
                        b.se(i % 7 - 3); // scaling_list_delta_coef.
                    }
                }
            }
        }
        b.u(1, 1).ue(3).u(1, 1); // ...slice_segment_header_extension_present_flag.
        match f.extension {
            None => {
                b.u(1, 0);
            }
            Some(e) => {
                b.u(1, 1).u(8, e);
            }
        }
        b.nal([0x44, 0x01])
    }

    #[test]
    fn set_key() {
        use crate::codec::h26x::SetKind;
        let key = |nal: &[u8]| {
            let (h, bits) = split(nal).unwrap();
            super::set_key(h, bits)
                .map(|(k, r)| (k.kind, k.id, r))
                .map_err(|e| e.0)
        };
        let mut vps = Bits::default();
        vps.u(4, 7).u(28, 0);
        assert_eq!(key(&vps.nal([0x40, 0x01])), Ok((SetKind::Vps, 7, 0)));
        let sps = |f: SpsFields| key(&build_sps(f));
        let d = SpsFields {
            sps_video_parameter_set_id: 3,
            sps_seq_parameter_set_id: 15,
            ..Default::default()
        };
        assert_eq!(sps(d), Ok((SetKind::Sps, 15, 3)));
        assert_eq!(
            sps(SpsFields {
                sps_max_sub_layers_minus1: 6,
                ..d
            }),
            Ok((SetKind::Sps, 15, 3))
        );
        let e = sps(SpsFields {
            sps_max_sub_layers_minus1: 7,
            ..d
        })
        .unwrap_err();
        assert!(e.contains("sps_max_sub_layers_minus1"), "{e}");
        let e = sps(SpsFields {
            sps_seq_parameter_set_id: 16,
            ..d
        })
        .unwrap_err();
        assert!(e.contains("sps_seq_parameter_set_id"), "{e}");
        let pps = |ids| {
            key(&build_pps(PpsFields {
                ids,
                ..Default::default()
            }))
        };
        assert_eq!(pps((63, 15)), Ok((SetKind::Pps, 63, 15)));
        for ids in [(64, 0), (0, 16)] {
            let e = pps(ids).unwrap_err();
            assert!(e.contains("PPS ids out of range"), "{ids:?}: {e}");
        }
        let e = key(&[0x02, 0x01, 0x80]).unwrap_err();
        assert!(e.contains("isn't a parameter set"), "{e}");
    }

    /// Parses first slice segment headers' references with various SPS/PPS
    /// settings.
    #[test]
    fn parse_refs() {
        let st = ShortTermRefPicSet::from_delta_pocs;
        let params = SliceParams {
            separate_colour_plane_flag: true,
            log2_max_pic_order_cnt_lsb: 5,
            short_term_ref_pic_sets: vec![
                st(&[(-1, true)], &[]),
                st(&[(-2, false)], &[]),
                st(&[(-1, true), (-3, true)], &[(2, false)]),
            ],
            long_term_ref_pics_sps: Some(vec![(3, true), (9, false), (17, true)]),
            output_flag_present_flag: true,
            num_extra_slice_header_bits: 2,
        };
        assert_eq!(params.max_pic_order_cnt_lsb(), 32);
        let parse = |p: &SliceParams, unit_type: u8, b: Bits| {
            let nal = b.nal([unit_type << 1, 0x01]);
            let (h, bits) = split(&nal).unwrap();
            p.parse_refs(h, bits).map_err(|e| match e {
                SliceError::Invalid(e) => e.0,
                SliceError::Incomplete => unreachable!(),
            })
        };
        let lt = |poc_lsb, used, delta_poc_msb_cycle| LongTermRef {
            poc_lsb,
            used,
            delta_poc_msb_cycle,
        };

        // slice_reserved_flag, slice_type, pic_output_flag, colour_plane_id.
        let start = |b: &mut Bits, p: &SliceParams| {
            b.u(u32::from(p.num_extra_slice_header_bits), 0b11).ue(1);
            if p.output_flag_present_flag {
                b.u(1, 0);
            }
            if p.separate_colour_plane_flag {
                b.u(2, 0b10);
            }
        };

        // An IDR picture has no references.
        let mut b = Bits::default();
        start(&mut b, &params);
        b.u(5, 21).u(1, 1).u(2, 2).ue(0).ue(0);
        let r = parse(&params, 19, b).unwrap();
        assert_eq!(r.pic_order_cnt_lsb, 0);
        assert_eq!(r.short_term, ShortTermRefPicSet::explicit_empty());
        assert_eq!(r.long_term(), &[]);

        // An SPS short-term set by index, and long-term pictures from the SPS
        // and the slice header.
        let mut b = Bits::default();
        start(&mut b, &params);
        b.u(5, 21).u(1, 1).u(2, 2);
        b.ue(2).ue(1); // num_long_term_sps, num_long_term_pics.
        b.u(2, 1).u(1, 1).ue(4); // lt_idx_sps, delta_poc_msb_present_flag, cycle.
        b.u(2, 2).u(1, 1).ue(3);
        b.u(5, 30).u(1, 1).u(1, 1).ue(2); // poc_lsb_lt, used_by_curr_pic_lt_flag, ...
        let r = parse(&params, 1, b).unwrap();
        assert_eq!(r.pic_order_cnt_lsb, 21);
        assert_eq!(r.short_term, params.short_term_ref_pic_sets[2]);
        assert_eq!(
            r.long_term(),
            &[
                lt(9, false, Some(4)),
                lt(17, true, Some(7)),
                lt(30, true, Some(2)),
            ]
        );

        // Same, without the optional fields, and with msb cycles that
        // accumulate.
        let p = SliceParams {
            separate_colour_plane_flag: false,
            output_flag_present_flag: false,
            num_extra_slice_header_bits: 0,
            ..params.clone()
        };
        let mut b = Bits::default();
        start(&mut b, &p);
        b.u(5, 7).u(1, 1).u(2, 1);
        b.ue(0).ue(3);
        b.u(5, 1).u(1, 0).u(1, 1).ue(1);
        b.u(5, 2).u(1, 1).u(1, 0);
        b.u(5, 3).u(1, 0).u(1, 1).ue(2);
        let r = parse(&p, 1, b).unwrap();
        assert_eq!(r.pic_order_cnt_lsb, 7);
        assert_eq!(r.short_term, params.short_term_ref_pic_sets[1]);
        assert_eq!(
            r.long_term(),
            &[
                lt(1, false, Some(1)),
                lt(2, true, None),
                lt(3, false, Some(3))
            ]
        );

        // An explicit short-term set, one SPS candidate and one SPS long-term
        // picture (so no indexes), or no SPS long-term pictures.
        let p = SliceParams {
            short_term_ref_pic_sets: vec![st(&[(-4, true)], &[])],
            long_term_ref_pics_sps: Some(vec![(5, true)]),
            ..params.clone()
        };
        let mut b = Bits::default();
        start(&mut b, &p);
        b.u(5, 9).u(1, 0).u(1, 0).ue(1).ue(0).ue(1).u(1, 1);
        b.ue(1).ue(0).u(1, 0);
        let r = parse(&p, 1, b).unwrap();
        assert_eq!(r.short_term, st(&[(-2, true)], &[]));
        assert_eq!(r.long_term(), &[lt(5, true, None)]);
        let mut b = Bits::default();
        start(&mut b, &p);
        b.u(5, 9).u(1, 1);
        b.ue(0).ue(1).u(5, 6).u(1, 0).u(1, 0);
        let r = parse(&p, 1, b).unwrap();
        assert_eq!(r.short_term, p.short_term_ref_pic_sets[0]);
        assert_eq!(r.long_term(), &[lt(6, false, None)]);
        let p = SliceParams {
            long_term_ref_pics_sps: Some(vec![]),
            ..p
        };
        let mut b = Bits::default();
        start(&mut b, &p);
        b.u(5, 9).u(1, 1);
        b.ue(1).u(5, 6).u(1, 1).u(1, 0);
        let r = parse(&p, 1, b).unwrap();
        assert_eq!(r.long_term(), &[lt(6, true, None)]);
        let p = SliceParams {
            long_term_ref_pics_sps: None,
            ..p
        };
        let mut b = Bits::default();
        start(&mut b, &p);
        b.u(5, 9).u(1, 1).ue(1).u(5, 6).u(1, 1).u(1, 0);
        let r = parse(&p, 1, b).unwrap();
        assert_eq!(r.long_term(), &[]);

        // Errors.
        let err = |b: Bits| {
            let mut full = Bits::default();
            start(&mut full, &params);
            full.u(5, 9).0.extend(b.0);
            parse(&params, 1, full).unwrap_err()
        };
        let mut b = Bits::default();
        b.u(1, 1).u(2, 3);
        assert!(err(b).contains("short_term_ref_pic_set_idx"));
        let mut b = Bits::default();
        b.u(1, 1).u(2, 0).ue(4);
        assert!(err(b).contains("num_long_term_sps"));
        let mut b = Bits::default();
        b.u(1, 1).u(2, 0).ue(3).ue(14);
        assert!(err(b).contains("too many"));
        let mut b = Bits::default();
        b.u(1, 1).u(2, 0).ue(3).ue(13);
        let e = err(b);
        assert!(
            e.contains("lt_idx_sps") && e.contains("UnexpectedEof"),
            "{e}"
        );
        let mut b = Bits::default();
        b.u(1, 1).u(2, 0).ue(1).ue(0).u(2, 3);
        assert!(err(b).contains("lt_idx_sps"));
    }

    #[test]
    fn aspect_ratio() {
        let parse = |aspect_ratio| {
            let nal = build_sps(SpsFields {
                vui: Some(VuiFields {
                    aspect_ratio,
                    ..Default::default()
                }),
                ..Default::default()
            });
            let (_, bits) = split(&nal).unwrap();
            Sps::from_bits(bits).unwrap().vui().unwrap().aspect_ratio()
        };
        assert_eq!(parse(None), None);
        let want = [
            None,
            Some((1, 1)),
            Some((12, 11)),
            Some((10, 11)),
            Some((16, 11)),
            Some((40, 33)),
            Some((24, 11)),
            Some((20, 11)),
            Some((32, 11)),
            Some((80, 33)),
            Some((18, 11)),
            Some((15, 11)),
            Some((64, 33)),
            Some((160, 99)),
            Some((4, 3)),
            Some((3, 2)),
            Some((2, 1)),
            None,
        ];
        for (idc, want) in want.into_iter().enumerate() {
            let a = parse(Some((idc as u64, 0, 0))).unwrap();
            assert_eq!(a.get(), want, "{idc}");
        }
        assert_eq!(parse(Some((17, 0, 0))), Some(AspectRatioInfo::Reserved(17)));
        assert_eq!(parse(Some((0, 0, 0))), Some(AspectRatioInfo::Unspecified));
        for (w, h, want) in [(4, 3, Some((4, 3))), (0, 3, None), (4, 0, None)] {
            let a = parse(Some((255, w, h))).unwrap();
            assert_eq!(a, AspectRatioInfo::Extended(w as u16, h as u16));
            assert_eq!(a.get(), want, "{w}:{h}");
        }
    }

    /// Parses VUI with each optional part, checking the fields Retina keeps.
    #[test]
    fn vui() {
        let parse = |sps_max_sub_layers_minus1, v: VuiFields| {
            let nal = build_sps(SpsFields {
                sps_max_sub_layers_minus1,
                vui: Some(v),
                ..Default::default()
            });
            let (_, bits) = split(&nal).unwrap();
            Sps::from_bits(bits).map_err(|e| e.0)
        };
        let sps = parse(0, VuiFields::default()).unwrap();
        let vui = sps.vui().unwrap();
        assert!(vui.timing_info().is_none());
        assert_eq!(vui.min_spatial_segmentation_idc(), None);

        let all = VuiFields {
            aspect_ratio: Some((255, 3, 2)),
            overscan_info_present_flag: true,
            video_signal_type: Some(true),
            chroma_loc_info_present_flag: true,
            default_display_window_flag: true,
            timing_info: Some((1001, 60000, true)),
            hrd: None,
            bitstream_restriction: Some(4095),
        };
        for v in [
            all,
            VuiFields {
                video_signal_type: Some(false),
                timing_info: Some((1, 30, false)),
                bitstream_restriction: Some(7),
                ..Default::default()
            },
        ] {
            let sps = parse(0, v).unwrap();
            let vui = sps.vui().unwrap();
            let (units, scale, _) = v.timing_info.unwrap();
            let t = vui.timing_info().unwrap();
            assert_eq!(
                (t.num_units_in_tick(), t.time_scale()),
                (units as u32, scale as u32)
            );
            assert_eq!(
                vui.min_spatial_segmentation_idc(),
                v.bitstream_restriction.map(|i| i as u16)
            );
        }
        let e = parse(
            0,
            VuiFields {
                bitstream_restriction: Some(4096),
                ..all
            },
        )
        .unwrap_err();
        assert!(e.contains("min_spatial_segmentation_idc"), "{e}");

        // HRD parameters, with four sub-layers taking each path.
        let mut sub_layers = [(false, false, false, 0); 7];
        sub_layers[..4].copy_from_slice(&[
            (true, false, false, 2),
            (false, true, false, 0),
            (false, false, true, 0),
            (false, false, false, 1),
        ]);
        for flags in 0..8 {
            let hrd = HrdFields {
                nal_hrd_parameters_present_flag: flags & 1 != 0,
                vcl_hrd_parameters_present_flag: flags & 2 != 0,
                sub_pic_hrd_params_present_flag: flags & 4 != 0,
                sub_layers,
            };
            let sps = parse(
                3,
                VuiFields {
                    hrd: Some(hrd),
                    ..all
                },
            )
            .unwrap_or_else(|e| panic!("{flags:#b}: {e}"));
            let vui = sps.vui().unwrap();
            assert_eq!(vui.timing_info().unwrap().time_scale(), 60000);
            assert_eq!(vui.min_spatial_segmentation_idc(), Some(4095));
        }
    }

    /// `HEVCDecoderConfigurationRecord`'s `parallelismType` is known only if
    /// `min_spatial_segmentation_idc` is set and all PPSs agree.
    #[test]
    fn record_parallelism_type() {
        let sps = |min_spatial_segmentation_idc| {
            build_sps(SpsFields {
                vui: Some(VuiFields {
                    bitstream_restriction: Some(min_spatial_segmentation_idc),
                    ..Default::default()
                }),
                ..Default::default()
            })
        };
        let pps = |entropy_coding_sync_enabled_flag, tiles: bool| {
            build_pps(PpsFields {
                entropy_coding_sync_enabled_flag,
                tiles: tiles.then_some((1, 1, true)),
                ..Default::default()
            })
        };
        let parse_pps = |nal: &[u8]| Pps::from_bits(split(nal).unwrap().1).unwrap();
        let parallelism = |min_spatial_segmentation_idc, ppss: &[(bool, bool)]| {
            let raw_sps = sps(min_spatial_segmentation_idc);
            let parsed_sps = Sps::from_bits(split(&raw_sps).unwrap().1).unwrap();
            let raw_ppss: Vec<_> = ppss.iter().map(|&(e, t)| pps(e, t)).collect();
            let parsed_ppss: Vec<_> = raw_ppss.iter().map(|p| parse_pps(p)).collect();
            let ppss: Vec<_> = parsed_ppss
                .iter()
                .zip(&raw_ppss)
                .map(|(p, r)| (p, &r[..]))
                .collect();
            let out = crate::codec::h265::record::decoder_configuration_record(
                &ppss,
                &raw_sps,
                &parsed_sps,
                b"\x40\x01\x0c",
            );
            let r = &out.record[..];
            assert_eq!(
                u16::from_be_bytes([r[13], r[14]]),
                0xf000 | min_spatial_segmentation_idc as u16
            );
            assert_eq!(r[15] & 0b1111_1100, 0b1111_1100);
            r[15] & 0b11
        };
        for (flags, want) in [
            ((false, false), 1),
            ((true, false), 3),
            ((false, true), 2),
            ((true, true), 0),
        ] {
            assert_eq!(parallelism(4, &[flags]), want, "{flags:?}");
            assert_eq!(parallelism(4, &[flags, flags]), want, "{flags:?}");
            assert_eq!(parallelism(0, &[flags]), 0, "{flags:?}");
        }
        assert_eq!(parallelism(4, &[(true, false), (false, false)]), 0);
        assert_eq!(parallelism(4, &[(false, true), (false, false)]), 0);
    }

    /// Parses a `st_ref_pic_set` from `b`.
    fn parse_st(
        b: Bits,
        candidates: &[ShortTermRefPicSet],
        in_slice_header: bool,
    ) -> Result<ShortTermRefPicSet, String> {
        let nal = b.nal([0x42, 0x01]);
        let (_, mut bits) = split(&nal).unwrap();
        ShortTermRefPicSet::from_bits::<_, Error>(&mut bits, candidates, in_slice_header)
            .map_err(|e| e.0)
    }

    #[test]
    fn explicit_st_ref_pic_set() {
        let st = ShortTermRefPicSet::from_delta_pocs;
        let mut b = Bits::default();
        b.ue(2).ue(2);
        b.ue(0).u(1, 0).ue(1).u(1, 1); // S0.
        b.ue(1).u(1, 0).ue(2).u(1, 1); // S1.
        let set = parse_st(b, &[], false).unwrap();
        assert_eq!(
            set,
            st(&[(-1, false), (-3, true)], &[(2, false), (5, true)])
        );
        assert_eq!(
            set.entries().collect::<Vec<_>>(),
            [(-1, false), (-3, true), (2, false), (5, true)]
        );

        // NumDeltaPocs and delta_poc_s*_minus1 limits.
        for (neg, pos, ok) in [(16, 0, true), (0, 16, true), (8, 9, false)] {
            let mut b = Bits::default();
            b.ue(neg).ue(pos);
            for _ in 0..neg + pos {
                b.ue(0).u(1, 1);
            }
            assert_eq!(parse_st(b, &[], false).is_ok(), ok, "{neg} {pos}");
        }
        for (v, ok) in [(32767, true), (32768, false)] {
            for (neg, pos) in [(1, 0), (0, 1)] {
                let mut b = Bits::default();
                b.ue(neg).ue(pos).ue(v).u(1, 1);
                let r = parse_st(b, &[], false);
                assert_eq!(r.is_ok(), ok, "{neg} {pos} {v}: {r:?}");
            }
        }
    }

    /// Inter RPS prediction, as in H.265 (7-61) and (7-62); expected values
    /// worked by hand.
    #[test]
    fn predicted_st_ref_pic_set() {
        let st = ShortTermRefPicSet::from_delta_pocs;
        let ref_rps = st(&[(-1, true), (-3, false)], &[(2, true), (5, false)]);
        let other = st(&[(-7, true)], &[]);

        // `flags` are `(used_by_curr_pic_flag, use_delta_flag)` for the
        // reference's S0, S1, then itself.
        let predict = |delta_rps: i64, flags: [(bool, bool); 5]| {
            let mut b = Bits::default();
            b.u(1, 1).u(1, u64::from(delta_rps < 0));
            b.ue(delta_rps.unsigned_abs() - 1);
            for (used, use_delta) in flags {
                b.u(1, u64::from(used));
                if !used {
                    b.u(1, u64::from(use_delta));
                }
            }
            parse_st(b, &[other.clone(), ref_rps.clone()], false).unwrap()
        };
        const U: (bool, bool) = (true, true);
        const D: (bool, bool) = (false, true); // unused but kept.
        const X: (bool, bool) = (false, false); // dropped.
        assert_eq!(
            predict(-2, [U, D, D, U, D]), // S1's 2 + -2 = 0 is never kept.
            st(&[(-2, false), (-3, true), (-5, false)], &[(3, true)])
        );
        assert_eq!(
            predict(1, [U, U, D, X, U]),
            st(&[(-2, true)], &[(1, true), (3, false)])
        );
        assert_eq!(
            predict(-4, [U, X, D, U, U]),
            st(&[(-2, false), (-4, true), (-5, true)], &[(1, true)])
        );
        assert_eq!(
            predict(2, [U, D, U, D, U]),
            st(
                &[(-1, false)],
                &[(1, true), (2, true), (4, true), (7, false)]
            )
        );
        assert_eq!(
            predict(-6, [U, D, X, U, D]),
            st(&[(-1, true), (-6, false), (-7, true), (-9, false)], &[])
        );
        assert_eq!(
            predict(-6, [U, D, X, X, D]),
            st(&[(-6, false), (-7, true), (-9, false)], &[])
        );
        assert_eq!(predict(-2, [X, X, X, X, X]), st(&[], &[]));

        // In a slice header, `delta_idx_minus1` picks the reference.
        let mut b = Bits::default();
        b.u(1, 1).ue(1).u(1, 0).ue(0).u(1, 1).u(1, 1);
        assert_eq!(
            parse_st(b, &[other.clone(), ref_rps.clone()], true),
            Ok(st(&[(-6, true)], &[(1, true)]))
        );
        let mut b = Bits::default();
        b.u(1, 1).ue(2).u(1, 0).ue(0);
        let e = parse_st(b, &[other.clone(), ref_rps.clone()], true).unwrap_err();
        assert!(e.contains("delta_idx_minus1"), "{e}");

        // abs_delta_rps_minus1 limit.
        for (v, ok) in [(32767, true), (32768, false)] {
            let mut b = Bits::default();
            b.u(1, 1).u(1, 0).ue(v).u(1, 1);
            let r = parse_st(b, std::slice::from_ref(&other), false);
            assert_eq!(r.is_ok(), ok, "{v}: {r:?}");
        }

        // At most 16 pictures.
        let s0: Vec<_> = (1..=16).map(|i| (-i, true)).collect();
        let full = st(&s0, &[]);
        for (delta_rps, ok) in [(-1, false), (-17, true), (1, true)] {
            let mut b = Bits::default();
            b.u(1, 1).u(1, u64::from(delta_rps < 0));
            b.ue((delta_rps as i64).unsigned_abs() - 1);
            for j in 0..17 {
                b.u(1, u64::from(j != 16 || delta_rps != -17));
                if j == 16 && delta_rps == -17 {
                    b.u(1, 0);
                }
            }
            let r = parse_st(b, std::slice::from_ref(&full), false);
            assert_eq!(r.is_ok(), ok, "{delta_rps}: {r:?}");
        }
    }

    #[test]
    fn ceil_log2() {
        for (n, want) in [
            (0, 0),
            (1, 0),
            (2, 1),
            (3, 2),
            (4, 2),
            (5, 3),
            (64, 6),
            (65, 7),
        ] {
            assert_eq!(super::ceil_log2(n), want, "{n}");
        }
    }

    #[test]
    fn slice_pps_id() {
        let parse = |unit_type: u8, first: bool, id: u64| {
            let mut b = Bits::default();
            b.u(1, u64::from(first));
            if first && (16..=23).contains(&unit_type) {
                b.u(1, 0); // no_output_of_prior_pics_flag.
            }
            b.ue(id).u(1, 1);
            let nal = b.nal([unit_type << 1, 0x01]);
            let (h, mut bits) = split(&nal).unwrap();
            super::slice_pps_id(h, &mut bits).map_err(|e| match e {
                SliceError::Invalid(e) => e.0,
                SliceError::Incomplete => unreachable!(),
            })
        };
        for unit_type in [1, 15, 16, 19, 23, 24] {
            assert_eq!(parse(unit_type, true, 5), Ok(Some(5)), "{unit_type}");
            assert_eq!(parse(unit_type, false, 5), Ok(None), "{unit_type}");
        }
        assert_eq!(parse(1, true, 63), Ok(Some(63)));
        let e = parse(1, true, 64).unwrap_err();
        assert!(e.contains("slice_pic_parameter_set_id"), "{e}");
    }

    #[test]
    fn parse_pps_fields() {
        let parse = |f: PpsFields| {
            let nal = build_pps(f);
            let (h, bits) = split(&nal).unwrap();
            assert_eq!(h.unit_type(), UnitType::PpsNut);
            Pps::from_bits(bits).map_err(|e| e.0)
        };
        let pps = parse(PpsFields::default()).unwrap();
        assert!(!pps.output_flag_present_flag);
        assert_eq!(pps.num_extra_slice_header_bits, 0);
        assert!(!pps.tiles_enabled_flag());
        assert!(!pps.entropy_coding_sync_enabled_flag());
        let pps = parse(PpsFields {
            output_flag_present_flag: true,
            num_extra_slice_header_bits: 5,
            cu_qp_delta_enabled_flag: true,
            tiles: Some((2, 3, false)),
            entropy_coding_sync_enabled_flag: true,
            deblocking: Some(false),
            extension: Some(0),
            ..Default::default()
        })
        .unwrap();
        assert!(pps.output_flag_present_flag);
        assert_eq!(pps.num_extra_slice_header_bits, 5);
        assert!(pps.tiles_enabled_flag());
        assert!(pps.entropy_coding_sync_enabled_flag());
        for tiles in [(2, 3, true), (0, 0, false)] {
            let pps = parse(PpsFields {
                tiles: Some(tiles),
                deblocking: Some(true),
                ..Default::default()
            })
            .unwrap();
            assert!(pps.tiles_enabled_flag());
            assert!(!pps.entropy_coding_sync_enabled_flag());
        }
        let pps = parse(PpsFields {
            scaling_list: true,
            output_flag_present_flag: true,
            ..Default::default()
        })
        .unwrap();
        assert!(pps.output_flag_present_flag);
        for (bits, want) in [
            (0x80, "pps_range_extension_flag"),
            (0x40, "pps_multilayer_extension_flag"),
            (0x20, "pps_3d_extension_flag"),
            (0x10, "pps_scc_extension_flag"),
            (0x01, "pps_extension_4bits"),
            (0x08, "pps_extension_4bits"),
        ] {
            let e = parse(PpsFields {
                extension: Some(bits),
                ..Default::default()
            })
            .unwrap_err();
            assert!(e.contains(want), "{bits:#x}: {e}");
        }
    }

    /// Sub-layer profile and level info is skipped according to its own flags.
    #[test]
    fn parse_sps_sub_layers() {
        for sub_layer_present in [
            [(false, false), (false, false), (false, false)],
            [(true, false), (false, false), (false, false)],
            [(false, false), (false, true), (false, false)],
            [(true, false), (false, true), (true, true)],
        ] {
            let mut f = SpsFields {
                sps_max_sub_layers_minus1: 3,
                ..Default::default()
            };
            f.sub_layer_present[..3].copy_from_slice(&sub_layer_present);
            let nal = build_sps(f);
            let (_, bits) = split(&nal).unwrap();
            let sps = Sps::from_bits(bits).unwrap_or_else(|e| panic!("{sub_layer_present:?}: {e}"));
            assert_eq!(sps.max_sub_layers(), 4);
            assert_eq!(sps.rfc6381_codec(), "hvc1.1.6.L93.90");
        }
    }

    #[test]
    fn rfc6381_codec_profile() {
        for (general_profile_space, want) in [(0, ""), (1, "A"), (2, "B"), (3, "C")] {
            let nal = build_sps(SpsFields {
                general_profile_space,
                ..Default::default()
            });
            let (_, bits) = split(&nal).unwrap();
            let sps = Sps::from_bits(bits).unwrap();
            assert_eq!(sps.rfc6381_codec(), format!("hvc1.{want}1.6.L93.90"));
        }
        let nal = build_sps(SpsFields {
            general_profile_idc: 2,
            ..Default::default()
        });
        let (_, bits) = split(&nal).unwrap();
        let sps = Sps::from_bits(bits).unwrap();
        assert_eq!(sps.rfc6381_codec(), "hvc1.2.6.L93.90");
    }

    /// The conformance window is subtracted in chroma samples.
    #[test]
    fn all_pixel_dimensions() {
        let dims = |f: SpsFields| {
            let nal = build_sps(f);
            let (_, bits) = split(&nal).unwrap();
            let sps = Sps::from_bits(bits).unwrap();
            sps.all_pixel_dimensions()
                .map(|d| (d.display, d.coded))
                .map_err(|e| e.0)
        };
        let d = SpsFields {
            pic_size: (64, 48),
            ..Default::default()
        };
        assert_eq!(dims(d), Ok(((64, 48), (64, 48))));
        for (chroma_format_idc, display) in
            [(0, (61, 41)), (1, (58, 34)), (2, (58, 41)), (3, (61, 41))]
        {
            let f = SpsFields {
                chroma_format_idc,
                conformance_window: Some([1, 2, 3, 4]),
                ..d
            };
            assert_eq!(
                dims(f),
                Ok((display, (64, 48))),
                "chroma_format_idc={chroma_format_idc}"
            );
        }
        let bad = |f: SpsFields, want: &str| {
            let e = dims(f).unwrap_err();
            assert!(e.contains(want), "{e}");
        };
        bad(
            SpsFields {
                pic_size: (65536, 48),
                ..d
            },
            "pic_width_in_luma_samples",
        );
        bad(
            SpsFields {
                pic_size: (64, 65536),
                ..d
            },
            "pic_height_in_luma_samples",
        );
        for w in [
            [16, 17, 0, 0],
            [0, 0, 12, 13],
            [40000, 0, 0, 0],
            [0, 0, 0, 40000],
        ] {
            bad(
                SpsFields {
                    conformance_window: Some(w),
                    ..d
                },
                "conformance window",
            );
        }
        assert_eq!(
            dims(SpsFields {
                conformance_window: Some([16, 16, 12, 12]),
                ..d
            }),
            Ok(((0, 0), (64, 48)))
        );
    }

    /// An SCC extension's palette predictor initializers are sized by the
    /// chroma format and bit depths, which are also available via accessors.
    #[test]
    fn parse_sps_scc_palette() {
        for chroma_format_idc in [0, 1] {
            let nal = build_sps(SpsFields {
                chroma_format_idc,
                bit_depth_luma_minus8: 2,
                bit_depth_chroma_minus8: 3,
                scc_palette_initializers: Some(3),
                ..Default::default()
            });
            let (_, bits) = split(&nal).unwrap();
            let sps = Sps::from_bits(bits).unwrap();
            assert_eq!(sps.chroma_format_idc(), chroma_format_idc as u8);
            assert_eq!(sps.bit_depth_luma_minus8(), 2);
            assert_eq!(sps.bit_depth_chroma_minus8(), 3);
        }
    }

    /// Each range-checked SPS field accepts its maximum and rejects one more.
    #[test]
    fn parse_sps_ranges() {
        let d = SpsFields::default();
        type Set = fn(&mut SpsFields, u64);
        let cases: [(&str, u64, Set); 8] = [
            ("num_short_term_ref_pic_sets", 64, |f, v| {
                f.num_short_term_ref_pic_sets = v
            }),
            ("num_long_term_ref_pics_sps", 32, |f, v| {
                f.num_long_term_ref_pics_sps = v
            }),
            ("sps_max_sub_layers_minus1", 6, |f, v| {
                f.sps_max_sub_layers_minus1 = v as u32
            }),
            ("chroma_format_idc", 3, |f, v| f.chroma_format_idc = v),
            ("bit_depth_luma_minus8", 8, |f, v| {
                f.bit_depth_luma_minus8 = v
            }),
            ("bit_depth_chroma_minus8", 8, |f, v| {
                f.bit_depth_chroma_minus8 = v
            }),
            ("log2_max_pic_order_cnt_lsb_minus4", 12, |f, v| {
                f.log2_max_pic_order_cnt_lsb_minus4 = v
            }),
            ("sps_max_dec_pic_buffering_minus1", 15, |f, v| {
                f.sps_max_dec_pic_buffering_minus1 = v
            }),
        ];
        let nal = build_sps(d);
        let (_, bits) = split(&nal).unwrap();
        assert!(Sps::from_bits(bits).unwrap().temporal_id_nesting_flag());
        let nal = build_sps(SpsFields {
            sps_max_sub_layers_minus1: 2,
            ..d
        });
        let (_, bits) = split(&nal).unwrap();
        let sps = Sps::from_bits(bits).unwrap();
        assert_eq!(sps.max_sub_layers(), 3);
        assert!(!sps.temporal_id_nesting_flag());
        for (name, max, set) in cases {
            let mut f = d;
            set(&mut f, max);
            let nal = build_sps(f);
            let (_, bits) = split(&nal).unwrap();
            Sps::from_bits(bits).unwrap_or_else(|e| panic!("{name}={max}: {e}"));
            set(&mut f, max + 1);
            let nal = build_sps(f);
            let (_, bits) = split(&nal).unwrap();
            let e = Sps::from_bits(bits).unwrap_err();
            assert!(e.0.contains(name), "{name}={}: {e}", max + 1);
        }
    }

    #[test]
    fn excessive_short_term_ref_pics() {
        init_logging();

        // data taken from fuzz testing.
        let data = [
            66, 23, 0, 219, 219, 219, 219, 219, 255, 255, 255, 255, 255, 255, 219, 219, 20, 66,
            219, 162, 219, 0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 219, 255,
            255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 219, 219, 210, 255,
        ];
        let (h, bits) = split(&data[..]).unwrap();
        assert_eq!(h.unit_type(), UnitType::SpsNut);
        let bits = LoggingBitReader(bits);
        Sps::from_bits(bits).unwrap_err();
    }

    #[test]
    fn parse_pps() {
        init_logging();
        let data = &b"D\x01\xc0\xf2\xc6\x8d\x03\xb3@"[..];
        let (h, bits) = split(data).unwrap();
        assert_eq!(h.unit_type(), UnitType::PpsNut);
        let bits = LoggingBitReader(bits);
        let _pps = dbg!(Pps::from_bits(bits).unwrap());
        // panic!("pps: {pps:#?}");
    }

    #[test]
    fn header() {
        Header::try_from([0xc0, 0x01]).unwrap_err(); // forbidden_zero_bit.
        Header::try_from([0x40, 0x00]).unwrap_err(); // zero TemporalId plus 1.
        let h = Header::try_from([0x41, 0x0f]).unwrap();
        assert_eq!(h.unit_type(), UnitType::VpsNut);
        assert_eq!(h.nuh_layer_id(), 0b10_0001);
        assert_eq!(h.nuh_temporal_id_plus1(), 7);
        let h = h.with_unit_type(UnitType::SpsNut);
        assert_eq!(*h, [0x43, 0x0f]);
        let h = Header::try_from([0x42, 0x09]).unwrap();
        assert_eq!(h.nuh_layer_id(), 1);
    }

    #[test]
    fn unit_type_roundtrip() {
        init_logging();
        for raw in 0..64 {
            let unit_type = UnitType::try_from(raw).unwrap();
            assert_eq!(raw, u8::from(unit_type));
        }
    }
}
