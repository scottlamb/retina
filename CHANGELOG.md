## unreleased

*   `unstable-extensions`: add RTP header extension support. `rtp::HeaderExtension`
    parses a packet's raw extension block (via `ValidatedPacket::extension`),
    including RFC 8285 elements. Known extensions, currently
    `rtp::AbsCaptureTime` (`abs-capture-time`), are typed: `rtp::ExtensionIds`
    holds the IDs a session negotiated via SDP `a=extmap`, and
    `rtp::Extensions` holds values, keyed by type. The client reads them into
    `ReceivedPacketMeta::extensions`; depacketizers merge each frame's
    packets' values into `VideoFrameStart::extensions`,
    `VideoFrameEnd::extensions`, and `AudioFrameRef::extensions`. With
    `unstable-send`, `VideoFrameInfo::with_extensions` and
    `AudioPacketizer::push_frame_with_extensions` supply a frame's values.
    The packetizer has its sink encode them once per frame
    (`PayloadSink::serialize_extensions`), leaves room for the block in the
    frame's first payload, and attaches it there
    (`Payload::encoded_extensions`). `rtp::Sender`'s sink encodes those with
    IDs from `SenderOptions::extension_ids`, and writes them
    (`Sender::packet_with_extensions`, `OutgoingPacketRef::extension`); with
    `unstable-server`, `server::SdpMedia::with_extension_ids` describes them.
*   `unstable-codec-analyzer`: add `codec::h264::Analyzer` and
    `codec::h265::Analyzer`, the transport-independent layers beneath the
    H.264 and H.265 RTP depacketizers, for transports Retina doesn't handle
    (such as FLV). Their interface is the dyn-compatible
    `codec::h26x::NalAnalyzer` trait, so transports which learn the codec at
    runtime can hold either. They report access units to a `VideoHandler`
    with the same metadata as the depacketizers, including `is_usable` and
    leading picture detection. NAL units may be supplied whole (`push_nal`)
    or in fragments as they arrive (`start_nal`, `extend_nal`, `finish_nal`),
    so large slices can be passed on with low latency.
*   `unstable-frame-deps`: describe which frames each video frame depends on,
    for senders that decide per destination what's decodable.
    `VideoFrameStart::deps` and `VideoFrameEnd::deps` return
    `codec::FrameDeps`: references read from the bitstream for H.265, and
    otherwise a chain from the last random access point.
    `codec::DecodeTracker` models a destination's decoder. `codec::CatchupIndex`
    and `codec::Catchup` choose which recent frames to keep, and which to send
    a destination that joins or falls behind. `with_first_seq` on depacketizers
    and analyzers lets a replacement continue its predecessor's numbering.
    With `unstable-send`, `VideoPacketizer` uses dependencies supplied via
    `VideoFrameInfo::with_deps`: after dropping frames for congestion, it
    resumes at the first frame that doesn't depend on them, rather than at the
    next random access point.
*   add `AudioParameters::from_aac_config`, for transports which carry a raw
    AAC `AudioSpecificConfig` (such as FLV).
*   `unstable-send`: add `codec::AudioPacketizer`, the audio counterpart of
    `VideoPacketizer`, and `AudioParameters::payload_format`. It supports AAC
    as RFC 3640 `AAC-hbr`, fragmenting access units that don't fit in one
    payload.
*   H.264 and H.265: drop data following an SPS's `rbsp_trailing_bits` (or an
    H.265 PPS's), so that in-band sets which differ only in such data aren't
    reported as parameter changes or re-parsed, by depacketizers or
    packetizers. Some cameras vary this data with every frame.
*   BREAKING: H.264 and H.265 parameters now change only at random access
    points (or at the first frame with parameters). Depacketizers report a
    frame which isn't a random access point and follows an in-band parameter
    change (in practice, a PPS added or replaced mid-GOP) as lost, with the
    new `LossReason::ParametersChangedMidGop`, as are the frames after it
    until the next random access point, which presents the change. Each such
    change is logged at warning level. Repeats of the sets in effect aren't
    changes. So `has_new_parameters` is true only at random access points, and
    one `VideoParameters` describes every frame from one random access point
    to the next. No camera is known to change parameters mid-GOP, and many
    consumers (`avc1`/`hvc1` MP4 files, MSE, WebCodecs) can't follow such a
    change. Likewise `VideoPacketizer` applies in-band parameter sets, and
    changes `parameters()` and `payload_format()`, only at random access
    points, and drops frames which change them elsewhere until the next one.
    It no longer re-inserts parameter sets from frames dropped for congestion
    at the next frame sent; `EachKeyFrame` inserts them at the next random
    access point.
*   `VideoParameters` is now a reference-counted handle: cloning it is an
    atomic increment rather than several allocations, and comparing clones
    doesn't compare their contents.
*   BREAKING: remove `ParameterSetInsertion::OnChange`. With parameters
    changing only at random access points, `EachKeyFrame` covers its uses,
    and also lets receivers which join late or lost a parameter set recover
    at the next random access point.
    `VideoParameters::parameter_sets` and the extra data hold the sets
    without it.
*   H.265: fix parsing of SPSs with `sps_3d_extension` or `sps_scc_extension`.
*   H.264 and H.265: drop filler data NALs, which have no effect on decoding
    but which some constant bitrate cameras send in quantity. Depacketizers
    omit them from frame data and don't retain them; packetizers don't send
    those supplied by the caller.
*   H.264 and H.265: an access unit without slices (possible only from a
    misbehaving sender) no longer produces an empty frame.
*   BREAKING: replace the crate-wide `retina::Error` with module-scoped error
    types, so signatures say what can fail:
    *   `client::Error` for `Session::{describe, setup, play, next_item,
        poll_next_item, queue_rtcp}`, `SessionGroup::await_teardown`,
        and `SessionCore`. It keeps `status_code()`.
    *   `server::Error` for `ConnectionCore::{poll_event, read_error}`.
    *   `codec::Error`, with a `kind()` of `codec::ErrorKind::Unsupported` or
        `codec::ErrorKind::Invalid`, for `Depacketizer::new`,
        `{Video,Audio,Message}Depacketizer::new`,
        `client::Stream::new_depacketizer`,
        `VideoParameters::{from_h264_parameter_sets, from_h265_parameter_sets}`,
        `VideoPacketizer::{new, set_parameters, push_frame}`,
        `VideoFrameStart::set_parameters`, and
        `{Video,Audio}SampleEntryBuilder::build`. This lets callers skip
        streams Retina doesn't handle without treating them like malformed
        ones.
    *   `rtp::ParseError` (instead of `&'static str`) for
        `rtp::PacketHeader::validate`.
    *   `rtcp::ParseError` (instead of `String`) for
        `rtcp::PacketRef::{parse, as_typed, as_sender_report}`.
    *   `h265::nal::Error` (instead of `String`) for
        `h265::nal::Sps::all_pixel_dimensions`.
    *   `client::ParseOptionError` for the `FromStr` impls of `Transport` and
        the client policy enums.
*   BREAKING: add a `tokio` feature (enabled by default) for the tokio-based
    client: `client::Session`, `client::SessionGroup::await_stale_sessions`,
    and `client::SessionOptions::bind`. With it disabled, Retina doesn't
    depend on tokio; callers of the sans-I/O `client::SessionCore` and
    `server::ConnectionCore` can use `default-features = false`.
*   BREAKING: `client::SessionGroup` no longer depends on tokio.
    `SessionGroup::stale_sessions` takes a `now: std::time::Instant`, and
    `StaleSessionStatus::max_expires` is a `std::time::Instant`. Expired
    sessions are forgotten lazily rather than via spawned tasks.
    `SessionGroup::await_teardown` works with any async runtime (and no
    longer panics if the tokio runtime has shut down), as does the new
    `SessionGroup::changed`.
*   BREAKING: remove `client::PlayOptions::enforce_timestamps_with_max_jump_secs`.
    How to handle non-monotonic timestamps is application policy; callers
    can check `Timestamp`s themselves.
*   client: handle more than one RTP source (SSRC) per stream. Each stream
    keeps a small table of sources, each with its own reorder buffer,
    sequence number and jitter statistics, timestamp extension, and sender
    report, and plays one: the SSRC from the `SETUP` response's `Transport`
    header if given, otherwise the first source to send two packets in
    sequence (or the only one heard, after a second). Packets from other
    sources, such as a stale live555 session's or another session's, are
    dropped and logged once per source rather than returned as per-packet
    errors, and no longer disrupt the played source's reordering or receiver
    report statistics. Packets whose payload type isn't among the stream's
    SDP formats are dropped, now even from the stream's known SSRC, which
    v0.4.22 exempted. Sender reports are routed by
    SSRC, and one alone no longer establishes the stream's source. RTCP BYE
    is parsed. Receiver reports describe only the played source.
    `UnknownRtcpSsrcPolicy::ProcessPackets` returns another source's sender
    report without a timestamp rather than placing it on the stream's
    timeline.
*   BREAKING: `client::Stream` describes every payload format its SDP media
    description offers, via `Stream::payload_formats`, a non-empty slice of
    `client::StreamFormat` (payload type and `codec::PayloadFormat`) in `m=`
    line order. The first is the default; formats after it that Retina
    can't describe are omitted. This replaces `Stream::encoding_name`,
    `rtp_payload_type`, `clock_rate_hz`, and `channels`, which described
    only the first. An ONVIF backchannel caller can choose which format to
    send. `Stream::parameters` is also removed: use
    `Stream::new_depacketizer` and its `parameters`. That depacketizer
    skips packets of the stream's other formats, such as comfort noise
    alongside audio: see `codec::Depacketizer::with_payload_type` (and the
    per-type counterparts), which uses `rtp::ReceivedPacketMeta`'s
    `payload_type`.
*   add `client::UdpTransportOptions::reorder`, taking an `rtp::ReorderOptions`
    (`max_delay`, `max_packets`), to put RTP packets received via UDP back in
    sequence order. Over TCP, packets are never held for reordering.
*   `unstable-rtp-receive`: add `rtp::Receiver`, the receive side beneath the
    client and the counterpart of `rtp::Sender`, for callers feeding
    depacketizers from their own receive path. It takes one RTP session's
    packets (`push`) and returns the played source's in sequence order on one
    timeline (`pop`, reordering per `rtp::ReorderOptions`, yielding
    `rtp::Received`, whose `packet_ref` supplies the pin position a
    depacketizer needs). Receiving never fails: dropped packets are counted in
    `rtp::ReceiverCounters`. It also routes RTCP (`rtcp`) and supplies
    reception statistics for receiver reports (`reception_report`). It's
    created with the stream's payload types as an `rtp::PayloadTypeSet`.
*   BREAKING: log via `tracing` rather than `log`. Applications using a
    `log` logger rather than a `tracing` subscriber can enable `tracing`'s
    `log` feature. RTSP requests (client `DESCRIBE`, `SETUP`, `PLAY`, and
    explicit `TEARDOWN`; server requests) have short-lived `rtsp_request`
    spans with the method, URL, and connection; the background `TEARDOWN`
    task of a dropped `Session` has an `rtsp_teardown` span, a child of the
    span current at drop. Messages put identifiers in fields with consistent
    names rather than in the message text: `conn`, `stream`, `session_id`,
    `session_group`, `session_seqnum`, `url`, `channel_id`, `seq`,
    `timestamp`, `status`, `error`, etc. `unstable-server`: add
    `server::Pending::span`.
*   `unstable-sans-io`: `client::SessionCore::into_teardown` returns a
    `client::TeardownCore`, which retries `TEARDOWN` as a dropped `Session`
    does, per `client::TeardownPolicy` and tracked in the session's
    `SessionGroup`, until success or the session's expiration. A dropped
    `Session` now uses it internally.
*   client: `InitialTimestampPolicy::Default` now means `Permissive`. It was
    `Require`, so by default `PLAY` failed with any server which doesn't send
    `rtptime` (such as MediaMTX) when playing more than one stream. Use `Require`
    if you'd rather fail than risk streams which aren't aligned with each other.
*   H.265: reject an SPS with an out-of-range
    `log2_max_pic_order_cnt_lsb_minus4` rather than overflowing (a panic in
    debug builds) while parsing its long-term reference pictures.
*   H.265: reject an SPS or PPS whose scaling list data has an invalid
    `scaling_list_delta_coef`, rather than ignoring the error and parsing the
    rest of the set from the wrong position.

## `v0.4.23` (2026-12-28)

*   H.265: don't end an access unit on a prefix SEI NAL with the RTP mark bit
    set, matching the H.264 behavior. Fixes duplicate timestamps with the
    TP-Link Tapo C560WS. Thanks to
    [@ithril-dev](https://github.com/ithril-dev) in
    [#178](https://github.com/scottlamb/retina/pull/178).
*   H.265: fix parsing of an SPS with temporal sub-layers whose profile and
    level flags differ. Such an SPS could be rejected or misparsed.
*   fewer read syscalls with TCP on platforms that use epoll or kqueue: don't
    follow each read with another that finds the socket empty, as `v0.4.20`
    through `v0.4.22` did. Thanks to
    [@karapetyansa](https://github.com/karapetyansa) in
    [#176](https://github.com/scottlamb/retina/pull/176).

## `v0.4.22` (2026-11-11)

*   bump MSRV to 1.96 (from 1.88).
*   add ONVIF audio backchannel support via `SessionOptions::backchannel`;
    sending streams have `Stream::direction` `StreamDirection::Sending` and
    take packets via a `futures::Sink` impl. Thanks to
    [@edenhaus](https://github.com/edenhaus) in
    [#148](https://github.com/scottlamb/retina/pull/148).
*   add `SessionOptions::receiver_reports` to send RTCP receiver reports. Thanks
    to [@edenhaus](https://github.com/edenhaus) in
    [#147](https://github.com/scottlamb/retina/pull/147).
*   add `SessionOptions::max_message_size` to limit RTSP message size. Thanks
    to [@edenhaus](https://github.com/edenhaus) in
    [#144](https://github.com/scottlamb/retina/pull/144).
*   add `SessionOptions::bind` to choose the local source address. Thanks to
    [@keesverruijt](https://github.com/keesverruijt) in
    [#149](https://github.com/scottlamb/retina/pull/149).
*   fix panics on malformed SDP and media descriptions with no format; trim
    and validate the `SETUP` response's session id; don't lose unflushed
    queued RTSP messages. Thanks to [@edenhaus](https://github.com/edenhaus) in
    [#142](https://github.com/scottlamb/retina/pull/142),
    [#143](https://github.com/scottlamb/retina/pull/143),
    [#145](https://github.com/scottlamb/retina/pull/145), and
    [#146](https://github.com/scottlamb/retina/pull/146).
*   accept a single `server_port` and whitespace around `Transport`
    parameters. Thanks to [@edenhaus](https://github.com/edenhaus) in
    [#158](https://github.com/scottlamb/retina/pull/158).
*   ignore empty format-specific parameters in SDP `fmtp` attributes. Thanks
    to [@anti-social](https://github.com/anti-social) in
    [#168](https://github.com/scottlamb/retina/pull/168).
*   H.264/H.265: drop a fragmentation unit continuation at stream start
    rather than failing. Thanks to [@boxerab](https://github.com/boxerab) in
    [#152](https://github.com/scottlamb/retina/pull/152).
*   tolerate cameras that interleave data within RTSP responses (seen on OMNY
    miniDome2EU) or send another stream's packets on a stream's channel (seen
    on a Rubetek intercom). Thanks to [@C-Format](https://github.com/C-Format)
    in [#154](https://github.com/scottlamb/retina/pull/154).
*   fix positions reported in RTSP message contexts and errors after blank
    lines between messages or messages split across reads. Thanks to
    [@bgreenway](https://github.com/bgreenway) in
    [#163](https://github.com/scottlamb/retina/pull/163).
*   fix the clock rates of static payload types 10 and 11 (L16 stereo and
    mono), and the duration of multi-channel RFC 3551 audio frames.
*   AAC: reject an `au-headers-length` that isn't a multiple of 16.
*   JPEG: cache in-band quantization tables with Q 128–254 for reuse by later
    frames, and write 16-bit tables with the correct precision.
*   H.265: fix a panic on an aggregation packet following an incomplete
    fragmentation unit. Found by the new fuzzing CI job.
*   H.264, H.265, and JPEG: when an SDP `rtpmap` attribute has a clock rate
    of 0 or none at all (e.g. `a=rtpmap:96 H264/0`), use 90000 instead of
    failing `PLAY` or skipping the stream. For other codecs, skip the stream
    at `DESCRIBE`.
    Fixes [#169](https://github.com/scottlamb/retina/issues/169). Thanks to
    [@boxerab](https://github.com/boxerab) in
    [#170](https://github.com/scottlamb/retina/pull/170).
*   BREAKING: the gzip ONVIF metadata encoding name is
    `vnd.onvif.metadata+gzip`, as the ONVIF Streaming Spec spells it, not
    `vnd.onvif.metadata.gzip`. Thanks to [@boxerab](https://github.com/boxerab)
    in [#165](https://github.com/scottlamb/retina/pull/165).
*   Keepalives: when the server refuses a keepalive with `401 Unauthorized` and a
    fresh `WWW-Authenticate` challenge, adopt the challenge and retry the
    keepalive once, a second later. Some cameras (Axis, for example) rotate their
    digest nonce and refuse a keepalive that reuses an old one, so every keepalive
    after the first rotation was refused and logged a warning. A server that
    refuses the retry too is retried at the normal interval, not every second.
    Thanks to [@bgreenway](https://github.com/bgreenway) in
    [#161](https://github.com/scottlamb/retina/pull/161).
*   add Opus audio depacketization
    ([RFC 7587](https://datatracker.ietf.org/doc/html/rfc7587)). Thanks to
    [@C-Format](https://github.com/C-Format) in
    [#156](https://github.com/scottlamb/retina/pull/156).
*   add `NtpTimestamp::now`, `From<SystemTime> for NtpTimestamp`, and
    `From<NtpTimestamp> for SystemTime`.
    Correct `NtpTimestamp`'s docs: its seconds wrap every 136 years, and
    `Display` is accurate through 2106, not just 2038.
*   H.265: treat all intra random access point (IRAP) pictures as random
    access points, not just IDR pictures. Previously CRA and BLA pictures
    were reported with `is_random_access_point() == false`, so e.g.
    `ParameterSetInsertion::EachKeyFrame` never prepended parameter sets on
    streams using CRA pictures (such as `libx265` defaults).
    Fixes [#132](https://github.com/scottlamb/retina/issues/132). Thanks to
    [@hsdfat](https://github.com/hsdfat) in
    [#140](https://github.com/scottlamb/retina/pull/140).
*   H.264: likewise treat pictures with a recovery point SEI message with
    `recovery_frame_cnt` 0 (open GOP random access points, as produced by
    `libx264` with `open-gop=1`) as random access points.
*   H.264/H.265: with `ParameterSetInsertion::EachKeyFrame` or
    `ParameterSetInsertion::OnChange`, prepend parameter sets to any frame
    that changes them, not only to random access points. Previously a
    parameter change on a non-key frame never reached the decoder.
*   AAC: with `aac::Framing::Adts`, fail frames that ADTS can't represent
    (audio object types other than 1–4, an explicit sampling frequency, or
    frames over 8184 bytes) rather than writing a corrupt header.
*   JPEG: append an end-of-image marker to frames whose data ends in
    `ff xx` or `xx d9`. Previously the check used the wrong boolean
    operator and skipped these.
*   RTCP sender reports: check the SSRC before placing the report's RTP
    timestamp on the stream's timeline. Previously a sender report from
    another SSRC, dropped under the default `UnknownRtcpSsrcPolicy`, could
    still set the stream's NPT epoch. Also, with
    `PlayOptions::enforce_timestamps_with_max_jump_secs`, a sender report that
    sets the epoch before the first RTP packet no longer makes that packet
    fail as a backward time jump when it's stamped slightly earlier.
*   `Credentials`'s `Debug` impl omits the password, so logging options or
    credentials with `{:?}` no longer reveals it.
*   JPEG: handle packet loss as the other codecs do. A frame missing a packet
    is dropped rather than returned with a gap in its data, and
    `VideoFrame::loss` counts all packets lost since the previous frame
    returned. Previously it counted only the loss just before the frame's
    final packet.

## `v0.4.21` (2026-10-04)

*   prefer `GET_PARAMETER` keepalives over `SET_PARAMETER`, as ffmpeg does,
    fixing TP-Link Tapo cameras (including the C100, C110, C120, C200, C210,
    C216, C520WS, and C720). These advertise `SET_PARAMETER` but reply to it
    with `400 Bad Request` and the previous request's `CSeq`, causing Retina to
    fail the session with an RTSP framing error on the first `SET_PARAMETER`
    keepalive, 15 seconds into each session. Reported by
    [@Toker38](https://github.com/Toker38) in
    [#133](https://github.com/scottlamb/retina/issues/133), by
    [@stollem](https://github.com/stollem) in
    [moonfire-nvr#342](https://github.com/scottlamb/moonfire-nvr/issues/342), and
    by [@audryhome](https://github.com/audryhome) in
    [moonfire-nvr#361](https://github.com/scottlamb/moonfire-nvr/issues/361).
*   ignore the `ssrc` parameter in the `PLAY` response's `RTP-Info` header,
    fixing some Dahua NVRs, which write it in decimal there but in hex in the
    `SETUP` response's `Transport` header. RTSP/1.0 doesn't define this
    parameter, and servers disagree on its radix; the SSRC now comes from
    `Transport` or the first RTP packet. Thanks to [@mnaza](https://github.com/mnaza) in
    [#137](https://github.com/scottlamb/retina/pull/137).
*   ignore unparseable and 16-bit `ssrc` values in the `SETUP` response's
    `Transport` header, learning the SSRC from the first RTP packet instead.
    This fixes Rubetek cameras, which send values such as `ssrc=0x6f7c`, and
    another camera which sends `ssrc=A046` but uses a different 32-bit SSRC in
    its RTP packets. Thanks to [@C-Format](https://github.com/C-Format) in
    [#138](https://github.com/scottlamb/retina/pull/138).

## `v0.4.20` (2026-08-14)

*   Retina now internally reads into and depacketizes from a ring buffer,
    finally realizing a change considered since the library's first days
    ([#5](https://github.com/scottlamb/retina/issues/5),
    [#6](https://github.com/scottlamb/retina/issues/6)).

    This speeds up the `client/h264` benchmark from 2.1 GiB/s to 4.6 GiB/s on an
    M2 Macbook Pro by reducing read syscalls and allocations. Real-world
    performance improvement will vary based on a program's time spent within
    Retina and the memory allocator in use.

    The direct packet access API (`<Session<Playing> as Stream>::poll_next`) now
    has to copy each packet into a fresh `Bytes` where it would have avoided
    this before when the previous `tokio_util::codec::Framed` approach allocated
    the `BytesMut` with sufficient buffer from the start. In practice, I think
    there's little regression if any, and the higher-level
    (`<Demuxed as Stream>::poll_next`) API is more commonly used.
*   accept schemeless `Content-Base` header (e.g. `192.168.1.10:554/stream0/`
    instead of `rtsp://192.168.1.10:554/stream0/`) as sent by some Anjvision
    cameras. See
    [moonfire-nvr#356](https://github.com/scottlamb/moonfire-nvr/issues/356).

## `v0.4.19` (2026-03-13)

*   support cameras which improperly set the RTP "MARK" bit on SEI data,
    including the [LV-IP22IR40DVBL](https://skyboo.net/2017/07/how-to-hack-my-own-ip-camera/) sold by Ivel.
    See [moonfire-nvr#352](https://github.com/scottlamb/moonfire-nvr/issues/352).

## `v0.4.18` (2026-03-10)

*   `retina::codec::FrameFormat`: support Annex B encoding
    ([#44](https://github.com/scottlamb/retina/issues/44)), ADTS encoding,
    and parameter set insertion control. This makes it easier to feed
    frames directly to a decoder or muxer without munging them. It also
    makes Retina's behavior more camera-agnostic: previously it would include
    inline parameters or not based on what the camera choose; now it's
    configurable via `frame_format`.
*   use the `RUST_LOG` environment variable to control logging in the examples
    and tests. (Formerly it used `MOONFIRE_LOG`, but Retina is not part of
    Moonfire, and `RUST_LOG` is standard.) Document in `README.md`.
    As requested in [#55](https://github.com/scottlamb/retina/issues/55).
*   restructure the `webrtc-proxy` example to avoid causing the upstream
    RTSP server's buffer to fill while waiting for the user to copy'n'paste
    tokens in both directions. Fixes
    [#80](https://github.com/scottlamb/retina/issues/80).
*   add a new `webcodecs` example that decodes video frames using WebCodecs API.
    This is the absolute lowest-latency way to watch RTSP streams from a browser!
*   expose receive timestamps (both wall clock and monotonic/instant) in packet
    contexts.
*   expose coded as well as display pixel dimensions in `VideoParameters` to ease
    construction of a WebCodecs `VideoDecoderConfiguration`.
*   expose number of audio channels in `AudioParameters` to ease construction of
    a WebCodecs `AudioDecoderConfig`.
*   allow producing `VideoParameters` from H.264 SPS and PPS NALs.

## `v0.4.17` (2026-02-17)

*   trim whitespace in SSRC values from `Transport` and `RTP-Info` headers,
    improving compatibility with some Hikvision cameras (e.g. iDS-2CD9396-BIS
    and DS-2CD3641G2-IZS). Thanks to
    [@myermukhanov](https://github.com/myermukhanov) in
    [#128](https://github.com/scottlamb/retina/pull/128).
*   ignore trailing semicolons in `RTP-Info` header parsing, improving compatibility
    with Laureii cameras. Reported by [@ZXY595](https://github.com/ZXY595) in
    [#117](https://github.com/scottlamb/retina/issues/117).
*   H.265: fix bug in which `TrailN`s (unit type 0) were rejected as a single NAL.
    This was noticeable with an Intel N100 encoder + ffmpeg + MediaMTX.
    As reported by [@anti-social](https://github.com/anti-social) in
    [#123](https://github.com/scottlamb/retina/issues/123).
*   H.264 and H.265: allow empty fragments, which are useless but sent by some
    cameras, as reported by [@nemosupremo](https://github.com/nemosupremo) in
    [#115](https://github.com/scottlamb/retina/issues/115).

## `v0.4.16` (2026-02-08)

*   fix inverted logic in simple audio `frame_length()` that caused valid G.711
    (PCMA/PCMU) audio streams to be rejected with "invalid length" errors.
    Reported by [C-Format](https://github.com/C-Format) in
    [#126](https://github.com/scottlamb/retina/issues/126).
*   fix resuming depacketization (via `Demuxed::poll_next`) after an error. Previously this could
    panic due to error paths not maintaining the invariants.
    See [#122](https://github.com/scottlamb/retina/122).
*   support `pps_scaling_list_data_present`, needed by some Reolink H.265 cameras.
    See [#112](https://github.com/scottlamb/retina/issues/112) and
    [#116](https://github.com/scottlamb/retina/issues/116).

## `v0.4.15` (2025-10-10)

*   fix parsing of the `Transport` when the `ssrc` parameter precedes other
    parameters and of SDP when the `control` attribute precedes other attributes.
    This improves compatibility with Luckfox's `rkip` server.
    See [#120](https://github.com/scottlamb/retina/issues/120).

## `v0.4.14` (2025-10-03)

*   fix H.265 ProfileTierLevel parsing when `sps_max_sub_layers_minus1 > 0`.
    This caused strange error messages because the SPS bitstream was
    mis-positioned. Thanks to [nemosupremo](https://github.com/nemosupremo)!
*   improve compatibility with some Tiandy cameras by warning rather than erroring
    when H.264 FU-A and H.265 FU change NAL types within a fragmented access
    unit. These cameras appear to never set the subsequent packets' NAL types correctly.
    See [scottlamb/moonfire-nvr#344](https://github.com/scottlamb/moonfire-nvr/issues/344).
*   update dependencies: `jiff` to 0.2 and `thiserror` to 2.0
*   add an example that uses ffmpeg to decode frames
*   update minimum Rust version to 1.85
*   ignore the "reserved" bit in FU-A payload, improving camera compatibility

## `v0.4.13` (2025-01-31)

*   fix H.265 SPS parsing flaw that affected the Tenda CP3PRO camera.
*   fix format of RTCP packet used for firewall hole punching.
*   support H.265 SPSs which set  `st_ref_pic_set.inter_ref_pic_set_prediction_flag`,
    including Xiaomi YI Pro 2K Home cameras running
    <https://github.com/roleoroleo/yi-hack-Allwinner-v2> firmware.
    Fixes [scottlamb/moonfire-nvr#333](https://github.com/scottlamb/moonfire-nvr/issues/333).
*   fix RFC 6381 codec string generation to match a significant bug fix in
    Technical Corrigendum 1 to ISO/IEC 14496-15:2014.

## `v0.4.12` (2025-01-28)

*   support H.265 ([#57](https://github.com/scottlamb/retina/issues/57)).
*   fix `Connecting via TCP to known-broken RTSP server` log line on
    connection to a non-broken server.

## `v0.4.11` (2025-01-22)

*   improve some error messages on bad H.264 `sprop-parameter-sets`
*   interoperate with V380 cameras by interpreting Annex B sequences in RTP
    payload contexts where single NALs are otherwise expected.
    (Fixes [#68](https://github.com/scottlamb/retina/issues/68),
    [[#108](https://github.com/scottlamb/retina/issues/108)]).
*   interpret Annex B sequences in H.264 `sprop-parameter-sets` also, improving
    interoperability with additional cameras. In particular, Retina now
    understands these video parameters at `DESCRIBE` time, rather than delaying
    until the first full video frame is received.
*   update minimum Rust to 1.70.
*   use [`jiff`](https://crates.io/crates/jiff) for date formatting.

## `v0.4.10` (2024-08-19)

*   update `base64` dep to 0.22
*   update minimum Rust version to 1.70.

## `v0.4.9` (2024-08-19)

*   added helpers for building `.mp4` `VisualSampleEntry` and `AudioSampleEntry`
    for H.264, MJPEG, and AAC.
*   shrunk `VideoParameters` from 112 bytes to 88 bytes and `AudioParameters`
    from 80 bytes to 64 bytes (measured on a 64-bit platform).

## `v0.4.8` (2024-05-26)

*   support MJPEG codec (contribution from [zanshi](https://github.com/zanshi))
*   permit `MP2T/` protocol in media description (contribution from
    (yujincheng08)[https://github.com/yujincheng08)]).
*   [#102](https://github.com/scottlamb/retina/102): support Reolink cameras
    which have extraneous bytes following the SPS.

## `v0.4.7` (2024-01-08)

*   support servers that do not set `Content-Type` on `DESCRIBE` responses

## `v0.4.6` (2023-12-29)

*   add default User-Agent header
*   add policy for handling session IDs. Required for some broken cameras which
    can change the session ID between `SETUP` calls.
*   ignore connection refused errors triggered by the firewall punch-through
    packets.
*   improve several vague or misleading log messages.
*   fix inverted logic in live555 bug detection, introduced with `v0.3.10`.
*   ignore `seq=0` and `seq=1` in `PLAY` response's `RTP-Info` header by default.
    These values are known to be set erroneously by the Hikvision DS-2CD2032-I
    and Tapo C320WS, respectively.
*   customizable behavior for RTCP packets with unknown ssrcs, now defaulting to
    ignoring them. This also is necessary to interoperate with the Tapo C320WS.
*   improve some incorrect, misleading, and/or uninformative logging.
*   minimum Rust is now 1.67.

## `v0.4.5` (2023-02-02)

*   minimum Rust version is now 1.64.
*   upgrade to `rtsp-types` 0.0.5, which ignores trailing whitespace in RTSP
    headers. This fixes errors when communicating with some Longse cameras
    ([#77](https://github.com/scottlamb/retina/pull/77)).
*   remove obsolete workaround for GW security GW security GW4089IP's bad out-of-band parameters.
    Instead, we treat them as unparseable and ignore them as described in the
    `v0.4.2` notes below.

## `v0.4.4` (2022-12-26)

*   improve interop with Ubiquiti cameras by ignoring `fmtp` attributes in
    SDP which have nothing (no required SP, no data) after the payload type.
*   fix parsing of RTP packets with extensions, which broke with `v0.4.0`
    (2e34bf92).

## `v0.4.3` (2022-09-28)

*   upgrade version of `h264-reader` crate. Compatibility note: Retina may now
    be stricter about parsing H.264 parameters (SPS/PPS). In practice, with some
    cameras this means unparseable "out-of-line" parameters (specified in the
    SDP) will be ignored in favor of parseable "in-line" parameters (specified
    within the RTP data stream).

## `v0.4.2` (2022-09-28)

*   ignore unparseable SDP media, improving compatibility with TP-Link cameras,
    as described in [scottlamb/moonfire-nvr#238](https://github.com/scottlamb/moonfire-nvr/issues/238).

## `v0.4.1` (2022-08-09)

*   Send keepalives at every half-session-timeout rather than a fixed 30-second
    interval. This allows persistent connections to servers that have timeouts
    shorter than 30 seconds.
*   Use `OPTIONS` for initial keepalive, and only switch to `SET_PARAMETER` if
    the server advertises its support. This allows persistent connections to
    `rtsp-simple-server` v0.19.3, which does not support the latter method and
    drops the connection on receiving unsupported methods.

## `v0.4.0` (2022-05-17)

*   BREAKING: remove deprecated `retina::client::Session<Playing>::teardown` and
    `retina::client::Demuxed::teardown`; made private some items already
    `#[doc(hidden)]`.
*   BREAKING: `retina::client::Session<Described>::setup` takes a new
    `SetupOptions` argument for future expansion.
*   BREAKING: the transport to use is configured per-stream as part of
    `retina::SetupOptions` (rather than the prior `retina::SessionOptions`) and
    takes per-transport options for future expansion.
*   BREAKING: `retina::StreamContext` has been split out of
    `retina::PacketContext`. Both must be printed to provide the same
    information as before. This change reduces how much data needs to be copied
    with each packet.
*   BREAKING: `PacketItem` and `CodecItem` are now `#[non_exhaustive]` for
    future expansion.
*   BREAKING: `retina::client::rtp::Packet` is now
    `retina::rtp::ReceivedPacket`, and field access has been removed in favor
    of accessors.
*   BREAKING: `retina::client::PacketItem::RtpPacket` has been renamed to
    `retina::client::PacketItem::Rtp`.
*   BREAKING: `retina::client::PacketItem::SenderReport` has been replaced with
    `retina::client::PacketItem::Rtcp`, to expose full RTCP compound packets.
    Likewise `retina::codec::CodecItem`.
*   BREAKING: `retina::codec::Parameters` is now `retina::codec::ParametersRef`,
    which references parameters stored within the `Stream` to reduce copying.
*   minimum Rust version is now 1.59.

## `v0.3.10` (2022-05-09)

*   ignore unparseable `rtptime` values in the `PLAY` response's `RTP-Info` header.
    This improves compatibility with the OMNY M5S2A 2812 camera, as described in
    [scottlamb/moonfire-nvr#224](https://github.com/scottlamb/moonfire-nvr/issues/224).

## `v0.3.9` (2022-04-12)

*   camera interop: eliminate `bad clockrate in rtpmap` errors with cameras that
    (incorrectly) add trailing spaces to this SDP parameter, as described at
    [scottlamb/moonfire-nvr#213](https://github.com/scottlamb/moonfire-nvr/issues/213#issue-1190760423).
*   camera interop: allow ignoring RTSP interleaved data messages on unassigned
    channels, also described at [scottlamb-moonfire-nvr#213](https://github.com/scottlamb/moonfire-nvr/issues/213#issuecomment-1089411093).
*   camera interop: when using TCP, default to attempting a `TEARDOWN`  before
    closing the connection, to improve behavior with cameras that have the
    live555 stale session bug but do not advertise it.
*   clarify `Session`'s expectations for tokio runtimes.
*   additional diagnostics/logging on certain camera failures.

## `v0.3.8` (2022-03-08)

*   fix depacketization of fragmented AAC frames
*   [#52](https://github.com/scottlamb/retina/issues/52): allow compatibility
    with cameras that incorrectly omit the SDP origin line.
*   fix panic if RTSP server precedes a data message with a CRLF.
*   expose SDP framerate via `retina::client::Stream::framerate`.

## `v0.3.7` (2022-01-28)

*   [#50](https://github.com/scottlamb/retina/pull/50): fix a panic on certain
    invalid H.264 `sprop-parameter-sets`
*   documentation improvements

## `v0.3.6` (2021-12-29)

*   correctly expire stale session entries that track live555 stale file
    descriptor sessions.
    See [moonfire-nvr#184](https://github.com/scottlamb/moonfire-nvr/issues/184).
*   ignore (rather than error on) spurious RTP data packets between the `PLAY`
    request and response. These are sent by some versions of
    [v4l2rtspserver](https://github.com/mpromonet/v4l2rtspserver).

## `v0.3.5` (2021-11-30)

*   [#42](https://github.com/scottlamb/retina/issues/42): support servers that
    don't send out-of-band H.264 parameters or send invalid parameters; wait for
    in-band parameters in this case. The in-band parameters must be valid.
*   documentation improvements.

## `v0.3.4` (2021-10-26)

*   use `rtsp-types` 0.0.3, and thus `nom` 7.0.

## `v0.3.3` (2021-10-20)

*   [#25](https://github.com/scottlamb/retina/issues/25): better HTTP
    authentication support via the new [`http-auth`
    crate](https://crates.io/crates/http-auth). Before, `retina` would only
    authenticate properly if the first requested challenge was `Digest`. Now, it
    will pick out a `Digest` or `Basic` challenge from a list.

## `v0.3.2` (2021-09-29)

*   better `TEARDOWN` handling, which often avoids the need to wait for session
    expiration ([(#34](https://github.com/scottlamb/retina/issues/34)).

## `v0.3.1` (2021-09-09)

*   warn when connecting via TCP to a known-broken live555 server version.
*   improve Geovision compatibility by skipping its strange RTP packets with
    payload type 50.
*   UDP fixes.
*   improve compatibility with cameras with non-compliant SDP, including
    Anpviz ([#26](https://github.com/scottlamb/retina/issues/26) and
    Geovision ([#33])(https://github.com/scottlamb/retina/issues/33)).
*   new mechanism to more reliably send `TEARDOWN` requests.

## `v0.3.0` (2021-08-31)

*   BREAKING CHANGE: [#30](https://github.com/scottlamb/retina/issues/30):
    experimental UDP support. Several `RtspMessageContext` fields have been
    replaced with `PacketContext`.
*   BREAKING CHANGE: remove `retina::client::SessionOptions::ignore_spurious_data`. This
    was an attempted workaround for old live555 servers
    ([#17](https://github.com/scottlamb/retina/issues/17)) that was ineffective.
*   [#22](https://github.com/scottlamb/retina/issues/22): fix handling of
    44.1 kHz AAC audio.

## `v0.2.0` (2021-08-20)

*   BREAKING CHANGE: `retina::client::Session::describe` now takes a new
    `options: SessionOptions`. The `creds` has moved into the `options`, along
    with some new options.
*   BREAKING CHANGE: renamed `PlayPolicy` to `PlayOptions` for consistency.
*   Added options to work around bugs found in Reolink cameras.
*   [#9](https://github.com/scottlamb/retina/issues/9). Improve compatibility
    with how some cameras handle the `control` and `RTP-Info` urls. This
    adopts a URL joining behavior which isn't RFC-compliant but seems to
    be more compatible in practice.

## `v0.1.0` (2021-08-13)

*   use `SET_PARAMETERS` rather than `GET_PARAMETERS` for keepalives.
    The latter doesn't work with GW Security GW4089IP cameras.
*   removed `rtcp` dependency. Fixes
    [#8](https://github.com/scottlamb/retina/issues/8). Avoids picking up
    various transitive dependencies needed by later versions of the `rtcp`
    crate, including `tokio`. (`retina`'s own `tokio` dependency will likely
    become optional in a future version.)

## `v0.0.5` (2021-07-08)

*   BREAKING CHANGE: New opaque error type with more uniform, richer error
    messages. No more `failure` dependency.
*   BREAKING CHANGE: `retina::client::Stream::parameters` now returns parameters
    by value. This allows shrinking depacketizer types.
*   BREAKING CHANGE: `retina::codec::VideoFrame::new_parameters` is now boxed.
    This allows shrinking `VideoFrame` and `CodecItem` by 80 bytes each (on
    64-bit platforms). The box is only rarely populated.
*   in `client mp4` example, handle an initial video parameter change correctly.

## `v0.0.4` (2021-06-28)

*   bugfix: Retina stopped receiving packets after receiving a keepalive response.

## `v0.0.3` (2021-06-28)

*   BREAKING CHANGE: `Session<Playing>` now directly implements `Stream` instead of
    through `pkts()`.
*   Performance improvements.

## `v0.0.2` (2021-06-25)

*   BREAKING CHANGE: Video frames are now provided as a single, contiguous `Bytes`, and
    H.264 depacketization is more efficient ([#4](https://github.com/scottlamb/retina/issues/4)).

## `v0.0.1` (2021-06-09)

Initial release.
