// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Client-specific RTP/RTCP handling atop [`crate::rtp::Receiver`]: logging
//! of dropped packets, the live555 stale session note, and
//! [`UnknownRtcpSsrcPolicy`].

use std::time::Instant;

use bytes::Bytes;
use tracing::{debug, trace, warn};

use crate::rtcp::ReceivedCompoundPacket;
use crate::rtp::{PacketHeader, Pushed, Receiver, ReceiverCounters};
use crate::{
    ConnectionContext, PacketContext, PacketContextInner, StreamContext, StreamContextInner,
};

use super::UnknownRtcpSsrcPolicy;
use super::conn::ConnCore;

/// A set-up stream's client policy and logging state, beside its
/// [`Receiver`].
#[derive(Debug)]
pub(crate) struct StreamPolicy {
    unknown_rtcp_ssrc: UnknownRtcpSsrcPolicy,
    seen_unknown_rtcp_ssrc: bool,

    /// Whether a packet has been dropped by the payload type filter, to warn
    /// about the first one only: a camera's audio comes fifty times a second.
    seen_filtered: bool,
}

/// If this is TCP, notes the unexpected SSRC may be due to the live555 bug.
fn note_stale_live555_data_if_tcp(
    conn: &ConnCore,
    stream_ctx: &StreamContext,
    pkt_ctx: &PacketContext,
    now: Instant,
) {
    if let (
        StreamContext(StreamContextInner::Tcp(stream_ctx)),
        PacketContext(PacketContextInner::Tcp { msg_ctx }),
    ) = (stream_ctx, pkt_ctx)
    {
        super::note_stale_live555_data(
            conn.tool.as_ref(),
            &conn.options,
            &conn.ctx,
            stream_ctx.rtp_channel_id,
            msg_ctx,
            now,
        );
    }
}

/// Logs a packet the reorder buffer dropped: a warning the first time each
/// kind of drop happens on a stream, then only at debug level.
fn note_dropped(
    conn_ctx: &ConnectionContext,
    stream_i: usize,
    seq: u16,
    pushed: Pushed,
    c: ReceiverCounters,
) {
    let first = match pushed {
        Pushed::Late => c.late == 1,
        Pushed::Duplicate => c.duplicates == 1,
        Pushed::Stray => c.strays == 1,
        _ => false,
    };
    if first {
        warn!(
            conn = %conn_ctx,
            stream = stream_i,
            seq,
            "dropping {pushed:?} packet; further such drops are logged at debug level"
        );
    } else {
        debug!(
            conn = %conn_ctx,
            stream = stream_i,
            seq,
            counters = ?c,
            "dropping {pushed:?} packet"
        );
    }
}

impl StreamPolicy {
    pub(crate) fn new(unknown_rtcp_ssrc: UnknownRtcpSsrcPolicy) -> Self {
        Self {
            unknown_rtcp_ssrc,
            seen_unknown_rtcp_ssrc: false,
            seen_filtered: false,
        }
    }

    /// Logs the outcome of [`Receiver::push`], and notes a possible live555
    /// stale session on the first packet from an unselected source.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn pushed<T>(
        &mut self,
        receiver: &Receiver<T>,
        conn: &ConnCore,
        stream_ctx: &StreamContext,
        pkt_ctx: &PacketContext,
        stream_id: usize,
        header: &PacketHeader,
        pushed: Pushed,
        now: Instant,
    ) {
        match pushed {
            Pushed::Held => {}
            Pushed::Late | Pushed::Duplicate | Pushed::Stray => note_dropped(
                &conn.ctx,
                stream_id,
                header.sequence_number(),
                pushed,
                receiver.counters(),
            ),
            Pushed::Filtered | Pushed::FilteredRtcp => {
                if !std::mem::replace(&mut self.seen_filtered, true) {
                    warn!(
                        conn = %conn.ctx,
                        stream = stream_id,
                        ssrc = format_args!("{:08x}", header.ssrc()),
                        payload_type = header.payload_type(),
                        rtcp = matches!(pushed, Pushed::FilteredRtcp),
                        receiver = ?receiver,
                        "skipping RTP packets whose payload type isn't one of the stream's \
                         SDP formats (e.g. another stream's on this stream's channel); \
                         won't log further ones"
                    );
                } else {
                    trace!(
                        stream = stream_id,
                        ssrc = format_args!("{:08x}", header.ssrc()),
                        payload_type = header.payload_type(),
                        "skipping RTP packet of another stream"
                    );
                }
            }
            Pushed::Unselected { first: true } => {
                warn!(
                    conn = %conn.ctx,
                    stream = stream_id,
                    ssrc = format_args!("{:08x}", header.ssrc()),
                    seq = header.sequence_number(),
                    selected_ssrc = ?receiver.selected_ssrc().map(|s| format!("{s:08x}")),
                    "ignoring RTP packets from another source; won't log further ones from it"
                );
                note_stale_live555_data_if_tcp(conn, stream_ctx, pkt_ctx, now);
            }
            Pushed::Unselected { first: false } => {
                trace!(
                    stream = stream_id,
                    ssrc = format_args!("{:08x}", header.ssrc()),
                    seq = header.sequence_number(),
                    "ignoring RTP packet from another source"
                );
            }
        }
    }

    /// Processes an RTCP compound packet, returning `None` if it should be
    /// skipped per [`UnknownRtcpSsrcPolicy`].
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn rtcp<T>(
        &mut self,
        receiver: &mut Receiver<T>,
        conn: &ConnCore,
        stream_ctx: &StreamContext,
        pkt_ctx: &PacketContext,
        stream_id: usize,
        data: Bytes,
        now: Instant,
    ) -> Result<Option<ReceivedCompoundPacket>, String> {
        let outcome = receiver.rtcp(&data[..], now).map_err(|e| e.to_string())?;
        if let Some(other) = outcome.other_source {
            match self.unknown_rtcp_ssrc {
                UnknownRtcpSsrcPolicy::AbortSession => {
                    note_stale_live555_data_if_tcp(conn, stream_ctx, pkt_ctx, now);
                    return Err(format!(
                        "Expected ssrc={:08x}, got RTCP SR ssrc={:08x}",
                        other.expected, other.ssrc
                    ));
                }
                UnknownRtcpSsrcPolicy::Default | UnknownRtcpSsrcPolicy::DropPackets => {
                    if !std::mem::replace(&mut self.seen_unknown_rtcp_ssrc, true) {
                        warn!(
                            conn = %conn.ctx,
                            stream = stream_id,
                            ssrc = format_args!("{:08x}", other.ssrc),
                            expected_ssrc = format_args!("{:08x}", other.expected),
                            "saw unknown RTCP SSRC"
                        );
                    }
                    return Ok(None);
                }
                UnknownRtcpSsrcPolicy::ProcessPackets => {}
            }
        }
        Ok(Some(ReceivedCompoundPacket {
            ctx: *pkt_ctx,
            stream_id,
            rtp_timestamp: outcome.rtp_timestamp,
            raw: data,
        }))
    }
}

/// Formats an error description for a failed [`PacketHeader::validate`].
pub(crate) fn validate_error<T>(
    receiver: &Receiver<T>,
    reason: crate::rtp::ParseError,
    pkt: crate::inputs::Split<'_>,
) -> String {
    format!(
        "corrupt RTP header; {receiver:?}: {reason}\n{:#?}",
        crate::hex::LimitedHex::from_split(pkt, 64),
    )
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroU32;

    use super::*;
    use crate::client::SessionOptions;
    use crate::rtp::ReceiverOptions;

    /// RFC 3550 section 6.4.1: a sender report from SSRC `ssrc`, with RTP
    /// timestamp 1_000_000 and no report blocks.
    fn sender_report(ssrc: u32) -> Bytes {
        let mut sr = b"\x80\xc8\x00\x06".to_vec();
        sr.extend_from_slice(&ssrc.to_be_bytes());
        sr.extend_from_slice(b"\x00\x00\x00\x00\x00\x00\x00\x00");
        sr.extend_from_slice(b"\x00\x0f\x42\x40\x00\x00\x00\x00\x00\x00\x00\x00");
        Bytes::from(sr)
    }

    /// A sender report from an unexpected SSRC is dropped by default, and
    /// handed over under `UnknownRtcpSsrcPolicy::ProcessPackets`, but never
    /// placed on the timeline.
    #[test]
    fn stray_sender_report() {
        let conn = ConnCore::new(ConnectionContext::dummy(), SessionOptions::default());
        let mut receiver = Receiver::<()>::new(
            [96].into_iter().collect(),
            NonZeroU32::new(90_000).unwrap(),
            ReceiverOptions::default().ssrc(0x110),
        );
        let mut rtcp = |policy, ssrc| {
            StreamPolicy::new(policy).rtcp(
                &mut receiver,
                &conn,
                &StreamContext::dummy(),
                &PacketContext::dummy(),
                0,
                sender_report(ssrc),
                Instant::now(),
            )
        };

        assert!(
            rtcp(UnknownRtcpSsrcPolicy::Default, 0x111)
                .unwrap()
                .is_none()
        );
        assert!(rtcp(UnknownRtcpSsrcPolicy::AbortSession, 0x111).is_err());
        let pkt = rtcp(UnknownRtcpSsrcPolicy::ProcessPackets, 0x111)
            .unwrap()
            .unwrap();
        assert_eq!(pkt.rtp_timestamp(), None);

        // The expected source's report is placed.
        let pkt = rtcp(UnknownRtcpSsrcPolicy::Default, 0x110)
            .unwrap()
            .unwrap();
        assert_eq!(pkt.rtp_timestamp().unwrap().timestamp(), 1_000_000);
    }

    /// Over TCP, the first packet from an unselected source, or an RTCP
    /// sender report from an unknown SSRC under
    /// `UnknownRtcpSsrcPolicy::AbortSession`, notes a presumed live555 stale
    /// session in the session group. Nothing else does.
    #[test]
    fn notes_stale_live555_session() {
        use crate::client::SessionGroup;
        use crate::{PacketContextInner, RtspMessageContext, TcpStreamContext};
        use std::sync::Arc;

        let tcp_stream = StreamContext(StreamContextInner::Tcp(TcpStreamContext {
            rtp_channel_id: 0,
        }));
        let tcp_pkt = PacketContext(PacketContextInner::Tcp {
            msg_ctx: RtspMessageContext::dummy(),
        });
        let receiver = Receiver::<()>::new(
            [96].into_iter().collect(),
            NonZeroU32::new(90_000).unwrap(),
            ReceiverOptions::default().ssrc(0x110),
        );
        let raw = crate::rtp::build_raw_rtp(1, 0, 96, 0x111, false, [0]).unwrap();
        let header = PacketHeader::validate(&raw[..]).unwrap().header;
        let now = Instant::now();
        let new_conn = || {
            let group = Arc::new(SessionGroup::default());
            let conn = ConnCore::new(
                ConnectionContext::dummy(),
                SessionOptions::default().session_group(group.clone()),
            );
            (group, conn)
        };
        let stale = |group: &SessionGroup| group.stale_sessions(now).num_sessions;

        let (group, conn) = new_conn();
        let mut policy = StreamPolicy::new(UnknownRtcpSsrcPolicy::Default);
        let mut push = |stream_ctx, pkt_ctx, pushed| {
            policy.pushed(
                &receiver, &conn, stream_ctx, pkt_ctx, 0, &header, pushed, now,
            )
        };
        let dummy = (&StreamContext::dummy(), &PacketContext::dummy());
        push(dummy.0, dummy.1, Pushed::Unselected { first: true });
        push(&tcp_stream, &tcp_pkt, Pushed::Unselected { first: false });
        push(&tcp_stream, &tcp_pkt, Pushed::Filtered);
        push(&tcp_stream, &tcp_pkt, Pushed::Stray);
        assert_eq!(stale(&group), 0);
        push(&tcp_stream, &tcp_pkt, Pushed::Unselected { first: true });
        assert_eq!(stale(&group), 1);

        let mut receiver = receiver;
        let mut rtcp = |policy, stream_ctx, pkt_ctx| {
            let (group, conn) = new_conn();
            let r = StreamPolicy::new(policy).rtcp(
                &mut receiver,
                &conn,
                stream_ctx,
                pkt_ctx,
                0,
                sender_report(0x111),
                now,
            );
            (r.is_err(), stale(&group))
        };
        assert_eq!(
            rtcp(UnknownRtcpSsrcPolicy::AbortSession, &tcp_stream, &tcp_pkt),
            (true, 1)
        );
        assert_eq!(
            rtcp(UnknownRtcpSsrcPolicy::AbortSession, dummy.0, dummy.1),
            (true, 0)
        );
        assert_eq!(
            rtcp(UnknownRtcpSsrcPolicy::DropPackets, &tcp_stream, &tcp_pkt),
            (false, 0)
        );
    }
}
