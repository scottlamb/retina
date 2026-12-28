// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Frame dependencies: which video frames reference which.
//!
//! The depacketizer describes each frame with a [`FrameDeps`]. A sender keeps a
//! [`DecodeTracker`] per destination to decide what's decodable there, and a
//! [`CatchupIndex`] beside its buffer of recent frames to decide what to keep
//! and what to send a destination that can't decode the newest frame.
//!
//! Comments here call references read from the bitstream "tier 1", and the
//! chain used otherwise "tier 0"; see [`FrameDeps`].

#![cfg_attr(not(feature = "unstable-frame-deps"), allow(dead_code))]

use std::collections::HashSet;
use std::collections::VecDeque;

/// The most references a frame may have. H.265 section 7.4.7.1 limits
/// `NumPicTotalCurr` to 8.
const MAX_REFS: usize = 8;

/// The most frames a reference set may hold: the decoded picture buffer's
/// maximum size, 16 in H.264 and H.265, the current picture included.
const MAX_LIVE: usize = 16;

/// Up to `N` frames, as differences from a frame's `seq`.
#[derive(Copy, Clone, PartialEq, Eq)]
struct Diffs<const N: usize> {
    len: u8,
    diffs: [u16; N],
}

impl<const N: usize> Default for Diffs<N> {
    fn default() -> Self {
        Self {
            len: 0,
            diffs: [0; N],
        }
    }
}

impl<const N: usize> Diffs<N> {
    /// Adds `target` (relative to `seq`) unless it's already present.
    /// Returns false on overflow: too many, or too far back.
    fn insert(&mut self, seq: u64, target: u64) -> bool {
        let Some(d) = seq.checked_sub(target).and_then(|d| u16::try_from(d).ok()) else {
            return false;
        };
        if self.as_slice().contains(&d) {
            return true;
        }
        if usize::from(self.len) == N {
            return false;
        }
        self.diffs[usize::from(self.len)] = d;
        self.len += 1;
        true
    }

    fn as_slice(&self) -> &[u16] {
        &self.diffs[..usize::from(self.len)]
    }

    fn iter(&self, seq: u64) -> impl Iterator<Item = u64> + Clone + '_ {
        self.as_slice().iter().map(move |&d| seq - u64::from(d))
    }
}

/// How a video frame depends on others, as the depacketizer sees it.
///
/// Small and `Copy`, to store beside each frame in a buffer or shared ring.
/// See [`crate::codec::VideoFrameEnd::deps`].
///
/// Frames are identified by `seq`, a decode-order number per depacketizer.
/// Each number is either a frame the depacketizer saw (whole or abandoned
/// mid-way) or a placeholder for whatever upstream loss may have hidden.
/// Placeholders and abandoned frames are never emitted, so a reference to one
/// is never satisfied.
///
/// References come from the bitstream where Retina can read them: for
/// H.265, each slice's reference picture set. Otherwise they're a chain: each
/// frame references the previous non-disposable frame since the random
/// access point, as [`crate::codec::VideoFrameEnd::is_usable`] assumes.
/// Either way they may be a superset of the true references, never a subset.
/// If Retina can't be sure of that, the frame references a placeholder, so
/// it's never decodable.
#[derive(Copy, Clone, Default, PartialEq, Eq)]
pub struct FrameDeps {
    seq: u64,
    rap_seq: u64,
    refs: Diffs<MAX_REFS>,
    live: Diffs<MAX_LIVE>,
    temporal_id: u8,
    is_random_access_point: bool,
    is_disposable: bool,
}

impl std::fmt::Debug for FrameDeps {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        struct List<I>(I);
        impl<I: Iterator<Item = u64> + Clone> std::fmt::Debug for List<I> {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.debug_list().entries(self.0.clone()).finish()
            }
        }
        f.debug_struct("FrameDeps")
            .field("seq", &self.seq)
            .field("rap_seq", &self.rap_seq)
            .field("refs", &List(self.refs()))
            .field("live", &List(self.live()))
            .field("temporal_id", &self.temporal_id)
            .field("is_random_access_point", &self.is_random_access_point)
            .field("is_disposable", &self.is_disposable)
            .finish()
    }
}

impl FrameDeps {
    /// Returns this frame's decode-order number, starting at 1.
    #[inline]
    pub fn seq(&self) -> u64 {
        self.seq
    }

    /// Returns the `seq` of the random access point this frame follows in
    /// decode order, or 0 if none has been seen.
    #[inline]
    pub fn rap_seq(&self) -> u64 {
        self.rap_seq
    }

    /// Returns the frames this one may reference, by `seq`.
    ///
    /// A frame is decodable if all of these were decodable and delivered.
    pub fn refs(&self) -> impl Iterator<Item = u64> + Clone + '_ {
        self.refs.iter(self.seq)
    }

    /// Returns the reference set after this frame, by `seq`: every frame a
    /// later frame may reference, this one included if it's a reference
    /// picture.
    ///
    /// A superset is fine. A decoder's state after this frame is these
    /// frames; see [`DecodeTracker`]. A frame which doesn't fit (more than
    /// 65535 frames old, or one of too many) is left out, so later frames
    /// which reference it aren't decodable.
    pub fn live(&self) -> impl Iterator<Item = u64> + Clone + '_ {
        self.live.iter(self.seq)
    }

    /// Returns the frame's temporal ID (H.265 `TemporalId`), or 0 if the codec
    /// doesn't say.
    #[inline]
    pub fn temporal_id(&self) -> u8 {
        self.temporal_id
    }

    /// As [`crate::codec::VideoFrameEnd::is_random_access_point`].
    #[inline]
    pub fn is_random_access_point(&self) -> bool {
        self.is_random_access_point
    }

    /// As [`crate::codec::VideoFrameEnd::is_disposable`].
    #[inline]
    pub fn is_disposable(&self) -> bool {
        self.is_disposable
    }

    /// Builds deps from explicit references and reference set, for tests.
    #[cfg(all(test, feature = "h264", feature = "unstable-send"))]
    pub(crate) fn for_test(
        seq: u64,
        rap_seq: u64,
        refs: &[u64],
        live: &[u64],
        is_disposable: bool,
    ) -> Self {
        let mut d = Self {
            seq,
            rap_seq,
            is_random_access_point: seq == rap_seq,
            is_disposable,
            ..Default::default()
        };
        for &r in refs {
            assert!(d.refs.insert(seq, r));
        }
        for &l in live {
            assert!(d.live.insert(seq, l));
        }
        d
    }

    /// Returns true if this frame references frames before its random
    /// access point: an open GOP's RASL picture, or a frame preceding the
    /// first random access point.
    fn reaches_before_rap(&self) -> bool {
        self.refs().any(|r| r < self.rap_seq) || (self.rap_seq == 0 && self.refs.len > 0)
    }
}

/// Models a destination decoder's reference pictures, to decide whether each
/// new frame is decodable there.
///
/// Sans-I/O and a few hundred bytes, so a sender can keep one per
/// destination. It holds the decodable frames delivered, pruned to the
/// reference set ([`FrameDeps::live`]) of the last frame delivered. That's what
/// the decoder holds as references.
///
/// A new destination starts with [`DecodeTracker::default`], which holds
/// nothing, so only a random access point is decodable, unless a
/// [`CatchupIndex`] plan brings it up to date.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct DecodeTracker {
    last_delivered: u64,
    len: u8,
    held: [u64; MAX_LIVE],
}

impl std::fmt::Debug for DecodeTracker {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("DecodeTracker")
            .field("last_delivered", &self.last_delivered)
            .field("held", &self.held())
            .finish()
    }
}

impl DecodeTracker {
    /// Returns true if `deps` can be delivered next and decoded: it follows
    /// the last frame delivered in decode order, and every frame it
    /// references is held.
    pub fn can_use(&self, deps: &FrameDeps) -> bool {
        deps.seq > self.last_delivered && deps.refs().all(|r| self.holds(r))
    }

    /// Returns true if the destination holds this frame as a reference: it was
    /// delivered and decodable, and it's in the reference set of the last
    /// frame delivered.
    pub fn holds(&self, seq: u64) -> bool {
        self.held().contains(&seq)
    }

    /// Returns the `seq` of the last frame delivered, if any.
    pub fn last_delivered(&self) -> Option<u64> {
        (self.last_delivered != 0).then_some(self.last_delivered)
    }

    fn held(&self) -> &[u64] {
        &self.held[..usize::from(self.len)]
    }

    /// Notes that the destination's decoder may have lost its reference
    /// pictures: it was sent a damaged frame, or reported a decoding error.
    ///
    /// Only a random access point is then decodable. The position is kept,
    /// so frames at or before [`DecodeTracker::last_delivered`] still can't
    /// be delivered, and a [`CatchupIndex`] plan won't resend them.
    pub fn forget_references(&mut self) {
        self.len = 0;
    }

    /// Records that a frame was delivered whole.
    ///
    /// A frame that wasn't (dropped, truncated, not received) needs no call.
    /// Nor is a frame delivered undecodable or partly delivered held, even
    /// if the decoder conceals it.
    ///
    /// # Panics
    ///
    /// If `deps` doesn't follow the last frame delivered in decode order:
    /// decoders need frames in decode order.
    pub fn delivered(&mut self, deps: &FrameDeps) {
        assert!(
            deps.seq > self.last_delivered,
            "frame {} delivered after frame {}",
            deps.seq,
            self.last_delivered
        );
        let decodable = self.can_use(deps);
        let mut held = [0; MAX_LIVE];
        let mut len = 0;
        for s in deps.live() {
            if (s == deps.seq && decodable) || (s != deps.seq && self.holds(s)) {
                held[len] = s;
                len += 1;
            }
        }
        self.held = held;
        self.len = len as u8;
        self.last_delivered = deps.seq;
    }
}

/// A plan to bring a destination up to date: frames to send, in decode
/// order. See [`CatchupIndex::plan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Catchup {
    seqs: Vec<u64>,
    bytes: usize,
}

impl Catchup {
    /// Returns the frames to send, by `seq`, in decode order.
    ///
    /// Deliver them in order, recording each via [`DecodeTracker::delivered`].
    pub fn seqs(&self) -> &[u64] {
        &self.seqs
    }

    /// Returns the frames' total size, as supplied to [`CatchupIndex::push`]
    /// or the `lookup` of [`Catchup::plan_with`].
    pub fn bytes(&self) -> usize {
        self.bytes
    }

    /// Plans as [`CatchupIndex::plan`] does, but over a buffer that stores
    /// each frame's [`FrameDeps`] itself, such as a shared ring.
    ///
    /// `newest` is the newest frame. `lookup` returns a buffered frame's
    /// `FrameDeps` and size by `seq`, or `None` if it's not buffered.
    pub fn plan_with(
        newest: &FrameDeps,
        dest: &DecodeTracker,
        mut lookup: impl FnMut(u64) -> Option<(FrameDeps, usize)>,
    ) -> Option<Catchup> {
        if newest.rap_seq == 0 {
            return None;
        }
        let mut target = *newest;
        if newest.reaches_before_rap() {
            // Find the latest frame of this GOP that doesn't.
            let mut s = newest.seq;
            loop {
                s -= 1;
                if s < newest.rap_seq {
                    return None;
                }
                if let Some((d, _)) = lookup(s)
                    && !d.reaches_before_rap()
                {
                    target = d;
                    break;
                }
            }
        }
        plan(&target, dest, lookup)
    }
}

/// Walks from `target` and its reference set over `refs`, stopping at frames
/// `dest` holds.
///
/// Members of the reference set that need frames before `target`'s random
/// access point are skipped: they're from the previous GOP, or RASL pictures
/// kept for later RASL pictures, which a plan skips too. Returns `None` if
/// `target` itself needs such a frame (a RASL picture that references the
/// previous GOP only via another), or if a needed frame is unavailable: not
/// found by `lookup`, or older than the destination's last delivered frame.
fn plan(
    target: &FrameDeps,
    dest: &DecodeTracker,
    mut lookup: impl FnMut(u64) -> Option<(FrameDeps, usize)>,
) -> Option<Catchup> {
    let mut planned = HashSet::new();
    let mut seqs = Vec::new();
    let mut bytes = 0;
    let mut new = Vec::new();
    let mut stack = Vec::new();
    for (i, root) in std::iter::once(target.seq).chain(target.live()).enumerate() {
        // Adds `root` and what it needs to the plan, unless it needs a frame
        // before the random access point.
        new.clear();
        stack.clear();
        stack.push(root);
        let mut decodable = true;
        let mut available = true;
        while let Some(s) = stack.pop() {
            if dest.holds(s) || planned.contains(&s) || new.iter().any(|&(n, _)| n == s) {
                continue;
            }
            if s < target.rap_seq {
                decodable = false;
                break;
            }
            let Some((d, b)) = lookup(s) else {
                available = false;
                continue;
            };
            available &= s > dest.last_delivered;
            new.push((s, b));
            stack.extend(d.refs());
        }
        if !decodable && i != 0 {
            continue;
        }
        if !decodable || !available {
            return None;
        }
        for &(s, b) in &new {
            planned.insert(s);
            seqs.push(s);
            bytes += b;
        }
    }
    seqs.sort_unstable();
    Some(Catchup { seqs, bytes })
}

#[derive(Clone, Debug)]
struct Entry {
    deps: FrameDeps,
    bytes: usize,
}

/// An index of the buffered frames needed to bring a decoder from any state
/// up to the newest frame.
///
/// Sans-I/O; it holds each needed frame's [`FrameDeps`] and size, not its
/// payload. The caller keeps payloads in whatever buffer it likes, found by
/// `seq`.
///
/// It retains the newest frame and everything its reference set needs,
/// transitively: what a joining decoder needs. Any destination's
/// [`CatchupIndex::plan`] is a subset of that, so retaining enough for a join
/// covers catching up after congestion too.
///
/// RASL pictures (an open GOP's leading pictures that reference the previous
/// GOP) are skipped: a plan made while they're the newest frames ends at the
/// latest frame that doesn't reference the previous GOP, and nothing from the
/// previous GOP is retained.
///
/// # Deciding what a destination gets
///
/// At each frame's start, for each destination, decide among three answers:
///
/// 1.  **Send** the frame, if the destination's tracker says it's decodable
///     ([`DecodeTracker::can_use`]) and the destination isn't congested.
/// 2.  **Catch up, then send.** If it isn't decodable, [`CatchupIndex::plan`]
///     (or [`Catchup::plan_with`] over a buffer that stores each frame's
///     deps). If [`Catchup::bytes`] fits the destination's budget, send the
///     plan's frames in order, then this frame.
/// 3.  **Drop** it otherwise. A later frame may be decodable by itself, or
///     have a plan that fits.
///
/// Record each frame sent whole via [`DecodeTracker::delivered`]. The
/// budget is the caller's policy, in bytes: for example, no limit for a
/// destination that's joining, and the room left in its send queue for one
/// that fell behind.
///
/// Plan before the frame starts. The index holds only frames that have
/// ended, so a plan brings the destination up to the previous frame, and the
/// current frame is then decodable: its references are within the previous
/// frame's reference set. A RASL picture is the exception: it stays
/// undecodable, as above.
///
/// Whatever drops packets keeps the tracker, so the tracker records only
/// what went out. With a [`super::VideoPacketizer`] per destination, that's
/// the packetizer: plan against [`super::VideoPacketizer::decode_tracker`]
/// and send the plan via [`super::VideoPacketizer::push_frame`] before
/// [`super::VideoPacketizer::start_frame`]. With one shared packetizer, each
/// destination's forwarder keeps its own [`DecodeTracker`] and sends the
/// plan's stored payloads.
#[derive(Clone, Debug, Default)]
pub struct CatchupIndex {
    /// Retained frames, in increasing `seq` order.
    entries: VecDeque<Entry>,

    /// The newest frame that doesn't reach before its random access point, or
    /// `None` if there's been no random access point. Then there may never be
    /// one, so keeping what frames need could take unbounded memory.
    target: Option<FrameDeps>,

    /// Scratch space for `push`'s returned seqs.
    evicted: Vec<u64>,
}

impl CatchupIndex {
    /// Adds the newest frame, of `bytes` bytes.
    ///
    /// Returns the seqs no longer needed, in increasing order, whose payloads
    /// the caller may drop. The newest frame is always retained until the
    /// next push.
    ///
    /// # Panics
    ///
    /// If `deps` doesn't follow the previous frame pushed in decode order.
    pub fn push(&mut self, deps: &FrameDeps, bytes: usize) -> std::vec::Drain<'_, u64> {
        if let Some(last) = self.entries.back() {
            assert!(
                deps.seq > last.deps.seq,
                "frame {} pushed after frame {}",
                deps.seq,
                last.deps.seq
            );
        }
        self.entries.push_back(Entry { deps: *deps, bytes });
        if deps.rap_seq == 0 {
            self.target = None;
        } else if !deps.reaches_before_rap()
            || self.target.is_none_or(|t| t.rap_seq != deps.rap_seq)
        {
            self.target = Some(*deps);
        }
        let mut keep = HashSet::new();
        if let Some(target) = self.target.as_ref() {
            let mut stack: Vec<u64> = std::iter::once(target.seq).chain(target.live()).collect();
            while let Some(s) = stack.pop() {
                if s < target.rap_seq || !keep.insert(s) {
                    continue;
                }
                if let Some(e) = self.find(s) {
                    stack.extend(e.deps.refs());
                }
            }
        }
        keep.insert(deps.seq);
        self.evicted.clear();
        let evicted = &mut self.evicted;
        self.entries.retain(|e| {
            let k = keep.contains(&e.deps.seq);
            if !k {
                evicted.push(e.deps.seq);
            }
            k
        });
        self.evicted.drain(..)
    }

    /// Notes that the caller has dropped a frame's payload the index still
    /// wanted, such as to meet a byte limit. Plans needing it fail.
    pub fn forget(&mut self, seq: u64) {
        if let Ok(i) = self.entries.binary_search_by_key(&seq, |e| e.deps.seq) {
            self.entries.remove(i);
        }
    }

    /// Returns the retained seqs, in increasing order.
    pub fn retained(&self) -> impl Iterator<Item = u64> + '_ {
        self.entries.iter().map(|e| e.deps.seq)
    }

    /// Returns the retained frames' total size.
    pub fn retained_bytes(&self) -> usize {
        self.entries.iter().map(|e| e.bytes).sum()
    }

    /// Plans what to send `dest` so it can decode the newest frame: the
    /// frames it lacks, in decode order, ending with the newest.
    ///
    /// If the newest frame is a RASL picture, the plan ends at the latest
    /// frame of its GOP that isn't; the destination then skips the remaining
    /// RASL pictures, as [`DecodeTracker::can_use`] reports.
    ///
    /// Returns `None` if no random access point precedes the newest frame, or
    /// if a needed frame is unavailable: lost upstream, forgotten, or older
    /// than the destination's last delivered frame. The destination can then
    /// wait for a frame that's decodable by itself.
    pub fn plan(&self, dest: &DecodeTracker) -> Option<Catchup> {
        let target = self.target.as_ref()?;
        plan(target, dest, |s| self.find(s).map(|e| (e.deps, e.bytes)))
    }

    fn find(&self, seq: u64) -> Option<&Entry> {
        self.entries
            .binary_search_by_key(&seq, |e| e.deps.seq)
            .ok()
            .map(|i| &self.entries[i])
    }
}

/// A reference picture identified by picture order count, as the H.265
/// analyzer reports it.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct PocRef {
    /// The full POC, or just its least significant bits if `lsb_mask` isn't
    /// `u32::MAX`.
    pub(crate) poc: i32,
    pub(crate) lsb_mask: u32,

    /// True if the current picture may reference it (H.265 `StCurrBefore`,
    /// `StCurrAfter`, or `LtCurr`); false if it's kept only for later
    /// pictures (`StFoll`, `LtFoll`).
    pub(crate) curr: bool,
}

impl PocRef {
    fn matches(&self, poc: i32) -> bool {
        (poc as u32 & self.lsb_mask) == (self.poc as u32 & self.lsb_mask)
    }
}

/// A picture's POC and reference picture set, from its first slice segment
/// header (H.265 section 8.3.2).
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct PicRefs {
    pub(crate) poc: i32,
    pub(crate) len: u8,
    pub(crate) rps: [PocRef; MAX_LIVE],
}

impl PicRefs {
    #[cfg_attr(not(feature = "h265"), allow(dead_code))]
    pub(crate) fn push(&mut self, r: PocRef) -> Result<(), ()> {
        if usize::from(self.len) == MAX_LIVE {
            return Err(());
        }
        self.rps[usize::from(self.len)] = r;
        self.len += 1;
        Ok(())
    }

    fn rps(&self) -> &[PocRef] {
        &self.rps[..usize::from(self.len)]
    }
}

/// What a codec knows about a frame, for [`DepsState`].
pub(crate) struct FrameFacts<'a> {
    pub(crate) is_random_access_point: bool,
    pub(crate) is_disposable: bool,
    pub(crate) is_rasl: bool,

    /// See [`super::VideoFrameStart::breaks_link`].
    pub(crate) breaks_link: bool,
    pub(crate) missing_prefix: bool,
    pub(crate) temporal_id: u8,
    pub(crate) pic_refs: Option<&'a PicRefs>,
}

/// Assigns `seq`s and computes [`FrameDeps`] per depacketizer.
#[derive(Copy, Clone, Debug)]
pub(crate) struct DepsState {
    next_seq: u64,

    /// The latest placeholder, which stands for frames lost upstream.
    placeholder: u64,

    /// True if `placeholder` is the latest seq allocated, so another loss
    /// needn't allocate another.
    last_was_placeholder: bool,

    /// The seq allocated at `frame_start` for the frame in progress.
    in_frame: Option<u64>,

    rap_seq: u64,

    /// [`FrameFacts::breaks_link`] of the frame at `rap_seq`: its RASL
    /// pictures aren't decodable, and so reference the placeholder.
    rap_breaks_link: bool,

    /// Tier 0: the latest non-disposable, non-leading frame since the random
    /// access point (or the placeholder after loss).
    chain: Option<u64>,

    /// Tier 0: the chain's frame just before the random access point, while
    /// its leading pictures may still follow and reference it.
    prev_gop_last: Option<u64>,

    /// Tier 0: the latest non-disposable RASL picture of this random access
    /// point.
    leading_chain: Option<u64>,

    /// Tier 0 is sound only if a destination holding `chain` must have
    /// decoded every frame since the random access point that a later one may
    /// reference. That's so if each frame of the chain references the one
    /// before, as tier 0 frames always do but tier 1 frames might not.
    /// Otherwise, tier 0 frames reference the placeholder.
    chain_covers: bool,

    /// As `chain_covers`, for `prev_gop_last`.
    prev_gop_covers: bool,

    /// As `chain_covers`, for `leading_chain`.
    leading_covers: bool,

    /// True if a complete frame since the random access point (or that
    /// frame itself) used tier 0. Its POC may be unknown, so the rest use tier
    /// 0 also, until the next random access point.
    tier0_gop: bool,

    /// Tier 1: `(POC, seq)` for each picture in the latest reference set.
    pocs: [(i32, u64); MAX_LIVE],
    npocs: u8,
}

impl Default for DepsState {
    fn default() -> Self {
        Self {
            next_seq: 2,
            placeholder: 1,
            last_was_placeholder: true,
            in_frame: None,
            rap_seq: 0,
            rap_breaks_link: false,
            chain: None,
            prev_gop_last: None,
            leading_chain: None,
            chain_covers: true,
            prev_gop_covers: true,
            leading_covers: true,
            tier0_gop: false,
            pocs: [(0, 0); MAX_LIVE],
            npocs: 0,
        }
    }
}

impl DepsState {
    /// Returns a state whose first `seq` is `first_seq`: the initial loss
    /// placeholder, which frames before the first random access point
    /// reference. Frames are numbered from `first_seq + 1`.
    ///
    /// # Panics
    ///
    /// If `first_seq` is 0, which means unset.
    pub(crate) fn with_first_seq(first_seq: u64) -> Self {
        assert_ne!(first_seq, 0, "seq 0 means unset");
        Self {
            next_seq: first_seq + 1,
            placeholder: first_seq,
            ..Self::default()
        }
    }

    fn alloc(&mut self) -> u64 {
        if self.next_seq - self.placeholder > u64::from(u16::MAX) {
            // Keep the placeholder close enough for `Diffs`.
            self.placeholder = self.next_seq;
            self.next_seq += 1;
        }
        let s = self.next_seq;
        self.next_seq += 1;
        self.last_was_placeholder = false;
        s
    }

    /// Notes upstream loss, which abandons any frame in progress.
    pub(crate) fn loss(&mut self) {
        self.in_frame = None;
        if !self.last_was_placeholder {
            self.placeholder = self.next_seq;
            self.next_seq += 1;
            self.last_was_placeholder = true;
        }
        self.chain = Some(self.placeholder);
        if self.leading_chain.is_some() || self.prev_gop_last.is_some() {
            self.leading_chain = Some(self.placeholder);
        }

        // A lost IDR would make POCs ambiguous: a new GOP's could match the
        // old GOP's pictures. So forget them all; tier 1 resumes at the
        // next IRAP picture.
        self.npocs = 0;
    }

    /// Returns provisional deps for a frame that has just started.
    pub(crate) fn start(&mut self, facts: &FrameFacts<'_>) -> FrameDeps {
        let seq = self.alloc();
        self.in_frame = Some(seq);
        self.compute(seq, facts).0
    }

    /// Returns the deps for a frame that has just ended, and commits them.
    pub(crate) fn end(&mut self, facts: &FrameFacts<'_>) -> FrameDeps {
        let seq = match self.in_frame.take() {
            Some(s) => s,
            None => self.alloc(),
        };
        let (deps, tier1) = self.compute(seq, facts);
        self.commit(&deps, tier1, facts);
        deps
    }

    /// Returns `(POC, seq)` of the picture `r` refers to, if known.
    fn find_poc(&self, r: &PocRef) -> Option<(i32, u64)> {
        self.pocs[..usize::from(self.npocs)]
            .iter()
            .rev()
            .find(|(poc, _)| r.matches(*poc))
            .copied()
    }

    /// Returns a frame's deps, and true if they're from tier 1.
    fn compute(&self, seq: u64, facts: &FrameFacts<'_>) -> (FrameDeps, bool) {
        let ph = self.placeholder;
        let complete_rap = facts.is_random_access_point && !facts.missing_prefix;
        let mut deps = FrameDeps {
            seq,
            rap_seq: if complete_rap { seq } else { self.rap_seq },
            temporal_id: facts.temporal_id,
            is_random_access_point: facts.is_random_access_point,
            is_disposable: facts.is_disposable,
            ..FrameDeps::default()
        };
        if let Some(t1) = self.tier1(seq, facts) {
            deps.refs = t1.0;
            deps.live = t1.1;
            return (deps, true);
        }

        // Tier 0. There are at most 4 references and 3 live, so these fail
        // only for a frame that's too old. If it's a reference, use the
        // placeholder, which isn't.
        let live = &mut deps.live;
        let refs = &mut deps.refs;
        let mut refer = |s| {
            if !refs.insert(seq, s) {
                refs.insert(seq, ph);
            }
        };
        if facts.missing_prefix {
            refer(ph);
        }
        if complete_rap {
            live.insert(seq, seq);
            if let Some(p) = self.chain.filter(|_| !facts.breaks_link) {
                live.insert(seq, p);
            }
        } else if facts.is_rasl && !facts.missing_prefix {
            refer(self.prev_gop_last.unwrap_or(ph));
            refer(if self.rap_seq != 0 { self.rap_seq } else { ph });
            if let Some(l) = self.leading_chain {
                refer(l);
            }
            if !self.prev_gop_covers || !self.leading_covers {
                refer(ph);
            }
            for s in [self.chain, self.prev_gop_last].into_iter().flatten() {
                live.insert(seq, s);
            }
            if !facts.is_disposable {
                live.insert(seq, seq);
            } else if let Some(l) = self.leading_chain {
                live.insert(seq, l);
            }
        } else {
            refer(self.chain.unwrap_or(ph));
            if !self.chain_covers {
                refer(ph);
            }
            if !facts.is_disposable {
                live.insert(seq, seq);
            } else if let Some(c) = self.chain {
                live.insert(seq, c);
            }
        }
        (deps, false)
    }

    /// Computes tier 1 references and reference set from the picture's RPS,
    /// or `None` to fall back to tier 0.
    fn tier1(
        &self,
        seq: u64,
        facts: &FrameFacts<'_>,
    ) -> Option<(Diffs<MAX_REFS>, Diffs<MAX_LIVE>)> {
        let pic = facts.pic_refs?;
        if facts.missing_prefix || (self.tier0_gop && !facts.is_random_access_point) {
            return None;
        }
        let mut refs = Diffs::default();
        let mut live = Diffs::default();
        if !facts.is_disposable {
            live.insert(seq, seq);
        }

        // Decoders discard such a picture, even if it references only pictures
        // since the random access point.
        let discarded = facts.is_rasl && self.rap_breaks_link;
        if discarded {
            refs.insert(seq, self.placeholder);
        }
        for r in pic.rps() {
            // A picture that's no longer available is harmless unless used.
            // If used, it was lost upstream.
            let found = self.find_poc(r).map(|(_, s)| s);
            if r.curr && !discarded && !refs.insert(seq, found.unwrap_or(self.placeholder)) {
                return None;
            }
            if let Some(s) = found {
                // If this doesn't fit, frames referencing `s` later aren't
                // decodable, which is safe.
                live.insert(seq, s);
            }
        }
        Some((refs, live))
    }

    fn commit(&mut self, deps: &FrameDeps, tier1: bool, facts: &FrameFacts<'_>) {
        let seq = deps.seq;
        let refers = |s| deps.refs().any(|r| r == s);
        let complete_rap = facts.is_random_access_point && !facts.missing_prefix;
        if complete_rap {
            self.prev_gop_covers = self.chain_covers;
            self.chain_covers = true;
            self.leading_covers = true;
            self.tier0_gop = false;
            self.prev_gop_last = self.chain.filter(|_| !facts.breaks_link);
            self.chain = Some(seq);
            self.leading_chain = None;
            self.rap_seq = seq;
            self.rap_breaks_link = facts.breaks_link;
        } else if facts.is_rasl && !facts.missing_prefix {
            if !facts.is_disposable {
                self.leading_covers &= [self.prev_gop_last, Some(self.rap_seq), self.leading_chain]
                    .into_iter()
                    .flatten()
                    .all(refers);
                self.leading_chain = Some(seq);
            }
        } else {
            self.prev_gop_last = None;
            self.leading_chain = None;
            if !facts.is_disposable {
                self.chain_covers &= refers(self.chain.unwrap_or(self.placeholder));
                self.chain = Some(seq);
            }
        }

        if let Some(pic) = facts.pic_refs.filter(|_| tier1) {
            let mut pocs = [(0, 0); MAX_LIVE];
            let mut n = 0;
            for r in pic.rps() {
                if let Some(e) = self.find_poc(r)
                    && n < MAX_LIVE - 1
                    && !pocs[..n].contains(&e)
                {
                    pocs[n] = e;
                    n += 1;
                }
            }
            if !facts.is_disposable {
                // A later picture that references a disposable one, in an
                // invalid stream, gets a placeholder: trackers don't hold it.
                pocs[n] = (pic.poc, seq);
                n += 1;
            }
            self.pocs = pocs;
            self.npocs = n as u8;
        } else {
            // Either the picture is missing its beginning, or it used tier 0.
            // Forget them all, as for loss.
            self.npocs = 0;
            self.tier0_gop |= !facts.missing_prefix;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;

    fn facts(rap: bool, disposable: bool) -> FrameFacts<'static> {
        FrameFacts {
            is_random_access_point: rap,
            is_disposable: disposable,
            is_rasl: false,
            breaks_link: false,
            missing_prefix: false,
            temporal_id: 0,
            pic_refs: None,
        }
    }

    fn refs(d: &FrameDeps) -> Vec<u64> {
        let mut v: Vec<_> = d.refs().collect();
        v.sort_unstable();
        v
    }

    fn live(d: &FrameDeps) -> Vec<u64> {
        let mut v: Vec<_> = d.live().collect();
        v.sort_unstable();
        v
    }

    /// Builds a picture with the given POC and RPS entries `(poc, curr)`.
    fn pic(poc: i32, rps: &[(i32, bool)]) -> PicRefs {
        let mut p = PicRefs {
            poc,
            ..PicRefs::default()
        };
        for &(poc, curr) in rps {
            p.push(PocRef {
                poc,
                lsb_mask: u32::MAX,
                curr,
            })
            .unwrap();
        }
        p
    }

    fn end_pic(s: &mut DepsState, rap: bool, disposable: bool, p: &PicRefs) -> FrameDeps {
        s.end(&FrameFacts {
            pic_refs: Some(p),
            ..facts(rap, disposable)
        })
    }

    #[test]
    fn tier0_chain() {
        let mut s = DepsState::default();
        let pre = s.end(&facts(false, false));
        assert_eq!(pre.seq, 2);
        assert_eq!(refs(&pre), [1]); // before the first RAP: the placeholder.
        let idr = s.end(&facts(true, false));
        assert_eq!((idr.seq, idr.rap_seq), (3, 3));
        assert_eq!(refs(&idr), [] as [u64; 0]);
        let p = s.end(&facts(false, false));
        assert_eq!(refs(&p), [3]);
        assert_eq!(live(&p), [4]);
        let b = s.end(&facts(false, true));
        assert_eq!(refs(&b), [4]);
        assert_eq!(live(&b), [4]);
        let p2 = s.end(&facts(false, false));
        assert_eq!(refs(&p2), [4]);

        let mut t = DecodeTracker::default();
        assert!(!t.can_use(&pre));
        t.delivered(&pre);
        assert!(t.can_use(&idr));
        t.delivered(&idr);
        assert!(!t.can_use(&idr), "already delivered");
        assert!(t.can_use(&p));
        // Skip p; b and p2 aren't decodable.
        assert!(!t.can_use(&b));
        assert!(!t.can_use(&p2));
    }

    /// `rap_seq` and `temporal_id` pass through; a frame before the first
    /// random access point reaches before it.
    #[test]
    fn accessors() {
        let mut s = DepsState::default();
        let pre = s.end(&FrameFacts {
            temporal_id: 2,
            ..facts(false, false)
        });
        assert_eq!((pre.rap_seq(), pre.temporal_id()), (0, 2));
        assert!(pre.reaches_before_rap());
        let idr = s.end(&facts(true, false));
        assert_eq!((idr.seq(), idr.rap_seq(), idr.temporal_id()), (3, 3, 0));
        assert!(idr.is_random_access_point());
        assert!(!idr.reaches_before_rap());
        let b = s.end(&FrameFacts {
            temporal_id: 1,
            ..facts(false, true)
        });
        assert_eq!((b.rap_seq(), b.temporal_id()), (3, 1));
        assert!(b.is_disposable() && !b.is_random_access_point());
        assert!(!b.reaches_before_rap());
    }

    #[test]
    fn tier0_loss() {
        let mut s = DepsState::default();
        let idr = s.end(&facts(true, false));
        let _p = s.end(&facts(false, false));
        s.start(&facts(false, false));
        s.loss(); // abandons seq 4; placeholder 5.
        let p = s.end(&facts(false, false));
        assert_eq!(p.seq, 6);
        assert_eq!(refs(&p), [5]);
        let idr2 = s.end(&facts(true, false));
        assert_eq!(idr2.seq, 7);
        let mut t = DecodeTracker::default();
        t.delivered(&idr);
        assert!(!t.can_use(&p));
        assert!(t.can_use(&idr2));
    }

    /// A depacketizer numbering from one more than the last seq seen shares
    /// a tracker with its predecessor, even with a placeholder the
    /// predecessor allocated unseen.
    #[test]
    fn first_seq_continues_numbering() {
        let mut s = DepsState::default();
        let idr = s.end(&facts(true, false));
        let p = s.end(&facts(false, false));
        s.loss(); // placeholder 4, never seen by the application.
        let mut t = DecodeTracker::default();
        t.delivered(&idr);
        t.delivered(&p);

        let mut s = DepsState::with_first_seq(p.seq + 1);
        let pre = s.end(&facts(false, false));
        assert_eq!(pre.seq, 5);
        assert_eq!(refs(&pre), [4]);
        assert!(!t.can_use(&pre)); // the new stream's start is unknown.
        let idr2 = s.end(&facts(true, false));
        assert!(t.can_use(&idr2));
        t.delivered(&idr2);
        let p2 = s.end(&facts(false, false));
        assert!(t.can_use(&p2));
    }

    #[test]
    fn tier0_rasl() {
        let mut s = DepsState::default();
        let _idr = s.end(&facts(true, false));
        let p = s.end(&facts(false, false));
        let cra = s.end(&facts(true, false));
        assert_eq!(live(&cra), [p.seq, cra.seq]);
        let rasl = s.end(&FrameFacts {
            is_rasl: true,
            ..facts(false, true)
        });
        assert_eq!(refs(&rasl), [p.seq, cra.seq]);
        assert!(rasl.reaches_before_rap());
        let trail = s.end(&facts(false, false));
        assert_eq!(refs(&trail), [cra.seq]);
        assert_eq!(live(&trail), [trail.seq]);

        // A destination joining at the CRA can't decode the RASL picture,
        // but can decode the trailing picture.
        let mut t = DecodeTracker::default();
        t.delivered(&cra);
        assert!(!t.can_use(&rasl));
        assert!(t.can_use(&trail));

        // After a splice, there's no reference to frames before it.
        let bla = s.end(&FrameFacts {
            breaks_link: true,
            ..facts(true, false)
        });
        assert_eq!(live(&bla), [bla.seq]);
        let rasl = s.end(&FrameFacts {
            is_rasl: true,
            ..facts(false, true)
        });
        assert_eq!(refs(&rasl), [s.placeholder, bla.seq]);
        assert!(rasl.reaches_before_rap());
    }

    /// Smart Codec's structure in H.265: an IDR kept as a long-term
    /// reference, refresh frames referencing only it, and P frames
    /// referencing the previous frame.
    fn smart_codec(gop: i32, refresh_every: i32) -> Vec<(FrameDeps, usize)> {
        let mut s = DepsState::default();
        let mut out = Vec::new();
        let mut prev = 0;
        for poc in 0..gop {
            let (rap, p, bytes) = if poc == 0 {
                (true, pic(0, &[]), 500_000)
            } else if poc % refresh_every == 1 || refresh_every == 1 {
                (false, pic(poc, &[(0, true)]), 20_000)
            } else {
                (false, pic(poc, &[(0, false), (prev, true)]), 2_500)
            };
            out.push((end_pic(&mut s, rap, false, &p), bytes));
            prev = poc;
        }
        out
    }

    #[test]
    fn tier1_full_dpb() {
        // Each picture keeps the previous 16 in its reference set, one more
        // than fits beside it. The POC table keeps 15 and the current one.
        let mut s = DepsState::default();
        for poc in 0..=17 {
            let rps: Vec<(i32, bool)> = (0.max(poc - 16)..poc).map(|p| (p, false)).collect();
            end_pic(&mut s, poc == 0, false, &pic(poc, &rps));
            assert_eq!(usize::from(s.npocs), (poc as usize + 1).min(MAX_LIVE));
            assert_eq!(s.pocs[usize::from(s.npocs) - 1].0, poc);
        }
    }

    #[test]
    fn tier1_smart_codec_join() {
        let frames = smart_codec(200, 60);
        let mut idx = CatchupIndex::default();
        let mut buffer = std::collections::BTreeMap::new();
        for (d, b) in &frames {
            for e in idx.push(d, *b) {
                buffer.remove(&e);
            }
            buffer.insert(d.seq, (*d, *b));
        }
        let idr = frames[0].0.seq;
        let refresh = frames[181].0.seq; // POC 181.
        let newest = frames[199].0.seq;
        let want: Vec<u64> = std::iter::once(idr).chain(refresh..=newest).collect();
        assert_eq!(idx.retained().collect::<Vec<_>>(), want);
        assert_eq!(
            buffer.keys().copied().collect::<Vec<_>>(),
            want,
            "push's evictions should leave the buffer holding exactly what's retained"
        );

        // A joining destination gets exactly that, and can decode it all.
        let plan = idx.plan(&DecodeTracker::default()).unwrap();
        assert_eq!(plan.seqs(), want);
        assert_eq!(plan.bytes(), 500_000 + 20_000 + 18 * 2_500);
        let mut t = DecodeTracker::default();
        for s in plan.seqs() {
            let d = &buffer[s].0;
            assert!(t.can_use(d), "{d:?} with {t:?}");
            t.delivered(d);
        }

        // plan_with over the buffer agrees.
        let with = Catchup::plan_with(&frames[199].0, &DecodeTracker::default(), |s| {
            buffer.get(&s).copied()
        })
        .unwrap();
        assert_eq!(with, plan);
    }

    #[test]
    fn tier1_smart_codec_after_drop() {
        let frames = smart_codec(200, 60);
        let mut idx = CatchupIndex::default();
        let mut t = DecodeTracker::default();
        for (i, (d, b)) in frames.iter().enumerate() {
            idx.push(d, *b).for_each(drop);
            // Deliver through POC 149, then drop until POC 160.
            if i < 150 {
                assert!(t.can_use(d));
                t.delivered(d);
            }
            if i == 160 {
                assert!(!t.can_use(d));
                let plan = idx.plan(&t).unwrap();
                let want: Vec<u64> = (frames[150].0.seq..=d.seq).collect();
                assert_eq!(plan.seqs(), want);
            }
        }

        // Without catching up, the destination resumes at the refresh frame
        // (POC 181), which references only the IDR.
        let mut t2 = t.clone();
        assert!(!t2.can_use(&frames[180].0));
        assert!(t2.can_use(&frames[181].0));
        t2.delivered(&frames[181].0);
        assert!(t2.can_use(&frames[182].0));
    }

    #[test]
    fn tier1_loss_until_irap() {
        let mut s = DepsState::default();
        let idr = end_pic(&mut s, true, false, &pic(0, &[]));
        let p1 = end_pic(&mut s, false, false, &pic(1, &[(0, true)]));
        s.loss();
        let p3 = end_pic(&mut s, false, false, &pic(3, &[(0, false), (2, true)]));
        assert_eq!(refs(&p3), [s.placeholder]);
        let idr2 = end_pic(&mut s, true, false, &pic(0, &[]));
        let p = end_pic(&mut s, false, false, &pic(1, &[(0, true)]));
        assert_eq!(refs(&p), [idr2.seq]);
        let _ = (idr, p1);
    }

    /// Delivers a frame, which must be decodable.
    #[track_caller]
    fn deliver(t: &mut DecodeTracker, d: &FrameDeps) {
        assert!(t.can_use(d), "{d:?} with {t:?}");
        t.delivered(d);
    }

    /// A frame without tier 1 references after a frame that doesn't
    /// reference its predecessor: there's no telling what it needs, so
    /// it's undecodable until the next random access point.
    #[test]
    fn mixed_broken_chain() {
        let mut s = DepsState::default();
        let idr = end_pic(&mut s, true, false, &pic(0, &[]));
        let intra = end_pic(&mut s, false, false, &pic(1, &[(0, false)]));
        let p2 = s.end(&facts(false, false));
        assert_eq!(refs(&p2), [s.placeholder, intra.seq]);
        let p3 = end_pic(&mut s, false, false, &pic(3, &[(2, true)]));

        let mut joined = DecodeTracker::default();
        deliver(&mut joined, &intra);
        let mut whole = DecodeTracker::default();
        deliver(&mut whole, &idr);
        deliver(&mut whole, &intra);
        for t in [&mut joined, &mut whole] {
            assert!(!t.can_use(&p2));
            assert!(!t.can_use(&p3));
        }

        // Tier 1 resumes at the IDR.
        let idr = end_pic(&mut s, true, false, &pic(0, &[]));
        let intra = end_pic(&mut s, false, false, &pic(1, &[(0, false)]));
        let p = end_pic(&mut s, false, false, &pic(2, &[(0, true)]));
        assert_eq!(refs(&p), [idr.seq]);
        for d in [&idr, &intra, &p] {
            deliver(&mut whole, d);
        }
    }

    /// If every frame so far references its predecessor, one without tier 1
    /// references costs nothing to a destination that has received them all.
    #[test]
    fn mixed_unbroken_chain() {
        let mut s = DepsState::default();
        let mut t = DecodeTracker::default();
        deliver(&mut t, &end_pic(&mut s, true, false, &pic(0, &[])));
        deliver(
            &mut t,
            &end_pic(&mut s, false, false, &pic(1, &[(0, true)])),
        );
        let mut skipped = t.clone();
        let p2 = end_pic(&mut s, false, false, &pic(2, &[(0, true), (1, true)]));
        deliver(&mut t, &p2);
        let p3 = s.end(&facts(false, false));
        assert_eq!(refs(&p3), [p2.seq]);
        deliver(&mut t, &p3);
        // POC 3 is unknown, so this uses the chain too.
        let p4 = end_pic(&mut s, false, false, &pic(4, &[(3, true)]));
        assert_eq!(refs(&p4), [p3.seq]);
        deliver(&mut t, &p4);
        assert!(!skipped.can_use(&p3));
        skipped.delivered(&p3);
        assert!(!skipped.can_use(&p4));
    }

    /// POCs from before a random access point without tier 1 references
    /// aren't mistaken for those after it.
    #[test]
    fn mixed_stale_poc() {
        let mut s = DepsState::default();
        end_pic(&mut s, true, false, &pic(0, &[]));
        end_pic(&mut s, false, false, &pic(1, &[(0, true)]));
        let idr = s.end(&facts(true, false));
        let p = end_pic(&mut s, false, false, &pic(2, &[(1, true)]));
        assert_eq!(refs(&p), [idr.seq]);
    }

    /// A long-term reference too old for `Diffs` doesn't disturb frames that
    /// merely keep it.
    #[test]
    fn tier1_ancient_long_term() {
        let mut s = DepsState::default();
        let mut t = DecodeTracker::default();
        let idr = end_pic(&mut s, true, false, &pic(0, &[]));
        deliver(&mut t, &idr);
        const N: i32 = 66_000;
        for poc in 1..N {
            let d = end_pic(
                &mut s,
                false,
                false,
                &pic(poc, &[(0, false), (poc - 1, poc > 1)]),
            );
            assert!(!s.tier0_gop);
            assert_eq!(d.refs().count(), usize::from(poc > 1));
            assert_eq!(
                d.live().any(|l| l == idr.seq),
                d.seq - idr.seq <= u64::from(u16::MAX)
            );
            deliver(&mut t, &d);
        }

        // One that uses it isn't decodable: POC 1 didn't reference the IDR, so
        // the chain doesn't cover it either.
        let d = end_pic(&mut s, false, false, &pic(N, &[(0, true)]));
        assert!(!t.can_use(&d));
    }

    /// The latest reference may be too old for `Diffs` too. Then the frame
    /// references the placeholder, rather than nothing.
    #[test]
    fn tier0_ancient_chain() {
        let mut s = DepsState::default();
        let idr = s.end(&facts(true, false));
        for _ in 0..70_000 {
            let d = s.end(&facts(false, true));
            assert_eq!(
                refs(&d),
                [if d.seq - idr.seq <= u64::from(u16::MAX) {
                    idr.seq
                } else {
                    s.placeholder
                }]
            );
        }
    }

    #[test]
    fn tier1_lsb_only_long_term() {
        let mut s = DepsState::default();
        let idr = end_pic(&mut s, true, false, &pic(0, &[]));
        let mut p = pic(17, &[]);
        p.push(PocRef {
            poc: 0,
            lsb_mask: 15,
            curr: true,
        })
        .unwrap();
        // POC 16 isn't known; POC 0 matches lsb 0.
        let d = end_pic(&mut s, false, false, &p);
        assert_eq!(refs(&d), [idr.seq]);
    }

    #[test]
    fn tracker_prunes_to_last_delivered() {
        let frames = smart_codec(10, 60);
        let mut t = DecodeTracker::default();
        for (d, _) in &frames[..5] {
            t.delivered(d);
        }
        // Skipping 5..8 leaves 4 and the IDR held, and 3 too: it stays in
        // the decoder's reference set until a later picture's RPS drops it.
        assert!(t.holds(frames[0].0.seq));
        assert!(t.holds(frames[4].0.seq));
        assert!(t.holds(frames[3].0.seq));
        assert!(!t.holds(frames[2].0.seq));
        assert!(t.can_use(&frames[5].0));
        assert!(!t.can_use(&frames[8].0));
    }

    #[test]
    #[should_panic(expected = "delivered after")]
    fn tracker_requires_decode_order() {
        let frames = smart_codec(3, 60);
        let mut t = DecodeTracker::default();
        t.delivered(&frames[1].0);
        t.delivered(&frames[0].0);
    }

    /// In an invalid stream, a reference to a disposable picture is
    /// unavailable, and plans don't include frames which need it.
    #[test]
    fn tier1_disposable_reference() {
        let mut s = DepsState::default();
        let mut index = CatchupIndex::default();
        let mut full = DecodeTracker::default();
        let mut frames = HashMap::new();
        for (poc, disposable, rps, usable) in [
            (0, false, &[][..], true),
            (1, true, &[(0, true)], true),
            (2, false, &[(0, false), (1, true)], false),
            (3, false, &[(0, true)], true),
        ] {
            let d = end_pic(&mut s, poc == 0, disposable, &pic(poc, rps));
            assert_eq!(full.can_use(&d), usable, "{d:?}");
            full.delivered(&d);
            index.push(&d, 1).for_each(drop);
            frames.insert(d.seq(), d);
            let mut joiner = DecodeTracker::default();
            let plan = index.plan(&joiner).unwrap();
            for s in plan.seqs() {
                assert!(joiner.can_use(&frames[s]), "{plan:?} at {d:?}");
                joiner.delivered(&frames[s]);
            }
        }
    }

    /// Before the first random access point, there's nothing to plan from.
    #[test]
    fn plan_fails_before_first_rap() {
        // An IDR, then a new depacketizer that joins mid-GOP.
        let mut s = DepsState::default();
        let mut index = CatchupIndex::default();
        let mut buffered = vec![s.end(&facts(true, false))];
        let _ = index.push(&buffered[0], 1);
        let mut s = DepsState::with_first_seq(1_000_000_000_000);
        let dest = DecodeTracker::default();
        for _ in 0..1000 {
            let d = s.end(&facts(false, false));
            let _ = index.push(&d, 1);
            buffered.push(d);

            // The index doesn't grow, though there may never be a random access point.
            assert_eq!(index.retained().collect::<Vec<_>>(), [d.seq()]);
            assert_eq!(index.plan(&dest), None);

            // Likewise when searching a buffer, which doesn't search it for
            // every earlier `seq`, or plan to send the old IDR.
            let mut lookups = 0;
            let plan = Catchup::plan_with(&d, &dest, |s| {
                lookups += 1;
                assert!(lookups < 100);
                let i = buffered.binary_search_by_key(&s, |b| b.seq()).ok()?;
                Some((buffered[i], 1))
            });
            assert_eq!(plan, None);
        }
    }

    #[test]
    fn plan_fails_on_forgotten_frame() {
        let frames = smart_codec(10, 60);
        let mut idx = CatchupIndex::default();
        for (d, b) in &frames {
            idx.push(d, *b).for_each(drop);
        }
        idx.forget(frames[0].0.seq);
        assert_eq!(idx.plan(&DecodeTracker::default()), None);
    }

    #[test]
    fn plan_skips_rasl() {
        let mut s = DepsState::default();
        let mut idx = CatchupIndex::default();
        let push = |d: FrameDeps, idx: &mut CatchupIndex| {
            idx.push(&d, 1).for_each(drop);
            d
        };
        push(s.end(&facts(true, false)), &mut idx);
        push(s.end(&facts(false, false)), &mut idx);
        let cra = push(s.end(&facts(true, false)), &mut idx);
        let rasl = push(
            s.end(&FrameFacts {
                is_rasl: true,
                ..facts(false, false)
            }),
            &mut idx,
        );
        let plan = idx.plan(&DecodeTracker::default()).unwrap();
        assert_eq!(plan.seqs(), [cra.seq]);
        // The previous GOP isn't retained; the RASL picture is, as newest.
        assert_eq!(idx.retained().collect::<Vec<_>>(), [cra.seq, rasl.seq]);
        let trail = push(s.end(&facts(false, false)), &mut idx);
        assert_eq!(idx.retained().collect::<Vec<_>>(), [cra.seq, trail.seq]);
    }

    /// A RASL picture that reaches the previous GOP only through another
    /// RASL picture isn't decodable after joining at its CRA either, so a
    /// plan can't include it, even if another frame keeps it as a reference.
    #[test]
    fn plan_excludes_indirect_rasl() {
        let mut s = DepsState::default();
        let mut idx = CatchupIndex::default();
        let mut buffer = std::collections::BTreeMap::new();
        let mut push = |d: FrameDeps| {
            for e in idx.push(&d, 1) {
                buffer.remove(&e);
            }
            buffer.insert(d.seq, d);
            let plan = idx.plan(&DecodeTracker::default());
            let mut t = DecodeTracker::default();
            for s in plan.iter().flat_map(Catchup::seqs) {
                let d = &buffer[s];
                assert!(t.can_use(d), "{d:?} with {t:?}");
                t.delivered(d);
            }
            plan
        };
        push(end_pic(&mut s, true, false, &pic(0, &[])));
        push(end_pic(&mut s, true, false, &pic(1, &[(0, false)])));
        push(end_pic(
            &mut s,
            false,
            false,
            &pic(2, &[(0, true), (1, true)]),
        ));
        assert_eq!(
            push(end_pic(
                &mut s,
                false,
                false,
                &pic(3, &[(1, true), (2, true)])
            )),
            None
        );

        // A RADL picture keeping the second RASL picture in its reference
        // set: a plan skips the RASL pictures.
        let radl = end_pic(&mut s, false, false, &pic(4, &[(1, true), (3, false)]));
        let plan = push(radl).unwrap();
        assert_eq!(plan.seqs(), [radl.rap_seq, radl.seq]);
    }

    #[test]
    fn plan_fails_before_last_delivered() {
        // A destination that skipped a frame it still needs, then received a
        // later one, can't be caught up: decoders need decode order.
        let mut s = DepsState::default();
        let mut idx = CatchupIndex::default();
        let idr = s.end(&facts(true, false));
        idx.push(&idr, 1).for_each(drop);
        let p1 = s.end(&facts(false, false));
        idx.push(&p1, 1).for_each(drop);
        let p2 = s.end(&facts(false, false));
        idx.push(&p2, 1).for_each(drop);
        let mut t = DecodeTracker::default();
        t.delivered(&idr);
        t.delivered(&p2); // undecodable, but delivered.
        assert_eq!(idx.plan(&t), None);
    }
}

#[cfg(test)]
mod proptests;
