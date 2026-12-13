// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Property tests of [`DepsState`], [`DecodeTracker`] and [`CatchupIndex`]
//! against a model of a stream's true references.
//!
//! The model is an H.265-like stream in decode order: IDR, BLA, and CRA pictures,
//! RASL and RADL leading pictures, and trailing pictures, each with a
//! reference picture set (RPS) that follows H.265's rules (a picture never
//! returns to the RPS once it leaves; trailing pictures reference neither
//! leading pictures nor pictures before their IRAP; and so on). BLA pictures
//! are splices: they restart the POC, and a decoder discards their RASL
//! pictures, which may reference a POC from before the splice. Pictures
//! may be lost upstream, wholly or in part. [`DepsState`] computes each
//! emitted frame's [`FrameDeps`], from the RPS (tier 1) or not (tier 0).
//!
//! Destinations then join at random points and skip, conceal, catch up, or
//! forget their references at random. Each destination's decoder is modeled
//! exactly: its decoded picture buffer is the RPS of the last frame it
//! received, less what it didn't decode, plus that frame if it decoded it.
//! The properties:
//!
//! *   **Sound**: a frame the [`DecodeTracker`] calls decodable has every true
//!     reference in the destination's decoder.
//! *   **No withholding**: a frame the destination's decoder could decode is
//!     called decodable, except as excused by [`Excuse`].
//! *   **Catch-up**: every [`CatchupIndex::plan`] is decodable frame by
//!     frame, by both the tracker and the model, and ends at the target. A
//!     plan for a destination holding nothing starts with a frame that's
//!     decodable by itself: a random access point, or an intra-coded frame
//!     that tier 1 knows references nothing. When the model says a catch-up
//!     is possible, the index has one, except as excused; and with exact
//!     (tier 1) references it's exactly the frames the model needs.
//!     [`Catchup::plan_with`] agrees with it.
//! *   **Retention**: the index retains exactly what a joining destination's
//!     plan needs, plus the newest frame, plus any RASL pictures (and what
//!     they need) that the target keeps as references, which plans skip.
//!
//! The excuses for withholding are [`Excuse`]'s, plus one more for plans: a
//! RASL picture that the index evicted while RASL pictures were the newest
//! frames, which a later target keeps as a reference. The plan would skip
//! it, but once evicted, can't tell it's a RASL picture, so it fails.

use std::collections::{BTreeMap, BTreeSet};

use proptest::prelude::*;

use super::*;

const NDESTS: usize = 3;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum Kind {
    Idr,
    Bla,
    Cra,
    Rasl,
    Radl,
    Trail,
}

impl Kind {
    fn is_irap(self) -> bool {
        matches!(self, Kind::Idr | Kind::Bla | Kind::Cra)
    }
}

/// What happened to a picture upstream.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum Fate {
    Intact,

    /// Packets were lost just before the picture; it arrived whole.
    LossBefore,

    /// Lost entirely.
    Lost,

    /// Started, then abandoned by loss within it.
    Abandoned,

    /// As `Abandoned`, then the rest of it arrived, missing its start.
    AbandonedWithTail,

    /// Its start was lost; the rest arrived.
    MissingPrefix,
}

impl Fate {
    fn loss(self) -> bool {
        self != Fate::Intact
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum Mode {
    /// No picture has an RPS (H.264, or JPEG).
    Tier0,

    /// Every picture has an RPS.
    Tier1,

    /// Some pictures have an RPS.
    Mixed,
}

/// Random choices for one picture, interpreted by [`build`].
#[derive(Copy, Clone)]
struct Choice {
    kind: u8,
    disposable: bool,
    refs: u32,
    foll: u32,
    fate: u8,
    has_pic_refs: bool,
    forget: u8,
    dests: [u8; NDESTS],
}

impl std::fmt::Debug for Choice {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "C({}, {}, {:#x}, {:#x}, {}, {}, {}, {:?})",
            self.kind,
            self.disposable,
            self.refs,
            self.foll,
            self.fate,
            self.has_pic_refs,
            self.forget,
            self.dests
        )
    }
}

fn choice() -> impl Strategy<Value = Choice> {
    let refs = prop_oneof![
        4 => Just(1u32),
        2 => Just(2),
        1 => Just(3),
        1 => Just(0),
        2 => any::<u32>(),
    ];
    let foll = prop_oneof![
        4 => Just(0u32),
        2 => 0u32..16,
        1 => any::<u32>(),
    ];
    (
        any::<u8>(),
        prop::bool::weighted(0.25),
        refs,
        foll,
        any::<u8>(),
        prop::bool::weighted(0.8),
        any::<u8>(),
        any::<[u8; NDESTS]>(),
    )
        .prop_map(
            |(kind, disposable, refs, foll, fate, has_pic_refs, forget, dests)| Choice {
                kind,
                disposable,
                refs,
                foll,
                fate,
                has_pic_refs,
                forget,
                dests,
            },
        )
}

/// A picture of the model stream.
#[derive(Clone, Debug)]
struct Pic {
    kind: Kind,
    disposable: bool,
    poc: i32,

    /// The index of the IRAP picture this one follows (its own if an IRAP).
    irap: usize,

    /// True references, by index.
    refs: Vec<usize>,

    /// The RPS, by index, in increasing order: the pictures kept as
    /// references after this one, other than itself. Includes `refs`.
    rps: Vec<usize>,

    /// The POC of a picture from before a splice that the RPS also has.
    spliced_ref: Option<i32>,

    /// As [`FrameFacts::breaks_link`].
    breaks_link: bool,

    fate: Fate,

    /// For [`Mode::Mixed`], whether the analyzer parsed this picture's RPS.
    has_pic_refs: bool,
}

/// Picks entries of `cands` per bits of `bits`, up to `max` of them.
fn pick(cands: &[usize], bits: u32, max: usize) -> Vec<usize> {
    cands
        .iter()
        .enumerate()
        .filter(|&(j, _)| j < 32 && bits >> j & 1 != 0)
        .map(|(_, &p)| p)
        .take(max)
        .collect()
}

/// Builds the model stream from `choices`.
fn build(choices: &[Choice], loss: bool) -> Vec<Pic> {
    let mut pics: Vec<Pic> = Vec::with_capacity(choices.len());
    let mut dpb: Vec<usize> = Vec::new(); // increasing.
    let mut irap = 0;
    let mut leading = false;
    let mut poc = 0;
    for (i, c) in choices.iter().enumerate() {
        let kind = if i == 0 || c.kind % 16 == 15 {
            if c.kind & 0x10 != 0 {
                Kind::Cra
            } else if c.kind & 0x20 != 0 {
                Kind::Bla
            } else {
                Kind::Idr
            }
        } else if leading && c.kind & 0x20 != 0 {
            if pics[irap].kind != Kind::Idr && c.kind & 0x40 != 0 {
                Kind::Rasl
            } else {
                Kind::Radl
            }
        } else {
            Kind::Trail
        };
        let prev_irap = irap;
        if kind.is_irap() {
            irap = i;
            leading = true;
        } else if kind == Kind::Trail {
            leading = false;
        }

        // H.265 section 8.3.2's constraints, most recent first.
        let recent = || dpb.iter().rev().copied();
        let non_leading_of = |irap: usize, p: usize| {
            p == irap || (pics[p].irap == irap && pics[p].kind == Kind::Trail)
        };
        let (ref_cands, foll_cands): (Vec<usize>, Vec<usize>) = match kind {
            Kind::Idr | Kind::Bla => (Vec::new(), Vec::new()),
            Kind::Cra => (
                Vec::new(),
                recent().filter(|&p| non_leading_of(prev_irap, p)).collect(),
            ),
            Kind::Rasl => (recent().collect(), recent().collect()),
            Kind::Radl => (
                recent()
                    .filter(|&p| p == irap || (pics[p].irap == irap && pics[p].kind == Kind::Radl))
                    .collect(),
                recent().collect(),
            ),
            Kind::Trail => {
                let c: Vec<usize> = recent().filter(|&p| non_leading_of(irap, p)).collect();
                (c.clone(), c)
            }
        };
        let refs = pick(&ref_cands, c.refs, MAX_REFS);
        let foll_cands: Vec<usize> = foll_cands
            .into_iter()
            .filter(|p| !refs.contains(p))
            .collect();
        let mut rps = refs.clone();
        rps.extend(pick(&foll_cands, c.foll, MAX_LIVE - 1 - refs.len()));
        rps.sort_unstable();
        let disposable = !kind.is_irap() && c.disposable;
        poc = match kind {
            Kind::Idr => 0,
            Kind::Bla => (c.refs % 8) as i32,
            _ => poc + 1,
        };

        // A RASL picture may also reference one from before a splice, whose POC
        // isn't also that of a picture since.
        let spliced_ref = (kind == Kind::Rasl
            && pics[irap].kind == Kind::Bla
            && irap > 0
            && refs.len() < MAX_REFS
            && rps.len() < MAX_LIVE - 1)
            .then(|| pics[irap - 1].poc)
            .filter(|&poc| pics[irap..].iter().all(|p| p.poc != poc));
        let fate = if !loss {
            Fate::Intact
        } else {
            match c.fate % 32 {
                31 => Fate::Lost,
                30 => Fate::Abandoned,
                29 => Fate::AbandonedWithTail,
                28 => Fate::MissingPrefix,
                27 => Fate::LossBefore,
                _ => Fate::Intact,
            }
        };
        dpb.clone_from(&rps);
        if !disposable {
            dpb.push(i);
        }
        pics.push(Pic {
            kind,
            disposable,
            poc,
            irap,
            refs,
            rps,
            spliced_ref,
            breaks_link: i == 0 || matches!(kind, Kind::Idr | Kind::Bla),
            fate,
            has_pic_refs: c.has_pic_refs,
        });
    }
    pics
}

/// A frame emitted by the depacketizer.
#[derive(Copy, Clone, Debug)]
struct Emitted {
    deps: FrameDeps,

    /// Missing its start, so not decodable however many references are held.
    damaged: bool,
}

/// The model stream run through [`DepsState`].
struct Stream {
    pics: Vec<Pic>,
    emitted: Vec<Option<Emitted>>,

    /// Whether the picture's deps came from tier 1.
    tier1: Vec<bool>,

    /// Picture by emitted `seq`.
    by_seq: BTreeMap<u64, usize>,
}

impl Stream {
    fn new(mode: Mode, pics: Vec<Pic>) -> Self {
        let mut s = DepsState::default();
        let mut pending_loss = false;
        let mut emitted = Vec::with_capacity(pics.len());
        let mut tier1 = Vec::with_capacity(pics.len());
        let mut by_seq = BTreeMap::new();
        for (i, p) in pics.iter().enumerate() {
            let has_pic_refs = match mode {
                Mode::Tier0 => false,
                Mode::Tier1 => true,
                Mode::Mixed => p.has_pic_refs,
            };
            let mut pic_refs = PicRefs {
                poc: p.poc,
                ..PicRefs::default()
            };
            for &r in &p.rps {
                pic_refs
                    .push(PocRef {
                        poc: pics[r].poc,
                        lsb_mask: u32::MAX,
                        curr: p.refs.contains(&r),
                    })
                    .unwrap();
            }
            if let Some(poc) = p.spliced_ref {
                pic_refs
                    .push(PocRef {
                        poc,
                        lsb_mask: u32::MAX,
                        curr: true,
                    })
                    .unwrap();
            }
            let facts = |missing_prefix| FrameFacts {
                is_random_access_point: p.kind.is_irap(),
                is_disposable: p.disposable,
                is_rasl: p.kind == Kind::Rasl,
                breaks_link: p.breaks_link,
                missing_prefix,
                temporal_id: 0,
                pic_refs: has_pic_refs.then_some(&pic_refs),
            };
            if p.fate != Fate::Lost && std::mem::take(&mut pending_loss) {
                s.loss();
            }
            let frame = |s: &mut DepsState, missing_prefix: bool| {
                let f = facts(missing_prefix);
                let start = s.start(&f);
                let end = s.end(&f);
                assert_eq!(start, end, "provisional deps differ for picture {i}");
                Some(Emitted {
                    deps: end,
                    damaged: missing_prefix,
                })
            };
            let e = match p.fate {
                Fate::Intact => frame(&mut s, false),
                Fate::LossBefore => {
                    s.loss();
                    frame(&mut s, false)
                }
                Fate::Lost => {
                    pending_loss = true;
                    None
                }
                Fate::Abandoned => {
                    s.start(&facts(false));
                    s.loss();
                    None
                }
                Fate::AbandonedWithTail => {
                    s.start(&facts(false));
                    s.loss();
                    frame(&mut s, true)
                }
                Fate::MissingPrefix => {
                    s.loss();
                    frame(&mut s, true)
                }
            };
            if let Some(e) = e {
                by_seq.insert(e.deps.seq, i);
            }
            emitted.push(e);
            tier1.push(has_pic_refs && !e.is_some_and(|e| e.damaged));
        }
        Self {
            pics,
            emitted,
            tier1,
            by_seq,
        }
    }

    fn seq(&self, p: usize) -> Option<u64> {
        self.emitted[p].map(|e| e.deps.seq)
    }

    fn intact(&self, p: usize) -> bool {
        self.emitted[p].is_some_and(|e| !e.damaged)
    }

    /// Returns the latest complete IRAP picture before `i`, if any.
    fn complete_irap_before(&self, i: usize) -> Option<usize> {
        (0..i)
            .rev()
            .find(|&p| self.pics[p].kind.is_irap() && self.intact(p))
    }

    /// Returns true if any decoder discards picture `i`: a RASL picture whose
    /// IRAP picture starts a sequence.
    fn discarded(&self, i: usize) -> bool {
        self.pics[i].kind == Kind::Rasl
            && self
                .complete_irap_before(i)
                .is_some_and(|r| self.pics[r].breaks_link)
    }

    /// Returns why the tracker may withhold picture `i` though a decoder
    /// could decode it, or misdescribe its references or reference set, if
    /// anything excuses it, given the complete IRAP picture `base` from which
    /// what happened matters.
    fn excuse(&self, base: Option<usize>, i: usize) -> Option<Excuse> {
        let after = base.map_or(0, |b| b + 1);
        let from = base.unwrap_or(0).min(i);
        if (after..=i).any(|p| self.pics[p].fate.loss()) {
            Some(Excuse::Loss)
        } else if (from..=i).any(|p| !self.tier1[p]) {
            Some(Excuse::Tier0)
        } else {
            None
        }
    }

    /// Returns the complete IRAP picture from which what happened matters to
    /// whether picture `i` is reported decodable: its own, or for a RASL
    /// picture, the one before.
    fn decodable_base(&self, i: usize) -> Option<usize> {
        let r = self.complete_irap_before(i + 1);
        match self.pics[i].kind {
            Kind::Rasl => r.and_then(|r| self.complete_irap_before(r)),
            _ => r,
        }
    }

    /// As [`Stream::decodable_base`], for whether picture `i`'s references
    /// and reference set are exact. Leading pictures and CRAs may keep
    /// pictures from before their IRAP.
    fn exact_base(&self, i: usize) -> Option<usize> {
        let r = self.complete_irap_before(i + 1);
        match self.pics[i].kind {
            Kind::Rasl | Kind::Radl | Kind::Cra => r.and_then(|r| self.complete_irap_before(r)),
            _ => r,
        }
    }

    /// Checks each frame's deps on their own.
    fn check_deps(&self) {
        for (i, p) in self.pics.iter().enumerate() {
            let Some(e) = self.emitted[i] else { continue };
            let d = &e.deps;
            assert_eq!(d.is_random_access_point(), p.kind.is_irap(), "picture {i}");
            assert_eq!(d.is_disposable(), p.disposable, "picture {i}");
            if e.damaged {
                continue;
            }

            // Sound: the closure of the declared references through intact
            // frames, unless it reaches a frame that's not, includes every
            // true reference.
            let mut closure = BTreeSet::new();
            let mut stack: Vec<u64> = d.refs().collect();
            let mut broken = false;
            while let Some(s) = stack.pop() {
                if !closure.insert(s) {
                    continue;
                }
                match self.by_seq.get(&s) {
                    Some(&q) if self.intact(q) => {
                        stack.extend(self.emitted[q].unwrap().deps.refs());
                    }
                    _ => broken = true,
                }
            }
            if !broken {
                for &r in &p.refs {
                    assert!(
                        self.seq(r).is_some_and(|s| closure.contains(&s)),
                        "picture {i}'s declared references {d:?} don't cover true reference \
                         {r} ({:?})",
                        self.emitted[r],
                    );
                }
            }

            // Exact, with tier 1 references and no loss.
            if self.excuse(self.exact_base(i), i).is_none() {
                let want_refs: BTreeSet<u64> =
                    p.refs.iter().map(|&r| self.seq(r).unwrap()).collect();
                let mut want_live: BTreeSet<u64> =
                    p.rps.iter().map(|&r| self.seq(r).unwrap()).collect();
                if !p.disposable {
                    want_live.insert(d.seq);
                }
                if self.discarded(i) {
                    assert!(broken, "picture {i}");
                } else {
                    assert_eq!(d.refs().collect::<BTreeSet<_>>(), want_refs, "picture {i}");
                }
                assert_eq!(d.live().collect::<BTreeSet<_>>(), want_live, "picture {i}");
            }
        }
    }
}

/// Why a frame a decoder could decode may be reported undecodable, or a
/// possible catch-up not found. These are the intended cases of
/// withholding.
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Excuse {
    /// Upstream loss since the IRAP picture (or for RASL pictures, the one
    /// before): tier 0 taints everything until the next complete IRAP, and
    /// tier 1 forgets every picture's POC.
    Loss,

    /// Tier 0 references (none parsed from the bitstream, or a picture
    /// without them since the IRAP): each frame references the previous
    /// non-disposable frame, not necessarily what it really references.
    Tier0,
}

/// A destination: its tracker, and a model of its decoder.
#[derive(Clone, Debug, Default)]
struct Dest {
    tracker: DecodeTracker,

    /// The pictures its decoder holds as references.
    dpb: BTreeSet<usize>,

    /// The last picture delivered.
    last: Option<usize>,
}

impl Dest {
    /// Returns true if the destination's decoder can decode picture `i`.
    fn can_decode(&self, s: &Stream, i: usize) -> bool {
        s.intact(i)
            && !s.discarded(i)
            && self.last.is_none_or(|l| i > l)
            && s.pics[i].refs.iter().all(|r| self.dpb.contains(r))
    }

    /// Asks the tracker whether picture `i` is decodable, checking it against
    /// the model.
    fn can_use(&self, s: &Stream, i: usize) -> bool {
        let deps = &s.emitted[i].unwrap().deps;
        let got = self.tracker.can_use(deps);
        let want = self.can_decode(s, i);
        assert!(
            !got || want,
            "picture {i} ({:?}) reported decodable, but isn't: {deps:?}, {self:?}",
            s.pics[i],
        );
        if want && !got {
            let excuse = s.excuse(s.decodable_base(i), i);
            assert!(
                excuse.is_some(),
                "picture {i} ({:?}) reported undecodable, but is: {deps:?}, {self:?}",
                s.pics[i],
            );
        }
        got
    }

    fn deliver(&mut self, s: &Stream, i: usize) {
        let decoded = self.can_decode(s, i);
        self.tracker.delivered(&s.emitted[i].unwrap().deps);
        let p = &s.pics[i];
        self.dpb.retain(|q| p.rps.contains(q));
        if decoded && !p.disposable {
            self.dpb.insert(i);
        }
        self.last = Some(i);
    }

    fn forget_references(&mut self) {
        self.tracker.forget_references();
        self.dpb.clear();
    }
}

/// The sender's index and buffer.
#[derive(Default)]
struct Sender {
    index: CatchupIndex,

    /// Buffered pictures, by seq.
    buffer: BTreeMap<u64, usize>,

    /// Seqs of pictures dropped while the index still wanted them.
    forgotten: BTreeSet<u64>,
}

/// Size of a picture, for [`Catchup::bytes`].
fn bytes(i: usize) -> usize {
    1000 + i
}

impl Sender {
    fn push(&mut self, s: &Stream, i: usize) {
        let deps = s.emitted[i].unwrap().deps;
        let evicted: Vec<u64> = self.index.push(&deps, bytes(i)).collect();
        assert!(evicted.is_sorted(), "{evicted:?}");
        for e in evicted {
            assert!(self.buffer.remove(&e).is_some(), "evicted {e} not buffered");
        }
        self.buffer.insert(deps.seq, i);
        assert!(
            self.index.retained().eq(self.buffer.keys().copied()),
            "retained {:?}, buffered {:?}",
            self.index.retained().collect::<Vec<_>>(),
            self.buffer.keys(),
        );
        assert_eq!(
            self.index.retained_bytes(),
            self.buffer.values().map(|&p| bytes(p)).sum::<usize>()
        );
    }

    fn forget(&mut self, seq: u64) {
        self.index.forget(seq);
        self.buffer.remove(&seq);
        self.forgotten.insert(seq);
    }

    /// Returns what the model says `dest` needs to decode `target`, and that
    /// plus what it needs to hold `target`'s reference set; or `None` if it
    /// can't be caught up.
    ///
    /// Members of the reference set that no destination can decode (lost or
    /// damaged upstream, or needing such a frame or one before the IRAP) are
    /// left out: only frames that aren't decodable anyway need them.
    fn model_plan(
        &self,
        s: &Stream,
        dest: &Dest,
        target: usize,
    ) -> Option<(BTreeSet<usize>, BTreeSet<usize>)> {
        let rap_seq = s.emitted[target].unwrap().deps.rap_seq;
        let rap = s.by_seq.get(&rap_seq).copied();

        // Returns what `p` needs beyond `out`, or `Err(true)` if no
        // destination can decode it, or `Err(false)` if only this one can't.
        let needs = |p: usize, out: &BTreeSet<usize>| -> Result<BTreeSet<usize>, bool> {
            let mut stack = vec![p];
            let mut needs = BTreeSet::new();
            let mut available = true;
            while let Some(q) = stack.pop() {
                if dest.dpb.contains(&q) || out.contains(&q) || needs.contains(&q) {
                    continue;
                }
                if rap.is_some_and(|r| q < r) || !s.intact(q) || s.discarded(q) {
                    return Err(true);
                }
                available &=
                    !self.forgotten.contains(&s.seq(q).unwrap()) && dest.last.is_none_or(|l| q > l);
                needs.insert(q);
                stack.extend(&s.pics[q].refs);
            }
            if available { Ok(needs) } else { Err(false) }
        };
        let hard = needs(target, &BTreeSet::new()).ok()?;
        let mut full = hard.clone();
        for &x in &s.pics[target].rps {
            if rap.is_some_and(|r| x < r) {
                continue;
            }
            match needs(x, &full) {
                Ok(n) => full.extend(n),
                Err(true) => {}
                Err(false) => return None,
            }
        }
        Some((hard, full))
    }

    /// Plans a catch-up of `dest` to the newest picture `newest`, checks it
    /// against the model, and delivers it. Returns the plan's seqs.
    fn catch_up(&self, s: &Stream, dest: &mut Dest, newest: usize) -> Option<Vec<u64>> {
        let Some(target) = self.index.target else {
            let newest = &s.emitted[newest].unwrap().deps;
            assert_eq!(newest.rap_seq, 0, "no target after push");
            assert_eq!(self.index.plan(&dest.tracker), None);
            assert_eq!(
                Catchup::plan_with(newest, &dest.tracker, |_| panic!()),
                None
            );
            return None;
        };
        let target_pic = s.by_seq[&target.seq];
        let plan = self.index.plan(&dest.tracker);

        // `plan_with` over the buffer agrees, unless the target was
        // forgotten: then `plan_with` may find an earlier one.
        if self.buffer.contains_key(&target.seq) {
            let with = Catchup::plan_with(&s.emitted[newest].unwrap().deps, &dest.tracker, |q| {
                self.buffer
                    .get(&q)
                    .map(|&p| (s.emitted[p].unwrap().deps, bytes(p)))
            });
            assert_eq!(with, plan);
        }

        let model = self.model_plan(s, dest, target_pic);
        let excuse = s.excuse(s.exact_base(target_pic), newest);
        let Some(plan) = plan else {
            // The index may have evicted a RASL picture while RASL pictures
            // were the newest, then the target keeps it as a reference
            // (directly or via another RASL picture). A plan would skip it,
            // but can't tell it's a RASL picture.
            let mut stack = s.pics[target_pic].rps.clone();
            let mut evicted_rasl = false;
            while let Some(x) = stack.pop() {
                if s.pics[x].kind == Kind::Rasl {
                    evicted_rasl |= s.seq(x).is_some_and(|q| !self.buffer.contains_key(&q));
                    stack.extend(&s.pics[x].refs);
                }
            }
            assert!(
                model.is_none() || excuse.is_some() || evicted_rasl,
                "no plan for {dest:?} to picture {target_pic}, but model has {model:?}"
            );
            return None;
        };
        let pics: Vec<usize> = plan.seqs().iter().map(|q| s.by_seq[q]).collect();
        let before = dest.clone();
        if dest.tracker.held().is_empty() && !pics.is_empty() {
            let first = &s.emitted[pics[0]].unwrap().deps;
            assert_eq!(first.refs().count(), 0, "plan starts at {first:?}");
            assert!(
                first.is_random_access_point() || s.pics[pics[0]].refs.is_empty(),
                "plan starts at {first:?}"
            );
        }
        for &p in &pics {
            assert!(self.buffer.contains_key(&s.seq(p).unwrap()));
            assert!(
                dest.can_use(s, p),
                "plan {pics:?} for {before:?}: picture {p} isn't decodable"
            );
            dest.deliver(s, p);
        }
        if plan.seqs().is_empty() {
            // The destination already holds the target, a frame before the
            // newest (which isn't decodable by itself).
            assert!(
                before.tracker.holds(target.seq),
                "empty plan for {before:?}"
            );
        } else {
            assert_eq!(plan.seqs().last(), Some(&target.seq), "plan for {before:?}");
        }
        assert_eq!(plan.bytes(), pics.iter().map(|&p| bytes(p)).sum::<usize>());
        let got: BTreeSet<usize> = pics.iter().copied().collect();
        match model {
            None => assert!(
                excuse.is_some(),
                "plan {pics:?} for {before:?} to picture {target_pic}, but model has none"
            ),
            Some((hard, full)) => {
                assert!(
                    got.is_superset(&hard),
                    "plan {pics:?} for {before:?} lacks some of {hard:?}"
                );
                if excuse.is_none() {
                    assert_eq!(got, full, "plan for {before:?} isn't as modeled");
                }
            }
        }
        Some(plan.seqs().to_vec())
    }
}

fn run(mode: Mode, choices: &[Choice], loss: bool, joins: [u8; NDESTS]) {
    let s = Stream::new(mode, build(choices, loss));
    s.check_deps();
    let n = s.pics.len();
    let mut sender = Sender::default();
    let mut dests: [Option<Dest>; NDESTS] = Default::default();
    for (i, c) in choices.iter().enumerate() {
        if s.emitted[i].is_none() {
            continue;
        }
        sender.push(&s, i);

        // A destination joining now. If it can be caught up, the index
        // retains what that needs and the newest frame. Anything more is for
        // RASL pictures the target keeps as references, which the plan
        // skips.
        let seq = s.seq(i).unwrap();
        if let Some(want) = sender.catch_up(&s, &mut Dest::default(), i) {
            let mut want: BTreeSet<u64> = want.into_iter().chain([seq]).collect();
            let retained: BTreeSet<u64> = sender.index.retained().collect();
            assert!(
                retained.is_superset(&want),
                "retained {retained:?}, but a join needs {want:?}"
            );
            let mut stack: Vec<u64> = retained
                .difference(&want)
                .copied()
                .filter(|q| s.pics[s.by_seq[q]].kind == Kind::Rasl)
                .collect();
            while let Some(q) = stack.pop() {
                if retained.contains(&q) && want.insert(q) {
                    stack.extend(s.emitted[s.by_seq[&q]].unwrap().deps.refs());
                }
            }
            assert_eq!(retained, want, "retained more than a join needs");
        }

        for (d, dest) in dests.iter_mut().enumerate() {
            if dest.is_none() && i >= usize::from(joins[d]) % n {
                *dest = Some(Dest::default());
            }
            let Some(dest) = dest else { continue };
            let roll = c.dests[d];
            if roll >= 248 {
                dest.forget_references();
            }
            if dest.can_use(&s, i) {
                if roll % 8 != 0 {
                    dest.deliver(&s, i);
                }
                continue;
            }
            match roll % 8 {
                0..=3 => {
                    let plan = sender.catch_up(&s, dest, i);
                    if plan.is_none_or(|p| p.last() != Some(&seq)) && dest.can_use(&s, i) {
                        dest.deliver(&s, i);
                    }
                }
                4 => dest.deliver(&s, i), // undecodable, for concealment.
                _ => {}                   // dropped.
            }
        }

        // Occasionally the caller drops a frame the index wanted.
        if c.forget % 16 == 15 && sender.buffer.len() > 1 {
            let k = usize::from(c.forget / 16) % (sender.buffer.len() - 1);
            let seq = *sender.buffer.keys().nth(k).unwrap();
            sender.forget(seq);
        }
    }
}

// `PROPTEST_CASES` sets the number of cases; the default, 256, keeps
// `cargo test` quick.
proptest! {
    #[test]
    fn tier0(
        choices in prop::collection::vec(choice(), 1..100),
        loss: bool,
        joins: [u8; NDESTS],
    ) {
        run(Mode::Tier0, &choices, loss, joins);
    }

    #[test]
    fn tier1(
        choices in prop::collection::vec(choice(), 1..100),
        loss: bool,
        joins: [u8; NDESTS],
    ) {
        run(Mode::Tier1, &choices, loss, joins);
    }

    /// Some frames fall back to tier 0 (as when tier 1 overflows), among
    /// tier 1 frames.
    #[test]
    fn mixed(
        choices in prop::collection::vec(choice(), 1..100),
        loss: bool,
        joins: [u8; NDESTS],
    ) {
        run(Mode::Mixed, &choices, loss, joins);
    }
}
