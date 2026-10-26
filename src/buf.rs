// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Buffers for received RTP data.
//!
//! A [`ReceivedPacketRef`](crate::rtp::ReceivedPacketRef) is how a packet
//! reaches any depacketizer, such as [`crate::codec::VideoDepacketizer`]. It
//! refers to the packet's payload in place within a [`MarkBuf`], which holds
//! received bytes—for example, RTSP interleaved data read from a TCP
//! connection, or UDP datagrams. The depacketizer refers to payload bytes in
//! place rather than copying them, and the buffer keeps them available as long
//! as a depacketizer needs them.
//!
//! A [`crate::client`] session fills its own buffers and lends out
//! `ReceivedPacketRef`s; see [`crate::client::Session::next_item`]. Callers
//! doing their own I/O fill a `MarkBuf` themselves, as below.
//!
//! # Supplying packets yourself
//!
//! The caller fills a `MarkBuf`, parses RTP packets out of it, and hands each
//! packet's payload to a depacketizer as a `ReceivedPacketRef`. This module
//! does no I/O itself; see the `depacketize-dump` example for a caller that
//! reads from a file.
//!
//! ```
//! # use retina::buf::MarkBuf;
//! # use retina::codec::{AudioDepacketizer, AudioFrameRef, AudioHandler};
//! # use retina::rtp::{ReceivedPacketMeta, ReceivedPacketRef};
//! struct MyHandler;
//! impl AudioHandler<u64> for MyHandler {
//!     fn audio_frame(&mut self, frame: &AudioFrameRef<'_, u64>) {
//!         // ...
//!     }
//! }
//!
//! let mut d = AudioDepacketizer::<u64>::new("pcmu", 8_000, None, None).unwrap();
//! let mut buf = MarkBuf::new(65536);
//! let received = b"payload";
//!
//! // Fill.
//! let pos = buf.end();
//! buf.extend(received);
//!
//! // Parse. Here the payload is all of `received`; typically there would be
//! // RTP headers to skip, as with `retina::rtp::PacketHeader::validate`.
//! buf.advance_unparsed(buf.end());
//!
//! // Depacketize.
//! let meta = ReceivedPacketMeta::new(
//!     0, // ctx, e.g. a file offset.
//!     retina::Timestamp::new(0, std::num::NonZeroU32::new(8_000).unwrap(), 0).unwrap(),
//!     0,    // payload type
//!     0,    // sequence number
//!     0,    // SSRC
//!     true, // mark
//!     retina::rtp::Continuity::Contiguous,
//! );
//! d.push(&ReceivedPacketRef::new(meta, &buf, pos, received.len() as u16), &mut MyHandler);
//! ```

pub use crate::inputs::Split;
use crate::to_u64;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

/// A reference to a byte range within a [`MarkBuf`].
///
/// 12 bytes of data (16 with padding).
#[cfg_attr(not(any(feature = "h264", feature = "h265")), allow(dead_code))]
#[derive(Clone, Copy, Debug)]
pub(crate) struct BufRange {
    pub pos: u64,
    pub len: u32,
}

const _: () = assert!(std::mem::size_of::<BufRange>() == 16);

/// A power-of-two ring buffer.
///
/// Data is accessed as up to two slices (the ring's discontiguous halves).
/// This is simpler than maintaining a copy region for contiguous access
/// and sufficient when callers can work with split slices (e.g. the RTSP
/// parser via [`crate::inputs::Split`]).
///
/// `start` and `end` are monotonically increasing stream positions;
/// the index into `buf` is obtained by masking with `buf.len() - 1`.
///
/// ```text
/// Contiguous data (start_i < end_i):
///
///   0             start_i        end_i       buf.len()
///   |  free space  | === data === |  free space  |
///
/// Wrapped data (end_i <= start_i):
///
///   0        end_i          start_i          buf.len()
///   | = data = |  free space  | ==== data ==== |
/// ```
pub(crate) struct RingBuf {
    buf: Box<[u8]>,

    /// Stream position of the first valid byte.
    start: u64,

    /// Stream position one past the last valid byte.
    end: u64,
}

#[allow(dead_code)] // Some methods reserved for future steps.
impl RingBuf {
    /// Creates a new ring buffer with at least `capacity` bytes
    /// (rounded up to a power of two).
    pub fn new(capacity: usize) -> Self {
        let capacity = capacity.max(1).checked_next_power_of_two().unwrap();
        Self {
            buf: vec![0; capacity].into_boxed_slice(),
            start: 0,
            end: 0,
        }
    }

    #[inline]
    fn mask(&self) -> usize {
        self.buf.len() - 1
    }

    /// Stream position of the first valid byte.
    #[inline]
    pub fn start(&self) -> u64 {
        self.start
    }

    /// Stream position one past the last valid byte.
    #[inline]
    pub fn end(&self) -> u64 {
        self.end
    }

    /// Number of valid bytes in the buffer.
    #[inline]
    pub fn len(&self) -> usize {
        (self.end - self.start) as usize
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.start == self.end
    }

    /// Ring capacity (always a power of two).
    #[inline]
    pub fn capacity(&self) -> usize {
        self.buf.len()
    }

    /// Free space available for writing without reallocation.
    #[inline]
    pub fn available(&self) -> usize {
        self.buf.len() - self.len()
    }

    /// Returns data at `[pos, pos+len)` as a [`Split`].
    ///
    /// # Panics
    ///
    /// Panics if the range is outside `[start, end)`.
    pub fn split(&self, pos: u64, len: usize) -> Split<'_> {
        assert!(
            pos >= self.start && pos + to_u64(len) <= self.end,
            "split({pos}, {len}) outside valid range [{}, {})",
            self.start,
            self.end,
        );
        let i = pos as usize & self.mask();
        let contiguous = self.buf.len() - i;
        if let Some(second_len) = len.checked_sub(contiguous) {
            Split::new(&self.buf[i..], &self.buf[..second_len])
        } else {
            Split::new(&self.buf[i..i + len], &[])
        }
    }

    /// Returns all buffered data as a [`Split`].
    pub fn data_split(&self) -> Split<'_> {
        if self.is_empty() {
            return Split::new(&[], &[]);
        }
        self.split(self.start, self.len())
    }

    /// Marks bytes before `pos` as consumed.
    ///
    /// # Panics
    ///
    /// Panics unless `start <= pos <= end`.
    pub fn advance_to(&mut self, pos: u64) {
        assert!(
            self.start <= pos && pos <= self.end,
            "advance_to({pos}): must be within [{}, {}]",
            self.start,
            self.end,
        );
        self.start = pos;
    }

    /// Returns the free space as up to two mutable slices.
    ///
    /// After writing `n` bytes into these slices (starting from the first),
    /// call [`advance_end`](Self::advance_end) to mark them as valid.
    ///
    /// Ensures at least `reserve` bytes of free space (growing if needed).
    /// If `reserve > 0`, the first slice is non-empty.
    pub fn spare_capacity(&mut self, reserve: usize) -> (&mut [u8], &mut [u8]) {
        self.reserve(reserve);
        if self.len() == self.buf.len() {
            // Full. `start_i == end_i` below, which is indistinguishable from
            // empty, so special-case it rather than returning the whole ring.
            return (&mut [], &mut []);
        }
        let mask = self.mask();
        let end_i = self.end as usize & mask;
        let start_i = self.start as usize & mask;

        if end_i < start_i {
            // Data wraps; free space is contiguous [end_i, start_i).
            (&mut self.buf[end_i..start_i], &mut [])
        } else {
            // Data is contiguous (or buffer is empty);
            // free space wraps: [end_i, buf.len()) and [0, start_i).
            let (head, tail) = self.buf.split_at_mut(end_i);
            (tail, &mut head[..start_i])
        }
    }

    /// Marks `n` additional bytes at the end as valid.
    ///
    /// # Panics
    ///
    /// Panics if `n > self.available()`.
    pub fn advance_end(&mut self, n: usize) {
        assert!(
            n <= self.available(),
            "advance_end({n}): only {} available",
            self.available(),
        );
        self.end += to_u64(n);
    }

    /// Appends `data` to the buffer, growing if necessary.
    pub fn extend(&mut self, data: &[u8]) {
        let (s1, s2) = self.spare_capacity(data.len());
        let mid = data.len().min(s1.len());
        s1[..mid].copy_from_slice(&data[..mid]);
        s2[..data.len() - mid].copy_from_slice(&data[mid..]);
        self.advance_end(data.len());
    }

    /// Ensures capacity for at least `additional` more bytes.
    #[inline]
    fn reserve(&mut self, additional: usize) {
        if additional > self.available() {
            self.realloc(additional);
        }
    }

    #[cold]
    fn realloc(&mut self, additional: usize) {
        let data_len = self.len();
        let new_size = data_len
            .checked_add(additional)
            .and_then(usize::checked_next_power_of_two)
            .unwrap();
        debug_assert!(new_size > self.buf.len());
        let mut new_buf = vec![0u8; new_size].into_boxed_slice();

        if data_len > 0 {
            let (s1, s2) = self.split(self.start, data_len).slices();
            // `start`'s index within the new ring is `start & (new_size - 1)`,
            // which is *not* necessarily its index within the old ring: it
            // differs by whichever multiple of the old size `start` has wrapped
            // by. The data can therefore still wrap around the end of the new
            // ring, so copy each source half in up to two chunks. `data_len <=
            // new_size`, so this never overwrites what it just wrote.
            let mut i = self.start as usize & (new_size - 1);
            for src in [s1, s2] {
                let contiguous = new_size - i;
                if let Some(second_len) = src.len().checked_sub(contiguous) {
                    new_buf[i..].copy_from_slice(&src[..contiguous]);
                    new_buf[..second_len].copy_from_slice(&src[contiguous..]);
                    i = second_len;
                } else {
                    new_buf[i..i + src.len()].copy_from_slice(src);
                    i += src.len();
                }
            }
        }

        self.buf = new_buf;
    }
}

impl std::fmt::Debug for RingBuf {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("RingBuf")
            .field("start", &self.start)
            .field("end", &self.end)
            .field("capacity", &self.buf.len())
            .finish()
    }
}

// ---------------------------------------------------------------------------
// Mark system
// ---------------------------------------------------------------------------

/// Shared registry of mark positions, held by [`MarkBuf`] and each live [`Mark`].
///
/// Uses `Arc<Mutex>` rather than `Rc<RefCell>` so that `Connection` (which
/// contains `MarkBuf`) remains `Send`—required for background teardown tasks.
#[derive(Debug)]
struct MarkRegistry {
    marks: Mutex<Vec<u64>>,

    /// Marks before this position have been revoked, and their data discarded;
    /// see [`MarkBuf::set_max_retained`]. Only increases, and only while
    /// `marks` is locked.
    revoked_below: AtomicU64,
}

impl MarkRegistry {
    fn new() -> Arc<Self> {
        Arc::new(Self {
            marks: Mutex::new(Vec::new()),
            revoked_below: AtomicU64::new(0),
        })
    }

    fn add(&self, pos: u64) {
        let mut marks = self.marks.lock().unwrap();
        let i = marks.partition_point(|&m| m < pos);
        marks.insert(i, pos);
    }

    fn remove(&self, pos: u64) {
        let mut marks = self.marks.lock().unwrap();
        if let Ok(i) = marks.binary_search(&pos) {
            marks.remove(i);
        } else if pos >= self.revoked_below.load(Ordering::Relaxed) {
            panic!("Mark::drop: no mark at position {pos}");
        }
        // Otherwise, `revoke_below` already removed it.
    }

    fn move_forward(&self, from: u64, to: u64) {
        let mut marks = self.marks.lock().unwrap();
        let i = marks
            .binary_search(&from)
            .unwrap_or_else(|_| panic!("Mark::move_forward: no mark at position {from}"));
        let j = marks.partition_point(|&m| m <= to);
        marks[i..j].rotate_left(1);
        marks[j - 1] = to;
    }

    /// Revokes all marks before `floor`, returning how many there were.
    fn revoke_below(&self, floor: u64) -> usize {
        let mut marks = self.marks.lock().unwrap();
        let n = marks.partition_point(|&m| m < floor);
        marks.drain(..n);
        self.revoked_below.fetch_max(floor, Ordering::Release);
        n
    }

    fn earliest(&self) -> Option<u64> {
        self.marks.lock().unwrap().first().copied()
    }
}

/// An RAII handle pinning a buffer position.
///
/// Data from this position onward stays accessible in the [`MarkBuf`].
/// Automatically releases when dropped, preventing mark leaks.
pub(crate) struct Mark {
    pos: u64,
    registry: Arc<MarkRegistry>,
}

impl Mark {
    /// The stream position this mark holds open.
    #[inline]
    #[allow(dead_code)]
    pub fn pos(&self) -> u64 {
        self.pos
    }

    /// Returns true if the buffer has discarded this mark's data, because it
    /// exceeded [`MarkBuf::set_max_retained`].
    ///
    /// Revocation happens only when the buffer is filled, which needs
    /// `&mut MarkBuf`, so a holder of `&MarkBuf` can check this once and rely
    /// on the answer while it holds that borrow.
    #[inline]
    pub fn is_revoked(&self) -> bool {
        self.pos < self.registry.revoked_below.load(Ordering::Acquire)
    }

    /// Moves this mark forward to `pos`, releasing the data before it.
    ///
    /// `pos` must not be beyond [`MarkBuf::unparsed`], as with
    /// [`MarkBuf::add_mark_at`].
    ///
    /// # Panics
    ///
    /// Panics if `pos` is before the mark's current position, or if the mark
    /// has been revoked: its data may have been discarded.
    pub fn move_forward(&mut self, pos: u64) {
        assert!(
            pos >= self.pos,
            "move_forward({pos}): before current position {}",
            self.pos
        );
        assert!(!self.is_revoked(), "move_forward({pos}): mark revoked");
        self.registry.move_forward(self.pos, pos);
        self.pos = pos;
    }
}

impl Drop for Mark {
    fn drop(&mut self) {
        self.registry.remove(self.pos);
    }
}

impl Mark {
    /// Returns true if this mark was created by `buf`.
    #[inline]
    #[cfg_attr(not(any(feature = "h264", feature = "h265")), allow(dead_code))]
    pub(crate) fn belongs_to(&self, buf: &MarkBuf) -> bool {
        Arc::ptr_eq(&self.registry, &buf.registry)
    }
}

impl std::fmt::Debug for Mark {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Mark").field("pos", &self.pos).finish()
    }
}

/// A growable ring buffer with mark-based retention.
///
/// Bytes are addressed by *stream position*: a `u64` offset from the first
/// byte ever written, which increases monotonically and never wraps.
///
/// The buffer has three regions:
///
/// ```text
///   retained                 unparsed               free
/// |---------------------|-----------------------|------------...
/// ^ oldest mark         ^ unparsed()            ^ end()
/// ```
///
/// * *Unparsed* bytes, `[unparsed(), end())`, have been received but not yet
///   parsed by the caller. The caller fills this region with
///   [`MarkBuf::spare_capacity`] and [`MarkBuf::advance_end`] (or
///   [`MarkBuf::extend`]) and consumes it with [`MarkBuf::advance_unparsed`].
/// * *Retained* bytes before `unparsed()` are kept only while something—
///   typically a depacketizer holding a partial frame—has marked them. They're
///   reclaimed lazily, when the caller next asks for spare capacity.
///
/// # Retention
///
/// Space is reclaimed only up to the *oldest* mark, so one long-retained
/// mark keeps everything received after it, and the buffer grows to hold it.
/// This matters when several streams share a buffer, as all of an RTSP
/// session's interleaved (TCP) streams do: a depacketizer holding a frame for
/// a long time, such as one accumulating ([`crate::codec::Accumulate::Yes`])
/// a frame on a stream whose packets have stalled, grows the buffer by
/// every other stream's data received in the meantime. (UDP streams each have
/// their own buffer.) Depacketizers release their marks when a frame ends or
/// is abandoned, and when they're dropped.
///
/// [`MarkBuf::set_max_retained`] bounds this. When reclaiming space finds more
/// than that many bytes retained, it discards the oldest anyway and *revokes*
/// the marks that pinned them. A depacketizer notices on its next packet,
/// abandoning its frame with [`crate::codec::LossReason::Evicted`].
///
/// # Contract
///
/// Depacketizers only mark bytes which the caller has already parsed: marks
/// are never beyond `unparsed()`. This guarantees reclaiming space never
/// discards unparsed data. The caller upholds it simply by advancing
/// `unparsed()` past a packet (as with [`MarkBuf::advance_unparsed`]) before
/// constructing a [`crate::rtp::ReceivedPacketRef`] to it;
/// [`crate::rtp::ReceivedPacketRef::new`] panics otherwise.
#[derive(Debug)]
pub struct MarkBuf {
    ring: RingBuf,
    registry: Arc<MarkRegistry>,
    unparsed: u64,

    /// See [`MarkBuf::set_max_retained`].
    max_retained: u64,
}

impl MarkBuf {
    /// Creates a new buffer with at least `capacity` bytes.
    ///
    /// The buffer grows as needed; see [`MarkBuf::spare_capacity`].
    pub fn new(capacity: usize) -> Self {
        Self {
            ring: RingBuf::new(capacity),
            registry: MarkRegistry::new(),
            unparsed: 0,
            max_retained: u64::MAX,
        }
    }

    /// Limits the bytes retained before [`MarkBuf::unparsed`] for marks.
    ///
    /// When reclaiming space (as [`MarkBuf::spare_capacity`] and
    /// [`MarkBuf::extend`] do), any bytes more than `max_retained` before
    /// `unparsed()` are discarded even if marked, and the marks that pinned
    /// them are revoked. Depacketizers holding a revoked mark abandon their
    /// in-progress frame on their next packet, reporting
    /// [`crate::codec::LossReason::Evicted`].
    ///
    /// Unparsed bytes never count toward or are discarded by this limit; the
    /// buffer still grows as needed to hold them.
    ///
    /// There's no limit by default.
    pub fn set_max_retained(&mut self, max_retained: usize) {
        self.max_retained = to_u64(max_retained);
    }

    /// Returns the stream position of the first unparsed byte.
    #[inline]
    pub fn unparsed(&self) -> u64 {
        self.unparsed
    }

    /// Returns the stream position one past the last buffered byte.
    #[inline]
    pub fn end(&self) -> u64 {
        self.ring.end()
    }

    /// Returns the number of unparsed bytes.
    #[inline]
    pub fn unparsed_len(&self) -> usize {
        (self.ring.end() - self.unparsed) as usize
    }

    /// Returns the unparsed bytes.
    pub fn unparsed_split(&self) -> Split<'_> {
        let len = self.unparsed_len();
        if len == 0 {
            return Split::new(&[], &[]);
        }
        self.ring.split(self.unparsed, len)
    }

    /// Creates a new mark at the current unparsed position.
    #[allow(dead_code)]
    pub(crate) fn add_mark(&self) -> Mark {
        self.add_mark_at(self.unparsed)
    }

    /// Creates a new mark at an arbitrary valid position.
    ///
    /// `pos` must be in `[start, unparsed]`: the data at `pos` must still be in
    /// the buffer, and must already have been parsed out of it. See the
    /// invariant documented on [`MarkBuf`]; this is the sole chokepoint for
    /// creating marks, so asserting here enforces it for all of them.
    pub(crate) fn add_mark_at(&self, pos: u64) -> Mark {
        assert!(
            pos >= self.ring.start() && pos <= self.unparsed,
            "add_mark_at({pos}): must be within [{}, {}]",
            self.ring.start(),
            self.unparsed,
        );
        self.registry.add(pos);
        Mark {
            pos,
            registry: Arc::clone(&self.registry),
        }
    }

    /// Returns the current capacity, which is always a power of two.
    #[cfg(all(test, any(feature = "h264", feature = "h265", feature = "tokio")))]
    pub(crate) fn capacity(&self) -> usize {
        self.ring.capacity()
    }

    /// Returns the stream position of the oldest byte still in the buffer.
    #[inline]
    pub(crate) fn start(&self) -> u64 {
        self.ring.start()
    }

    /// Returns bytes at stream positions `[pos, pos+len)`.
    ///
    /// # Panics
    ///
    /// Panics if the range is not within `[start(), end())`.
    #[inline]
    pub fn split(&self, pos: u64, len: usize) -> Split<'_> {
        self.ring.split(pos, len)
    }

    /// Marks bytes before `new_unparsed` as parsed.
    ///
    /// Does **not** reclaim ring buffer space; that happens lazily in
    /// [`spare_capacity`](Self::spare_capacity). This ensures that data
    /// between the old and new unparsed positions (e.g. message bodies)
    /// remains accessible until the next buffer fill.
    ///
    /// # Panics
    ///
    /// Panics unless `unparsed <= new_unparsed <= end`.
    pub fn advance_unparsed(&mut self, new_unparsed: u64) {
        assert!(
            self.unparsed <= new_unparsed && new_unparsed <= self.ring.end(),
            "advance_unparsed({new_unparsed}): must be within [{}, {}]",
            self.unparsed,
            self.ring.end(),
        );
        self.unparsed = new_unparsed;
    }

    /// Returns the free space as up to two mutable slices.
    ///
    /// Ensures at least `reserve` bytes of free space, reclaiming space behind
    /// the oldest mark (or the unparsed position, if there are no marks) and
    /// growing if needed. The slices may be larger than `reserve`. If
    /// `reserve > 0`, the first slice is non-empty.
    ///
    /// After writing `n` bytes into these slices (filling the first before the
    /// second), call [`advance_end`](Self::advance_end). The slices are
    /// initialized memory, suitable for `std::io::Read` or `IoSliceMut`.
    pub fn spare_capacity(&mut self, reserve: usize) -> (&mut [u8], &mut [u8]) {
        self.reclaim();
        self.ring.spare_capacity(reserve)
    }

    /// Marks `n` additional bytes at the end as valid.
    ///
    /// Call after writing into slices returned by [`spare_capacity`](Self::spare_capacity).
    ///
    /// # Panics
    ///
    /// Panics if `n` exceeds the available space.
    pub fn advance_end(&mut self, n: usize) {
        self.ring.advance_end(n);
    }

    /// Reclaims space behind the oldest mark (or unparsed position), revoking
    /// marks beyond [`MarkBuf::set_max_retained`].
    ///
    /// Relies on the [`MarkBuf`] invariant that no mark is beyond `unparsed`,
    /// so `floor <= unparsed` and this never discards unparsed data.
    fn reclaim(&mut self) {
        let mut floor = self.registry.earliest().unwrap_or(self.unparsed);
        debug_assert!(floor <= self.unparsed);
        let min_floor = self.unparsed.saturating_sub(self.max_retained);
        if floor < min_floor {
            let n = self.registry.revoke_below(min_floor);
            tracing::debug!(
                "revoking {n} mark(s) retaining {} bytes; limit is {}",
                self.unparsed - floor,
                self.max_retained,
            );
            // Discard only what's beyond the limit, so the holder of a
            // revoked mark can still mark data after `min_floor` before the
            // next reclaim.
            floor = min_floor;
        }
        self.ring.advance_to(floor);
    }

    /// Appends `data` to the buffer, growing if necessary.
    ///
    /// This is a convenience for callers which already have the data in hand;
    /// [`spare_capacity`](Self::spare_capacity) avoids an extra copy when
    /// reading from a socket or file.
    pub fn extend(&mut self, data: &[u8]) {
        self.reclaim();
        self.ring.extend(data);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ring_basic() {
        let mut buf = RingBuf::new(8);
        assert_eq!(buf.capacity(), 8);
        assert!(buf.is_empty());

        buf.extend(b"hello");
        assert_eq!(buf.len(), 5);
        assert_eq!(buf.split(0, 5).slices(), (&b"hello"[..], &b""[..]));

        buf.advance_to(3);
        assert_eq!(buf.start(), 3);
        assert_eq!(buf.len(), 2);
        assert_eq!(buf.split(3, 2).slices(), (&b"lo"[..], &b""[..]));
    }

    #[test]
    fn ring_wrap() {
        let mut buf = RingBuf::new(8);
        buf.extend(b"abcdefgh");
        assert_eq!(buf.available(), 0);
        buf.advance_to(6);
        assert_eq!(buf.available(), 6);
        buf.extend(b"ijkl");
        assert_eq!(buf.len(), 6);
        assert_eq!(buf.split(6, 6).slices(), (&b"gh"[..], &b"ijkl"[..]));
    }

    #[test]
    fn ring_realloc() {
        let mut buf = RingBuf::new(4);
        buf.extend(b"ab");
        buf.advance_to(1);
        buf.extend(b"cde");
        assert_eq!(buf.len(), 4);
        assert_eq!(buf.available(), 0);

        buf.extend(b"fg");
        assert!(buf.capacity() >= 8);
        assert_eq!(buf.len(), 6);
        let (s1, s2) = buf.split(1, 6).slices();
        let mut all = Vec::new();
        all.extend_from_slice(s1);
        all.extend_from_slice(s2);
        assert_eq!(&all, b"bcdefg");
    }

    /// Regression test: a realloc while the data wraps the old ring *and*
    /// `start` has wrapped an odd number of times. `start`'s index within the
    /// new ring is then `old_index + old_size`, so the data still wraps in the
    /// new ring and a naive single-shot copy runs off the end.
    #[test]
    fn ring_realloc_wrapped_odd_parity() {
        let mut buf = RingBuf::new(8);
        buf.extend(b"abcdefgh");
        buf.advance_to(8);
        buf.extend(b"ABCDEFGH");
        buf.advance_to(11); // start=11: index 3, an odd number of wraps.
        buf.extend(b"xyz"); // start=11, end=19, len=8 (full, and wrapped).
        assert_eq!(buf.len(), 8);
        assert_eq!(buf.available(), 0);

        buf.extend(b"!"); // forces the realloc.
        assert_eq!(buf.len(), 9);
        let (s1, s2) = buf.split(11, 9).slices();
        let mut all = Vec::new();
        all.extend_from_slice(s1);
        all.extend_from_slice(s2);
        assert_eq!(&all, b"DEFGHxyz!");
    }

    /// Forces a realloc from every reachable `(start position, data length)`
    /// state, covering all start indices and wrap parities.
    #[test]
    fn ring_realloc_from_every_state() {
        const CAP: usize = 8;
        for start in 0..(4 * CAP as u64) {
            for len in 1..=CAP {
                let mut buf = RingBuf::new(CAP);

                // Churn `start` bytes through the ring without growing it, so
                // `start` lands at the intended index and number of wraps.
                let mut pos = 0u64;
                while pos < start {
                    let n = ((start - pos) as usize).min(CAP);
                    buf.extend(&vec![0u8; n]);
                    pos += n as u64;
                    buf.advance_to(pos);
                }
                assert_eq!(buf.capacity(), CAP);

                let data: Vec<u8> = (0..len).map(|i| (start as usize + i) as u8).collect();
                buf.extend(&data);
                let more: Vec<u8> = (0..CAP).map(|i| (i as u8) | 0x80).collect();
                buf.extend(&more); // forces the realloc
                assert!(buf.capacity() > CAP, "start={start} len={len}");

                let want: Vec<u8> = data.iter().chain(more.iter()).copied().collect();
                let (s1, s2) = buf.split(start, want.len()).slices();
                let got: Vec<u8> = s1.iter().chain(s2.iter()).copied().collect();
                assert_eq!(got, want, "start={start} len={len}");
            }
        }
    }

    /// `spare_capacity` must report no room when the ring is exactly full and
    /// nothing more was reserved; `start_i == end_i` is otherwise ambiguous
    /// with the empty case.
    #[test]
    fn spare_capacity_when_full() {
        let mut buf = RingBuf::new(8);
        buf.extend(b"abcdefgh");
        assert_eq!(buf.available(), 0);
        let (s1, s2) = buf.spare_capacity(0);
        assert_eq!((s1.len(), s2.len()), (0, 0));
    }

    #[test]
    fn spare_capacity_and_advance_end() {
        let mut buf = RingBuf::new(8);
        let (first, _) = buf.spare_capacity(5);
        first[..5].copy_from_slice(b"hello");
        buf.advance_end(5);
        assert_eq!(buf.len(), 5);
        assert_eq!(buf.data_split().slices(), (&b"hello"[..], &b""[..]));
    }

    #[test]
    fn data_split_empty() {
        let buf = RingBuf::new(8);
        assert_eq!(buf.data_split().slices(), (&b""[..], &b""[..]));
    }

    /// Verify `spare_capacity` returns enough space even when the buffer is
    /// empty but the internal cursor has wrapped past the end of the
    /// underlying array.
    #[test]
    fn spare_capacity_after_wrap() {
        let mut buf = RingBuf::new(8); // allocates 8 bytes

        // Fill the buffer almost completely, then consume everything,
        // leaving end near the end of the underlying array.
        let (s1, _) = buf.spare_capacity(7);
        s1[..7].copy_from_slice(b"abcdefg");
        buf.advance_end(7);
        buf.advance_to(buf.end()); // consume all data; buffer is now empty

        // end is at index 7. Requesting more bytes than the remaining
        // space (8 - 7 = 1) must still work because the buffer is empty
        // and the whole ring is available.
        let (s1, s2) = buf.spare_capacity(5);
        assert!(
            s1.len() + s2.len() >= 5,
            "s1.len()={}, s2.len()={}",
            s1.len(),
            s2.len(),
        );
    }

    // -----------------------------------------------------------------------
    // Mark / MarkBuf tests
    // -----------------------------------------------------------------------

    #[test]
    fn mark_raii() {
        let mut buf = MarkBuf::new(16);
        buf.extend(b"abcdefgh");
        buf.advance_unparsed(4);

        let mark = buf.add_mark(); // pins pos=4
        assert_eq!(mark.pos(), 4);

        buf.advance_unparsed(8);
        // Mark keeps data from pos 4 accessible.
        assert_eq!(buf.split(4, 4).slices(), (&b"efgh"[..], &b""[..]));

        // Drop mark → should auto-release.
        drop(mark);
        // After drop, buffer can reclaim space on next extend.
        buf.extend(b"more");
        // Data from pos 4 might be overwritten now (buffer is free to reclaim).
    }

    #[test]
    fn mark_multiple() {
        let mut buf = MarkBuf::new(16);
        buf.extend(b"0123456789");
        buf.advance_unparsed(2);

        let mark1 = buf.add_mark(); // pos=2
        buf.advance_unparsed(5);
        let mark2 = buf.add_mark(); // pos=5

        // Both marks pin their data.
        assert_eq!(buf.split(2, 3).slices(), (&b"234"[..], &b""[..]));
        assert_eq!(buf.split(5, 5).slices(), (&b"56789"[..], &b""[..]));

        // Dropping mark1 allows reclaim up to mark2.
        drop(mark1);
        buf.extend(b""); // trigger reclaim

        // mark2 still works.
        assert_eq!(buf.split(5, 5).slices(), (&b"56789"[..], &b""[..]));

        drop(mark2);
    }

    #[test]
    fn mark_move_forward() {
        let mut buf = MarkBuf::new(16);
        buf.extend(b"0123456789");
        buf.advance_unparsed(8);
        let mut a = buf.add_mark_at(2);
        let b = buf.add_mark_at(4);

        // Moving `a` past `b` leaves `b` pinning its data.
        a.move_forward(6);
        assert_eq!(a.pos(), 6);
        buf.extend(b"");
        assert_eq!(buf.start(), 4);
        drop(b);
        buf.extend(b"");
        assert_eq!(buf.start(), 6);
        a.move_forward(6);
        drop(a);
        buf.extend(b"");
        assert_eq!(buf.start(), 8);
    }

    #[test]
    fn mark_release_order() {
        let mut buf = MarkBuf::new(8);
        buf.extend(b"abcdef");
        buf.advance_unparsed(2);
        let mark1 = buf.add_mark(); // pos=2

        buf.advance_unparsed(4);
        let mark2 = buf.add_mark(); // pos=4

        buf.advance_unparsed(6);
        let mark3 = buf.add_mark(); // pos=6

        // Release middle mark first.
        drop(mark2);
        // ring start still pinned to mark1's pos=2.
        assert_eq!(buf.split(2, 4).slices(), (&b"cdef"[..], &b""[..]));

        // Release first mark.
        drop(mark1);
        // Now ring can advance to mark3's pos=6 on next operation.

        // Release last mark.
        drop(mark3);
    }

    #[test]
    fn unparsed_split() {
        let mut buf = MarkBuf::new(16);
        buf.extend(b"hello world");
        assert_eq!(buf.unparsed_len(), 11);
        assert_eq!(
            buf.unparsed_split().slices(),
            (&b"hello world"[..], &b""[..])
        );

        buf.advance_unparsed(6);
        assert_eq!(buf.unparsed_len(), 5);
        assert_eq!(buf.unparsed_split().slices(), (&b"world"[..], &b""[..]));
    }

    /// Bytes beyond `max_retained` are discarded at the next fill, revoking
    /// the marks that pinned them but no others.
    #[test]
    fn max_retained_revokes_old_marks() {
        let mut buf = MarkBuf::new(16);
        buf.set_max_retained(8);
        buf.extend(b"0123456789");
        buf.advance_unparsed(1);
        let old = buf.add_mark_at(0);
        buf.advance_unparsed(6);
        let young = buf.add_mark_at(4);

        // 6 bytes retained: within the limit.
        buf.extend(b"");
        assert!(!old.is_revoked());
        assert_eq!(buf.start(), 0);

        // 10 retained: discard to 2 before `unparsed`, revoking `old` only.
        buf.advance_unparsed(10);
        buf.extend(b"abc");
        assert!(old.is_revoked());
        assert!(!young.is_revoked());
        assert_eq!(buf.start(), 2);
        assert_eq!(buf.split(2, 8).slices(), (&b"23456789"[..], &b""[..]));

        // The next fill reclaims up to `young`.
        buf.extend(b"");
        assert_eq!(buf.start(), 4);

        // A mark added after revocation, at a position before `revoked_below`
        // can't exist, so dropping in any order works.
        drop(young);
        drop(old);
        let m = buf.add_mark();
        assert!(!m.is_revoked());
    }

    /// Unparsed bytes are never discarded, even past `max_retained`.
    #[test]
    fn max_retained_keeps_unparsed() {
        let mut buf = MarkBuf::new(16);
        buf.set_max_retained(2);
        buf.extend(b"0123456789");
        let m = buf.add_mark_at(0);
        buf.extend(b"abc");
        assert!(!m.is_revoked());
        assert_eq!(buf.unparsed_len(), 13);
        buf.advance_unparsed(8);
        buf.extend(b"");
        // It discards only what's beyond the limit...
        assert!(m.is_revoked());
        assert_eq!(buf.start(), 6);
        assert_eq!(buf.unparsed_len(), 5);

        // ...then, with no marks remaining, all parsed bytes at the next fill.
        buf.extend(b"");
        assert_eq!(buf.start(), 8);
    }

    /// Mimics the TCP read path: repeated `spare_capacity`/`advance_end`/
    /// `advance_unparsed` while a mark pins a long-lived frame, forcing the
    /// ring to grow with the data wrapped at a range of start positions.
    #[test]
    fn mark_buf_growth_like_tcp_reads() {
        // Vary the round the mark is taken on so the realloc happens at many
        // different `(start index, wrap parity)` combinations.
        for mark_round in 0..40u64 {
            const READ: usize = 4096;
            let mut buf = MarkBuf::new(64 * 1024);
            let mut mark = None;
            let mut model = Vec::new();
            let mut mark_pos = 0;
            for round in 0..48u64 {
                let pos = buf.end();
                let (s1, s2) = buf.spare_capacity(READ);
                assert!(s1.len() + s2.len() >= READ);
                let mid = READ.min(s1.len());
                // Fill with a position-derived pattern so misplaced bytes show.
                for (i, b) in s1[..mid].iter_mut().enumerate() {
                    *b = (pos + i as u64) as u8;
                }
                for (i, b) in s2[..READ - mid].iter_mut().enumerate() {
                    *b = (pos + (mid + i) as u64) as u8;
                }
                buf.advance_end(READ);
                buf.advance_unparsed(buf.end());
                if round == mark_round {
                    mark_pos = pos;
                    mark = Some(buf.add_mark_at(pos));
                    model.clear();
                }
                if round >= mark_round {
                    model.extend((pos..pos + READ as u64).map(|p| p as u8));
                }
            }
            // Everything from the mark onward must still read back intact.
            let (s1, s2) = buf.split(mark_pos, model.len()).slices();
            let got: Vec<u8> = s1.iter().chain(s2.iter()).copied().collect();
            assert_eq!(got, model, "mark_round={mark_round}");
            drop(mark);
        }
    }
}
