use super::{Advice, Pool};
use std::alloc::{Layout, alloc_zeroed, dealloc, handle_alloc_error};
use std::ptr::NonNull;

pub(super) const FILL_SEEN: u8 = 0;
pub(super) const FILL_NEW: u8 = 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Slot(u64);

impl Slot {
    pub(super) const EMPTY: Slot = Slot(0);

    #[inline(always)]
    fn shard(self) -> usize {
        (self.0 >> 32) as usize
    }

    #[inline(always)]
    fn position(self) -> usize {
        (self.0 as u32) as usize
    }
}

const ZERO_SLOT: Slot = Slot(u64::MAX);

const LANES: usize = 8;
const MULTIPLIER: u64 = 0x9e37_79b9_7f4a_7c15;
const MINIMUM_BUCKETS: usize = 2;
// A shard grows to a huge page of fingerprints and then splits, so growing the table never holds
// more than a few shards' worth of memory twice.
const SHARD_BUCKETS: usize = HUGE_PAGE / size_of::<Bucket>();
const HUGE_PAGE: usize = 1 << 21;
// Past this many bits of hash prefix, fingerprints that crowd one shard grow it instead.
const MAXIMUM_DEPTH: u32 = 20;
const PAGE: usize = 4096;
const FILL_PART: usize = 2048;
pub(super) const FILL_PREFETCH: usize = 8;
const MAXIMUM_GROUPS: usize = 1 << 12;
// The directory at its deepest beside the one it replaces, and the smallest shards of every group.
#[cfg(not(target_arch = "wasm32"))]
const FILL_SLACK: usize = 8 << 20;
const NO_GROUP: u16 = u16::MAX;

#[derive(Clone, Copy)]
#[repr(C, align(64))]
struct Bucket([u64; LANES]);

// Zeroed memory from the allocator, aligned to a huge page once it spans one.
struct Slab<T> {
    pointer: NonNull<T>,
    length: usize,
}

// SAFETY: a slab owns its memory as a `Box<[T]>` would.
unsafe impl<T: Send> Send for Slab<T> {}
// SAFETY: a slab owns its memory as a `Box<[T]>` would.
unsafe impl<T: Sync> Sync for Slab<T> {}

impl<T> Slab<T> {
    fn layout(length: usize) -> Layout {
        let layout = Layout::array::<T>(length).expect("a table that fits in memory");
        if layout.size() >= HUGE_PAGE {
            layout.align_to(HUGE_PAGE).expect("a huge page alignment")
        } else {
            layout
        }
    }

    fn empty() -> Self {
        Self {
            pointer: NonNull::dangling(),
            length: 0,
        }
    }
}

impl<T: Copy> Slab<T> {
    // Every `T` the slab holds must be valid as all zero bytes.
    fn zeroed(length: usize, advice: Option<Advice>) -> Self {
        if length == 0 {
            return Self::empty();
        }
        let layout = Self::layout(length);
        // SAFETY: the layout has a nonzero size, as `T` isn't zero-sized.
        let pointer = unsafe { alloc_zeroed(layout) }.cast::<T>();
        let Some(pointer) = NonNull::new(pointer) else {
            handle_alloc_error(layout)
        };
        let slab = Self { pointer, length };
        if let Some(advice) = advice
            && layout.size() >= HUGE_PAGE
        {
            advice(slab.pointer.as_ptr().cast(), layout.size());
        }
        // Writes a 0 in each page the allocator gave as zeros, which the kernel backs with no
        // memory until it is touched. A page first read is the kernel's one page of zeros, and the
        // write that follows must replace it under every thread's eyes: a second fault, and a
        // flush of the page's mapping on every core. A page first written is the table's own
        // from the start, and a huge one where advised.
        for offset in (0..layout.size()).step_by(PAGE) {
            // SAFETY: the offset lies inside the allocation, which no one else sees yet.
            unsafe { slab.pointer.cast::<u8>().add(offset).write_volatile(0) };
        }
        slab
    }
}

impl<T> std::ops::Deref for Slab<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        // SAFETY: the slab owns `length` initialized values at `pointer`.
        unsafe { std::slice::from_raw_parts(self.pointer.as_ptr(), self.length) }
    }
}

impl<T> std::ops::DerefMut for Slab<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        // SAFETY: the slab owns `length` initialized values at `pointer`, borrowed uniquely.
        unsafe { std::slice::from_raw_parts_mut(self.pointer.as_ptr(), self.length) }
    }
}

impl<T> Drop for Slab<T> {
    fn drop(&mut self) {
        if self.length == 0 {
            return;
        }
        // SAFETY: the slab allocated its pointer with this layout.
        unsafe { dealloc(self.pointer.as_ptr().cast(), Self::layout(self.length)) }
    }
}

#[inline(always)]
pub(super) fn prefetch<T>(value: &T) {
    let address: *const T = value;
    #[cfg(target_arch = "x86_64")]
    // SAFETY: a prefetch is a hint to the cache. It reads nothing the program sees and never
    // faults, and the address is that of a live value.
    unsafe {
        std::arch::x86_64::_mm_prefetch::<{ std::arch::x86_64::_MM_HINT_T0 }>(address.cast());
    }
    #[cfg(not(target_arch = "x86_64"))]
    let _ = address;
}

#[inline(always)]
fn hash(fingerprint: u64) -> u64 {
    fingerprint.wrapping_mul(MULTIPLIER)
}

#[inline(always)]
fn prefix(hash: u64, bits: u32) -> usize {
    (hash >> 32 >> (32 - bits)) as usize
}

fn limit(buckets: usize) -> usize {
    buckets * LANES / 8 * 7
}

fn buckets_for(len: usize) -> usize {
    let mut buckets = MINIMUM_BUCKETS;
    while len > limit(buckets) {
        buckets *= 2;
    }
    buckets
}

// The lanes of the bucket that hold the fingerprint, then those that are empty, `LANE_BITS` bits
// each.
#[cfg(target_arch = "x86_64")]
#[inline(always)]
fn lanes(bucket: &Bucket, fingerprint: u64) -> (u32, u32) {
    use std::arch::x86_64::{
        __m128i, _mm_and_si128, _mm_cmpeq_epi32, _mm_load_si128, _mm_movemask_epi8,
        _mm_packs_epi32, _mm_set1_epi64x, _mm_setzero_si128, _mm_shuffle_epi32,
    };
    // SAFETY: SSE2 is part of x86_64, and a bucket is 64 bytes aligned to 64.
    unsafe {
        let at = bucket.0.as_ptr().cast::<__m128i>();
        let pairs = [
            _mm_load_si128(at),
            _mm_load_si128(at.add(1)),
            _mm_load_si128(at.add(2)),
            _mm_load_si128(at.add(3)),
        ];
        let mask = |value: __m128i| {
            let equal = |pair: __m128i| {
                let halves = _mm_cmpeq_epi32(pair, value);
                _mm_and_si128(halves, _mm_shuffle_epi32::<0b1011_0001>(halves))
            };
            let low = _mm_packs_epi32(equal(pairs[0]), equal(pairs[1]));
            let high = _mm_packs_epi32(equal(pairs[2]), equal(pairs[3]));
            _mm_movemask_epi8(_mm_packs_epi32(low, high)) as u32
        };
        (
            mask(_mm_set1_epi64x(fingerprint as i64)),
            mask(_mm_setzero_si128()),
        )
    }
}

#[cfg(target_arch = "x86_64")]
const LANE_BITS: u32 = 2;

#[cfg(not(target_arch = "x86_64"))]
#[inline(always)]
fn lanes(bucket: &Bucket, fingerprint: u64) -> (u32, u32) {
    let mut lanes = (0, 0);
    for (lane, &stored) in bucket.0.iter().enumerate() {
        lanes.0 |= u32::from(stored == fingerprint) << lane;
        lanes.1 |= u32::from(stored == 0) << lane;
    }
    lanes
}

#[cfg(not(target_arch = "x86_64"))]
const LANE_BITS: u32 = 1;

// Fingerprints whose hashes share their first `depth` bits, in buckets of a cache line each,
// probed from the next bits of the hash on. Each bucket fills from its first lane, and a full one
// passes on to the next, so the first empty lane a probe meets ends it.
struct Shard {
    buckets: Slab<Bucket>,
    indices: Option<Slab<[u32; LANES]>>,
    depth: u32,
    prefix: usize,
    shift: u32,
    len: usize,
}

impl Shard {
    fn new(
        buckets: usize,
        (depth, prefix): (u32, usize),
        is_indexed: bool,
        advice: Option<Advice>,
    ) -> Self {
        debug_assert!(buckets.is_power_of_two() && buckets >= MINIMUM_BUCKETS);
        Self {
            buckets: Slab::zeroed(buckets, advice),
            indices: is_indexed.then(|| Slab::zeroed(buckets, advice)),
            depth,
            prefix,
            shift: u64::BITS - buckets.trailing_zeros(),
            len: 0,
        }
    }

    fn placeholder() -> Self {
        Self {
            buckets: Slab::empty(),
            indices: None,
            depth: 0,
            prefix: 0,
            shift: 0,
            len: 0,
        }
    }

    #[inline(always)]
    fn home(&self, hash: u64) -> usize {
        ((hash << self.depth) >> self.shift) as usize
    }

    #[inline(always)]
    fn touch(&self, hash: u64) {
        let home = self.home(hash);
        prefetch(&self.buckets[home]);
        if let Some(indices) = &self.indices {
            prefetch(&indices[home]);
        }
    }

    #[inline(always)]
    fn find(&self, hash: u64, fingerprint: u64) -> Result<usize, usize> {
        let mask = self.buckets.len() - 1;
        let mut bucket = self.home(hash);
        loop {
            let (matching, empty) = lanes(&self.buckets[bucket], fingerprint);
            if matching != 0 {
                return Ok(bucket * LANES + (matching.trailing_zeros() / LANE_BITS) as usize);
            }
            if empty != 0 {
                return Err(bucket * LANES + (empty.trailing_zeros() / LANE_BITS) as usize);
            }
            bucket = (bucket + 1) & mask;
        }
    }

    #[inline(always)]
    fn put(&mut self, position: usize, fingerprint: u64, index: u32) {
        self.buckets[position / LANES].0[position % LANES] = fingerprint;
        if let Some(indices) = &mut self.indices {
            indices[position / LANES][position % LANES] = index;
        }
        self.len += 1;
    }

    fn index(&self, position: usize) -> Option<u32> {
        let indices = self.indices.as_ref()?;
        Some(indices[position / LANES][position % LANES])
    }

    fn place(&mut self, fingerprint: u64, index: u32) {
        let position = self.find(hash(fingerprint), fingerprint).unwrap_err();
        self.put(position, fingerprint, index);
    }

    fn limit(&self) -> usize {
        limit(self.buckets.len())
    }

    fn entries(&self) -> impl Iterator<Item = (u64, u32)> + '_ {
        self.buckets
            .iter()
            .enumerate()
            .flat_map(move |(bucket, lanes)| {
                lanes
                    .0
                    .iter()
                    .enumerate()
                    .filter_map(move |(lane, &stored)| {
                        let index = self
                            .indices
                            .as_ref()
                            .map_or(0, |indices| indices[bucket][lane]);
                        (stored != 0).then_some((stored, index))
                    })
            })
    }

    fn resized(&self, buckets: usize, advice: Option<Advice>) -> Shard {
        let at = (self.depth, self.prefix);
        let mut shard = Shard::new(buckets, at, self.indices.is_some(), advice);
        for (fingerprint, index) in self.entries() {
            shard.place(fingerprint, index);
        }
        shard
    }

    // The two shards one level deeper whose fingerprints this one holds: those whose hashes have a
    // 0 next, then a 1.
    fn split(&self, room: Option<usize>, advice: Option<Advice>) -> [Shard; 2] {
        let bit = u64::BITS - 1 - self.depth;
        let upper = self
            .entries()
            .filter(|&(fingerprint, _)| hash(fingerprint) >> bit & 1 == 1)
            .count();
        let lens = [self.len - upper, upper];
        let mut half = 0;
        let mut halves = lens.map(|len| {
            let buckets = room.unwrap_or_else(|| buckets_for(len * 2).min(SHARD_BUCKETS));
            let at = (self.depth + 1, self.prefix * 2 + half);
            half += 1;
            Shard::new(
                buckets.max(buckets_for(len)),
                at,
                self.indices.is_some(),
                advice,
            )
        });
        for (fingerprint, index) in self.entries() {
            halves[(hash(fingerprint) >> bit & 1) as usize].place(fingerprint, index);
        }
        halves
    }

    fn clear(&mut self) {
        self.buckets.fill(Bucket([0; LANES]));
        self.len = 0;
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn bytes(&self) -> usize {
        self.buckets.len() * size_of::<Bucket>()
            + self
                .indices
                .as_ref()
                .map_or(0, |indices| indices.len() * size_of::<[u32; LANES]>())
    }
}

// The fingerprints of the states a search found, in shards of up to a huge page each that grow
// and split on their own (extendible hashing): the directory maps the first bits of a hash to the
// shard that holds the fingerprints whose hashes start with them.
pub(super) struct FingerprintSet {
    directory: Vec<u32>,
    bits: u32,
    shards: Vec<Shard>,
    pub(super) len: usize,
    pub(super) zero: Option<u32>,
    is_indexed: bool,
    advice: Option<Advice>,
}

#[inline(always)]
fn slot(shard: usize, position: usize) -> Slot {
    debug_assert!(u32::try_from(shard).is_ok() && u32::try_from(position).is_ok());
    Slot(((shard as u64) << 32) | (position as u64))
}

impl FingerprintSet {
    pub(super) const INITIAL_CAPACITY: usize = 1 << 12;

    #[cfg(any(test, target_arch = "wasm32"))]
    pub(super) fn new(is_indexed: bool, advice: Option<Advice>) -> FingerprintSet {
        Self::with_capacity(is_indexed, advice, Self::INITIAL_CAPACITY)
    }

    pub(super) fn with_capacity(is_indexed: bool, advice: Option<Advice>, capacity: usize) -> Self {
        let buckets = (capacity / LANES)
            .next_power_of_two()
            .clamp(MINIMUM_BUCKETS, SHARD_BUCKETS);
        FingerprintSet {
            directory: vec![0],
            bits: 0,
            shards: vec![Shard::new(buckets, (0, 0), is_indexed, advice)],
            len: 0,
            zero: None,
            is_indexed,
            advice,
        }
    }

    #[inline(always)]
    fn shard_of(&self, hash: u64) -> usize {
        self.directory[prefix(hash, self.bits)] as usize
    }

    #[inline(always)]
    pub(super) fn touch(&self, fingerprint: u64) {
        let hash = hash(fingerprint);
        self.shards[self.shard_of(hash)].touch(hash);
    }

    #[inline(always)]
    pub(super) fn find(&self, fingerprint: u64) -> Result<Slot, Slot> {
        if fingerprint == 0 {
            return self.zero.map_or(Err(ZERO_SLOT), |_| Ok(ZERO_SLOT));
        }
        let hash = hash(fingerprint);
        let shard = self.shard_of(hash);
        match self.shards[shard].find(hash, fingerprint) {
            Ok(position) => Ok(slot(shard, position)),
            Err(position) => Err(slot(shard, position)),
        }
    }

    pub(super) fn is_indexed(&self) -> bool {
        self.is_indexed
    }

    pub(super) fn known_index(&self, slot: Slot) -> u32 {
        if self.is_indexed { self.index(slot) } else { 0 }
    }

    pub(super) fn index(&self, slot: Slot) -> u32 {
        if slot == ZERO_SLOT
            && let Some(index) = self.zero
        {
            return index;
        }
        self.shards[slot.shard()]
            .index(slot.position())
            .expect("a search that reads its states' indices keeps them")
    }

    pub(super) fn forget_indices(&mut self) {
        self.is_indexed = false;
        for shard in &mut self.shards {
            shard.indices = None;
        }
    }

    pub(super) fn clear(&mut self) {
        for shard in &mut self.shards {
            shard.clear();
        }
        self.len = 0;
        self.zero = None;
    }

    #[cfg(not(target_arch = "wasm32"))]
    pub(super) fn reset(&mut self, capacity: usize) {
        let buckets = (capacity / LANES)
            .next_power_of_two()
            .clamp(MINIMUM_BUCKETS, SHARD_BUCKETS);
        self.directory.clear();
        self.directory.push(0);
        self.bits = 0;
        self.shards.clear();
        self.shards
            .push(Shard::new(buckets, (0, 0), self.is_indexed, self.advice));
        self.len = 0;
        self.zero = None;
    }

    #[cfg(not(target_arch = "wasm32"))]
    pub(super) fn shard_count(&self) -> usize {
        self.shards.len()
    }

    #[cfg(not(target_arch = "wasm32"))]
    pub(super) fn allocated_bytes(&self) -> usize {
        self.shards.iter().map(Shard::bytes).sum::<usize>()
            + self.directory.len() * size_of::<u32>()
    }

    // At least the bytes the table holds at any moment of a `fill` of this many fingerprints. A
    // shard made for its fingerprints has under 16/7 slots for each, and one made by a split
    // twice that, while the shard it replaces is still there: one of the first kind, one of those
    // the table holds now, or a half of one, which may have up to twice its buckets. The factor
    // counts a split shard and one of the first kind; what a larger half takes past that is covered
    // only with the bytes the table holds now and the slack, so neither can be lowered alone.
    #[cfg(not(target_arch = "wasm32"))]
    pub(super) fn fill_bytes(&self, count: usize) -> usize {
        let width = size_of::<u64>() + if self.is_indexed { size_of::<u32>() } else { 0 };
        (self.len.saturating_add(count))
            .saturating_mul(3 * 16 * width)
            .div_ceil(7)
            .saturating_add(self.allocated_bytes())
            .saturating_add(FILL_SLACK)
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[inline(always)]
    pub(super) fn would_grow(&self, slot: Slot) -> bool {
        slot != ZERO_SLOT && {
            let shard = &self.shards[slot.shard()];
            shard.len >= shard.limit()
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    pub(super) fn growth_bytes(&self, slot: Slot, fingerprint: u64) -> usize {
        let current = self.allocated_bytes();
        if slot == ZERO_SLOT {
            return current;
        }
        let shard = &self.shards[slot.shard()];
        if shard.len < shard.limit() {
            return current;
        }
        let bucket_width = size_of::<Bucket>()
            + if self.is_indexed {
                size_of::<[u32; LANES]>()
            } else {
                0
            };
        if shard.buckets.len() < SHARD_BUCKETS || shard.depth == MAXIMUM_DEPTH {
            current + shard.buckets.len() * bucket_width
        } else {
            let bit = u64::BITS - 1 - shard.depth;
            let upper = shard
                .entries()
                .filter(|&(fp, _)| hash(fp) >> bit & 1 == 1)
                .count()
                + usize::from(hash(fingerprint) >> bit & 1 == 1);
            let total = shard.len + 1;
            let lower = total - upper;
            let lower_buckets = buckets_for(lower * 2)
                .min(SHARD_BUCKETS)
                .max(buckets_for(lower));
            let upper_buckets = buckets_for(upper * 2)
                .min(SHARD_BUCKETS)
                .max(buckets_for(upper));
            let dir_growth = if shard.depth == self.bits {
                self.directory.len() * size_of::<u32>()
            } else {
                0
            };
            current - shard.bytes() + (lower_buckets + upper_buckets) * bucket_width + dir_growth
        }
    }

    pub(super) fn entries(&self) -> impl Iterator<Item = (u64, u32)> + '_ {
        self.zero
            .map(|index| (0, index))
            .into_iter()
            .chain(self.shards.iter().flat_map(Shard::entries))
    }

    pub(super) fn for_each_fingerprint(&self, mut visit: impl FnMut(u64)) {
        if self.zero.is_some() {
            visit(0);
        }
        for shard in &self.shards {
            for bucket in shard.buckets.iter() {
                for &stored in &bucket.0 {
                    if stored != 0 {
                        visit(stored);
                    }
                }
            }
        }
    }

    /// Drains every fingerprint into `partitions` buckets indexed by `fp >> shift`, dropping each
    /// shard slab as soon as it is read. Returns `by_partition[part] = Vec<Vec<u64>>` (one chunk
    /// per worker thread) so the caller can sort each partition in parallel without copying on 1w.
    pub(super) fn drain_partitioned(
        &mut self,
        partitions: usize,
        shift: u32,
        threads: usize,
    ) -> Vec<Vec<Vec<u64>>> {
        let len = self.len + usize::from(self.zero.is_some());
        let has_zero = self.zero.take().is_some();
        self.len = 0;
        let shards = std::mem::take(&mut self.shards);
        let drain_slice = |slice: Vec<Shard>, include_zero: bool, reserve: usize| {
            let mut buckets: Vec<Vec<u64>> = (0..partitions)
                .map(|_| Vec::with_capacity(reserve))
                .collect();
            if include_zero {
                buckets[0].push(0);
            }
            for shard in slice {
                for bucket in shard.buckets.iter() {
                    for &fp in &bucket.0 {
                        if fp != 0 {
                            buckets[(fp >> shift) as usize].push(fp);
                        }
                    }
                }
            }
            buckets
        };
        #[cfg(not(target_arch = "wasm32"))]
        if threads > 1 && shards.len() > 1 {
            let workers = threads.min(shards.len());
            let mut groups: Vec<Vec<Shard>> = (0..workers).map(|_| Vec::new()).collect();
            for (index, shard) in shards.into_iter().enumerate() {
                groups[index % workers].push(shard);
            }
            let reserve = (len / partitions / workers).saturating_add(16);
            let local: Vec<Vec<Vec<u64>>> = std::thread::scope(|scope| {
                let mut handles = Vec::with_capacity(workers);
                for (worker, group) in groups.into_iter().enumerate() {
                    let include_zero = has_zero && worker == 0;
                    handles.push(scope.spawn(move || drain_slice(group, include_zero, reserve)));
                }
                handles
                    .into_iter()
                    .map(|handle| handle.join().expect("partition drain thread"))
                    .collect()
            });
            let mut by_part: Vec<Vec<Vec<u64>>> = (0..partitions)
                .map(|_| Vec::with_capacity(workers))
                .collect();
            for worker_buckets in local {
                for (part, bucket) in worker_buckets.into_iter().enumerate() {
                    if !bucket.is_empty() {
                        by_part[part].push(bucket);
                    }
                }
            }
            return by_part;
        }
        let _ = threads;
        let reserve = (len / partitions)
            .saturating_add(len / partitions / 16)
            .saturating_add(16);
        let buckets = drain_slice(shards, has_zero, reserve);
        buckets
            .into_iter()
            .map(|bucket| {
                if bucket.is_empty() {
                    Vec::new()
                } else {
                    vec![bucket]
                }
            })
            .collect()
    }

    pub(super) fn insert(&mut self, slot: Slot, fingerprint: u64, index: u32) {
        if slot == ZERO_SLOT {
            self.zero = Some(index);
            return;
        }
        let id = slot.shard();
        let shard = &mut self.shards[id];
        shard.put(slot.position(), fingerprint, index);
        self.len += 1;
        if shard.len > shard.limit() {
            if shard.buckets.len() < SHARD_BUCKETS || shard.depth == MAXIMUM_DEPTH {
                *shard = shard.resized(shard.buckets.len() * 2, self.advice);
            } else {
                self.split(id, None);
            }
        }
    }

    // Splits the shard in two, the first half in its place and the second at the end, each with
    // room for this many buckets, or for twice its fingerprints, up to a huge page, where `None`.
    fn split(&mut self, id: usize, room: Option<usize>) {
        if self.shards[id].depth == self.bits {
            self.deepen();
        }
        let [lower, upper] = self.shards[id].split(room, self.advice);
        self.place_halves(id, lower, upper);
    }

    fn deepen(&mut self) {
        self.directory = (0..self.directory.len() * 2)
            .map(|at| self.directory[at / 2])
            .collect();
        self.bits += 1;
    }

    fn place_halves(&mut self, id: usize, lower: Shard, upper: Shard) {
        let span = 1 << (self.bits - upper.depth);
        let first = upper.prefix * span;
        debug_assert_eq!(self.directory[first], id as u32);
        let upper_id = self.shards.len() as u32;
        for entry in &mut self.directory[first..first + span] {
            *entry = upper_id;
        }
        self.shards[id] = lower;
        self.shards.push(upper);
    }

    // Splits each shard shallower than `bits`, and each larger than a huge page, until none is,
    // so each `bits`-bit prefix of the directory names shards no other prefix does.
    fn reshape(&mut self, bits: u32, pool: &Pool) {
        loop {
            let splitting: Vec<usize> = (0..self.shards.len())
                .filter(|&id| {
                    let shard = &self.shards[id];
                    shard.depth < bits
                        || shard.buckets.len() > SHARD_BUCKETS && shard.depth < MAXIMUM_DEPTH
                })
                .collect();
            if splitting.is_empty() {
                return;
            }
            let deepest = splitting
                .iter()
                .map(|&id| self.shards[id].depth)
                .max()
                .expect("a shard to split");
            while self.bits <= deepest {
                self.deepen();
            }
            let (shards, advice) = (&self.shards, self.advice);
            let large = splitting
                .iter()
                .filter(|&&id| shards[id].len >= FILL_PART)
                .count();
            let halves: Vec<[Shard; 2]> = if large > 1 {
                pool.run(
                    splitting
                        .iter()
                        .map(|&id| move || shards[id].split(None, advice)),
                )
            } else {
                splitting
                    .iter()
                    .map(|&id| shards[id].split(None, advice))
                    .collect()
            };
            for (id, [lower, upper]) in splitting.into_iter().zip(halves) {
                self.place_halves(id, lower, upper);
            }
        }
    }

    // Each fingerprint's status, new or seen, and, where `is_resolved` and the set is indexed, its
    // index, as inserting them one by one in order would give: the first time a fingerprint
    // comes, it's new and takes the next index from `first_index` on.
    pub(super) fn fill(
        &mut self,
        runs: &[&[u64]],
        pool: &Pool,
        first_index: u32,
        is_resolved: bool,
    ) -> (Vec<u8>, Vec<u32>) {
        let count: usize = runs.iter().map(|run| run.len()).sum();
        if count == 0 {
            return (Vec::new(), Vec::new());
        }
        let threads = pool.threads().min(count.div_ceil(FILL_PART)).max(1);
        let is_indexed = self.is_indexed;
        let is_resolved = is_resolved && is_indexed;
        if threads == 1 {
            return self.fill_in_order(runs, first_index, is_resolved);
        }
        let groups = threads.next_power_of_two().min(MAXIMUM_GROUPS);
        let group_bits = groups.trailing_zeros();
        self.reshape(group_bits, pool);
        let part_length = count.div_ceil(threads);
        let parts = split_runs(runs, part_length);

        let sorted: Vec<SortedPart> = pool.run(parts.iter().map(|part| {
            move || {
                let length: usize = part.iter().map(|run| run.len()).sum();
                let room = length / groups + length / groups / 4 + 8;
                let mut sorted = SortedPart {
                    buckets: (0..groups).map(|_| Vec::with_capacity(room)).collect(),
                    groups: Vec::with_capacity(length),
                    zeros: 0,
                };
                for &fingerprint in part.iter().flat_map(|run| run.iter()) {
                    if fingerprint == 0 {
                        sorted.groups.push(NO_GROUP);
                        sorted.zeros += 1;
                        continue;
                    }
                    let group = prefix(hash(fingerprint), group_bits);
                    sorted.buckets[group].push(fingerprint);
                    sorted.groups.push(group as u16);
                }
                sorted
            }
        }));

        let (sorted, bits, advice) = (&sorted, self.bits, self.advice);
        let directory = &self.directory[..];
        let mut guard =
            BorrowedGroups::take(&mut self.shards, &mut self.len, directory, bits, group_bits);
        let span = 1 << (bits - group_bits);
        let decided: Vec<DecidedGroup> =
            pool.run(guard.owned.iter_mut().enumerate().map(|(group, shards)| {
                move || {
                    let positions: Vec<usize> = directory[group * span..(group + 1) * span]
                        .iter()
                        .map(|id| {
                            shards
                                .binary_search_by_key(id, |&(id, _)| id)
                                .expect("a shard of the group")
                        })
                        .collect();
                    let local = |hash: u64| positions[prefix(hash, bits) - group * span];
                    let mut incoming = vec![0usize; shards.len()];
                    for sorted in sorted {
                        for &fingerprint in &sorted.buckets[group] {
                            incoming[local(hash(fingerprint))] += 1;
                        }
                    }
                    for ((_, shard), &incoming) in shards.iter_mut().zip(&incoming) {
                        let buckets = buckets_for(shard.len + incoming);
                        if buckets > shard.buckets.len() {
                            *shard = shard.resized(buckets, advice);
                        }
                    }
                    let mut decided = DecidedGroup::default();
                    for sorted in sorted {
                        let bucket = &sorted.buckets[group];
                        let mut statuses = Vec::with_capacity(bucket.len());
                        let mut slots =
                            Vec::with_capacity(if is_indexed { bucket.len() } else { 0 });
                        for (position, &fingerprint) in bucket.iter().enumerate() {
                            if let Some(&ahead) = bucket.get(position + FILL_PREFETCH) {
                                let hash = hash(ahead);
                                shards[local(hash)].1.touch(hash);
                            }
                            let hash = hash(fingerprint);
                            let at = local(hash);
                            let shard = &mut shards[at].1;
                            let (status, position) = match shard.find(hash, fingerprint) {
                                Ok(position) => (FILL_SEEN, position),
                                Err(position) => {
                                    shard.put(position, fingerprint, 0);
                                    (FILL_NEW, position)
                                }
                            };
                            statuses.push(status);
                            if is_indexed {
                                slots.push(slot(at, position));
                            }
                        }
                        decided.statuses.push(statuses);
                        decided.slots.push(slots);
                    }
                    decided
                }
            }));

        let zeros: Vec<Vec<u8>> = sorted
            .iter()
            .map(|sorted| {
                (0..sorted.zeros)
                    .map(|_| match self.zero {
                        Some(_) => FILL_SEEN,
                        None => {
                            self.zero = Some(0);
                            FILL_NEW
                        }
                    })
                    .collect()
            })
            .collect();

        let mut statuses = vec![FILL_SEEN; count];
        let (decided_ref, zeros_ref) = (&decided, &zeros);
        let gathered: Vec<GatheredPart> = pool.run(
            statuses
                .chunks_mut(part_length)
                .zip(sorted)
                .enumerate()
                .map(|(part, (statuses, sorted))| {
                    move || {
                        let mut cursors = vec![0; groups];
                        let mut zero = 0;
                        let mut gathered = GatheredPart::default();
                        if is_indexed {
                            gathered.ranks = sorted
                                .buckets
                                .iter()
                                .map(|bucket| Vec::with_capacity(bucket.len()))
                                .collect();
                        }
                        for (status, &group) in statuses.iter_mut().zip(&sorted.groups) {
                            if group == NO_GROUP {
                                *status = zeros_ref[part][zero];
                                zero += 1;
                                gathered.zero_ranks.push(gathered.new);
                            } else {
                                let group = group as usize;
                                *status = decided_ref[group].statuses[part][cursors[group]];
                                cursors[group] += 1;
                                if is_indexed {
                                    gathered.ranks[group].push(gathered.new);
                                }
                            }
                            if *status == FILL_NEW {
                                gathered.new += 1;
                            }
                        }
                        gathered
                    }
                }),
        );
        if !is_indexed {
            drop(guard);
            self.reshape(0, pool);
            return (statuses, Vec::new());
        }

        let mut next = first_index;
        let firsts: Vec<u32> = gathered
            .iter()
            .map(|gathered| {
                let first = next;
                next += gathered.new;
                first
            })
            .collect();
        let (gathered, firsts) = (&gathered, &firsts);
        let found: Vec<Vec<Vec<u32>>> =
            pool.run(guard.owned.iter_mut().zip(&decided).enumerate().map(
                |(group, (shards, decided))| {
                    move || {
                        let mut found = Vec::new();
                        for (part, (statuses, slots)) in
                            decided.statuses.iter().zip(&decided.slots).enumerate()
                        {
                            let ranks = &gathered[part].ranks[group];
                            let mut indices =
                                Vec::with_capacity(if is_resolved { slots.len() } else { 0 });
                            for (position, (&status, &slot)) in
                                statuses.iter().zip(slots).enumerate()
                            {
                                let at = slot.position();
                                let indices_of = shards[slot.shard()]
                                    .1
                                    .indices
                                    .as_mut()
                                    .expect("an indexed shard");
                                let index = &mut indices_of[at / LANES][at % LANES];
                                if status == FILL_NEW {
                                    *index = firsts[part] + ranks[position];
                                }
                                if is_resolved {
                                    indices.push(*index);
                                }
                            }
                            found.push(indices);
                        }
                        found
                    }
                },
            ));
        drop(guard);
        self.reshape(0, pool);
        let mut zero_indices: Vec<Vec<u32>> = Vec::with_capacity(firsts.len());
        for (part, statuses) in zeros.iter().enumerate() {
            let mut indices = Vec::with_capacity(statuses.len());
            for (&status, &rank) in statuses.iter().zip(&gathered[part].zero_ranks) {
                if status == FILL_NEW {
                    self.zero = Some(firsts[part] + rank);
                }
                indices.push(
                    self.zero
                        .expect("the index of the state whose fingerprint is 0"),
                );
            }
            zero_indices.push(indices);
        }
        if !is_resolved {
            return (statuses, Vec::new());
        }

        let mut resolved = vec![0; count];
        let (found, zero_indices) = (&found, &zero_indices);
        pool.run(
            resolved
                .chunks_mut(part_length)
                .zip(sorted)
                .enumerate()
                .map(|(part, (resolved, sorted))| {
                    move || {
                        let mut cursors = vec![0; groups];
                        let mut zero = 0;
                        for (index, &group) in resolved.iter_mut().zip(&sorted.groups) {
                            if group == NO_GROUP {
                                *index = zero_indices[part][zero];
                                zero += 1;
                            } else {
                                let group = group as usize;
                                *index = found[group][part][cursors[group]];
                                cursors[group] += 1;
                            }
                        }
                    }
                }),
        );
        (statuses, resolved)
    }

    fn fill_in_order(
        &mut self,
        runs: &[&[u64]],
        first_index: u32,
        is_resolved: bool,
    ) -> (Vec<u8>, Vec<u32>) {
        let count: usize = runs.iter().map(|run| run.len()).sum();
        let mut statuses = Vec::with_capacity(count);
        let mut indices = Vec::with_capacity(if is_resolved { count } else { 0 });
        let mut next = first_index;
        for &run in runs {
            for (position, &fingerprint) in run.iter().enumerate() {
                if let Some(&ahead) = run.get(position + FILL_PREFETCH) {
                    self.touch(ahead);
                }
                match self.find(fingerprint) {
                    Ok(slot) => {
                        statuses.push(FILL_SEEN);
                        if is_resolved {
                            indices.push(self.index(slot));
                        }
                    }
                    Err(slot) => {
                        self.insert(slot, fingerprint, next);
                        statuses.push(FILL_NEW);
                        if is_resolved {
                            indices.push(next);
                        }
                        next += 1;
                    }
                }
            }
        }
        (statuses, indices)
    }

    #[cfg(test)]
    pub(super) fn capacity(&self) -> usize {
        self.shards
            .iter()
            .map(|shard| shard.buckets.len() * LANES)
            .sum()
    }
}

struct BorrowedGroups<'a> {
    shards: &'a mut [Shard],
    len: &'a mut usize,
    owned: Vec<Vec<(u32, Shard)>>,
}

impl<'a> BorrowedGroups<'a> {
    fn take(
        shards: &'a mut [Shard],
        len: &'a mut usize,
        directory: &[u32],
        dir_bits: u32,
        group_bits: u32,
    ) -> Self {
        let span = 1 << (dir_bits - group_bits);
        let owned = directory
            .chunks(span)
            .map(|entries| {
                let mut ids: Vec<u32> = entries.to_vec();
                ids.sort_unstable();
                ids.dedup();
                ids.into_iter()
                    .map(|id| {
                        (
                            id,
                            std::mem::replace(&mut shards[id as usize], Shard::placeholder()),
                        )
                    })
                    .collect()
            })
            .collect();
        Self { shards, len, owned }
    }
}

impl Drop for BorrowedGroups<'_> {
    fn drop(&mut self) {
        for (id, shard) in self.owned.drain(..).flatten() {
            self.shards[id as usize] = shard;
        }
        *self.len = self.shards.iter().map(|shard| shard.len).sum();
    }
}

struct SortedPart {
    buckets: Vec<Vec<u64>>,
    groups: Vec<u16>,
    zeros: usize,
}

#[derive(Default)]
struct DecidedGroup {
    statuses: Vec<Vec<u8>>,
    slots: Vec<Vec<Slot>>,
}

#[derive(Default)]
struct GatheredPart {
    new: u32,
    ranks: Vec<Vec<u32>>,
    zero_ranks: Vec<u32>,
}

fn split_runs<'r>(runs: &[&'r [u64]], length: usize) -> Vec<Vec<&'r [u64]>> {
    let mut parts = vec![Vec::new()];
    let mut room = length;
    for &run in runs {
        let mut run = run;
        while !run.is_empty() {
            if room == 0 {
                parts.push(Vec::new());
                room = length;
            }
            let (head, tail) = run.split_at(run.len().min(room));
            parts.last_mut().expect("a part").push(head);
            room -= head.len();
            run = tail;
        }
    }
    parts
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    // The fingerprint whose hash is this.
    fn with_hash(hash: u64) -> u64 {
        let mut inverse = MULTIPLIER;
        for _ in 0..5 {
            inverse = inverse.wrapping_mul(2u64.wrapping_sub(MULTIPLIER.wrapping_mul(inverse)));
        }
        hash.wrapping_mul(inverse)
    }

    // Fingerprints whose hashes share their first 40 bits, which every table takes to one bucket.
    fn crowded(count: u64) -> Vec<u64> {
        (1..=count)
            .map(|low| with_hash(0x00ab_cdef_1234 << 24 | low))
            .collect()
    }

    fn scattered(seed: u64, count: usize, range: u64) -> Vec<u64> {
        let mut random = seed;
        (0..count)
            .map(|_| {
                random ^= random << 13;
                random ^= random >> 7;
                random ^= random << 17;
                random % range
            })
            .collect()
    }

    fn one_by_one(fingerprints: &[u64], first: u32) -> (FingerprintSet, Vec<(u8, u32)>) {
        let mut set = FingerprintSet::new(true, None);
        let mut next = first;
        let filled = fingerprints
            .iter()
            .map(|&fingerprint| match set.find(fingerprint) {
                Ok(slot) => (FILL_SEEN, set.index(slot)),
                Err(slot) => {
                    set.insert(slot, fingerprint, next);
                    next += 1;
                    (FILL_NEW, next - 1)
                }
            })
            .collect();
        (set, filled)
    }

    #[test]
    fn finds_the_lanes_that_match_and_those_that_are_empty() {
        let mut bucket = Bucket([0; LANES]);
        for (seed, fingerprint) in scattered(5, 400, 4).into_iter().zip(scattered(9, 400, 3)) {
            bucket.0[seed as usize * 2 + (fingerprint & 1) as usize] =
                [0, 42, u64::MAX, 42 << 32][fingerprint as usize % 4];
            for wanted in [0, 42, u64::MAX, 42 << 32, 42 | 1 << 32] {
                let (matching, empty) = lanes(&bucket, wanted);
                for (lane, &stored) in bucket.0.iter().enumerate() {
                    let bit = |mask: u32| mask >> (lane as u32 * LANE_BITS) & 1 == 1;
                    assert_eq!(bit(matching), stored == wanted);
                    assert_eq!(bit(empty), stored == 0);
                }
            }
        }
    }

    #[test]
    fn hashes_back_to_the_fingerprint() {
        for fingerprint in [1, 7, u64::MAX, 0x1234_5678_9abc_def0] {
            assert_eq!(with_hash(hash(fingerprint)), fingerprint);
        }
    }

    #[test]
    fn fills_a_single_partition_in_run_order() {
        let pool = Pool::new(4, 1 << 20);
        let runs: &[&[u64]] = &[&[], &[91, 0, 7], &[0, 91, 12], &[]];
        for indexed in [false, true] {
            for resolve in [false, true] {
                let mut set = FingerprintSet::new(indexed, None);
                let slot = set.find(7).unwrap_err();
                set.insert(slot, 7, 6);
                let (statuses, indices) = set.fill(runs, &pool, 7, resolve);
                assert_eq!(
                    statuses,
                    [
                        FILL_NEW, FILL_NEW, FILL_SEEN, FILL_SEEN, FILL_SEEN, FILL_NEW
                    ]
                );
                if indexed && resolve {
                    assert_eq!(indices, [7, 8, 6, 8, 7, 9]);
                } else {
                    assert!(indices.is_empty());
                }
                if indexed {
                    for (fingerprint, index) in [(7, 6), (91, 7), (0, 8), (12, 9)] {
                        assert_eq!(set.index(set.find(fingerprint).unwrap()), index);
                    }
                }
            }
        }
    }

    #[test]
    fn grows_and_splits_keeping_every_index() {
        let mut fingerprints = crowded(100);
        fingerprints.extend((1..300_000u64).map(|seed| seed.wrapping_mul(0x2545_f491_4f6c_dd1d)));
        let (set, filled) = one_by_one(&fingerprints, 0);
        assert!(filled.iter().all(|&(status, _)| status == FILL_NEW));
        assert!(set.shards.len() > 1);
        assert!(set.capacity() < fingerprints.len() * 4);
        for shard in &set.shards {
            assert!(shard.buckets.len() <= SHARD_BUCKETS && shard.len <= shard.limit());
            let first = shard.prefix << (set.bits - shard.depth);
            let span = 1 << (set.bits - shard.depth);
            let id = set.directory[first];
            assert!(
                set.directory[first..first + span]
                    .iter()
                    .all(|&at| at == id)
            );
        }
        assert_eq!(set.entries().count(), fingerprints.len());
        for (index, &fingerprint) in fingerprints.iter().enumerate() {
            assert_eq!(set.index(set.find(fingerprint).unwrap()), index as u32);
        }
    }

    #[test]
    fn fills_on_threads_what_inserting_one_by_one_adds() {
        let mut fingerprints = scattered(0x2545_f491_4f6c_dd1d, 5000, 3000);
        fingerprints.extend(crowded(30));
        fingerprints.extend(crowded(40));
        let (expected, wanted) = one_by_one(&fingerprints, 0);
        let mut set = FingerprintSet::new(false, None);
        let (scattered, crowded) = fingerprints.split_at(5000);
        let (statuses, indices) = set.fill(&[scattered, crowded], &Pool::new(4, 1 << 20), 0, true);
        assert!(indices.is_empty());
        assert_eq!(
            statuses,
            wanted.iter().map(|&(status, _)| status).collect::<Vec<_>>()
        );
        assert!(fingerprints.iter().all(|&fp| set.find(fp).is_ok()));
        assert_eq!(
            (set.len, set.zero.is_some()),
            (expected.len, expected.zero.is_some())
        );
    }

    #[test]
    fn fills_the_same_on_any_number_of_threads() {
        let fingerprints: Vec<u64> = scattered(0x1234_5678_9abc_def1, 90_000, 40_000)
            .into_iter()
            .map(|seed| (seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) & !0xff) | (seed % 3))
            .zip(scattered(7, 90_000, 50))
            .map(|(fingerprint, zero)| fingerprint * zero.min(1))
            .chain(crowded(50))
            .collect();
        assert!(fingerprints.contains(&0));
        let (expected, wanted) = one_by_one(&fingerprints, 0);
        for threads in [1, 2, 3, 5, 16, 33] {
            let pool = Pool::new(threads, 1 << 20);
            let mut set = FingerprintSet::new(true, None);
            let (first, rest) = fingerprints.split_at(70_001);
            let (second, third) = rest.split_at(1);
            let mut filled = Vec::new();
            for runs in [
                &[&first[..30_000]][..],
                &[&first[30_000..], second, &[], third],
            ] {
                let before = set.len as u32 + u32::from(set.zero.is_some());
                let (statuses, indices) = set.fill(runs, &pool, before, true);
                filled.extend(statuses.into_iter().zip(indices));
            }
            assert_eq!(filled, wanted, "{threads} threads");
            assert_eq!((set.len, set.zero), (expected.len, expected.zero));
            for &fingerprint in &fingerprints {
                let slot = set.find(fingerprint).expect("a fingerprint filled");
                let wanted = expected.find(fingerprint).expect("a fingerprint inserted");
                assert_eq!(set.index(slot), expected.index(wanted), "{fingerprint}");
            }
        }
    }

    #[test]
    fn fills_indices_as_inserting_one_by_one_would() {
        let mut fingerprints: Vec<u64> = (1..=300).collect();
        fingerprints.extend(scattered(0x9e37_79b9_7f4a_7c15, 5000, 2000));
        fingerprints.extend(crowded(3));
        let (_, wanted) = one_by_one(&fingerprints, 0);
        let (known, rest) = fingerprints.split_at(300);
        let (_, known_filled) = one_by_one(known, 0);
        let pool = Pool::new(4, 1 << 20);
        let mut set = FingerprintSet::new(true, None);
        let mut unresolved = FingerprintSet::new(true, None);
        for (index, &fingerprint) in known.iter().enumerate() {
            for set in [&mut set, &mut unresolved] {
                let slot = set.find(fingerprint).unwrap_err();
                set.insert(slot, fingerprint, index as u32);
            }
        }
        let (statuses, indices) = set.fill(&[rest], &pool, 300, true);
        let halves = rest.split_at(2500);
        let (same, none) = unresolved.fill(&[halves.0, halves.1], &pool, 300, false);
        assert_eq!(same, statuses);
        assert!(none.is_empty());
        let filled: Vec<(u8, u32)> = statuses.into_iter().zip(indices).collect();
        assert_eq!(known_filled, wanted[..300]);
        assert_eq!(filled, wanted[300..]);
        for &fingerprint in rest {
            let found = unresolved.find(fingerprint).expect("a fingerprint filled");
            let wanted = set.find(fingerprint).expect("a fingerprint filled");
            assert_eq!(unresolved.index(found), set.index(wanted), "{fingerprint}");
        }
    }

    #[test]
    fn splits_what_a_fill_grows_past_a_huge_page() {
        let fingerprints: Vec<u64> = (1..=600_000u64)
            .map(|seed| seed.wrapping_mul(0x2545_f491_4f6c_dd1d))
            .collect();
        let mut set = FingerprintSet::new(false, None);
        let pool = Pool::new(2, 1 << 20);
        let (statuses, _) = set.fill(&[&fingerprints], &pool, 0, false);
        assert!(statuses.iter().all(|&status| status == FILL_NEW));
        assert!(
            set.shards
                .iter()
                .all(|shard| shard.buckets.len() <= SHARD_BUCKETS)
        );
        assert!(set.shards.len() > 2);
        assert!(fingerprints.iter().all(|&fp| set.find(fp).is_ok()));
        set.clear();
        assert!(fingerprints.iter().all(|&fp| set.find(fp).is_err()));
        assert_eq!(set.entries().count(), 0);
    }

    #[test]
    fn advises_shards_that_grow_to_a_huge_page() {
        static ADVISED: AtomicUsize = AtomicUsize::new(0);
        fn count(address: *const u8, length: usize) {
            assert!(length >= HUGE_PAGE && (address as usize).is_multiple_of(HUGE_PAGE));
            ADVISED.fetch_add(1, Ordering::Relaxed);
        }
        let mut set = FingerprintSet::new(false, Some(count));
        let mut fingerprint = 0u64;
        while set.shards.len() == 1 {
            assert_eq!(
                ADVISED.load(Ordering::Relaxed),
                usize::from(set.shards[0].buckets.len() == SHARD_BUCKETS)
            );
            fingerprint += 1;
            let slot = set.find(fingerprint).unwrap_err();
            set.insert(slot, fingerprint, 0);
        }
        assert_eq!(ADVISED.load(Ordering::Relaxed), 3);
    }

    #[test]
    fn slot_preserves_shard_ids_past_255() {
        let encoded = slot(256, 12345);
        assert_eq!((encoded.shard(), encoded.position()), (256, 12345));
        let high = slot(100_000, (1 << 24) + 7);
        assert_eq!((high.shard(), high.position()), (100_000, (1 << 24) + 7));

        let mut set = FingerprintSet::with_capacity(true, None, 16);
        while set.shards.len() <= 256 {
            let count = set.shards.len();
            for id in 0..count {
                if set.shards.len() > 256 {
                    break;
                }
                set.split(id, Some(MINIMUM_BUCKETS));
            }
        }
        // Find a fingerprint that maps to shard >= 256 and verify insert + lookup round-trip.
        let fp = (1u64..)
            .find(|&candidate| set.shard_of(hash(candidate)) >= 256)
            .unwrap();
        let at = set.find(fp).unwrap_err();
        assert!(at.shard() >= 256);
        set.insert(at, fp, 777);
        let found = set.find(fp).expect("inserted into shard >= 256");
        assert_eq!(set.index(found), 777);
    }

    #[test]
    fn panic_during_parallel_fill_retains_existing_shards() {
        fn panic_on_advice(_address: *const u8, _length: usize) {
            panic!("advice failed");
        }
        let mut set = FingerprintSet::with_capacity(false, Some(panic_on_advice), 16);
        let initial = 0x1234_5678_9abc_def0u64;
        let at = set.find(initial).unwrap_err();
        set.insert(at, initial, 0);
        // Enough fingerprints to push a shard past HUGE_PAGE during parallel fill resize.
        let incoming: Vec<u64> = (1..=300_000u64)
            .map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15))
            .collect();
        let pool = Pool::new(2, 1 << 20);
        let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = set.fill(&[&incoming], &pool, 1, false);
        }));
        assert!(panicked.is_err());
        assert_eq!(set.len, set.entries().count());
        assert!(set.find(initial).is_ok());
    }
}
