use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hash, Hasher};

use tla_values::Id;

use crate::symmetry::IntegerHasher;

/// An empty entry, which no id is: ids count up from 0 and stop well short of it.
pub const EMPTY: Id = u32::MAX;
const GONE: Id = EMPTY - 1;

const PROBATION: u64 = 1 << 13;
const MINIMUM_HIT_RATE: f64 = 0.2;
const IDLE_LIMIT: u32 = 1 << 8;
const IDLE_COST: u32 = 4;
const REST: u32 = 15;
pub const MAXIMUM_ENTRIES: usize = 1 << 22;
const FULL_WINDOW: u64 = 1 << 16;
const FULL_MINIMUM_HITS: u64 = FULL_WINDOW / 2;
const DIRECT_SPARSITY: usize = 16;
const DIRECT_MINIMUM: usize = 1 << 16;
const DIRECT_MAXIMUM: usize = 1 << 23;

const WINDOW: u64 = 1 << 14;
const PROBE_BUDGET: u64 = 32 * WINDOW;
const CLUSTER_CAPACITY: usize = 1 << 12;

const OFFSET_BASIS: u32 = 0x811c_9dc5;

#[inline(always)]
fn fold(hash: u32, key: Id) -> u32 {
    (hash ^ key).wrapping_mul(0x0100_0193)
}

#[inline(always)]
fn hash_keys(keys: &[Id]) -> u32 {
    keys.iter().fold(OFFSET_BASIS, |hash, &key| fold(hash, key))
}

#[derive(Clone, Copy)]
struct Packed {
    key: u64,
    value: Id,
    height: u32,
}

const EMPTY_PACKED: Packed = Packed {
    key: 0,
    value: EMPTY,
    height: 0,
};

#[inline(always)]
fn pack(keys: &[Id]) -> u64 {
    match keys {
        [first] => u64::from(*first),
        [first, second] => u64::from(*first) | u64::from(*second) << 32,
        _ => unreachable!("packing more than two keys"),
    }
}

#[inline(always)]
fn mix(key: u64) -> usize {
    (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as usize
}

#[inline(always)]
fn wide_home(keys: &[Id]) -> usize {
    let hash = hash_keys(keys);
    (hash ^ (hash >> 15)) as usize
}

const FIRST: u64 = 0xffff_ffff;

/// A table of the values of one expression, keyed by the ids it reads.
pub struct MemoTable {
    width: usize,
    direct: Vec<Id>,
    direct_heights: Vec<u32>,
    packed: Vec<Packed>,
    wide: Vec<Id>,
    mask: usize,
    size: usize,
    lookups: u64,
    hits: u64,
    probes: u64,
    is_enabled: bool,
    is_kept: bool,
    is_direct: bool,
    is_clustered: bool,
    can_cluster: bool,
    largest: Id,
    maximum: usize,
    // How often its keys were lately computed for nothing, less `IDLE_COST` for each time they
    // were for a lookup, and how many lookups are to go by without them.
    idle: u32,
    rest: u32,
    full_lookups: u64,
    full_hits: u64,
    // How many recursive calls nest below each entry of a table of three keys or more whose
    // evaluation made any, by its keys (`height_key`): TLC keeps no table and evaluates the
    // expression again where it reads it, so its stack goes that much deeper there. A table of one
    // or two keys keeps the height beside the value.
    heights: HashMap<HeightKey, u32, BuildHasherDefault<IntegerHasher>>,
    // Whether each entry of a table of three keys or more ends with that height instead, as where
    // most have one.
    has_row_heights: bool,
    stored: Option<Vec<u32>>,
    floor: Id,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct HeightKey([Id; 6]);

impl Hash for HeightKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        for [low, high] in self.0.as_chunks::<2>().0 {
            state.write_u64(u64::from(*low) | u64::from(*high) << 32);
        }
    }
}

#[inline(always)]
fn height_key(keys: &[Id]) -> HeightKey {
    let mut key = [EMPTY; 6];
    key[..keys.len()].copy_from_slice(keys);
    HeightKey(key)
}

const INITIAL_CAPACITY: usize = 64;

impl MemoTable {
    pub fn new(width: usize) -> MemoTable {
        MemoTable {
            width,
            direct: if width == 1 {
                vec![EMPTY; INITIAL_CAPACITY]
            } else {
                Vec::new()
            },
            direct_heights: Vec::new(),
            packed: if width == 2 {
                vec![EMPTY_PACKED; INITIAL_CAPACITY]
            } else {
                Vec::new()
            },
            wide: if width > 2 {
                vec![EMPTY; INITIAL_CAPACITY * (width + 1)]
            } else {
                Vec::new()
            },
            mask: INITIAL_CAPACITY - 1,
            size: 0,
            lookups: 0,
            hits: 0,
            probes: 0,
            is_enabled: true,
            is_kept: false,
            is_direct: width == 1,
            is_clustered: false,
            can_cluster: width > 1,
            largest: 0,
            maximum: MAXIMUM_ENTRIES,
            idle: 0,
            rest: 0,
            full_lookups: 0,
            full_hits: 0,
            heights: HashMap::default(),
            has_row_heights: false,
            stored: None,
            floor: 0,
        }
    }

    /// A table that doesn't turn off once full, and forgets what it holds then.
    pub fn kept(width: usize) -> MemoTable {
        MemoTable {
            is_kept: true,
            ..MemoTable::new(width)
        }
    }

    /// A table most of whose entries' evaluations made recursive calls.
    pub(crate) fn deep(width: usize) -> MemoTable {
        let mut table = MemoTable::new(width);
        // Its first key is the value of a name, which many entries may share.
        table.can_cluster = false;
        if width > 2 {
            table.has_row_heights = true;
            table.wide = vec![EMPTY; INITIAL_CAPACITY * table.stride()];
        }
        table
    }

    #[inline(always)]
    fn stride(&self) -> usize {
        self.width + 1 + usize::from(self.has_row_heights)
    }

    /// Takes no more than `maximum` entries from now on.
    pub fn limit(&mut self, maximum: usize) {
        self.maximum = maximum;
    }

    pub(crate) fn maximum(&self) -> usize {
        self.maximum
    }

    #[inline]
    pub(crate) fn shorten(&mut self, maximum: usize) {
        self.maximum = self.maximum.min(maximum);
    }

    pub fn width(&self) -> usize {
        self.width
    }

    pub fn is_enabled(&self) -> bool {
        self.is_enabled
    }

    pub fn size(&self) -> usize {
        self.size
    }

    pub fn lookups(&self) -> u64 {
        self.lookups
    }

    pub fn hits(&self) -> u64 {
        self.hits
    }

    fn capacity(&self) -> usize {
        self.mask + 1
    }

    fn grow(&mut self) {
        let capacity = self.capacity() * 2;
        self.is_clustered = self.can_cluster && capacity >= CLUSTER_CAPACITY;
        self.rehash(capacity);
    }

    fn rehash(&mut self, capacity: usize) {
        self.stored = None;
        self.probes = 0;
        self.mask = capacity - 1;
        if self.width <= 2 {
            let old = std::mem::replace(&mut self.packed, vec![EMPTY_PACKED; capacity]);
            for entry in old.into_iter().filter(|entry| entry.value != EMPTY) {
                let slot = self.free_packed(entry.key);
                self.packed[slot] = entry;
            }
            return;
        }
        let stride = self.stride();
        let old = std::mem::replace(&mut self.wide, vec![EMPTY; capacity * stride]);
        for row in old.chunks_exact(stride).filter(|row| row[0] != EMPTY) {
            let slot = self.free_wide(&row[1..=self.width]);
            self.wide[slot * stride..(slot + 1) * stride].copy_from_slice(row);
        }
    }

    #[inline(always)]
    fn packed_home(&self, key: u64) -> usize {
        mix(if self.is_clustered { key & FIRST } else { key }) & self.mask
    }

    #[inline(always)]
    fn wide_home(&self, keys: &[Id]) -> usize {
        if self.is_clustered {
            mix(u64::from(keys[0])) & self.mask
        } else {
            wide_home(keys) & self.mask
        }
    }

    #[inline(always)]
    fn review(&mut self) {
        if self.probes > PROBE_BUDGET {
            self.scatter();
        }
        if self.lookups.is_multiple_of(WINDOW) {
            self.probes = 0;
        }
    }

    #[cold]
    fn scatter(&mut self) {
        self.is_clustered = false;
        self.can_cluster = false;
        self.rehash(self.capacity());
    }

    fn free_packed(&self, key: u64) -> usize {
        let mut slot = self.packed_home(key);
        while self.packed[slot].value != EMPTY {
            slot = (slot + 1) & self.mask;
        }
        slot
    }

    fn free_wide(&self, keys: &[Id]) -> usize {
        let stride = self.stride();
        let mut slot = self.wide_home(keys);
        while self.wide[slot * stride] != EMPTY {
            slot = (slot + 1) & self.mask;
        }
        slot
    }

    fn reserve_direct(&mut self, id: Id) {
        let capacity = (2 * self.direct.len()).max(id as usize + 1);
        if capacity <= DIRECT_MAXIMUM && capacity <= DIRECT_SPARSITY * self.size + DIRECT_MINIMUM {
            self.direct.resize(capacity, EMPTY);
            return;
        }
        let direct = std::mem::take(&mut self.direct);
        let heights = std::mem::take(&mut self.direct_heights);
        self.stored = None;
        self.is_direct = false;
        self.size = 0;
        self.mask = INITIAL_CAPACITY - 1;
        self.packed = vec![EMPTY_PACKED; INITIAL_CAPACITY];
        for (key, &value) in direct.iter().enumerate() {
            if value != EMPTY {
                let height = heights.get(key).copied().unwrap_or(0);
                self.store(&[key as Id], value, height);
            }
        }
    }

    #[inline(always)]
    fn open(&mut self) -> bool {
        self.lookups += 1;
        if self.lookups == PROBATION {
            self.end_probation();
        }
        self.is_enabled
    }

    /// Takes back the last lookup, which found nothing, where that is an answer too: only what the
    /// table keeps then counts against it.
    pub(crate) fn uncount_miss(&mut self) {
        self.lookups -= 1;
    }

    /// Whether to do without the table this once, as its keys were mostly computed for nothing.
    #[inline(always)]
    pub(crate) fn is_resting(&mut self) -> bool {
        let is_resting = self.rest > 0;
        self.rest -= u32::from(is_resting);
        is_resting
    }

    /// Notes that its keys were computed for nothing, as one can't be a key. A table that this
    /// mostly happens to is tried only now and then.
    pub(crate) fn note_idle(&mut self) {
        self.idle = (self.idle + 1).min(IDLE_LIMIT);
        if self.idle == IDLE_LIMIT {
            self.rest = REST;
        }
    }

    #[inline(always)]
    pub(crate) fn note_keyed(&mut self) {
        if self.idle != 0 {
            self.idle = self.idle.min(IDLE_LIMIT / 2).saturating_sub(IDLE_COST);
        }
    }

    #[cold]
    fn end_probation(&mut self) {
        if (self.hits as f64) < self.lookups as f64 * MINIMUM_HIT_RATE {
            self.turn_off();
        }
    }

    fn turn_off(&mut self) {
        self.is_enabled = false;
        self.stored = None;
        self.heights = HashMap::default();
        self.direct = Vec::new();
        self.direct_heights = Vec::new();
        self.packed = Vec::new();
        self.wide = Vec::new();
    }

    #[inline(always)]
    fn review_full(&mut self, is_hit: bool) {
        if self.is_kept || self.size < self.maximum {
            return;
        }
        self.full_lookups += 1;
        self.full_hits += u64::from(is_hit);
        if self.full_lookups == FULL_WINDOW {
            if self.full_hits < FULL_MINIMUM_HITS {
                self.turn_off();
            }
            self.full_lookups = 0;
            self.full_hits = 0;
        }
    }

    fn has_room(&mut self) -> bool {
        if self.is_kept && self.size >= self.maximum {
            self.clear();
        }
        self.is_enabled && self.size < self.maximum
    }

    fn clear(&mut self) {
        self.direct.fill(EMPTY);
        self.direct_heights.clear();
        self.packed.fill(EMPTY_PACKED);
        self.wide.fill(EMPTY);
        self.size = 0;
        self.probes = 0;
        self.heights.clear();
        if let Some(stored) = &mut self.stored {
            stored.clear();
        }
    }

    fn claim(&mut self) -> bool {
        if !self.has_room() {
            return false;
        }
        if (self.size + 1) * 2 > self.capacity() {
            self.grow();
        }
        self.size += 1;
        true
    }

    /// Forgets every entry that reads or holds an id from `bound` on, ids a store has let go of.
    pub fn forget_from(&mut self, bound: Id) {
        if !self.is_enabled {
            return;
        }
        if self.largest < bound {
            if bound >= self.floor
                && let Some(stored) = &mut self.stored
            {
                stored.clear();
                self.floor = bound;
            }
            return;
        }
        self.heights
            .retain(|keys, _| keys.0.iter().all(|&key| key == EMPTY || key < bound));
        self.largest = bound.saturating_sub(1);
        let mut stored = match self.stored.take() {
            Some(stored) if bound >= self.floor => {
                self.forget_stored(bound, &stored);
                stored
            }
            _ => {
                self.forget_all(bound);
                Vec::new()
            }
        };
        stored.clear();
        self.stored = Some(stored);
        self.floor = bound;
    }

    fn forget_all(&mut self, bound: Id) {
        if self.is_direct {
            self.direct.truncate(bound as usize);
            self.direct_heights.truncate(bound as usize);
            for value in self.direct.iter_mut().filter(|value| **value >= bound) {
                *value = EMPTY;
            }
            self.size = self.direct.iter().filter(|&&value| value != EMPTY).count();
            return;
        }
        let capacity = self.capacity();
        self.size = 0;
        if self.width <= 2 {
            let old = std::mem::replace(&mut self.packed, vec![EMPTY_PACKED; capacity]);
            for entry in old {
                if entry.value < bound
                    && (entry.key as Id) < bound
                    && ((entry.key >> 32) as Id) < bound
                {
                    let slot = self.free_packed(entry.key);
                    self.packed[slot] = entry;
                    self.size += 1;
                }
            }
            return;
        }
        let stride = self.stride();
        let old = std::mem::replace(&mut self.wide, vec![EMPTY; capacity * stride]);
        for row in old.chunks_exact(stride) {
            if row[..=self.width].iter().all(|&id| id < bound) {
                let slot = self.free_wide(&row[1..=self.width]);
                self.wide[slot * stride..(slot + 1) * stride].copy_from_slice(row);
                self.size += 1;
            }
        }
    }

    fn forget_stored(&mut self, bound: Id, stored: &[u32]) {
        if self.is_direct {
            for &key in stored {
                let value = self.direct.get(key as usize).copied().unwrap_or(EMPTY);
                if value != EMPTY && (key >= bound || value >= bound) {
                    self.direct[key as usize] = EMPTY;
                    self.size -= 1;
                }
            }
            self.direct.truncate(bound as usize);
            self.direct_heights.truncate(bound as usize);
            return;
        }
        let stride = self.stride();
        let is_packed = self.width <= 2;
        for &slot in stored {
            let slot = slot as usize;
            let is_forgotten = if is_packed {
                let entry = self.packed[slot];
                entry.value < GONE
                    && (entry.value >= bound
                        || (entry.key as Id) >= bound
                        || ((entry.key >> 32) as Id) >= bound)
            } else {
                let row = &self.wide[slot * stride..(slot + 1) * stride];
                row[0] < GONE && row[..=self.width].iter().any(|&id| id >= bound)
            };
            if is_forgotten {
                self.set_value(slot, GONE);
                self.size -= 1;
            }
        }
        let mut packed = Vec::new();
        let mut wide = Vec::new();
        for &slot in stored {
            let mut slot = slot as usize;
            if self.value_at(slot) != GONE {
                continue;
            }
            let mut before = (slot + self.mask) & self.mask;
            while self.value_at(before) != EMPTY {
                if self.value_at(before) == GONE {
                    slot = before;
                }
                before = (before + self.mask) & self.mask;
            }
            packed.clear();
            wide.clear();
            while self.value_at(slot) != EMPTY {
                if self.value_at(slot) != GONE {
                    if is_packed {
                        packed.push(self.packed[slot]);
                    } else {
                        wide.extend_from_slice(&self.wide[slot * stride..(slot + 1) * stride]);
                    }
                }
                self.set_value(slot, EMPTY);
                slot = (slot + 1) & self.mask;
            }
            for &entry in &packed {
                let slot = self.free_packed(entry.key);
                self.packed[slot] = entry;
            }
            for row in wide.chunks_exact(stride) {
                let slot = self.free_wide(&row[1..=self.width]);
                self.wide[slot * stride..(slot + 1) * stride].copy_from_slice(row);
            }
        }
    }

    #[inline(always)]
    fn value_at(&self, slot: usize) -> Id {
        if self.width <= 2 {
            self.packed[slot].value
        } else {
            self.wide[slot * self.stride()]
        }
    }

    #[inline(always)]
    fn set_value(&mut self, slot: usize, value: Id) {
        if self.width <= 2 {
            self.packed[slot].value = value;
        } else {
            let stride = self.stride();
            self.wide[slot * stride] = value;
        }
    }

    #[inline(always)]
    fn note_stored(&mut self, place: usize) {
        if let Some(stored) = &mut self.stored {
            stored.push(place as u32);
        }
    }

    /// The value stored for the keys, or [`EMPTY`].
    #[inline(always)]
    pub fn get(&mut self, keys: &[Id]) -> Id {
        self.find(keys).0
    }

    /// The value stored for the keys, or [`EMPTY`], and how many recursive calls nested below
    /// its evaluation.
    #[inline(always)]
    pub fn find(&mut self, keys: &[Id]) -> (Id, u32) {
        if !self.open() {
            return (EMPTY, 0);
        }
        let (value, height) = if self.is_direct {
            let key = keys[0] as usize;
            let value = self.direct.get(key).copied().unwrap_or(EMPTY);
            (value, self.direct_heights.get(key).copied().unwrap_or(0))
        } else if self.width <= 2 {
            let key = pack(keys);
            let mut slot = self.packed_home(key);
            loop {
                let entry = self.packed[slot];
                if entry.value == EMPTY || entry.key == key {
                    break (entry.value, entry.height);
                }
                self.probes += 1;
                slot = (slot + 1) & self.mask;
            }
        } else {
            let stride = self.stride();
            let mut slot = self.wide_home(keys);
            let (value, last) = loop {
                let row = &self.wide[slot * stride..(slot + 1) * stride];
                if row[0] == EMPTY || row[1..].iter().zip(keys).all(|(stored, key)| stored == key) {
                    break (row[0], row[stride - 1]);
                }
                self.probes += 1;
                slot = (slot + 1) & self.mask;
            };
            if self.has_row_heights {
                (value, last)
            } else {
                (value, self.wide_height(keys, value))
            }
        };
        if self.is_clustered {
            self.review();
        }
        if value != EMPTY {
            self.hits += 1;
        }
        self.review_full(value != EMPTY);
        (value, height)
    }

    #[inline(always)]
    fn wide_height(&self, keys: &[Id], value: Id) -> u32 {
        if value == EMPTY || self.heights.is_empty() {
            return 0;
        }
        self.heights.get(&height_key(keys)).copied().unwrap_or(0)
    }

    /// Stores a value for the keys with how many recursive calls nested below its evaluation,
    /// unless the table is off or full.
    pub fn set_with_height(&mut self, keys: &[Id], value: Id, height: u32) {
        if !self.store(keys, value, height) || self.width <= 2 || self.has_row_heights {
            return;
        }
        if height > 0 {
            self.heights.insert(height_key(keys), height);
        } else if !self.heights.is_empty() {
            self.heights.remove(&height_key(keys));
        }
    }

    /// How many recursive calls nested below the evaluation of the value stored for the keys.
    pub fn height(&self, keys: &[Id]) -> u32 {
        if self.is_direct {
            return self
                .direct_heights
                .get(keys[0] as usize)
                .copied()
                .unwrap_or(0);
        }
        if self.width <= 2 {
            let key = pack(keys);
            let mut slot = self.packed_home(key);
            loop {
                let entry = self.packed[slot];
                if entry.value == EMPTY || entry.key == key {
                    return entry.height;
                }
                slot = (slot + 1) & self.mask;
            }
        }
        if self.has_row_heights {
            let stride = self.stride();
            let mut slot = self.wide_home(keys);
            loop {
                let row = &self.wide[slot * stride..(slot + 1) * stride];
                if row[0] == EMPTY {
                    return 0;
                }
                if row[1..].starts_with(keys) {
                    return row[stride - 1];
                }
                slot = (slot + 1) & self.mask;
            }
        }
        self.heights.get(&height_key(keys)).copied().unwrap_or(0)
    }

    /// Stores a value for the keys, unless the table is off or full, and says whether it did.
    pub fn set(&mut self, keys: &[Id], value: Id) -> bool {
        self.store(keys, value, 0)
    }

    fn store(&mut self, keys: &[Id], value: Id, height: u32) -> bool {
        self.largest = keys
            .iter()
            .fold(self.largest.max(value), |largest, &key| largest.max(key));
        if self.is_direct {
            if !self.has_room() {
                return false;
            }
            let key = keys[0];
            if key as usize >= self.direct.len() {
                self.reserve_direct(key);
            }
            if self.is_direct {
                if self.direct[key as usize] == EMPTY {
                    self.size += 1;
                }
                self.direct[key as usize] = value;
                self.note_stored(key as usize);
                if height > 0 || !self.direct_heights.is_empty() {
                    if self.direct_heights.len() < self.direct.len() {
                        self.direct_heights.resize(self.direct.len(), 0);
                    }
                    self.direct_heights[key as usize] = height;
                }
                return true;
            }
        }
        if self.width <= 2 && self.is_enabled {
            let key = pack(keys);
            let mut slot = self.packed_home(key);
            while self.packed[slot].value != EMPTY {
                if self.packed[slot].key == key {
                    self.packed[slot] = Packed { key, value, height };
                    self.note_stored(slot);
                    return true;
                }
                slot = (slot + 1) & self.mask;
            }
        }
        if !self.claim() {
            return false;
        }
        if self.width <= 2 {
            let key = pack(keys);
            let slot = self.free_packed(key);
            self.packed[slot] = Packed { key, value, height };
            self.note_stored(slot);
            return true;
        }
        let stride = self.stride();
        let slot = self.free_wide(keys);
        let row = &mut self.wide[slot * stride..(slot + 1) * stride];
        row[0] = value;
        row[1..=self.width].copy_from_slice(keys);
        if self.has_row_heights {
            row[stride - 1] = height;
        }
        self.note_stored(slot);
        true
    }
}

/// What a call of a recursive definition that reads TLC's registers gave.
#[derive(Clone, Copy)]
pub(crate) struct ReadEntry {
    pub value: Id,
    pub height: u32,
    /// When the registers it read last changed (`Registers::changes`), as it was evaluated.
    pub changed: u64,
    /// The evaluation it is of (`Machine::evaluation`).
    pub evaluation: u64,
    /// The evaluation that last read the value, after the one that was within, if it had too.
    pub read_in: [u64; 2],
    /// The evaluation, if any, that read an earlier value before one within it read this one.
    pub outdated_in: u64,
}

impl ReadEntry {
    /// Whether the evaluation that runs has read the value, and whether the one it is within
    /// has, noting that the first does now.
    pub fn note_read(&mut self, evaluation: u64, outer: u64) -> (bool, bool) {
        let read = self.read_in;
        let is_read_outside = read.contains(&outer);
        self.read_in = [if is_read_outside { outer } else { evaluation }, evaluation];
        (read.contains(&evaluation), is_read_outside)
    }
}

const READ_ENTRIES: usize = 1 << 20;

/// The calls of a recursive definition that reads TLC's registers, by the ids that key them.
pub(crate) struct ReadTable {
    entries: HashMap<HeightKey, ReadEntry, BuildHasherDefault<IntegerHasher>>,
    largest: Id,
    maximum: usize,
    /// The last evaluation begun before the table was emptied to make room: the table has
    /// forgotten what that one and those begun before it read.
    pub emptied_in: Option<u64>,
    /// Whether it has forgotten any entry.
    pub has_forgotten: bool,
    /// How many times a register had changed as the first call was kept (`Registers::changes`).
    pub begun_at: Option<u64>,
}

impl Default for ReadTable {
    fn default() -> ReadTable {
        ReadTable {
            entries: HashMap::default(),
            largest: 0,
            maximum: READ_ENTRIES,
            emptied_in: None,
            has_forgotten: false,
            begun_at: None,
        }
    }
}

impl ReadTable {
    pub fn limit(&mut self, maximum: usize) {
        self.maximum = maximum.min(READ_ENTRIES);
    }

    pub fn get(&mut self, keys: &[Id]) -> Option<&mut ReadEntry> {
        self.entries.get_mut(&height_key(keys))
    }

    /// Forgets every call, as a table that saw none of the run so far.
    pub fn forget_all(&mut self) {
        *self = ReadTable {
            maximum: self.maximum,
            has_forgotten: true,
            begun_at: Some(0),
            ..ReadTable::default()
        };
    }

    /// Keeps an entry, where the last evaluation begun is `begun`.
    pub fn set(&mut self, keys: &[Id], entry: ReadEntry, begun: u64) {
        if self.entries.len() >= self.maximum {
            self.entries.clear();
            self.largest = 0;
            self.emptied_in = Some(begun);
            self.has_forgotten = true;
        }
        let held = keys.iter().copied().filter(|&key| key < GONE).max();
        self.largest = self.largest.max(entry.value).max(held.unwrap_or(0));
        self.entries.insert(height_key(keys), entry);
    }

    /// Forgets every entry that reads or holds an id from `bound` on, ids a store has let go of.
    pub fn forget_from(&mut self, bound: Id) {
        if self.largest < bound {
            return;
        }
        let count = self.entries.len();
        self.entries.retain(|keys, entry| {
            entry.value < bound && keys.0.iter().all(|&key| key >= GONE || key < bound)
        });
        self.has_forgotten |= self.entries.len() < count;
        self.largest = bound.saturating_sub(1);
    }
}

const EPOCH_ENTRIES: usize = 64;
const EPOCH_MINIMUM_HIT_RATE: f64 = 0.1;
/// How many bound names an epoch cache keys its entries by.
pub const EPOCH_KEYS: usize = 4;

/// A cache of an expression that reads too many state variables for a memo table, but no primed
/// ones, while one state is current. Its value is then a function of the bound names it reads, up
/// to four, which key its entries; an entry from an earlier current state doesn't match. Entries
/// are direct-mapped: a collision overwrites.
pub struct EpochCache {
    epochs: [u64; EPOCH_ENTRIES],
    keys: [[Id; EPOCH_KEYS]; EPOCH_ENTRIES],
    values: [Id; EPOCH_ENTRIES],
    heights: [u32; EPOCH_ENTRIES],
    lookups: u64,
    hits: u64,
    is_enabled: bool,
}

impl Default for EpochCache {
    fn default() -> EpochCache {
        EpochCache {
            epochs: [0; EPOCH_ENTRIES],
            keys: [[0; EPOCH_KEYS]; EPOCH_ENTRIES],
            values: [EMPTY; EPOCH_ENTRIES],
            heights: [0; EPOCH_ENTRIES],
            lookups: 0,
            hits: 0,
            is_enabled: true,
        }
    }
}

impl EpochCache {
    pub fn is_enabled(&self) -> bool {
        self.is_enabled
    }

    /// The entry for the keys, where the keys past the bound names read are 0.
    pub fn entry(keys: &[Id; EPOCH_KEYS]) -> usize {
        let hash = hash_keys(keys);
        (hash ^ (hash >> 15)) as usize & (EPOCH_ENTRIES - 1)
    }

    pub fn get(&mut self, epoch: u64, entry: usize, keys: &[Id; EPOCH_KEYS]) -> Id {
        self.lookups += 1;
        if self.lookups == PROBATION
            && (self.hits as f64) < self.lookups as f64 * EPOCH_MINIMUM_HIT_RATE
        {
            self.is_enabled = false;
        }
        if self.epochs[entry] != epoch || &self.keys[entry] != keys {
            return EMPTY;
        }
        self.hits += 1;
        self.values[entry]
    }

    pub fn set(
        &mut self,
        epoch: u64,
        entry: usize,
        keys: &[Id; EPOCH_KEYS],
        value: Id,
        height: u32,
    ) {
        self.epochs[entry] = epoch;
        self.keys[entry] = *keys;
        self.values[entry] = value;
        self.heights[entry] = height;
    }

    /// How many recursive calls nested below the evaluation of the entry `get` last found.
    pub fn height(&self, entry: usize) -> u32 {
        self.heights[entry]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stores_and_finds_values_of_every_width() {
        for width in 1..=6 {
            let mut table = MemoTable::new(width);
            for key in 0..1000u32 {
                let keys: Vec<Id> = (0..width as u32).map(|index| key * 7 + index).collect();
                assert_eq!(table.get(&keys), EMPTY);
                table.set(&keys, key);
            }
            for key in 0..1000u32 {
                let keys: Vec<Id> = (0..width as u32).map(|index| key * 7 + index).collect();
                assert_eq!(table.get(&keys), key);
            }
        }
    }

    #[test]
    fn keeps_the_height_of_an_entry_until_it_forgets_it() {
        for width in 1..=3 {
            let mut table = MemoTable::kept(width);
            let keys: Vec<Id> = (0..width as u32).map(|index| 10 + index).collect();
            let low: Vec<Id> = (0..width as u32).map(|index| 2 + index).collect();
            let other: Vec<Id> = (0..width as u32).map(|index| 20 + index).collect();
            table.set_with_height(&keys, 5, 1500);
            table.set_with_height(&low, 6, 700);
            table.set_with_height(&other, 7, 0);
            assert_eq!(table.height(&keys), 1500);
            assert_eq!(table.height(&low), 700);
            assert_eq!(table.height(&other), 0);
            table.forget_from(100);
            assert_eq!(table.height(&keys), 1500);
            table.forget_from(10);
            assert_eq!(table.get(&keys), EMPTY);
            assert_eq!(table.height(&keys), 0);
            assert_eq!(table.get(&low), 6);
            assert_eq!(table.height(&low), 700);
            table.set_with_height(&low, 6, 0);
            assert_eq!(table.height(&low), 0);
        }
    }

    #[test]
    fn a_deep_table_holds_what_a_map_does_as_ids_are_let_go() {
        for width in 2..=6 {
            let mut random = tla_values::random::JavaRandom::seeded(width as u64);
            let mut table = MemoTable::deep(width);
            table.limit(3_000);
            let mut known: HashMap<Vec<Id>, (Id, u32)> = HashMap::new();
            let mut most = 0;
            for step in 0..60_000 {
                if step % 5_000 == 4_999 {
                    let bound = 5_000 + random.next_int(3_000) as Id;
                    table.forget_from(bound);
                    known.retain(|keys, (value, _)| {
                        *value < bound && keys.iter().all(|&key| key < bound)
                    });
                    assert_eq!(table.size(), known.len());
                }
                let mut keys: Vec<Id> = (1..width).map(|_| random.next_int(6) as Id).collect();
                keys.insert(0, random.next_int(8_000) as Id);
                let (value, height) = table.find(&keys);
                match known.get(&keys) {
                    Some(&held) => {
                        assert_eq!((value, height), held);
                        assert_eq!(table.height(&keys), held.1);
                    }
                    None => {
                        assert_eq!(value, EMPTY);
                        let entry = (random.next_int(8_000) as Id, random.next_int(4_000) as u32);
                        table.set_with_height(&keys, entry.0, entry.1);
                        if known.len() < 3_000 {
                            known.insert(keys, entry);
                        }
                    }
                }
                most = most.max(known.len());
                if !table.is_enabled() {
                    break;
                }
            }
            assert_eq!(most, 3_000, "width {width}");
        }
    }

    #[test]
    fn a_deep_table_finds_entries_that_share_their_first_key_in_a_few_steps() {
        let mut table = MemoTable::deep(3);
        let mut most = 0;
        for key in 0..3_000 {
            assert_eq!(table.find(&[7, key, 1]).0, EMPTY);
            table.set_with_height(&[7, key, 1], key, 1);
            assert_eq!(table.find(&[7, key, 1]), (key, 1));
            most = most.max(table.probes);
        }
        assert!(most < 30_000, "{most}");
    }

    #[test]
    fn rests_a_table_whose_keys_are_mostly_computed_for_nothing() {
        let mut table = MemoTable::new(2);
        let mut tries = 0;
        for _ in 0..10_000 {
            if !table.is_resting() {
                tries += 1;
                table.note_idle();
            }
        }
        assert!(tries < 1_000, "{tries}");

        while table.is_resting() {}
        table.note_keyed();
        for step in 0..10_000 {
            assert!(!table.is_resting());
            if step % 4 == 0 {
                table.note_keyed();
            } else {
                table.note_idle();
            }
        }
    }

    #[test]
    fn tells_apart_keys_that_differ_only_after_the_first() {
        for width in 2..=6 {
            let mut table = MemoTable::new(width);
            let keys = |first: u32, last: u32| {
                let mut keys = vec![first; width];
                keys[width - 1] = last;
                keys
            };
            for first in 0..40u32 {
                for last in 0..40u32 {
                    table.set(&keys(first, last), first * 40 + last);
                }
            }
            for first in 0..40u32 {
                for last in 0..40u32 {
                    assert_eq!(table.get(&keys(first, last)), first * 40 + last);
                }
            }
            assert_eq!(table.size(), 1600);
        }
    }

    #[test]
    fn a_sparse_direct_table_becomes_a_hash_table() {
        let mut table = MemoTable::new(1);
        table.set(&[5], 1);
        table.set(&[DIRECT_MAXIMUM as Id + 10], 2);
        for key in 100..200 {
            table.set(&[key * 1_000_003], key);
        }
        assert!(!table.is_direct);
        assert_eq!(table.get(&[5]), 1);
        assert_eq!(table.get(&[DIRECT_MAXIMUM as Id + 10]), 2);
        for key in 100..200 {
            assert_eq!(table.get(&[key * 1_000_003]), key);
        }
        assert_eq!(table.size(), 102);
    }

    #[test]
    fn a_table_whose_entries_share_a_first_key_scatters_them() {
        for width in 2..=6 {
            let mut table = MemoTable::new(width);
            let keys = |key: u32| {
                let mut keys = vec![7; width];
                keys[width - 1] = key;
                keys
            };
            for key in 0..2000u32 {
                table.set(&keys(key), key);
            }
            assert!(table.is_clustered);
            for key in 0..2000u32 {
                assert_eq!(table.get(&keys(key)), key, "width {width}, key {key}");
            }
            assert!(!table.is_clustered);
            for key in 0..2000u32 {
                assert_eq!(table.get(&keys(key)), key, "width {width}, key {key}");
            }
            assert_eq!(table.get(&keys(2000)), EMPTY);
            assert_eq!(table.size(), 2000);
        }
    }

    #[test]
    fn a_table_clusters_only_once_it_is_large() {
        let mut table = MemoTable::new(2);
        for key in 0..1000u32 {
            table.set(&[key, 1], key);
        }
        assert!(!table.is_clustered);
        for key in 1000..3000u32 {
            table.set(&[key, 1], key);
        }
        assert!(table.is_clustered);
        for key in 0..3000u32 {
            assert_eq!(table.get(&[key, 1]), key);
        }
    }

    #[test]
    fn a_table_whose_first_keys_differ_stays_clustered() {
        let mut table = MemoTable::new(3);
        for key in 0..WINDOW as u32 {
            table.set(&[key, key % 5, 1], key);
        }
        for key in 0..WINDOW as u32 {
            assert_eq!(table.get(&[key, key % 5, 1]), key);
        }
        assert!(table.is_clustered);
    }

    #[test]
    fn a_limited_table_takes_no_more_entries() {
        for width in 1..=6 {
            let mut table = MemoTable::new(width);
            table.limit(100);
            for key in 0..200u32 {
                table.set(&vec![key; width], key);
            }
            assert_eq!(table.size(), 100, "width {width}");
            assert_eq!(table.get(&vec![99; width]), 99);
            assert_eq!(table.get(&vec![100; width]), EMPTY);
        }
    }

    #[test]
    fn a_full_table_turns_off_once_half_its_lookups_miss() {
        for (hit_every, is_kept) in [(1, true), (3, false)] {
            let mut table = MemoTable::new(2);
            table.limit(100);
            for key in 0..100u32 {
                table.set(&[key, 0], key);
            }
            for lookup in 0..FULL_WINDOW as u32 {
                let key = if lookup % hit_every == 0 {
                    lookup % 100
                } else {
                    1000 + lookup
                };
                table.get(&[key, 0]);
            }
            assert_eq!(
                table.is_enabled(),
                is_kept,
                "a hit every {hit_every} lookups"
            );
        }
    }

    #[test]
    fn a_full_kept_table_forgets_and_keeps_hitting() {
        for width in 1..=6 {
            let mut table = MemoTable::kept(width);
            table.limit(100);
            let keys = |candidate: u32, argument: u32| {
                let mut keys = vec![candidate; width];
                keys[width - 1] = candidate * 8 + argument;
                keys
            };
            for candidate in 0..20_000u32 {
                for argument in 1..=7u32 {
                    assert_eq!(table.get(&keys(candidate, argument)), EMPTY);
                    table.set(&keys(candidate, argument), argument);
                    assert_eq!(
                        table.get(&keys(candidate, argument)),
                        argument,
                        "width {width}, candidate {candidate}"
                    );
                }
            }
            assert!(table.is_enabled());
            assert!(table.size() <= 100);
            assert_eq!(table.hits() * 2, table.lookups());
        }
    }

    #[test]
    fn a_full_kept_table_never_turns_off() {
        let mut table = MemoTable::kept(2);
        table.limit(100);
        for key in 0..4 * FULL_WINDOW as u32 {
            assert_eq!(table.get(&[key, key]), EMPTY);
            table.set(&[key, key], key);
            assert_eq!(table.get(&[key, key]), key);
        }
        assert!(table.is_enabled());
    }

    #[test]
    fn a_kept_table_that_rarely_hits_turns_off() {
        let mut table = MemoTable::kept(2);
        for key in 0..PROBATION as u32 {
            assert_eq!(table.get(&[key, key]), EMPTY);
            table.set(&[key, key], key);
        }
        assert!(!table.is_enabled());
    }

    #[test]
    fn a_table_that_rarely_hits_turns_off() {
        let mut table = MemoTable::new(2);
        for key in 0..PROBATION as u32 {
            assert_eq!(table.get(&[key, key]), EMPTY);
            table.set(&[key, key], key);
        }
        assert!(!table.is_enabled());
        assert_eq!(table.get(&[0, 0]), EMPTY);
    }

    #[test]
    fn forgets_only_the_entries_that_read_or_hold_forgotten_ids() {
        for width in 1..=6 {
            let mut table = MemoTable::new(width);
            let keys = |key: u32| vec![key; width];
            for key in 0..100u32 {
                table.set(&keys(key), 99 - key);
            }
            table.forget_from(60);
            for key in 0..100u32 {
                let expected = if key < 60 && 99 - key < 60 {
                    99 - key
                } else {
                    EMPTY
                };
                assert_eq!(table.get(&keys(key)), expected, "width {width}, key {key}");
            }
            assert_eq!(table.size(), 20);
            table.forget_from(50);
            for key in 0..100u32 {
                assert_eq!(table.get(&keys(key)), EMPTY, "width {width}, key {key}");
            }
            assert_eq!(table.size(), 0);
        }
    }

    #[test]
    fn forgets_by_what_it_stored_what_it_forgets_by_every_entry() {
        let mut seed = 0x2545_f491_4f6c_dd1du64;
        let mut draw = move |below: u32| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed >> 11) as u32 % below
        };
        for width in 1..=6 {
            for stores in [40usize, 3000, 20000] {
                let mut logged = MemoTable::new(width);
                let mut whole = MemoTable::new(width);
                let mut bound = 50u32;
                let mut known: Vec<Vec<Id>> = Vec::new();
                for level in 0..12 {
                    for _ in 0..stores {
                        let keys: Vec<Id> = (0..width)
                            .map(|index| {
                                if index == 0 {
                                    draw(8)
                                } else {
                                    draw(bound + 60)
                                }
                            })
                            .collect();
                        let value = draw(bound + 60);
                        if logged.get(&keys) == EMPTY {
                            logged.set(&keys, value);
                        }
                        if whole.get(&keys) == EMPTY {
                            whole.set(&keys, value);
                        }
                        for _ in 0..2 {
                            assert_eq!(logged.get(&keys), whole.get(&keys));
                        }
                        known.push(keys);
                    }
                    let forgotten = if level % 5 == 4 { bound - 20 } else { bound };
                    logged.forget_from(forgotten);
                    whole.stored = None;
                    whole.forget_from(forgotten);
                    assert_eq!(logged.size(), whole.size(), "width {width}, level {level}");
                    for keys in &known {
                        assert_eq!(
                            logged.get(keys),
                            whole.get(keys),
                            "width {width}, level {level}, keys {keys:?}"
                        );
                    }
                    known.retain(|keys| {
                        let kept = logged.get(keys);
                        whole.get(keys) != EMPTY && kept != EMPTY
                    });
                    assert!(logged.is_enabled() && whole.is_enabled());
                    bound += 40;
                }
            }
        }
    }

    #[test]
    fn an_epoch_cache_answers_only_for_its_epoch() {
        let mut cache = EpochCache::default();
        let keys = [3, 4, 0, 0];
        let entry = EpochCache::entry(&keys);
        cache.set(7, entry, &keys, 42, 0);
        assert_eq!(cache.get(7, entry, &keys), 42);
        assert_eq!(cache.get(8, entry, &keys), EMPTY);
        assert_eq!(cache.get(7, entry, &[3, 5, 0, 0]), EMPTY);
    }
}
