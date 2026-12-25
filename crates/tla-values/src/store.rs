//! A hash-consed store of TLA+ values, ported from `src/engine/store.ts` without its shared mode.
//! Every finite value is interned once and named by its id, so equal values have equal ids.
//! Composite values keep their elements in TLC's order.
//!
//! The store hashes and allocates exactly as the TypeScript store does, so the same operations in
//! the same order give the same ids, and it stops (a [`Bail`]) for the same reasons in the same
//! places. Texts are UTF-16, as JavaScript's strings are, since TLC's order compares unranked
//! strings by their code units and its fingerprints read them.

use std::collections::HashMap;
use std::mem::take;
use std::ops::Range;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

mod shapes;

pub use shapes::ShapeJoin;

/// The name of an interned value.
pub type Id = u32;

pub const KIND_BOOL: u8 = 0;
pub const KIND_INT: u8 = 1;
pub const KIND_STRING: u8 = 2;
pub const KIND_MODEL: u8 = 3;
pub const KIND_SET: u8 = 4;
/// A function whose domain isn't 1..n, records included. Its block holds the domain in TLC's
/// order, then the range.
pub const KIND_FUNCTION: u8 = 5;
/// A function with domain 1..n, the empty function included. Its block holds the range.
pub const KIND_TUPLE: u8 = 6;
/// A function TLC keeps lazy (`FcnLambdaValue`), over a domain it can't enumerate: its payload
/// numbers it among those the machine that built it keeps, which apply it. The store can't
/// compare, fingerprint or print one, as TLC can't without enumerating its domain.
pub const KIND_LAZY_FUNCTION: u8 = 7;

/// Nat, Int or STRING held as a value, as an element of a set is (TLC's `UserValue`): its payload
/// is [`NAT`], [`INT`] or [`STRINGS`]. The store tests membership in one and compares two as TLC
/// does. It can't fingerprint or print one, as TLC can't.
pub const KIND_INFINITE_SET: u8 = 8;
/// An operator's table that a configuration gives a literal, as the literal's value (TLC's
/// `OpRcdValue`): its payload names the text TLC prints of it (`OpRcdValue.toString`). The store
/// can't compare, fingerprint or enumerate one, where TLC fails.
pub const KIND_TABLE: u8 = 9;
pub const TABLE_COMPARISON: Bail = Bail("unsupported: comparing an operator's table");
/// TLC's singleton AnySet.ANY, which cannot be compared, sized or fingerprinted.
pub const KIND_ANY: u8 = 10;
pub const ANY_COMPARISON: Bail = Bail("unsupported: comparing ANY");
pub const NAT: i32 = 0;
pub const INT: i32 = 1;
pub const STRINGS: i32 = 2;

/// Why the store stops at a function TLC keeps lazy, an engine limit.
pub const LAZY_FUNCTION: Bail = Bail("unsupported: comparing a function TLC keeps lazy");

/// Why the store stops comparing a function TLC keeps lazy over a value that isn't a set, as
/// `[e \in <<2>> |-> e]`: TLC fails there (`FcnLambdaValue.equals` builds the function, and an
/// integer's, a string's or a set's `equals` fails on a function), which the replay words, as it
/// does where the engine stopped building such a function.
pub const NON_SET_LAZY_FUNCTION: Bail = Bail("a function over a non-set");

const LAZY_OVER_NON_SET: u32 = 1 << 30;

/// Why the store stops comparing a function over a run of integers with one over an untyped
/// model value, where TLC fails if it holds the first over an interval.
pub const INTERVAL_KEYS: Bail =
    Bail("a function over an interval compared with one over other keys");

/// Why the store stops comparing a record with a function of its size over an untyped model
/// value, where TLC fails if the record asks.
pub const RECORD_KEYS: Bail =
    Bail("a record compared with a function of its size over a model value");

pub const FALSE: Id = 0;
pub const TRUE: Id = 1;
pub const EMPTY_SET: Id = 2;
pub const EMPTY_TUPLE: Id = 3;
/// The id of no value, which the search gives a startup definition that failed as TLC started.
pub const NO_VALUE: Id = u32::MAX;

/// Where the store meets something TLC reports as an error, or the engine doesn't handle, with
/// the TypeScript store's reason, word for word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bail(pub &'static str);

pub type Outcome<T> = Result<T, Bail>;

const SMALL_INT_MIN: i32 = -256;
pub(crate) const SMALL_INT_MAX: i32 = 4096;
const INITIAL_CAPACITY: usize = 1 << 12;
static STORES: AtomicU64 = AtomicU64::new(0);
pub(crate) const EMPTY_SLOT: Id = Id::MAX;
const INSERTION_LENGTH: usize = 16;
const LINEAR_SIZE: usize = 16;
const SCANNED_SIZE: usize = 256;
/// From how many sets on merging them at once repays telling whether their elements compare.
pub const MANY_SETS: usize = 8;
/// From how many keys on merging functions, or finding a key, repays telling whether they compare,
/// which walks each key the store hasn't told of before.
pub const MANY_KEYS: usize = 8;
const SHORT_SCALAR_SET: usize = 16;
const SCAN_LANES: usize = 8;

#[inline(always)]
fn position_of(words: &[Id], key: Id) -> Option<usize> {
    #[inline(always)]
    fn matches(lanes: &[Id], key: Id) -> u32 {
        let lanes: &[Id; SCAN_LANES] = lanes.try_into().expect("a scan's lanes");
        lanes.iter().enumerate().fold(0, |mask, (lane, &word)| {
            mask | u32::from(word == key) << lane
        })
    }
    if words.len() < SCAN_LANES {
        return words.iter().position(|&word| word == key);
    }
    let mut start = 0;
    while start + SCAN_LANES <= words.len() {
        let mask = matches(&words[start..start + SCAN_LANES], key);
        if mask != 0 {
            return Some(start + mask.trailing_zeros() as usize);
        }
        start += SCAN_LANES;
    }
    let last = words.len() - SCAN_LANES;
    let mask = matches(&words[last..], key);
    (mask != 0).then(|| last + mask.trailing_zeros() as usize)
}

// A function whose keys are all strings, which TLC compares only with another record.
const IS_RECORD: u8 = 1;
const IS_INT_RUN: u8 = 2;
// Whether a set, tuple or function holds, at any depth, a function TLC keeps lazy, which TLC
// builds to compare: the store's equal ids say nothing of it.
const HOLDS_LAZY: u8 = 4;
// A tuple that TLC built somewhere as a function (`FcnRcdValue` or `FcnLambdaValue`) and not as a
// `TupleValue`. Equal ids don't tell TLC's classes apart, so the mark stays once made.
const BUILT_AS_FUNCTION: u8 = 8;
// All immediate parts were interned before the overlay was attached.
const BASE_WORDS: u8 = 16;
// Whether a composite holds ANY, whose equality fails even against the identical object.
const HOLDS_ANY: u8 = 32;
const HOLDS_TABLE: u8 = 64;
// Whether a composite holds Nat, Int or STRING, which compare but can't be fingerprinted.
const HOLDS_INFINITE: u8 = 128;
const CANT_COMPARE: u8 = HOLDS_LAZY | HOLDS_ANY | HOLDS_TABLE;

/// What a composite holds by one of its parts: what the part is, and what it holds.
#[inline(always)]
fn held_flags(part: &Meta) -> u8 {
    let own = match part.kind {
        KIND_LAZY_FUNCTION => HOLDS_LAZY,
        KIND_ANY => HOLDS_ANY,
        KIND_TABLE => HOLDS_TABLE,
        KIND_INFINITE_SET => HOLDS_INFINITE,
        _ => 0,
    };
    own | part.flags & (CANT_COMPARE | HOLDS_INFINITE)
}

const KEY_STRIDE: usize = 64;
const MISSING_FIELD: u8 = u8::MAX;
const MAX_SHAPED_FIELDS: usize = u8::MAX as usize - 1;

#[derive(Clone, Copy)]
#[repr(C)]
struct Meta {
    kind: u8,
    flags: u8,
    shape: u16,
    size: u32,
    payload: i32,
    hash: u32,
}

const _: () = assert!(std::mem::size_of::<Meta>() == 16);

#[derive(Clone)]
struct RecordLayout {
    keys: Box<[Id]>,
    prefix: u32,
}

#[derive(Clone)]
struct Text {
    units: Box<[u16]>,
    rank: i32,
    model_type: u16,
}

/// The fixed fields of a record constructor: its keys, sorted, and the hash of the block up to
/// them, so building a record hashes only its values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordShape {
    keys: Vec<Id>,
    prefix: u32,
    shape_id: u16,
    serial: u64,
    generation: u32,
    epoch: u64,
}

impl RecordShape {
    pub fn keys(&self) -> &[Id] {
        &self.keys
    }
}

/// TLC's order of strings and model value names, which it ranks by when it first interns them:
/// `setStringOrder`, `rankString` and `getStringRank` in `src/values.ts`.
#[derive(Clone, Default)]
struct StringOrder {
    ranks: HashMap<Box<[u16]>, i32>,
}

impl StringOrder {
    fn rank(&mut self, text: &[u16]) -> i32 {
        let size = self.ranks.len() as i32;
        *self.ranks.entry(text.into()).or_insert(size)
    }
}

#[inline(always)]
fn imul(left: u32, right: u32) -> u32 {
    left.wrapping_mul(right)
}

#[inline(always)]
fn mix(hash: u32) -> u32 {
    let first = imul(hash ^ (hash >> 16), 0x7feb352d);
    let second = imul(first ^ (first >> 15), 0x846ca68b);
    second ^ (second >> 16)
}

#[inline(always)]
fn seed(kind: u8, size: u32) -> u32 {
    imul(kind as u32 + 7, 0x9e3779b1) ^ size
}

#[inline(always)]
fn fold(hash: u32, word: u32) -> u32 {
    imul(hash ^ word, 0x01000193)
}

fn get_model_type(units: &[u16]) -> u16 {
    if units.len() > 2 && units[1] == u16::from(b'_') {
        units[0]
    } else {
        0
    }
}

/// A store, or an overlay on a store that another holds: a worker of a parallel search interns
/// in an overlay of its own while the store under it doesn't change, and finds a value the store
/// under it holds by that value's id there, so each value still has one id. An overlay keeps a copy
/// of the base's values, blocks and texts, extended by what the base added each time it is laid on
/// again, and numbers its own after them: it reads an id, a block's offset or a text's index as a
/// store of its own does, and looks a value up in the base's tables and then in its own.
pub struct Store {
    base: Option<Arc<Store>>,
    id_base: u32,
    heap_base: usize,
    text_base: usize,
    shape_base: u16,
    serial: u64,
    owner_serial: u64,
    attach_epoch: u64,
    copied: Option<(u64, u32)>,
    meta: Vec<Meta>,
    heap: Vec<u32>,
    table: Vec<[u32; 2]>,
    mask: usize,
    texts: Vec<Text>,
    string_ids: HashMap<Box<[u16]>, Id>,
    model_ids: HashMap<Box<[u16]>, Id>,
    order: StringOrder,
    unordered_rank: i32,
    small_ints: Vec<Id>,
    generation: u32,
    scratch: Vec<u32>,
    sort_scratch: Vec<u32>,
    pair_scratch: Vec<u32>,
    patch_indexes: Vec<u32>,
    patch_values: Vec<u32>,
    shapes: shapes::Shapes,
    record_shapes: Vec<RecordLayout>,
    record_shape_ids: HashMap<Box<[Id]>, u16>,
    shape_fields: Vec<u8>,
    record_key_count: u16,
    record_keys: Vec<Id>,
    record_keys_copied: usize,
    own_record_keys: Vec<Id>,
    marked: Vec<Id>,
    marks_copied: usize,
    // Whether the empty sequence the store holds may be TLC's empty record, which TLC prints and
    // writes apart from it: the store then writes neither.
    is_empty_tuple_ambiguous: bool,
    // Whether a function the store holds may be one TLC holds with its keys out of their sorted
    // order, as `@@` builds it (`CombineFcn`), which TLC prints so until it normalizes it.
    is_function_order_ambiguous: bool,
}

/// How much a store held at some moment ([`Store::extent`]).
#[derive(Clone, Copy, Debug)]
pub struct Extent {
    values: usize,
    words: usize,
    texts: usize,
    record_shapes: usize,
}

impl Extent {
    pub fn values(&self) -> usize {
        self.values
    }

    pub fn words(&self) -> usize {
        self.words
    }
}

impl Default for Store {
    fn default() -> Self {
        Self::new()
    }
}

impl Store {
    /// A store reset with no strings ranked.
    pub fn new() -> Store {
        Store::ranked(std::iter::empty())
    }

    /// A store reset with the given texts ranked, in order.
    pub fn ranked<'a>(order: impl IntoIterator<Item = &'a [u16]>) -> Store {
        let mut store = Store::empty();
        store.reset(order);
        store
    }

    fn empty() -> Store {
        let serial = STORES.fetch_add(1, Ordering::Relaxed);
        Store {
            base: None,
            id_base: 0,
            heap_base: 0,
            text_base: 0,
            shape_base: 0,
            serial,
            owner_serial: serial,
            attach_epoch: 0,
            copied: None,
            meta: Vec::with_capacity(INITIAL_CAPACITY),
            heap: Vec::with_capacity(1 << 16),
            table: vec![[0, EMPTY_SLOT]; INITIAL_CAPACITY * 2],
            mask: INITIAL_CAPACITY * 2 - 1,
            texts: Vec::new(),
            string_ids: HashMap::new(),
            model_ids: HashMap::new(),
            order: StringOrder::default(),
            unordered_rank: i32::MAX,
            small_ints: Vec::with_capacity((SMALL_INT_MAX - SMALL_INT_MIN + 1) as usize),
            generation: 0,
            scratch: vec![0; 64],
            sort_scratch: vec![0; 64],
            pair_scratch: vec![0; 64],
            patch_indexes: vec![0; 16],
            patch_values: vec![0; 16],
            shapes: shapes::Shapes::default(),
            record_shapes: Vec::new(),
            record_shape_ids: HashMap::new(),
            shape_fields: Vec::new(),
            record_key_count: 0,
            record_keys: Vec::new(),
            record_keys_copied: 0,
            own_record_keys: Vec::new(),
            marked: Vec::new(),
            marks_copied: 0,
            is_empty_tuple_ambiguous: false,
            is_function_order_ambiguous: false,
        }
    }

    /// A store that holds nothing, not even the values a reset interns, to stand in for one lent
    /// elsewhere until it is given back. Making it allocates nothing.
    pub fn placeholder() -> Store {
        Store {
            base: None,
            id_base: 0,
            heap_base: 0,
            text_base: 0,
            shape_base: 0,
            serial: u64::MAX,
            owner_serial: u64::MAX,
            attach_epoch: 0,
            copied: None,
            meta: Vec::new(),
            heap: Vec::new(),
            table: Vec::new(),
            mask: 0,
            texts: Vec::new(),
            string_ids: HashMap::new(),
            model_ids: HashMap::new(),
            order: StringOrder::default(),
            unordered_rank: i32::MAX,
            small_ints: Vec::new(),
            generation: 0,
            scratch: Vec::new(),
            sort_scratch: Vec::new(),
            pair_scratch: Vec::new(),
            patch_indexes: Vec::new(),
            patch_values: Vec::new(),
            shapes: shapes::Shapes::default(),
            record_shapes: Vec::new(),
            record_shape_ids: HashMap::new(),
            shape_fields: Vec::new(),
            record_key_count: 0,
            record_keys: Vec::new(),
            record_keys_copied: 0,
            own_record_keys: Vec::new(),
            marked: Vec::new(),
            marks_copied: 0,
            is_empty_tuple_ambiguous: false,
            is_function_order_ambiguous: false,
        }
    }

    /// A private copy with the same value IDs, for inspecting a paused machine without
    /// interning values or changing the order of strings in its live store.
    pub fn snapshot(&self) -> Self {
        Self {
            base: self.base.clone(),
            id_base: self.id_base,
            heap_base: self.heap_base,
            text_base: self.text_base,
            shape_base: self.shape_base,
            meta: self.meta.clone(),
            heap: self.heap.clone(),
            table: self.table.clone(),
            mask: self.mask,
            texts: self.texts.clone(),
            string_ids: self.string_ids.clone(),
            model_ids: self.model_ids.clone(),
            order: self.order.clone(),
            unordered_rank: self.unordered_rank,
            small_ints: self.small_ints.clone(),
            generation: self.generation,
            record_shapes: self.record_shapes.clone(),
            record_shape_ids: self.record_shape_ids.clone(),
            shape_fields: self.shape_fields.clone(),
            record_key_count: self.record_key_count,
            record_keys: self.record_keys.clone(),
            record_keys_copied: self.record_keys_copied,
            own_record_keys: self.own_record_keys.clone(),
            is_empty_tuple_ambiguous: self.is_empty_tuple_ambiguous,
            is_function_order_ambiguous: self.is_function_order_ambiguous,
            ..Store::empty()
        }
    }

    /// [`Store::snapshot`] with the `BUILT_AS_FUNCTION` marks as they were at `count`
    /// ([`Store::mark_count`]), for a store that isn't an overlay.
    pub fn snapshot_at(&self, count: usize) -> Self {
        let mut snapshot = self.snapshot();
        self.move_marks(&mut snapshot, self.mark_count(), count);
        snapshot
    }

    /// Marks this store's snapshot, marked as at the count `from`, as at the count `to`.
    pub fn move_marks(&self, snapshot: &mut Store, from: usize, to: usize) {
        for &id in &self.marked[from.min(to)..from.max(to)] {
            let flags = &mut snapshot.meta[id as usize].flags;
            if from < to {
                *flags |= BUILT_AS_FUNCTION;
            } else {
                *flags &= !BUILT_AS_FUNCTION;
            }
        }
    }

    /// An overlay on a store, which interns what the store doesn't hold while the store doesn't
    /// change: each thread of a parallel search evaluates in one of its own.
    pub fn overlay(base: Arc<Store>) -> Store {
        let mut store = Store::empty();
        store.attach(base);
        store
    }

    /// Lays an overlay on a store again, forgetting the values it held: its ids name the store's
    /// values from now on. A store only adds values until it is reset, so an overlay laid again on
    /// the store it was last laid on copies only what the store added since.
    pub fn attach(&mut self, base: Arc<Store>) {
        assert!(
            base.base.is_none() && base.copied.is_none(),
            "an overlay laid on an overlay"
        );
        if self.table.is_empty() {
            *self = Self::empty();
        } else {
            self.clear_own_slots();
        }
        let (values, words, texts) = if self.copied == Some((base.serial, base.generation)) {
            for &id in &self.own_record_keys {
                self.meta[id as usize].shape = 0;
            }
            self.own_record_keys.clear();
            for &id in &self.marked {
                if (id as usize) < self.id_base as usize {
                    self.meta[id as usize].flags &= !BUILT_AS_FUNCTION;
                }
            }
            (self.id_base as usize, self.heap_base, self.text_base)
        } else {
            self.own_record_keys.clear();
            self.small_ints.clone_from(&base.small_ints);
            (0, 0, 0)
        };
        self.meta.truncate(values);
        self.shapes.forget_from(values as Id);
        self.meta.extend_from_slice(&base.meta[values..]);
        let marks_copied = if values == 0 { 0 } else { self.marks_copied };
        for &id in &base.marked[marks_copied..] {
            self.meta[id as usize].flags |= BUILT_AS_FUNCTION;
        }
        self.marks_copied = base.marked.len();
        self.marked.clear();
        let keys_copied = if values == 0 {
            0
        } else {
            self.record_keys_copied
        };
        for (offset, &id) in base.record_keys[keys_copied..].iter().enumerate() {
            self.meta[id as usize].shape = (keys_copied + offset + 1) as u16;
        }
        self.record_keys_copied = base.record_keys.len();
        self.record_key_count = base.record_key_count;
        self.record_keys.clear();
        let keep_shapes = if values == 0 {
            0
        } else {
            self.shape_base as usize
        };
        self.record_shapes.truncate(keep_shapes);
        self.shape_fields.truncate(keep_shapes * KEY_STRIDE);
        if keep_shapes < base.record_shapes.len() {
            self.record_shapes
                .extend_from_slice(&base.record_shapes[keep_shapes..]);
            self.shape_fields
                .extend_from_slice(&base.shape_fields[keep_shapes * KEY_STRIDE..]);
        }
        self.record_shape_ids.clear();
        self.heap.truncate(words);
        self.heap.extend_from_slice(&base.heap[words..]);
        self.texts.truncate(texts);
        self.texts
            .extend(base.texts[texts..].iter().map(|text| Text {
                units: text.units.clone(),
                rank: text.rank,
                model_type: text.model_type,
            }));
        self.id_base = base.meta.len() as Id;
        self.heap_base = base.heap.len();
        self.text_base = base.texts.len();
        self.shape_base = base.record_shapes.len() as u16;
        self.owner_serial = base.serial;
        self.attach_epoch = self.attach_epoch.wrapping_add(1).max(1);
        self.generation = base.generation;
        self.copied = Some((base.serial, base.generation));
        self.unordered_rank = base.unordered_rank;
        self.is_empty_tuple_ambiguous = base.is_empty_tuple_ambiguous;
        self.is_function_order_ambiguous = base.is_function_order_ambiguous;
        self.string_ids.clear();
        self.model_ids.clear();
        self.base = Some(base);
    }

    /// Empties the slots of the table the overlay's own values took, or the whole table where they
    /// fill much of it.
    fn clear_own_slots(&mut self) {
        let own = &self.meta[(self.id_base as usize).min(self.meta.len())..];
        if own.len() * 8 >= self.table.len() {
            self.table.fill([0, EMPTY_SLOT]);
            return;
        }
        for (index, meta) in own.iter().enumerate() {
            let id = self.id_base + index as Id;
            let mut slot = meta.hash as usize & self.mask;
            while self.table[slot][1] != id {
                slot = (slot + 1) & self.mask;
            }
            self.table[slot] = [0, EMPTY_SLOT];
        }
    }

    /// Notes that the empty sequence the store holds may be TLC's empty record
    /// (`RecordValue.EmptyRcd`), as TLCGet of a simulation's run gives it, which TLC prints `[]`
    /// and writes `{}`: the store then writes no empty sequence.
    pub fn set_empty_tuple_ambiguous(&mut self) {
        self.is_empty_tuple_ambiguous = true;
    }

    pub fn is_empty_tuple_ambiguous(&self) -> bool {
        self.is_empty_tuple_ambiguous
    }

    /// Notes that a function the store holds may be one TLC holds with its keys out of their
    /// sorted order, as `@@` builds it (`CombineFcn`): the store then writes a function of
    /// several keys but integers only where TLC has normalized it.
    pub fn set_function_order_ambiguous(&mut self) {
        self.is_function_order_ambiguous = true;
    }

    pub fn is_function_order_ambiguous(&self) -> bool {
        self.is_function_order_ambiguous
    }

    /// Marks a value TLC builds as a function (`FcnRcdValue` or `FcnLambdaValue`), which over
    /// 1..n is a tuple here but not TLC's `TupleValue`, and gives it back.
    pub fn mark_built_as_function(&mut self, id: Id) -> Id {
        let meta = &mut self.meta[id as usize];
        if meta.kind == KIND_TUPLE && meta.size > 0 && meta.flags & BUILT_AS_FUNCTION == 0 {
            meta.flags |= BUILT_AS_FUNCTION;
            if self.base.is_none() || id < self.id_base {
                self.marked.push(id);
            }
        }
        id
    }

    /// Whether TLC may hold a tuple as a function rather than as a `TupleValue`, which a tuple of
    /// names doesn't bind to (`ContextEnumerator`).
    pub fn is_built_as_function(&self, id: Id) -> bool {
        self.meta(id).flags & BUILT_AS_FUNCTION != 0
    }

    /// Whether an overlay marked a value as built as a function since it was laid on its store.
    pub fn has_new_marks(&self) -> bool {
        !self.marked.is_empty()
            || self.meta[(self.id_base as usize).min(self.meta.len())..]
                .iter()
                .any(|meta| meta.flags & BUILT_AS_FUNCTION != 0)
    }

    /// Takes the marks an overlay laid on this store made of this store's values.
    pub fn take_marks(&mut self, overlay: &Store) {
        for &id in &overlay.marked {
            self.mark_built_as_function(id);
        }
    }

    /// How many values are marked as built as a function, for [`Store::rollback_marks`].
    pub fn mark_count(&self) -> usize {
        self.marked.len()
    }

    /// Clears the `BUILT_AS_FUNCTION` marks added since `count`.
    pub fn rollback_marks(&mut self, count: usize) {
        assert!(self.base.is_none(), "rolling back marks on an overlay");
        if count >= self.marked.len() {
            return;
        }
        for id in self.marked.drain(count..) {
            self.meta[id as usize].flags &= !BUILT_AS_FUNCTION;
        }
        self.generation = self.generation.wrapping_add(1);
    }

    pub fn is_overlay(&self) -> bool {
        self.base.is_some()
    }

    /// Whether a value is an overlay's own, which the overlay lets go of where it is laid again
    /// (`attach`), rather than one of the store under it, whose id stays.
    #[inline(always)]
    pub fn is_own(&self, id: Id) -> bool {
        self.base.is_some() && id >= self.id_base
    }

    /// How much the store holds now, for [`Store::truncate`].
    pub fn extent(&self) -> Extent {
        Extent {
            values: self.meta.len(),
            words: self.heap.len(),
            texts: self.texts.len(),
            record_shapes: self.record_shapes.len(),
        }
    }

    /// Whether a record shape the store named since holds a key it also interned since: compiled
    /// expressions know the shapes by their numbers, so the store lets go of none, nor of its keys.
    pub fn has_new_record_keys(&self, extent: &Extent) -> bool {
        self.record_shapes[extent.record_shapes..]
            .iter()
            .any(|shape| shape.keys.iter().any(|&key| key as usize >= extent.values))
    }

    /// Lets go of the values interned since, whose ids name other values from now on. The ranks of
    /// texts stay, as TLC's string table keeps them, and so does what the store notes of the
    /// values it may have held.
    pub fn truncate(&mut self, extent: &Extent) {
        assert!(
            extent.values >= self.id_base as usize && !self.has_new_record_keys(extent),
            "truncating values the store keeps"
        );
        let bound = extent.values as Id;
        self.meta.truncate(extent.values);
        self.heap.truncate(extent.words);
        self.texts.truncate(extent.texts);
        self.string_ids.retain(|_, id| *id < bound);
        self.model_ids.retain(|_, id| *id < bound);
        self.marked.retain(|&id| id < bound);
        self.shapes.forget_from(bound);
        self.table.fill([0, EMPTY_SLOT]);
        for (index, meta) in self.meta[self.id_base as usize..].iter().enumerate() {
            let mut slot = meta.hash as usize & self.mask;
            while self.table[slot][1] != EMPTY_SLOT {
                slot = (slot + 1) & self.mask;
            }
            self.table[slot] = [meta.hash, self.id_base + index as Id];
        }
    }

    /// Lets go of the store under an overlay, keeping the overlay's own values to import.
    pub fn detach(&mut self) {
        self.base = None;
    }

    /// The id here of a value of an overlay laid on this store, which the overlay may have let go
    /// of: the overlay's own values are interned here, parts first, and `imported` keeps the id
    /// each was given, by its position among them.
    #[inline]
    pub fn import(&mut self, overlay: &Store, id: Id, imported: &mut Vec<Id>) -> Id {
        let Some(index) = id.checked_sub(overlay.id_base).map(|index| index as usize) else {
            return id;
        };
        match imported.get(index) {
            Some(&known) if known != EMPTY_SLOT => known,
            _ => self.import_new(overlay, id, index, imported),
        }
    }

    fn import_new(&mut self, overlay: &Store, id: Id, index: usize, imported: &mut Vec<Id>) -> Id {
        let meta = overlay.meta[id as usize];
        let text = || &overlay.texts[meta.payload as usize].units;
        let value = match meta.kind {
            KIND_STRING => self.str(text()),
            KIND_MODEL => self.model(text()),
            KIND_TABLE => self.table(text()),
            KIND_SET | KIND_FUNCTION | KIND_TUPLE => {
                let length = meta.size as usize * if meta.kind == KIND_FUNCTION { 2 } else { 1 };
                let source = overlay.words(meta.payload as usize, length);
                let mut unchanged = true;
                if meta.flags & BASE_WORDS == 0 {
                    for &word in source {
                        unchanged &= self.import(overlay, word, imported) == word;
                    }
                }
                if unchanged {
                    let shape = if meta.flags & IS_RECORD != 0
                        && meta.shape != 0
                        && meta.shape <= overlay.shape_base
                    {
                        meta.shape
                    } else {
                        0
                    };
                    self.intern_imported(meta, source, meta.hash, shape)
                } else {
                    let mut scratch = self.take_scratch(source.len());
                    let words = &mut scratch[..source.len()];
                    let mut hash = seed(meta.kind, meta.size);
                    for (word, &from) in words.iter_mut().zip(source) {
                        *word = if from < overlay.id_base {
                            from
                        } else {
                            imported[(from - overlay.id_base) as usize]
                        };
                        hash = fold(hash, *word);
                    }
                    let shape = if meta.flags & IS_RECORD != 0
                        && meta.shape != 0
                        && meta.shape <= overlay.shape_base
                    {
                        meta.shape
                    } else {
                        0
                    };
                    let value = self.intern_imported(meta, words, mix(hash), shape);
                    self.scratch = scratch;
                    value
                }
            }
            KIND_BOOL | KIND_INT | KIND_LAZY_FUNCTION | KIND_INFINITE_SET | KIND_ANY => {
                self.intern_scalar(meta.kind, meta.payload)
            }
            kind => unreachable!("an overlay holds a value of no kind the store makes: {kind}"),
        };
        if meta.flags & BUILT_AS_FUNCTION != 0 {
            self.mark_built_as_function(value);
        }
        if imported.len() <= index {
            imported.resize(overlay.meta.len() - overlay.id_base as usize, EMPTY_SLOT);
        }
        imported[index] = value;
        value
    }

    fn intern_imported(&mut self, meta: Meta, words: &[Id], hash: u32, known_shape: u16) -> Id {
        match self.find_block(meta.kind, words, meta.size, hash) {
            Ok(id) => id,
            Err(slot) => {
                let shape = if known_shape != 0
                    && (known_shape as usize) <= self.record_shapes.len()
                    && *self.record_shapes[known_shape as usize - 1].keys
                        == words[..meta.size as usize]
                {
                    known_shape
                } else if meta.kind == KIND_FUNCTION && meta.flags & IS_RECORD != 0 {
                    self.intern_record_shape(&words[..meta.size as usize])
                } else {
                    0
                };
                let offset = self.heap.len() as i32;
                self.heap.extend_from_slice(words);
                self.allocate_flagged(
                    meta.kind,
                    offset,
                    meta.size,
                    meta.flags & !(BASE_WORDS | BUILT_AS_FUNCTION),
                    shape,
                    hash,
                    slot,
                )
            }
        }
    }

    /// Reads the slot of this store's table an overlay's own value would take into the cache,
    /// for an `import` of it a few values on, where the value is a block of this store's values.
    pub fn prefetch_import(&self, overlay: &Store, id: Id) {
        if id >= overlay.id_base {
            let meta = overlay.meta[id as usize];
            if meta.flags & BASE_WORDS != 0 {
                prefetch(&self.table[meta.hash as usize & self.mask]);
            }
        }
    }

    /// Empties the store and ranks the given texts, in order, as `setStringOrder` and then
    /// `resetStore` do.
    pub fn reset<'a>(&mut self, order: impl IntoIterator<Item = &'a [u16]>) {
        assert!(self.base.is_none(), "an overlay reset");
        self.generation = self.generation.wrapping_add(1);
        self.id_base = 0;
        self.heap_base = 0;
        self.text_base = 0;
        self.shape_base = 0;
        self.owner_serial = self.serial;
        self.copied = None;
        self.order.ranks.clear();
        self.unordered_rank = i32::MAX;
        self.shapes.forget();
        self.record_shapes.clear();
        self.record_shape_ids.clear();
        self.shape_fields.clear();
        self.record_key_count = 0;
        self.record_keys.clear();
        self.record_keys_copied = 0;
        self.own_record_keys.clear();
        for text in order {
            self.order.rank(text);
        }
        self.meta.clear();
        self.marked.clear();
        self.marks_copied = 0;
        self.heap.clear();
        self.table.fill([0, EMPTY_SLOT]);
        self.texts.clear();
        self.string_ids.clear();
        self.model_ids.clear();
        self.small_ints.clear();
        self.intern_scalar(KIND_BOOL, 0);
        self.intern_scalar(KIND_BOOL, 1);
        self.intern_block(KIND_SET, &[], 0);
        self.intern_block(KIND_TUPLE, &[], 0);
        for value in SMALL_INT_MIN..=SMALL_INT_MAX {
            let id = self.intern_scalar(KIND_INT, value);
            self.small_ints.push(id);
        }
    }

    /// Ranks texts the store's caller ranked, as a trace's `rankStrings` records.
    pub fn rank_strings<'a>(&mut self, texts: impl IntoIterator<Item = &'a [u16]>) {
        assert!(self.base.is_none(), "an overlay ranks texts");
        for text in texts {
            self.order.rank(text);
        }
    }

    /// Makes the strings ranked from now on unordered: comparing one with another string bails.
    /// A search ranks what ToString makes as it evaluates it, which may be in another order than
    /// TLC's, so their order is TLC's only when the interpreter makes them again.
    pub fn freeze_string_order(&mut self) {
        self.unordered_rank = self.order.ranks.len() as i32;
        self.shapes.forget();
    }

    pub fn has_unordered_strings(&self) -> bool {
        (self.get_order().ranks.len() as i32) > self.unordered_rank
    }

    /// TLC's rank of a text, ranking it if it has none, as `getStringRank` does.
    pub fn get_string_rank(&mut self, text: &[u16]) -> i32 {
        match &self.base {
            // TLC ranks a text when it first meets it, which threads would race to do.
            Some(base) => *base
                .order
                .ranks
                .get(text)
                .expect("a text ranked while workers run"),
            None => self.order.rank(text),
        }
    }

    /// Ranks a text as `get_string_rank` does, and gives the string the store already holds of it
    /// that rank, which it held unranked, as one `\o` made.
    pub fn rank_text(&mut self, text: &[u16]) -> i32 {
        let rank = self.get_string_rank(text);
        if let Some(string) = self.find_str(text) {
            let payload = self.meta(string).payload;
            let known = &mut self.texts[payload as usize];
            if known.rank < 0 {
                known.rank = rank;
                self.shapes.forget();
            }
        }
        rank
    }

    /// TLC's ranked texts, in the order of their ranks, as `getStringOrder` gives them.
    pub fn get_string_order(&self) -> Vec<&[u16]> {
        let order = self.get_order();
        let mut texts = vec![&[][..]; order.ranks.len()];
        for (text, &rank) in &order.ranks {
            texts[rank as usize] = text;
        }
        texts
    }

    /// Bumped on every reset, so that caches keyed by ids can tell they are stale.
    pub fn generation(&self) -> u32 {
        self.generation
    }

    pub fn value_count(&self) -> usize {
        self.meta.len()
    }

    fn get_order(&self) -> &StringOrder {
        self.base.as_ref().map_or(&self.order, |base| &base.order)
    }

    #[inline(always)]
    fn meta(&self, id: Id) -> &Meta {
        &self.meta[id as usize]
    }

    #[inline(always)]
    fn text(&self, index: i32) -> &Text {
        &self.texts[index as usize]
    }

    #[inline(always)]
    pub fn kind_of(&self, id: Id) -> u8 {
        self.meta(id).kind
    }

    #[inline(always)]
    pub fn size_of(&self, id: Id) -> u32 {
        self.meta(id).size
    }

    pub fn offset_of(&self, id: Id) -> u32 {
        self.meta(id).payload as u32
    }

    pub fn hash_of(&self, id: Id) -> u32 {
        self.meta(id).hash
    }

    pub fn int_of(&self, id: Id) -> i32 {
        self.meta(id).payload
    }

    pub fn text_of(&self, id: Id) -> &[u16] {
        &self.text(self.meta(id).payload).units
    }

    /// The string of a text, if the store holds one, without interning it.
    pub fn find_str(&self, units: &[u16]) -> Option<Id> {
        self.string_ids.get(units).copied()
    }

    /// The rank a string or a model value's text had when the store interned it, or -1.
    pub fn text_rank_of(&self, id: Id) -> i32 {
        self.text(self.meta(id).payload).rank
    }

    /// Whether a string or a model value compares with others without bailing: its text was
    /// ranked before `freeze_string_order`.
    pub fn is_text_ordered(&self, id: Id) -> bool {
        self.is_startup_rank(self.text_rank_of(id))
    }

    pub(crate) fn is_startup_rank(&self, rank: i32) -> bool {
        (0..self.unordered_rank).contains(&rank)
    }

    pub fn is_model_id(&self, id: Id) -> bool {
        self.kind_of(id) == KIND_MODEL
    }

    /// A model value named like A_x is typed: TLC compares it only with model values of its type
    /// or untyped ones. Returns its type's character code, or 0 if it is untyped.
    pub fn get_model_type(&self, id: Id) -> u16 {
        self.text(self.meta(id).payload).model_type
    }

    pub fn is_record(&self, id: Id) -> bool {
        self.meta(id).flags & IS_RECORD != 0
    }

    #[inline(always)]
    fn word(&self, at: usize) -> u32 {
        self.heap[at]
    }

    #[inline]
    fn words(&self, offset: usize, length: usize) -> &[u32] {
        if length == 0 {
            &[]
        } else {
            &self.heap[offset..offset + length]
        }
    }

    #[inline]
    pub(crate) fn block(&self, id: Id) -> &[u32] {
        let meta = self.meta(id);
        let length = if meta.kind == KIND_FUNCTION {
            2 * meta.size
        } else {
            meta.size
        };
        self.words(meta.payload as usize, length as usize)
    }

    #[inline]
    pub fn element_at(&self, set: Id, index: u32) -> Id {
        self.word(self.meta(set).payload as usize + index as usize)
    }

    pub fn set_elements(&self, set: Id) -> &[Id] {
        self.block(set)
    }

    pub fn tuple_elements(&self, tuple: Id) -> &[Id] {
        self.block(tuple)
    }

    pub fn bool(&self, value: bool) -> Id {
        if value { TRUE } else { FALSE }
    }

    fn grow_table(&mut self) {
        let slots = self.table.len() * 2;
        let mask = slots - 1;
        let mut next = vec![[0, EMPTY_SLOT]; slots];
        for (index, meta) in self.meta[self.id_base as usize..].iter().enumerate() {
            let mut slot = meta.hash as usize & mask;
            while next[slot][1] != EMPTY_SLOT {
                slot = (slot + 1) & mask;
            }
            next[slot] = [meta.hash, self.id_base + index as Id];
        }
        self.table = next;
        self.mask = mask;
    }

    fn allocate(&mut self, kind: u8, payload: i32, size: u32, hash: u32, slot: usize) -> Id {
        let flags = if matches!(kind, KIND_SET | KIND_FUNCTION | KIND_TUPLE) {
            self.get_flags(kind, payload as usize, size as usize)
        } else {
            0
        };
        let shape = if kind == KIND_FUNCTION
            && flags & IS_RECORD != 0
            && size > 0
            && size as usize <= MAX_SHAPED_FIELDS
        {
            self.intern_record_shape_from_heap(payload as usize, size as usize)
        } else {
            0
        };
        self.allocate_flagged(kind, payload, size, flags, shape, hash, slot)
    }

    #[allow(clippy::too_many_arguments)]
    fn allocate_flagged(
        &mut self,
        kind: u8,
        payload: i32,
        size: u32,
        flags: u8,
        shape: u16,
        hash: u32,
        slot: usize,
    ) -> Id {
        let id = self.value_count() as Id;
        self.meta.push(Meta {
            kind,
            flags,
            shape,
            size,
            payload,
            hash,
        });
        self.table[slot] = [hash, id];
        if (self.meta.len() - self.id_base as usize) * 2 > self.table.len() {
            self.grow_table();
        }
        id
    }

    fn record_flags(&self, offset: usize, size: usize, keys_in_base: bool) -> u8 {
        let mut flags = IS_RECORD;
        let mut largest = 0;
        if !keys_in_base && self.id_base != 0 {
            for &key in self.words(offset, size) {
                largest = largest.max(key);
            }
        }
        for &word in self.words(offset + size, size) {
            let part = self.meta(word);
            largest = largest.max(word);
            flags |= held_flags(part);
        }
        flags
            | if largest < self.id_base {
                BASE_WORDS
            } else {
                0
            }
    }

    fn intern_record_shape_from_heap(&mut self, offset: usize, size: usize) -> u16 {
        let keys = &self.heap[offset..offset + size];
        if let Some(&shape) = self
            .base
            .as_ref()
            .and_then(|base| base.record_shape_ids.get(keys))
            .or_else(|| self.record_shape_ids.get(keys))
        {
            return shape;
        }
        let keys: Box<[Id]> = keys.into();
        self.insert_record_shape(keys)
    }

    fn intern_record_shape(&mut self, keys: &[Id]) -> u16 {
        if keys.is_empty()
            || keys.len() > MAX_SHAPED_FIELDS
            || !keys.iter().all(|&key| self.meta(key).kind == KIND_STRING)
        {
            return 0;
        }
        if let Some(&shape) = self
            .base
            .as_ref()
            .and_then(|base| base.record_shape_ids.get(keys))
            .or_else(|| self.record_shape_ids.get(keys))
        {
            return shape;
        }
        self.insert_record_shape(keys.into())
    }

    fn insert_record_shape(&mut self, keys: Box<[Id]>) -> u16 {
        if self.record_shapes.len() >= u16::MAX as usize {
            return 0;
        }
        let shape = self.record_shapes.len() as u16 + 1;
        let prefix = keys
            .iter()
            .fold(seed(KIND_FUNCTION, keys.len() as u32), |hash, &key| {
                fold(hash, key)
            });
        let row_start = self.shape_fields.len();
        self.shape_fields
            .resize(row_start + KEY_STRIDE, MISSING_FIELD);
        for (position, &key) in keys.iter().enumerate() {
            let slot = self.record_key_slot(key);
            if slot != 0 {
                self.shape_fields[row_start + slot as usize - 1] = position as u8;
            }
        }
        self.record_shapes.push(RecordLayout {
            keys: keys.clone(),
            prefix,
        });
        self.record_shape_ids.insert(keys, shape);
        shape
    }

    fn record_key_slot(&mut self, key: Id) -> u16 {
        debug_assert_eq!(self.meta[key as usize].kind, KIND_STRING);
        let existing = self.meta[key as usize].shape;
        if existing != 0 {
            return existing;
        }
        if self.record_key_count as usize >= KEY_STRIDE {
            return 0;
        }
        self.record_key_count += 1;
        let slot = self.record_key_count;
        self.meta[key as usize].shape = slot;
        if self.base.is_none() && self.copied.is_none() {
            self.record_keys.push(key);
        } else if key < self.id_base {
            self.own_record_keys.push(key);
        }
        slot
    }

    /// The interned record shape id of a record, or 0 if not an interned record.
    #[inline(always)]
    pub fn record_shape_id(&self, id: Id) -> u16 {
        let meta = self.meta(id);
        if meta.kind == KIND_FUNCTION {
            meta.shape
        } else {
            0
        }
    }

    /// Whether a value is a function TLC keeps lazy or holds one, which equality builds.
    pub fn is_kept_lazy(&self, id: Id) -> bool {
        let meta = self.meta(id);
        meta.kind == KIND_LAZY_FUNCTION || meta.flags & HOLDS_LAZY != 0
    }

    pub fn holds_any(&self, id: Id) -> bool {
        let meta = self.meta(id);
        meta.kind == KIND_ANY || meta.flags & HOLDS_ANY != 0
    }

    pub fn holds_table(&self, id: Id) -> bool {
        let meta = self.meta(id);
        meta.kind == KIND_TABLE || meta.flags & HOLDS_TABLE != 0
    }

    /// Whether equality or ordering can fail even for two copies of the same interned id.
    pub fn comparison_can_fail(&self, id: Id) -> bool {
        self.is_kept_lazy(id) || self.holds_any(id) || self.holds_table(id)
    }

    fn get_flags(&self, kind: u8, offset: usize, size: usize) -> u8 {
        let keys = self.words(offset, size);
        let is_record =
            kind == KIND_FUNCTION && keys.iter().all(|&key| self.meta(key).kind == KIND_STRING);
        let is_run = match (keys.first(), keys.last()) {
            (Some(&first), Some(&last)) => {
                let (first, last) = (self.meta(first), self.meta(last));
                first.kind == KIND_INT
                    && last.kind == KIND_INT
                    && i64::from(last.payload) - i64::from(first.payload) == size as i64 - 1
            }
            _ => false,
        };
        let length = if kind == KIND_FUNCTION {
            2 * size
        } else {
            size
        };
        let mut flags = 0;
        let mut largest = 0;
        for &word in self.words(offset, length) {
            let part = self.meta(word);
            largest = largest.max(word);
            flags |= held_flags(part);
        }
        flags
            | if is_record { IS_RECORD } else { 0 }
            | if is_run { IS_INT_RUN } else { 0 }
            | if largest < self.id_base {
                BASE_WORDS
            } else {
                0
            }
    }

    #[inline(always)]
    fn find(&self, hash: u32, is_match: impl Fn(Id) -> bool) -> Result<Id, usize> {
        if let Some(base) = &self.base
            && let Ok(id) = probe(&base.table, base.mask, hash, &is_match)
        {
            return Ok(id);
        }
        probe(&self.table, self.mask, hash, &is_match)
    }

    fn intern_scalar(&mut self, kind: u8, payload: i32) -> Id {
        let hash = mix(imul(kind as u32 + 1, 0x9e3779b1) ^ payload as u32);
        let found = self.find(hash, |id| {
            let meta = self.meta(id);
            meta.kind == kind && meta.payload == payload && meta.size == 0
        });
        match found {
            Ok(id) => id,
            Err(slot) => self.allocate(kind, payload, 0, hash, slot),
        }
    }

    fn find_block(&self, kind: u8, words: &[u32], size: u32, hash: u32) -> Result<Id, usize> {
        self.find(hash, |id| {
            let meta = self.meta(id);
            meta.kind == kind
                && meta.size == size
                && is_same(self.words(meta.payload as usize, words.len()), words)
        })
    }

    fn intern_block(&mut self, kind: u8, words: &[u32], size: u32) -> Id {
        let unmixed = words
            .iter()
            .fold(seed(kind, size), |hash, &word| fold(hash, word));
        let hash = mix(unmixed);
        let found = self.find_block(kind, words, size, hash);
        match found {
            Ok(id) => id,
            Err(slot) => {
                let offset = self.heap.len() as i32;
                self.heap.extend_from_slice(words);
                self.allocate(kind, offset, size, hash, slot)
            }
        }
    }

    fn intern_scratch(&mut self, kind: u8, length: usize, size: u32) -> Id {
        let scratch = take(&mut self.scratch);
        let id = self.intern_block(kind, &scratch[..length], size);
        self.scratch = scratch;
        id
    }

    fn take_scratch(&mut self, length: usize) -> Vec<u32> {
        if self.scratch.len() < length {
            self.scratch.resize(2 * length, 0);
        }
        take(&mut self.scratch)
    }

    fn take_pair_scratch(&mut self, length: usize) -> Vec<u32> {
        if self.pair_scratch.len() < length {
            self.pair_scratch.resize(2 * length, 0);
        }
        take(&mut self.pair_scratch)
    }

    /// An integer, which fails as TLC's arithmetic overflows outside 32 bits.
    pub fn int(&mut self, value: i64) -> Outcome<Id> {
        if (i64::from(SMALL_INT_MIN)..=i64::from(SMALL_INT_MAX)).contains(&value) {
            return Ok(self.small_int(value as i32));
        }
        let Ok(value) = i32::try_from(value) else {
            return Err(Bail("integer overflow"));
        };
        Ok(self.intern_scalar(KIND_INT, value))
    }

    #[inline(always)]
    fn small_int(&self, value: i32) -> Id {
        self.small_ints[(value - SMALL_INT_MIN) as usize]
    }

    #[inline(always)]
    fn position_key(&mut self, index: u32) -> Id {
        let value = index as i64 + 1;
        if value <= i64::from(SMALL_INT_MAX) {
            return self.small_int(value as i32);
        }
        self.intern_scalar(KIND_INT, value as i32)
    }

    fn intern_text(&mut self, units: &[u16], rank: i32) -> i32 {
        let index = self.texts.len() as i32;
        self.texts.push(Text {
            units: units.into(),
            rank,
            model_type: get_model_type(units),
        });
        index
    }

    /// A string. One the spec mentions has a rank already; one it builds keeps whatever rank it
    /// has now.
    pub fn str(&mut self, units: &[u16]) -> Id {
        let known = self
            .base
            .as_ref()
            .and_then(|base| base.string_ids.get(units));
        if let Some(&id) = known.or_else(|| self.string_ids.get(units)) {
            return id;
        }
        let rank = self.get_order().ranks.get(units).copied().unwrap_or(-1);
        let index = self.intern_text(units, rank);
        let id = self.intern_scalar(KIND_STRING, index);
        self.string_ids.insert(units.into(), id);
        id
    }

    pub fn table(&mut self, units: &[u16]) -> Id {
        let hash = mix(units
            .iter()
            .fold(seed(KIND_TABLE, units.len() as u32), |hash, &unit| {
                fold(hash, u32::from(unit))
            }));
        let found = self.find(hash, |id| {
            let meta = self.meta(id);
            meta.kind == KIND_TABLE && *self.text(meta.payload).units == *units
        });
        match found {
            Ok(id) => id,
            Err(slot) => {
                let index = self.intern_text(units, -1);
                self.allocate(KIND_TABLE, index, 0, hash, slot)
            }
        }
    }

    /// A model value, ranked as TLC ranks its name.
    pub fn model(&mut self, units: &[u16]) -> Id {
        let known = self
            .base
            .as_ref()
            .and_then(|base| base.model_ids.get(units));
        if let Some(&id) = known.or_else(|| self.model_ids.get(units)) {
            return id;
        }
        assert!(self.base.is_none(), "a model value made while workers run");
        let rank = self.order.rank(units);
        let index = self.intern_text(units, rank);
        let id = self.intern_scalar(KIND_MODEL, index);
        self.model_ids.insert(units.into(), id);
        id
    }

    fn check_ordered(&self, left: i32, right: i32, reason: &'static str) -> Outcome<()> {
        let unordered = self.unordered_rank;
        if self.text(left).rank >= unordered || self.text(right).rank >= unordered {
            return Err(Bail(reason));
        }
        Ok(())
    }

    fn check_model_types(&self, left: Id, right: Id) -> Outcome<()> {
        let left_type = self.get_model_type(left);
        let right_type = self.get_model_type(right);
        if left_type != 0 && right_type != 0 && left_type != right_type {
            return Err(Bail("differently typed model values"));
        }
        Ok(())
    }

    /// TLC's `Value#compareTo`. Two values TLC can't compare make the store bail. It returns the
    /// numbers the TypeScript store does, not only their signs. A tuple's keys are interned as
    /// they are compared, as they are there.
    pub fn compare(&mut self, left: Id, right: Id) -> Outcome<i32> {
        if left == right && !self.comparison_can_fail(left) {
            return Ok(0);
        }
        let (left_meta, right_meta) = (*self.meta(left), *self.meta(right));
        if left_meta.kind == KIND_ANY {
            return if right_meta.kind == KIND_MODEL {
                Ok(1)
            } else {
                Err(ANY_COMPARISON)
            };
        }
        if left_meta.kind == KIND_LAZY_FUNCTION || right_meta.kind == KIND_LAZY_FUNCTION {
            return Err(self.lazy_comparison(left, right));
        }
        if left_meta.kind == KIND_TABLE || right_meta.kind == KIND_TABLE {
            return Err(TABLE_COMPARISON);
        }
        if left_meta.kind == right_meta.kind {
            return match left_meta.kind {
                KIND_INT => Ok(if left_meta.payload < right_meta.payload {
                    -1
                } else {
                    1
                }),
                KIND_STRING => {
                    let (left, right) = (left_meta.payload, right_meta.payload);
                    self.compare_texts(left, right)
                }
                KIND_BOOL => Ok(if left < right { -1 } else { 1 }),
                KIND_MODEL => {
                    self.check_model_types(left, right)?;
                    let (left, right) = (left_meta.payload, right_meta.payload);
                    self.check_ordered(left, right, "an order of model values the search ranked")?;
                    Ok(self.text(left).rank - self.text(right).rank)
                }
                KIND_SET => self.compare_sets(left, right),
                // Nat is less than Int, and TLC compares STRING with neither
                // (`Naturals.compareTo`, `Integers.compareTo`, `Strings.compareTo`).
                KIND_INFINITE_SET if left_meta.payload.max(right_meta.payload) == STRINGS => {
                    Err(Bail("values TLC can't compare"))
                }
                KIND_INFINITE_SET => Ok(left_meta.payload - right_meta.payload),
                KIND_FUNCTION | KIND_TUPLE => self.compare_functions(left, right),
                _ => Err(Bail("values TLC can't compare")),
            };
        }
        if left_meta.kind == KIND_MODEL {
            return if self.get_model_type(left) == 0 {
                Ok(-1)
            } else {
                Err(Bail("typed model value"))
            };
        }
        if right_meta.kind == KIND_MODEL {
            return if self.get_model_type(right) == 0 {
                Ok(1)
            } else {
                Err(Bail("typed model value"))
            };
        }
        if is_function_kind(left_meta.kind) && is_function_kind(right_meta.kind) {
            return self.compare_functions(left, right);
        }
        Err(Bail("values TLC can't compare"))
    }

    // A text TLC made as it ran, which the store holds unranked, comes after those it interned
    // as it started, and two such compare in the order TLC made them, which the store doesn't
    // know.
    fn compare_texts(&self, left: i32, right: i32) -> Outcome<i32> {
        self.check_ordered(left, right, "an order of strings the search ranked")?;
        match (self.text(left).rank, self.text(right).rank) {
            (-1, -1) => Err(Bail("an order of strings the search made")),
            (_, -1) => Ok(-1),
            (-1, _) => Ok(1),
            (left, right) => Ok(left - right),
        }
    }

    fn compare_sets(&mut self, left: Id, right: Id) -> Outcome<i32> {
        let size = self.size_of(left);
        let right_size = self.size_of(right);
        if size != right_size {
            return Ok(size as i32 - right_size as i32);
        }
        let (left_offset, right_offset) = (self.offset_of(left), self.offset_of(right));
        for index in 0..size {
            let comparison = self.compare(
                self.word((left_offset + index) as usize),
                self.word((right_offset + index) as usize),
            )?;
            if comparison != 0 {
                return Ok(comparison);
            }
        }
        Ok(0)
    }

    fn compare_functions(&mut self, left: Id, right: Id) -> Outcome<i32> {
        let (left_meta, right_meta) = (*self.meta(left), *self.meta(right));
        let size = left_meta.size;
        if size > 0 && right_meta.size > 0 && self.is_record(left) != self.is_record(right) {
            // TLC compares a record only with a record (`RecordValue.compareTo`), which may fail
            // before the sizes decide. Of one size, a function asking compares by its keys, which
            // fail against strings unless they are untyped model values: the evaluator, which
            // knows which TLC built as a record, finds whether it fails.
            let function = if self.is_record(left) {
                &right_meta
            } else {
                &left_meta
            };
            if size != right_meta.size {
                return Err(Bail("record compared with a function"));
            }
            if self.has_untyped_model_key(function) {
                return Err(RECORD_KEYS);
            }
        }
        if size != right_meta.size {
            return Ok(size as i32 - right_meta.size as i32);
        }
        if !are_keys_same(&left_meta, &right_meta) {
            self.check_interval_keys(&left_meta, &right_meta)?;
            for index in 0..size {
                let left_key = self.key_of(&left_meta, index);
                let right_key = self.key_of(&right_meta, index);
                if left_key == right_key && !self.comparison_can_fail(left_key) {
                    continue;
                }
                let comparison = self.compare(left_key, right_key)?;
                if comparison != 0 {
                    return Ok(comparison);
                }
            }
        }
        for index in 0..size {
            let left_value = self.range_value_of(&left_meta, index);
            let right_value = self.range_value_of(&right_meta, index);
            if left_value == right_value && !self.comparison_can_fail(left_value) {
                continue;
            }
            let comparison = self.compare(left_value, right_value)?;
            if comparison != 0 {
                return Ok(comparison);
            }
        }
        Ok(0)
    }

    // TLC holds a function over a run of integers either over an interval (`FcnRcdValue.intv`, as
    // `[i \in 0..n |-> e]` makes one, and a tuple compared with a function) or over the run's
    // elements (as `[i \in {0, 1} |-> e]` makes one), which the store doesn't tell apart. Against
    // a function of its size with an untyped model value among its keys, the first fails
    // (`FcnRcdValue.compareToInterval`, `compareOtherInterval` and `equals`), and the second
    // compares the keys, which the model value passes. The store fails as TLC may, and the
    // evaluator, which knows how TLC built the function, finds whether it does.
    fn check_interval_keys(&self, left: &Meta, right: &Meta) -> Outcome<()> {
        if left.size > 0
            && (self.is_int_run(left) && self.has_untyped_model_key(right)
                || self.is_int_run(right) && self.has_untyped_model_key(left))
        {
            return Err(INTERVAL_KEYS);
        }
        Ok(())
    }

    fn is_int_run(&self, meta: &Meta) -> bool {
        meta.kind == KIND_TUPLE || meta.flags & IS_INT_RUN != 0
    }

    // An untyped model value comes before any value that isn't a model value in TLC's order, so a
    // function holds one among its keys only if its first key is a model value: the keys of any
    // other function aren't read.
    fn has_untyped_model_key(&self, meta: &Meta) -> bool {
        let keys = self.words(meta.payload as usize, meta.size as usize);
        meta.kind == KIND_FUNCTION
            && keys
                .first()
                .is_some_and(|&first| self.kind_of(first) == KIND_MODEL)
            && keys
                .iter()
                .any(|&key| self.kind_of(key) == KIND_MODEL && self.get_model_type(key) == 0)
    }

    #[inline(always)]
    fn key_of(&mut self, meta: &Meta, index: u32) -> Id {
        if meta.kind == KIND_TUPLE {
            self.position_key(index)
        } else {
            self.word(meta.payload as usize + index as usize)
        }
    }

    #[inline(always)]
    fn range_value_of(&self, meta: &Meta, index: u32) -> Id {
        let start = if meta.kind == KIND_TUPLE {
            0
        } else {
            meta.size
        };
        self.word(meta.payload as usize + (start + index) as usize)
    }

    /// TLC's equality. Equal values have equal ids, so two distinct ids are unequal, but TLC
    /// compares composite values element by element up to the first difference, which fails where
    /// those elements are values TLC can't compare. The store bails wherever TLC would fail.
    /// Equal ids, two booleans, integers or strings, and two tuples or sets of different sizes are
    /// told apart in place; the rest goes through `equals_other`.
    #[inline(always)]
    pub fn equals(&mut self, left: Id, right: Id) -> Outcome<bool> {
        if left == right {
            // TLC builds a function it kept lazy to compare it, with itself too.
            if self.comparison_can_fail(left) {
                return Err(if self.holds_table(left) {
                    TABLE_COMPARISON
                } else if self.holds_any(left) {
                    ANY_COMPARISON
                } else {
                    self.lazy_comparison(left, right)
                });
            }
            return Ok(true);
        }
        let (left_meta, right_meta) = (self.meta(left), self.meta(right));
        if left_meta.kind == right_meta.kind
            && (left_meta.kind <= KIND_STRING
                || matches!(left_meta.kind, KIND_TUPLE | KIND_SET)
                    && left_meta.size != right_meta.size)
        {
            return Ok(false);
        }
        self.equals_other(left, right)
    }

    /// TLC's `left.equals(right)` where `left` is the value TLC asks: a function with a key that
    /// isn't a string is no record, so it compares with any function by its keys and values
    /// (`FcnRcdValue.equals`), where `equals`, which doesn't know which of the two TLC asks,
    /// stops in case the record is the one asked.
    /// Equal ids, and two scalars, tuples of different lengths or sets of different sizes of one
    /// kind, are told apart in place, as `equals` tells them.
    #[inline(always)]
    pub fn equals_asked(&mut self, left: Id, right: Id) -> Outcome<bool> {
        let (left_meta, right_meta) = (self.meta(left), self.meta(right));
        if left == right {
            if left_meta.flags & CANT_COMPARE == 0
                && left_meta.kind != KIND_LAZY_FUNCTION
                && left_meta.kind != KIND_ANY
                && left_meta.kind != KIND_TABLE
            {
                return Ok(true);
            }
        } else if left_meta.kind == right_meta.kind
            && (left_meta.kind <= KIND_STRING
                || matches!(left_meta.kind, KIND_TUPLE | KIND_SET)
                    && left_meta.size != right_meta.size)
        {
            return Ok(false);
        }
        self.equals_asked_other(left, right)
    }

    #[inline(never)]
    fn equals_asked_other(&mut self, left: Id, right: Id) -> Outcome<bool> {
        let (left_meta, right_meta) = (*self.meta(left), *self.meta(right));
        let is_record_asked_by_function = is_function_kind(left_meta.kind)
            && is_function_kind(right_meta.kind)
            && left_meta.size > 0
            && right_meta.size > 0
            && !self.is_record(left)
            && self.is_record(right);
        if !is_record_asked_by_function {
            return self.equals(left, right);
        }
        if left_meta.size != right_meta.size {
            return Ok(false);
        }
        for index in 0..left_meta.size {
            let left_key = self.key_of(&left_meta, index);
            let right_key = self.key_of(&right_meta, index);
            if left_key != right_key && !self.equals(left_key, right_key)? {
                return Ok(false);
            }
        }
        Ok(false)
    }

    #[inline(never)]
    fn equals_other(&mut self, left: Id, right: Id) -> Outcome<bool> {
        let (left_kind, right_kind) = (self.kind_of(left), self.kind_of(right));
        if left_kind == KIND_ANY {
            return if right_kind == KIND_MODEL {
                Ok(false)
            } else {
                Err(ANY_COMPARISON)
            };
        }
        if left_kind == KIND_LAZY_FUNCTION || right_kind == KIND_LAZY_FUNCTION {
            return Err(self.lazy_comparison(left, right));
        }
        if left_kind == KIND_TABLE || right_kind == KIND_TABLE {
            return Err(TABLE_COMPARISON);
        }
        if left_kind == right_kind {
            return match left_kind {
                KIND_MODEL => self.check_model_types(left, right).map(|()| false),
                KIND_SET => self.equals_sets(left, right),
                KIND_FUNCTION | KIND_TUPLE => self.equals_functions(left, right),
                // `UserValue.equals` compares.
                KIND_INFINITE_SET => self.compare(left, right).map(|order| order == 0),
                KIND_BOOL | KIND_INT | KIND_STRING => Ok(false),
                _ => Err(Bail("equality of values TLC can't compare")),
            };
        }
        if left_kind == KIND_MODEL {
            return if self.get_model_type(left) == 0 {
                Ok(false)
            } else {
                Err(Bail("typed model value"))
            };
        }
        if right_kind == KIND_MODEL {
            return if self.get_model_type(right) == 0 {
                Ok(false)
            } else {
                Err(Bail("typed model value"))
            };
        }
        if is_function_kind(left_kind) && is_function_kind(right_kind) {
            return self.equals_functions(left, right);
        }
        Err(Bail("equality of values TLC can't compare"))
    }

    // SetEnumValue.equals: sets of one size compare their elements in order up to the first that
    // differ, whose comparison decides, or fails.
    fn equals_sets(&mut self, left: Id, right: Id) -> Outcome<bool> {
        let size = self.size_of(left);
        if size != self.size_of(right) {
            return Ok(false);
        }
        let (left_offset, right_offset) = (self.offset_of(left), self.offset_of(right));
        for index in 0..size {
            let left_element = self.word((left_offset + index) as usize);
            let right_element = self.word((right_offset + index) as usize);
            if left_element != right_element || self.comparison_can_fail(left_element) {
                return self.equals(left_element, right_element);
            }
        }
        Ok(false)
    }

    // The equals of TLC's functions, records and tuples: functions of one size compare their
    // domains in order and then their ranges, up to the first elements that differ.
    fn equals_functions(&mut self, left: Id, right: Id) -> Outcome<bool> {
        let (left_meta, right_meta) = (*self.meta(left), *self.meta(right));
        let size = left_meta.size;
        if size > 0 && right_meta.size > 0 && self.is_record(left) != self.is_record(right) {
            return Err(Bail("record compared with a function"));
        }
        if size != right_meta.size {
            return Ok(false);
        }
        if !are_keys_same(&left_meta, &right_meta) {
            self.check_interval_keys(&left_meta, &right_meta)?;
            for index in 0..size {
                let left_key = self.key_of(&left_meta, index);
                let right_key = self.key_of(&right_meta, index);
                if left_key != right_key || self.comparison_can_fail(left_key) {
                    return self.equals(left_key, right_key);
                }
            }
        }
        for index in 0..size {
            let left_value = self.range_value_of(&left_meta, index);
            let right_value = self.range_value_of(&right_meta, index);
            if left_value != right_value || self.comparison_can_fail(left_value) {
                return self.equals(left_value, right_value);
            }
        }
        Ok(false)
    }

    /// The set of the given elements, in any order and with duplicates.
    pub fn set_of(&mut self, elements: &[Id]) -> Outcome<Id> {
        let length = elements.len();
        if length == 0 {
            return Ok(EMPTY_SET);
        }
        if length == 1 {
            return Ok(self.intern_block(KIND_SET, elements, 1));
        }
        if elements.iter().any(|&element| self.holds_any(element)) {
            return self.set_of_range(elements);
        }
        let mut is_sorted = true;
        for index in 1..length {
            if self.compare(elements[index - 1], elements[index])? >= 0 {
                is_sorted = false;
                break;
            }
        }
        if is_sorted {
            return Ok(self.intern_block(KIND_SET, elements, length as u32));
        }
        let mut words = self.take_scratch(length);
        words[..length].copy_from_slice(elements);
        let id = self.intern_sorted_set(&mut words, length);
        self.scratch = words;
        id
    }

    /// The set of `words`, in any order and with duplicates, as `setOfRange` takes it.
    pub fn set_of_range(&mut self, elements: &[Id]) -> Outcome<Id> {
        let length = elements.len();
        if length == 0 {
            return Ok(EMPTY_SET);
        }
        let mut words = self.take_scratch(length);
        words[..length].copy_from_slice(elements);
        let id = self.intern_sorted_set(&mut words, length);
        self.scratch = words;
        id
    }

    fn intern_sorted_set(&mut self, words: &mut [u32], length: usize) -> Outcome<Id> {
        if words[..length].iter().any(|&word| self.holds_any(word)) {
            // UserValue.compareTo accepts a typed model as its argument, whose reverse
            // comparison fails. ValueVec.sort asks the inserted element as the receiver.
            let mut unique = usize::from(length > 0);
            for index in 1..length {
                let element = words[index];
                let (mut low, mut high, mut position, mut order) = (0, unique, 0, 0);
                while low < high {
                    position = low + (high - low) / 2;
                    order = self.compare(element, words[position])?;
                    if order == 0 {
                        break;
                    }
                    if order < 0 {
                        high = position;
                    } else {
                        low = position + 1;
                    }
                }
                if order != 0 {
                    let at = if order < 0 { position } else { position + 1 };
                    words.copy_within(at..unique, at + 1);
                    words[at] = element;
                    unique += 1;
                }
            }
            return Ok(self.intern_block(KIND_SET, &words[..unique], unique as u32));
        }
        self.sort_words(words, length)?;
        let mut unique = 1;
        for index in 1..length {
            if words[index] != words[unique - 1] {
                words[unique] = words[index];
                unique += 1;
            }
        }
        Ok(self.intern_block(KIND_SET, &words[..unique], unique as u32))
    }

    fn sort_words(&mut self, words: &mut [u32], length: usize) -> Outcome<()> {
        for start in (0..length).step_by(INSERTION_LENGTH) {
            let end = (start + INSERTION_LENGTH).min(length);
            for index in start + 1..end {
                let word = words[index];
                let mut position = index;
                while position > start && self.compare(words[position - 1], word)? > 0 {
                    words[position] = words[position - 1];
                    position -= 1;
                }
                words[position] = word;
            }
        }
        if length <= INSERTION_LENGTH {
            return Ok(());
        }
        let mut other = take(&mut self.sort_scratch);
        if other.len() < length {
            other.resize(2 * length, 0);
        }
        let merged = self.merge_runs(words, &mut other, length);
        self.sort_scratch = other;
        merged
    }

    fn merge_runs(&mut self, words: &mut [u32], other: &mut [u32], length: usize) -> Outcome<()> {
        let mut is_in_words = true;
        let mut width = INSERTION_LENGTH;
        while width < length {
            let (source, target): (&[u32], &mut [u32]) = if is_in_words {
                (&*words, &mut *other)
            } else {
                (&*other, &mut *words)
            };
            for low in (0..length).step_by(2 * width) {
                let middle = (low + width).min(length);
                let high = (low + 2 * width).min(length);
                let (mut left, mut right, mut out) = (low, middle, low);
                while left < middle && right < high {
                    if self.compare(source[left], source[right])? <= 0 {
                        target[out] = source[left];
                        left += 1;
                    } else {
                        target[out] = source[right];
                        right += 1;
                    }
                    out += 1;
                }
                let rest = middle - left;
                target[out..out + rest].copy_from_slice(&source[left..middle]);
                out += rest;
                target[out..out + high - right].copy_from_slice(&source[right..high]);
            }
            is_in_words = !is_in_words;
            width *= 2;
        }
        if !is_in_words {
            words[..length].copy_from_slice(&other[..length]);
        }
        Ok(())
    }

    /// The set of elements already in TLC's order without duplicates.
    pub fn set_of_sorted(&mut self, elements: &[Id]) -> Id {
        self.intern_block(KIND_SET, elements, elements.len() as u32)
    }

    pub fn is_member(&mut self, element: Id, set: Id) -> Outcome<bool> {
        match self.kind_of(set) {
            KIND_ANY => return Ok(true),
            KIND_INFINITE_SET => return self.is_member_of_infinite(element, set),
            KIND_SET => {}
            _ => return Err(Bail("membership in a non-set")),
        }
        let kind = self.kind_of(element);
        if kind <= KIND_STRING && self.size_of(set) as usize <= SHORT_SCALAR_SET {
            let elements = self.set_elements(set);
            if elements.iter().all(|&value| self.kind_of(value) == kind) {
                return Ok(elements.contains(&element));
            }
        }
        // TLC compares the element with the set's, which builds a function it kept lazy.
        if self.size_of(set) > 0 {
            if self.is_kept_lazy(element) || self.is_kept_lazy(set) {
                let is_failing = self.is_lazy_over_non_set(element)
                    && !self.is_kept_lazy(set)
                    && !self.holds_any(set)
                    && self
                        .set_elements(set)
                        .iter()
                        .all(|&value| self.kind_of(value) != KIND_MODEL);
                return Err(if is_failing {
                    NON_SET_LAZY_FUNCTION
                } else {
                    LAZY_FUNCTION
                });
            }
            if self.holds_any(element) || self.holds_any(set) {
                let kind = self.kind_of(element);
                let models = kind == KIND_ANY
                    && self
                        .set_elements(set)
                        .iter()
                        .all(|&value| self.kind_of(value) == KIND_MODEL);
                let any = kind == KIND_MODEL
                    && self
                        .set_elements(set)
                        .iter()
                        .all(|&value| self.kind_of(value) == KIND_ANY);
                if models || any {
                    let untyped = if models {
                        self.set_elements(set)
                            .iter()
                            .all(|&value| self.get_model_type(value) == 0)
                    } else {
                        self.get_model_type(element) == 0
                    };
                    return if untyped {
                        Ok(false)
                    } else {
                        Err(Bail(
                            "unsupported: ANY membership without its normalization phase",
                        ))
                    };
                }
                return Err(ANY_COMPARISON);
            }
        }
        if self.is_member_by_id(element, set) {
            return self.holds_id(set, element);
        }
        if self.find_in_block(set, element)? != -1 {
            return Ok(true);
        }
        let size = self.size_of(set) as usize;
        let offset = self.offset_of(set) as usize;
        let kind = self.kind_of(element);
        if size > 0
            && kind <= KIND_STRING
            && self.kind_of(self.word(offset)) == kind
            && self.kind_of(self.word(offset + size - 1)) == kind
        {
            return Ok(false);
        }
        // SetEnumValue.member binary-searches a set TLC has normalized with the element's
        // compareTo, which fails for values TLC can't compare, so a miss makes the same
        // comparisons, in the same order.
        let (mut low, mut high) = (0, size);
        while low < high {
            let middle = low + ((high - low) >> 1);
            let comparison = self.compare(element, self.word(offset + middle))?;
            if comparison == 0 {
                return Ok(true);
            }
            if comparison < 0 {
                high = middle;
            } else {
                low = middle + 1;
            }
        }
        // A set TLC hasn't normalized, a set enumeration's, it checks element by element with
        // equals, which fails on a value of another kind. A set holds one kind of value after any
        // untyped model values, which come first, so its first and its last element are the kinds
        // to check.
        if size > 0 {
            self.check_comparable(element, self.word(offset))?;
            if size > 1 {
                self.check_comparable(element, self.word(offset + size - 1))?;
            }
        }
        Ok(false)
    }

    /// Whether a set holds an element, where [`Self::is_member`] answers by scanning the set for
    /// the element's id: a set short enough to scan, with neither holding a function TLC keeps
    /// lazy or ANY, and no comparison of TLC's search able to fail. Elsewhere, `None`.
    pub fn find_in_set(&mut self, set: Id, element: Id) -> Option<bool> {
        let meta = *self.meta(set);
        let size = meta.size as usize;
        if meta.kind != KIND_SET
            || size == 0
            || size > SCANNED_SIZE
            || meta.flags & IS_INT_RUN != 0
            || self.comparison_can_fail(set)
            || self.comparison_can_fail(element)
            || !self.is_member_by_id(element, set)
        {
            return None;
        }
        Some(position_of(self.words(meta.payload as usize, size), element).is_some())
    }

    fn holds_id(&mut self, set: Id, element: Id) -> Outcome<bool> {
        if self.size_of(set) as usize <= SCANNED_SIZE && self.meta(set).flags & IS_INT_RUN == 0 {
            return Ok(position_of(self.set_elements(set), element).is_some());
        }
        Ok(self.find_in_block(set, element)? != -1)
    }

    fn check_comparable(&self, left: Id, right: Id) -> Outcome<()> {
        let (left_kind, right_kind) = (self.kind_of(left), self.kind_of(right));
        if left_kind == right_kind {
            if left_kind == KIND_MODEL {
                self.check_model_types(left, right)?;
            }
            return Ok(());
        }
        if left_kind == KIND_MODEL || right_kind == KIND_MODEL {
            let model = if left_kind == KIND_MODEL { left } else { right };
            if self.get_model_type(model) != 0 {
                return Err(Bail("typed model value"));
            }
            return Ok(());
        }
        if is_function_kind(left_kind) && is_function_kind(right_kind) {
            return Ok(());
        }
        Err(Bail("membership of a value TLC can't compare"))
    }

    fn merge(
        &mut self,
        left: Id,
        right: Id,
        capacity: usize,
        keep: Merge,
    ) -> Outcome<(Vec<u32>, usize)> {
        let (left_size, right_size) = (self.size_of(left) as usize, self.size_of(right) as usize);
        let (left_offset, right_offset) = (
            self.offset_of(left) as usize,
            self.offset_of(right) as usize,
        );
        let mut merged = self.take_scratch(capacity);
        let mut length = 0;
        let (mut left_index, mut right_index) = (0, 0);
        while left_index < left_size && right_index < right_size {
            let left_element = self.word(left_offset + left_index);
            let right_element = self.word(right_offset + right_index);
            if left_element == right_element && !self.comparison_can_fail(left_element) {
                if keep != Merge::Difference {
                    merged[length] = left_element;
                    length += 1;
                }
                left_index += 1;
                right_index += 1;
                continue;
            }
            let comparison = match self.compare(left_element, right_element) {
                Ok(comparison) => comparison,
                Err(bail) => {
                    self.scratch = merged;
                    return Err(bail);
                }
            };
            if comparison < 0 {
                if keep != Merge::Intersection {
                    merged[length] = left_element;
                    length += 1;
                }
                left_index += 1;
            } else {
                if keep == Merge::Union {
                    merged[length] = right_element;
                    length += 1;
                }
                right_index += 1;
            }
        }
        if keep != Merge::Intersection {
            for index in left_index..left_size {
                merged[length] = self.word(left_offset + index);
                length += 1;
            }
        }
        if keep == Merge::Union {
            for index in right_index..right_size {
                merged[length] = self.word(right_offset + index);
                length += 1;
            }
        }
        Ok((merged, length))
    }

    fn finish_merge(&mut self, merged: Vec<u32>, length: usize, operands: &[Id]) -> Id {
        self.scratch = merged;
        for &operand in operands {
            if length == self.size_of(operand) as usize {
                return operand;
            }
        }
        self.intern_scratch(KIND_SET, length, length as u32)
    }

    pub fn union(&mut self, left: Id, right: Id) -> Outcome<Id> {
        let (left_size, right_size) = (self.size_of(left), self.size_of(right));
        if left_size == 0 {
            return Ok(right);
        }
        if right_size == 0 || left == right && !self.comparison_can_fail(left) {
            return Ok(left);
        }
        let single = match (left_size, right_size) {
            (_, 1) => Some((left, self.word(self.offset_of(right) as usize))),
            (1, _) => Some((right, self.word(self.offset_of(left) as usize))),
            _ => None,
        };
        if let Some((set, element)) = single
            && let Some(union) = self.with_comparable_element(set, element)?
        {
            return Ok(union);
        }
        let capacity = (left_size + right_size) as usize;
        let (merged, length) = self.merge(left, right, capacity, Merge::Union)?;
        Ok(self.finish_merge(merged, length, &[left, right]))
    }

    /// `UNION sets`, where the elements of `sets` are sets and no comparison of two of their
    /// elements can fail, so that the order it compares them in doesn't show. Elsewhere, and of
    /// fewer than [`MANY_SETS`], `None`.
    pub fn union_of(&mut self, sets: Id) -> Option<Id> {
        if (self.size_of(sets) as usize) < MANY_SETS {
            return None;
        }
        let elements = self.shape_in_sets(sets)?;
        let sets = self.set_elements(sets).to_vec();
        let union = self.union_comparable(&sets);
        if self.size_of(union) > 0 {
            self.note_set_shape(union, elements);
        }
        Some(union)
    }

    /// The union of sets no two of whose elements fail to compare. It merges each with those
    /// before it only once they are at most twice as long, so an element is moved a logarithmic
    /// number of times, and interns the union alone.
    pub fn union_comparable(&mut self, sets: &[Id]) -> Id {
        let sets: Vec<Id> = sets
            .iter()
            .copied()
            .filter(|&set| self.size_of(set) > 0)
            .collect();
        match sets[..] {
            [] => return EMPTY_SET,
            [set] => return set,
            [left, right] => {
                return self
                    .union(left, right)
                    .expect("elements that compare without failing");
            }
            _ => {}
        }
        let mut words = take(&mut self.scratch);
        let mut merged = take(&mut self.sort_scratch);
        words.clear();
        let mut starts: Vec<usize> = Vec::new();
        for (index, &set) in sets.iter().enumerate() {
            starts.push(words.len());
            words.extend_from_slice(self.set_elements(set));
            let is_last = index + 1 == sets.len();
            while let [.., left, right] = starts[..]
                && (is_last || right - left < 2 * (words.len() - right))
            {
                self.merge_last(&mut words, &mut merged, left, right);
                starts.pop();
            }
        }
        self.sort_scratch = merged;
        let length = words.len();
        self.finish_merge(words, length, &sets)
    }

    // Merges the sorted runs from `left` and from `right` on, the last two of `words`.
    fn merge_last(
        &mut self,
        words: &mut Vec<u32>,
        merged: &mut Vec<u32>,
        left: usize,
        right: usize,
    ) {
        merged.clear();
        let (mut low, mut high) = (left, right);
        while low < right && high < words.len() {
            let (first, second) = (words[low], words[high]);
            let is_same = first == second;
            let is_first = is_same
                || self
                    .compare(first, second)
                    .expect("elements that compare without failing")
                    < 0;
            merged.push(if is_first { first } else { second });
            low += usize::from(is_first);
            high += usize::from(is_same || !is_first);
        }
        merged.extend_from_slice(&words[low..right]);
        merged.extend_from_slice(&words[high..]);
        words.truncate(left);
        words.extend_from_slice(merged);
    }

    fn with_comparable_element(&mut self, set: Id, element: Id) -> Outcome<Option<Id>> {
        let Some(joined) = self.joined_element_shape(element, set) else {
            return Ok(None);
        };
        let size = self.size_of(set) as usize;
        let offset = self.offset_of(set) as usize;
        let (mut low, mut high) = (0, size);
        while low < high {
            let middle = low + ((high - low) >> 1);
            let current = self.word(offset + middle);
            let comparison = if current == element {
                0
            } else {
                self.compare(element, current)?
            };
            if comparison == 0 {
                return Ok(Some(set));
            }
            if comparison < 0 {
                high = middle;
            } else {
                low = middle + 1;
            }
        }
        let mut words = self.take_scratch(size + 1);
        words[..low].copy_from_slice(&self.heap[offset..offset + low]);
        words[low] = element;
        words[low + 1..=size].copy_from_slice(&self.heap[offset + low..offset + size]);
        self.scratch = words;
        let union = self.intern_scratch(KIND_SET, size + 1, size as u32 + 1);
        self.note_set_shape(union, joined);
        Ok(Some(union))
    }

    pub fn intersection(&mut self, left: Id, right: Id) -> Outcome<Id> {
        let (left_size, right_size) = (self.size_of(left), self.size_of(right));
        if left_size == 0 || left == right && !self.comparison_can_fail(left) {
            return Ok(left);
        }
        if right_size == 0 {
            return Ok(right);
        }
        let (merged, length) = self.merge(left, right, left_size as usize, Merge::Intersection)?;
        Ok(self.finish_merge(merged, length, &[left]))
    }

    pub fn difference(&mut self, left: Id, right: Id) -> Outcome<Id> {
        let (left_size, right_size) = (self.size_of(left), self.size_of(right));
        if left_size == 0 || right_size == 0 {
            return Ok(left);
        }
        if left == right && !self.comparison_can_fail(left) {
            return Ok(EMPTY_SET);
        }
        let (merged, length) = self.merge(left, right, left_size as usize, Merge::Difference)?;
        Ok(self.finish_merge(merged, length, &[left]))
    }

    pub fn is_subset(&mut self, left: Id, right: Id) -> Outcome<bool> {
        if left == right && !self.comparison_can_fail(left) {
            return Ok(true);
        }
        let left_size = self.size_of(left);
        let offset = self.offset_of(left) as usize;
        for index in 0..left_size as usize {
            if !self.is_member(self.word(offset + index), right)? {
                return Ok(false);
            }
        }
        // TLC still compares the elements of a larger set, which may fail.
        Ok(left_size <= self.size_of(right))
    }

    pub fn with_element(&mut self, set: Id, element: Id) -> Outcome<Id> {
        let size = self.size_of(set) as usize;
        let offset = self.offset_of(set) as usize;
        let mut merged = self.take_scratch(size + 1);
        let mut length = 0;
        let mut is_inserted = false;
        for index in 0..size {
            let current = self.word(offset + index);
            if current == element && !self.comparison_can_fail(element) {
                self.scratch = merged;
                return Ok(set);
            }
            if !is_inserted {
                let comparison = match self.compare(element, current) {
                    Ok(comparison) => comparison,
                    Err(bail) => {
                        self.scratch = merged;
                        return Err(bail);
                    }
                };
                if comparison < 0 {
                    merged[length] = element;
                    length += 1;
                    is_inserted = true;
                }
            }
            merged[length] = current;
            length += 1;
        }
        if !is_inserted {
            merged[length] = element;
            length += 1;
        }
        self.scratch = merged;
        Ok(self.intern_scratch(KIND_SET, length, length as u32))
    }

    pub fn tuple_of(&mut self, elements: &[Id]) -> Id {
        if elements.is_empty() {
            return EMPTY_TUPLE;
        }
        self.intern_block(KIND_TUPLE, elements, elements.len() as u32)
    }

    pub fn create_record_shape(&mut self, keys: &[Id]) -> RecordShape {
        let prefix = keys
            .iter()
            .fold(seed(KIND_FUNCTION, keys.len() as u32), |hash, &key| {
                fold(hash, key)
            });
        let shape_id = self.intern_record_shape(keys);
        let is_overlay = self.base.is_some() || self.copied.is_some();
        let is_overlay_local = is_overlay && shape_id > self.shape_base;
        RecordShape {
            keys: keys.to_vec(),
            prefix,
            shape_id,
            serial: if is_overlay_local {
                self.serial
            } else {
                self.owner_serial
            },
            generation: self.generation,
            epoch: if is_overlay_local {
                self.attach_epoch
            } else {
                0
            },
        }
    }

    /// The record of a shape with these values, which are as many as its keys. It is looked up
    /// against the shape's keys and the values where they are, and copied only when new.
    pub fn record_of(&mut self, shape: &RecordShape, values: &[Id]) -> Id {
        let size = shape.keys.len();
        let values = &values[..size];
        let unmixed = values
            .iter()
            .fold(shape.prefix, |hash, &value| fold(hash, value));
        let hash = mix(unmixed);
        let is_overlay = self.base.is_some() || self.copied.is_some();
        let shape_id = if shape.shape_id != 0
            && shape.generation == self.generation
            && ((shape.epoch == 0
                && shape.serial == self.owner_serial
                && (!is_overlay || shape.shape_id <= self.shape_base))
                || (shape.epoch != 0
                    && shape.serial == self.serial
                    && shape.epoch == self.attach_epoch))
        {
            shape.shape_id
        } else {
            0
        };
        let found = if shape_id != 0 {
            self.find(hash, |id| {
                let meta = self.meta(id);
                meta.shape == shape_id
                    && meta.kind == KIND_FUNCTION
                    && is_same(self.words(meta.payload as usize + size, size), values)
            })
        } else {
            self.find(hash, |id| {
                let meta = self.meta(id);
                let other = meta.payload as usize;
                meta.kind == KIND_FUNCTION
                    && meta.size == size as u32
                    && is_same(self.words(other + size, size), values)
                    && is_same(self.words(other, size), &shape.keys)
            })
        };
        match found {
            Ok(id) => id,
            Err(slot) => {
                let start = self.heap.len();
                self.heap.extend_from_slice(&shape.keys);
                self.heap.extend_from_slice(values);
                if shape_id != 0 {
                    let flags = self.record_flags(start, size, shape_id <= self.shape_base);
                    self.allocate_flagged(
                        KIND_FUNCTION,
                        start as i32,
                        size as u32,
                        flags,
                        shape_id,
                        hash,
                        slot,
                    )
                } else {
                    self.allocate(KIND_FUNCTION, start as i32, size as u32, hash, slot)
                }
            }
        }
    }

    /// A record with the same shape and keys as `record`, replacing its range with `values`.
    pub fn record_with_values(&mut self, record: Id, values: &[Id]) -> Id {
        let meta = *self.meta(record);
        let size = meta.size as usize;
        let shape_id = meta.shape;
        debug_assert!(meta.kind == KIND_FUNCTION && shape_id != 0 && values.len() == size);
        let prefix = self.record_shapes[shape_id as usize - 1].prefix;
        let unmixed = values.iter().fold(prefix, |hash, &value| fold(hash, value));
        let hash = mix(unmixed);
        let found = self.find(hash, |id| {
            let other = self.meta(id);
            other.shape == shape_id
                && other.kind == KIND_FUNCTION
                && is_same(self.words(other.payload as usize + size, size), values)
        });
        match found {
            Ok(id) => id,
            Err(slot) => {
                let start = self.heap.len();
                let key_offset = meta.payload as usize;
                self.heap.extend_from_within(key_offset..key_offset + size);
                self.heap.extend_from_slice(values);
                let flags = self.record_flags(start, size, shape_id <= self.shape_base);
                self.allocate_flagged(
                    KIND_FUNCTION,
                    start as i32,
                    meta.size,
                    flags,
                    shape_id,
                    hash,
                    slot,
                )
            }
        }
    }

    fn is_position_keys(&self, keys: &[Id]) -> bool {
        keys.iter().enumerate().all(|(index, &key)| {
            let meta = self.meta(key);
            meta.kind == KIND_INT && i64::from(meta.payload) == index as i64 + 1
        })
    }

    /// The function with the given domain in TLC's order and the range in the same order. A
    /// domain of 1..n makes a tuple.
    pub fn function_of_sorted(&mut self, domain: &[Id], range: &[Id]) -> Id {
        let size = domain.len();
        if size == 0 {
            return EMPTY_TUPLE;
        }
        if self.is_position_keys(domain) {
            return self.intern_block(KIND_TUPLE, &range[..size], size as u32);
        }
        let mut words = self.take_pair_scratch(2 * size);
        words[..size].copy_from_slice(domain);
        words[size..2 * size].copy_from_slice(&range[..size]);
        let id = self.intern_block(KIND_FUNCTION, &words[..2 * size], size as u32);
        self.pair_scratch = words;
        id
    }

    fn intern_pairs(&mut self, words: &[u32], size: usize) -> Id {
        if self.is_position_keys(&words[..size]) {
            return self.intern_block(KIND_TUPLE, &words[size..2 * size], size as u32);
        }
        self.intern_block(KIND_FUNCTION, &words[..2 * size], size as u32)
    }

    /// The function from the elements of a set, in its order, to `values`, one for each.
    pub fn function_over_set(&mut self, set: Id, values: &[Id]) -> Id {
        let size = self.size_of(set) as usize;
        if size == 0 {
            return EMPTY_TUPLE;
        }
        let offset = self.offset_of(set) as usize;
        if self.is_position_keys(self.words(offset, size)) {
            return self.intern_block(KIND_TUPLE, &values[..size], size as u32);
        }
        let mut words = self.take_pair_scratch(2 * size);
        words[..size].copy_from_slice(self.words(offset, size));
        words[size..2 * size].copy_from_slice(&values[..size]);
        let id = self.intern_block(KIND_FUNCTION, &words[..2 * size], size as u32);
        self.pair_scratch = words;
        id
    }

    /// The function of the given pairs, keys in any order but without duplicates.
    pub fn function_of(&mut self, keys: &[Id], values: &[Id]) -> Outcome<Id> {
        let size = keys.len();
        let mut is_sorted = true;
        for index in 1..size {
            if self.compare(keys[index - 1], keys[index])? >= 0 {
                is_sorted = false;
                break;
            }
        }
        if is_sorted {
            return Ok(self.function_of_sorted(keys, values));
        }
        if size <= INSERTION_LENGTH {
            let mut words = self.take_scratch(2 * size);
            let sorted = self.insert_pairs(&mut words, keys, values);
            let id = sorted.map(|()| self.intern_pairs(&words, size));
            self.scratch = words;
            return id;
        }
        let mut order: Vec<usize> = (0..size).collect();
        self.merge_sort(&mut order, keys)?;
        let domain: Vec<Id> = order.iter().map(|&index| keys[index]).collect();
        let range: Vec<Id> = order.iter().map(|&index| values[index]).collect();
        Ok(self.function_of_sorted(&domain, &range))
    }

    /// The function over the keys of both functions, with `combine`'s value of the two at a key of
    /// both, asked in the order of the keys. `None`, with nothing asked, where comparing two of the
    /// keys could fail, a tuple's keys aren't all interned, or there are fewer than [`MANY_KEYS`].
    pub fn merge_functions(
        &mut self,
        left: Id,
        right: Id,
        mut combine: impl FnMut(&mut Store, Id, Id) -> Outcome<Id>,
    ) -> Outcome<Option<Id>> {
        let is_long_tuple =
            |meta: &Meta| meta.kind == KIND_TUPLE && meta.size > SMALL_INT_MAX as u32;
        if ((self.size_of(left) + self.size_of(right)) as usize) < MANY_KEYS
            || is_long_tuple(self.meta(left))
            || is_long_tuple(self.meta(right))
            || !self.are_keys_comparable(&[left, right])
        {
            return Ok(None);
        }
        let is_left_longer = self.size_of(left) >= self.size_of(right);
        let (long, short) = if is_left_longer {
            (left, right)
        } else {
            (right, left)
        };
        let (long, short) = (*self.meta(long), *self.meta(short));
        let (long_size, short_size) = (long.size as usize, short.size as usize);
        let most = long_size + short_size;
        let is_searched = short_size * 2 * (long_size.max(1).ilog2() as usize + 1) <= long_size;
        let mut words = self.take_pair_scratch(2 * most);
        let (mut size, mut from) = (0, 0);
        let mut merge = |store: &mut Store| {
            for index in 0..short_size as u32 {
                let key = store.key_of(&short, index);
                let (at, is_found) = if is_searched {
                    store.search_keys(&long, from, key)?
                } else {
                    store.scan_keys(&long, from, key)?
                };
                store.copy_pairs(&long, from..at, &mut words, size, most);
                size += at - from;
                let mut value = store.range_value_of(&short, index);
                if is_found {
                    let other = store.range_value_of(&long, at as u32);
                    value = if is_left_longer {
                        combine(store, other, value)?
                    } else {
                        combine(store, value, other)?
                    };
                }
                words[size] = key;
                words[most + size] = value;
                size += 1;
                from = at + usize::from(is_found);
            }
            store.copy_pairs(&long, from..long_size, &mut words, size, most);
            size += long_size - from;
            words.copy_within(most..most + size, size);
            Ok(store.intern_pairs(&words, size))
        };
        let merged = merge(self);
        self.pair_scratch = words;
        merged.map(Some)
    }

    // Where a key is, or would be, among a function's keys from a position on.
    fn search_keys(&mut self, function: &Meta, from: usize, key: Id) -> Outcome<(usize, bool)> {
        let (mut low, mut high) = (from, function.size as usize);
        while low < high {
            let middle = low + ((high - low) >> 1);
            let current = self.key_of(function, middle as u32);
            if current == key {
                return Ok((middle, true));
            }
            if self.compare(current, key)? < 0 {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        Ok((low, false))
    }

    fn scan_keys(&mut self, function: &Meta, from: usize, key: Id) -> Outcome<(usize, bool)> {
        for index in from..function.size as usize {
            let current = self.key_of(function, index as u32);
            if current == key {
                return Ok((index, true));
            }
            if self.compare(current, key)? > 0 {
                return Ok((index, false));
            }
        }
        Ok((function.size as usize, false))
    }

    // Copies a function's keys at the positions to `words[to..]` and its values `apart` on.
    fn copy_pairs(
        &mut self,
        function: &Meta,
        positions: Range<usize>,
        words: &mut [u32],
        to: usize,
        apart: usize,
    ) {
        let (offset, length) = (function.payload as usize, positions.len());
        let mut values = offset;
        if function.kind == KIND_TUPLE {
            for (word, position) in words[to..].iter_mut().zip(positions.clone()) {
                *word = self.position_key(position as u32);
            }
        } else {
            words[to..to + length].copy_from_slice(self.words(offset + positions.start, length));
            values += function.size as usize;
        }
        words[to + apart..to + apart + length]
            .copy_from_slice(self.words(values + positions.start, length));
    }

    /// The position of a key among a function's keys, as comparing them one by one finds it.
    /// `None` where a comparison could fail, or a function that is no tuple has fewer than
    /// [`MANY_KEYS`].
    pub fn find_comparable_key(&mut self, function: Id, key: Id) -> Outcome<Option<Option<u32>>> {
        let is_comparable = if self.kind_of(function) == KIND_TUPLE {
            self.kind_of(key) == KIND_INT
        } else {
            self.size_of(function) as usize >= MANY_KEYS && self.is_key_comparable(function, key)
        };
        if !is_comparable {
            return Ok(None);
        }
        let position = self.find_key(function, key)?;
        Ok(Some(u32::try_from(position).ok()))
    }

    fn insert_pairs(&mut self, words: &mut [u32], keys: &[Id], values: &[Id]) -> Outcome<()> {
        let size = keys.len();
        for (index, &key) in keys.iter().enumerate() {
            let mut position = index;
            while position > 0 && self.compare(words[position - 1], key)? > 0 {
                words[position] = words[position - 1];
                words[size + position] = words[size + position - 1];
                position -= 1;
            }
            words[position] = key;
            words[size + position] = values[index];
        }
        Ok(())
    }

    fn merge_sort(&mut self, order: &mut [usize], keys: &[Id]) -> Outcome<()> {
        if order.len() <= 1 {
            return Ok(());
        }
        let middle = order.len() / 2;
        self.merge_sort(&mut order[..middle], keys)?;
        self.merge_sort(&mut order[middle..], keys)?;
        let mut merged = Vec::with_capacity(order.len());
        let (mut left, mut right) = (0, middle);
        while left < middle && right < order.len() {
            if self.compare(keys[order[left]], keys[order[right]])? <= 0 {
                merged.push(order[left]);
                left += 1;
            } else {
                merged.push(order[right]);
                right += 1;
            }
        }
        merged.extend_from_slice(&order[left..middle]);
        merged.extend_from_slice(&order[right..]);
        order.copy_from_slice(&merged);
        Ok(())
    }

    /// A function's key at a position. A tuple's key is interned as it is read, as it is there.
    pub fn get_key(&mut self, function: Id, index: u32) -> Id {
        let meta = *self.meta(function);
        self.key_of(&meta, index)
    }

    /// A function's key at a position, if it is interned: always, except for the key of a tuple
    /// beyond the small integers that hasn't been read.
    pub fn peek_key(&self, function: Id, index: u32) -> Option<Id> {
        if self.kind_of(function) != KIND_TUPLE {
            return Some(self.word((self.offset_of(function) + index) as usize));
        }
        let value = index as i64 + 1;
        if value <= i64::from(SMALL_INT_MAX) {
            return Some(self.small_int(value as i32));
        }
        None
    }

    #[inline]
    pub fn get_range_value(&self, function: Id, index: u32) -> Id {
        let meta = self.meta(function);
        let start = if meta.kind == KIND_TUPLE {
            0
        } else {
            meta.size
        };
        self.word((meta.payload as u32 + start + index) as usize)
    }

    /// The position of a key in the domain of a function, or -1.
    pub fn find_key(&mut self, function: Id, key: Id) -> Outcome<i32> {
        if self.kind_of(function) == KIND_TUPLE {
            let key = *self.meta(key);
            if key.kind != KIND_INT {
                return Ok(-1);
            }
            let position = i64::from(key.payload) - 1;
            return Ok(
                if position >= 0 && position < i64::from(self.size_of(function)) {
                    position as i32
                } else {
                    -1
                },
            );
        }
        self.find_in_block(function, key)
    }

    fn find_in_block(&mut self, block: Id, key: Id) -> Outcome<i32> {
        let meta = *self.meta(block);
        let (offset, size) = (meta.payload as usize, meta.size as usize);
        let key_meta = *self.meta(key);
        // TLC compares a key that is or holds a function it keeps lazy, which fails, where the
        // store would find it by its id.
        if size > 0 {
            if self.is_kept_lazy(key) {
                return Err(LAZY_FUNCTION);
            }
            if self.holds_any(key) {
                return Err(ANY_COMPARISON);
            }
        }
        if meta.kind == KIND_FUNCTION
            && meta.shape != 0
            && key_meta.kind == KIND_STRING
            && key_meta.shape != 0
            && (size <= LINEAR_SIZE || !self.has_unordered_strings())
        {
            let pos = self.shape_fields
                [(meta.shape as usize - 1) * KEY_STRIDE + (key_meta.shape as usize - 1)];
            if pos != MISSING_FIELD {
                return Ok(i32::from(pos));
            }
            if size <= LINEAR_SIZE {
                return Ok(-1);
            }
        }
        if meta.flags & IS_INT_RUN != 0 && key_meta.kind == KIND_INT {
            let low = self.meta(self.word(offset)).payload;
            let position = i64::from(key_meta.payload) - i64::from(low);
            return Ok(if position >= 0 && position < size as i64 {
                position as i32
            } else {
                -1
            });
        }
        if size <= LINEAR_SIZE || size <= SCANNED_SIZE && self.is_key_comparable(block, key) {
            return Ok(position_of(self.words(offset, size), key).map_or(-1, |index| index as i32));
        }
        self.search_comparing(offset, size, key)
    }

    #[inline(never)]
    fn search_comparing(&mut self, offset: usize, size: usize, key: Id) -> Outcome<i32> {
        let (mut low, mut high) = (0i64, size as i64 - 1);
        while low <= high {
            let middle = (low + high) >> 1;
            let current = self.word(offset + middle as usize);
            if current == key {
                return Ok(middle as i32);
            }
            if self.compare(current, key)? < 0 {
                low = middle + 1;
            } else {
                high = middle - 1;
            }
        }
        Ok(-1)
    }

    /// `f[k]`. A tuple or a function over a run of integers, at an integer in its domain, finds
    /// its value by subtraction in place; the rest goes through `apply_other`.
    #[inline(always)]
    pub fn apply(&mut self, function: Id, key: Id) -> Outcome<Id> {
        let (meta, key_meta) = (self.meta(function), self.meta(key));
        let run = match meta.kind {
            _ if key_meta.kind != KIND_INT => None,
            KIND_TUPLE => Some((1, 0)),
            KIND_FUNCTION if meta.flags & IS_INT_RUN != 0 => Some((
                self.meta(self.word(meta.payload as usize)).payload,
                meta.size,
            )),
            _ => None,
        };
        if let Some((low, values)) = run {
            let position = i64::from(key_meta.payload) - i64::from(low);
            if position >= 0 && position < i64::from(meta.size) {
                return Ok(self.word((meta.payload as u32 + values) as usize + position as usize));
            }
        }
        self.apply_other(function, key)
    }

    #[inline(never)]
    fn apply_other(&mut self, function: Id, key: Id) -> Outcome<Id> {
        let meta = *self.meta(function);
        if meta.kind == KIND_FUNCTION
            && meta.shape != 0
            && (meta.size as usize <= LINEAR_SIZE || !self.has_unordered_strings())
        {
            let key_meta = *self.meta(key);
            if key_meta.kind == KIND_STRING && key_meta.shape != 0 {
                let pos = self.shape_fields
                    [(meta.shape as usize - 1) * KEY_STRIDE + (key_meta.shape as usize - 1)];
                if pos != MISSING_FIELD {
                    return Ok(self.word(meta.payload as usize + meta.size as usize + pos as usize));
                }
            }
        }
        // An id among so few keys is its position, unless TLC compares the key, which fails.
        if meta.kind == KIND_FUNCTION && meta.size as usize <= LINEAR_SIZE {
            let (offset, size) = (meta.payload as usize, meta.size as usize);
            if let Some(position) = position_of(self.words(offset, size), key)
                && !self.comparison_can_fail(key)
            {
                return Ok(self.word(offset + size + position));
            }
        }
        if !is_function_kind(meta.kind) {
            return Err(Bail("applied a non-function"));
        }
        let position = self.find_key(function, key)?;
        if position == -1 {
            return Err(Bail("applied a function outside its domain"));
        }
        Ok(self.get_range_value(function, position as u32))
    }

    fn intern_patched(&mut self, function: Id, count: usize) -> Id {
        let meta = *self.meta(function);
        let offset = meta.payload as usize;
        let length = if meta.kind == KIND_TUPLE {
            meta.size
        } else {
            2 * meta.size
        } as usize;
        let shape = if meta.kind == KIND_FUNCTION {
            meta.shape
        } else {
            0
        };
        let (mut unmixed, mut from) = if shape != 0 {
            (
                self.record_shapes[shape as usize - 1].prefix,
                meta.size as usize,
            )
        } else {
            (seed(meta.kind, meta.size), 0)
        };
        for patch in 0..count {
            let to = self.patch_indexes[patch] as usize;
            for index in from..to {
                unmixed = fold(unmixed, self.word(offset + index));
            }
            unmixed = fold(unmixed, self.patch_values[patch]);
            from = to + 1;
        }
        for index in from..length {
            unmixed = fold(unmixed, self.word(offset + index));
        }
        let hash = mix(unmixed);
        let found = if shape != 0 {
            let value_start = meta.size as usize;
            self.find(hash, |id| {
                let other = self.meta(id);
                other.shape == shape
                    && other.kind == KIND_FUNCTION
                    && self.is_patched_from(
                        other.payload as usize,
                        offset,
                        value_start,
                        length,
                        count,
                    )
            })
        } else {
            self.find(hash, |id| {
                let other = self.meta(id);
                other.kind == meta.kind
                    && other.size == meta.size
                    && self.is_patched_from(other.payload as usize, offset, 0, length, count)
            })
        };
        let id = match found {
            Ok(id) => id,
            Err(slot) => {
                let start = self.heap.len();
                self.heap.extend_from_within(offset..offset + length);
                for patch in 0..count {
                    self.heap[start + self.patch_indexes[patch] as usize] =
                        self.patch_values[patch];
                }
                if shape != 0 {
                    let flags =
                        self.record_flags(start, meta.size as usize, shape <= self.shape_base);
                    self.allocate_flagged(
                        KIND_FUNCTION,
                        start as i32,
                        meta.size,
                        flags,
                        shape,
                        hash,
                        slot,
                    )
                } else {
                    self.allocate(meta.kind, start as i32, meta.size, hash, slot)
                }
            }
        };
        // TLC's EXCEPT keeps the function's class.
        if meta.flags & BUILT_AS_FUNCTION != 0 {
            self.mark_built_as_function(id);
        }
        id
    }

    fn is_patched_from(
        &self,
        other: usize,
        offset: usize,
        start: usize,
        length: usize,
        count: usize,
    ) -> bool {
        let (other, source) = (self.words(other, length), self.words(offset, length));
        let mut from = start;
        for patch in 0..count {
            let to = self.patch_indexes[patch] as usize;
            if other[to] != self.patch_values[patch]
                || !is_same(&other[from..to], &source[from..to])
            {
                return false;
            }
            from = to + 1;
        }
        is_same(&other[from..length], &source[from..length])
    }

    /// `[fn EXCEPT ![key] = value]`.
    pub fn except(&mut self, function: Id, key: Id, value: Id) -> Outcome<Id> {
        let kind = self.kind_of(function);
        if !is_function_kind(kind) {
            return Err(Bail("EXCEPT on a non-function"));
        }
        let position = self.find_key(function, key)?;
        // TLC leaves a function alone when EXCEPT names a key outside its domain, but a tuple
        // fails to fingerprint later, so the store leaves both to the reference interpreter.
        if position == -1 {
            return Err(Bail("EXCEPT outside the domain"));
        }
        Ok(self.except_one_at(function, position as u32, value))
    }

    /// An EXCEPT whose key was found before evaluating its right-hand side. That evaluation may
    /// rank a string, so a lookup that can compare keys must run again.
    pub fn except_selected(
        &mut self,
        function: Id,
        key: Id,
        position: u32,
        value: Id,
    ) -> Outcome<Id> {
        if self.kind_of(function) == KIND_TUPLE || self.size_of(function) as usize <= LINEAR_SIZE {
            Ok(self.except_one_at(function, position, value))
        } else {
            self.except(function, key, value)
        }
    }

    fn except_one_at(&mut self, function: Id, position: u32, value: Id) -> Id {
        let meta = self.meta(function);
        let index = if meta.kind == KIND_TUPLE {
            position
        } else {
            meta.size + position
        };
        if self.word((meta.payload as u32 + index) as usize) == value {
            return function;
        }
        self.patch_indexes[0] = index;
        self.patch_values[0] = value;
        self.intern_patched(function, 1)
    }

    /// `[fn EXCEPT ![k1] = v1, ..., ![kn] = vn]`, given the position of each key in the function,
    /// interned once. A later update of a key replaces an earlier one.
    pub fn except_at(&mut self, function: Id, positions: &[u32], values: &[Id]) -> Id {
        let offset = self.offset_of(function) as usize;
        let value_start = if self.kind_of(function) == KIND_TUPLE {
            0
        } else {
            self.size_of(function)
        };
        let count = positions.len();
        if self.patch_indexes.len() < count {
            self.patch_indexes.resize(2 * count, 0);
            self.patch_values.resize(2 * count, 0);
        }
        let mut patches = 0;
        for (update, &position) in positions.iter().enumerate() {
            let index = value_start + position;
            let mut patch = patches;
            while patch > 0 && self.patch_indexes[patch - 1] > index {
                patch -= 1;
            }
            if patch > 0 && self.patch_indexes[patch - 1] == index {
                self.patch_values[patch - 1] = values[update];
                continue;
            }
            self.patch_indexes.copy_within(patch..patches, patch + 1);
            self.patch_values.copy_within(patch..patches, patch + 1);
            self.patch_indexes[patch] = index;
            self.patch_values[patch] = values[update];
            patches += 1;
        }
        let is_changed = (0..patches).any(|patch| {
            self.word(offset + self.patch_indexes[patch] as usize) != self.patch_values[patch]
        });
        if is_changed {
            self.intern_patched(function, patches)
        } else {
            function
        }
    }

    /// `r.field` for a record, given where the field was in the last record read: records of one
    /// shape map each field key directly to its offset in O(1), falling back to the hint.
    #[inline(always)]
    pub fn apply_field(&mut self, function: Id, key: Id, hint: &mut u32) -> Outcome<Id> {
        let meta = *self.meta(function);
        if meta.kind == KIND_FUNCTION {
            let shape = meta.shape;
            if shape != 0 && (meta.size as usize <= LINEAR_SIZE || !self.has_unordered_strings()) {
                let key_meta = *self.meta(key);
                if key_meta.kind == KIND_STRING && key_meta.shape != 0 {
                    let pos = self.shape_fields
                        [(shape as usize - 1) * KEY_STRIDE + (key_meta.shape as usize - 1)];
                    if pos != MISSING_FIELD {
                        return Ok(
                            self.word(meta.payload as usize + meta.size as usize + pos as usize)
                        );
                    }
                    if meta.size as usize <= LINEAR_SIZE {
                        return Err(Bail("applied a function outside its domain"));
                    }
                }
            }
            let (size, offset) = (meta.size, meta.payload as usize);
            if *hint < size && self.word(offset + *hint as usize) == key {
                return Ok(self.word(offset + (size + *hint) as usize));
            }
            let found = self.find_key(function, key)?;
            if found != -1 {
                *hint = found as u32;
                return Ok(self.word(offset + (size + *hint) as usize));
            }
        }
        self.apply(function, key)
    }

    /// `r.field` of a function that has the key, found by the key's id without comparing, where
    /// `hint` is the position it was last found at: None where `apply_field` would search with
    /// comparisons or fail.
    #[inline(always)]
    pub fn field_by_id(&self, function: Id, key: Id, hint: &mut u32) -> Option<Id> {
        let meta = self.meta(function);
        if meta.kind != KIND_FUNCTION {
            return None;
        }
        if meta.size as usize > LINEAR_SIZE && self.has_unordered_strings() {
            return None;
        }
        let shape = meta.shape;
        if shape != 0 {
            let key_meta = self.meta(key);
            if key_meta.kind == KIND_STRING && key_meta.shape != 0 {
                let pos = self.shape_fields
                    [(shape as usize - 1) * KEY_STRIDE + (key_meta.shape as usize - 1)];
                if pos != MISSING_FIELD {
                    return Some(
                        self.word(meta.payload as usize + meta.size as usize + pos as usize),
                    );
                }
                return None;
            }
        }
        let (size, offset) = (meta.size, meta.payload as usize);
        if *hint >= size || self.word(offset + *hint as usize) != key {
            *hint = self
                .words(offset, size as usize)
                .iter()
                .position(|&stored| stored == key)? as u32;
        }
        Some(self.word(offset + (size + *hint) as usize))
    }

    /// Whether a key is in a function's domain, where the function's own keys tell what
    /// [`Self::is_member`] answers of [`Self::domain_of`], which builds the domain: an integer
    /// in a tuple or a function over a run of integers, by its bounds; or, in a function of few
    /// keys, a key found by its id, or a boolean, integer or string missing from keys of its
    /// kind alone, which `is_member` scans for the id and then tells by those kinds. Elsewhere,
    /// and wherever a comparison could fail, `None`.
    pub fn find_in_domain(&self, function: Id, key: Id) -> Option<bool> {
        let meta = *self.meta(function);
        let size = meta.size as usize;
        let key_meta = *self.meta(key);
        if size == 0 {
            return None;
        }
        if meta.kind == KIND_TUPLE {
            return (key_meta.kind == KIND_INT)
                .then_some(key_meta.payload >= 1 && key_meta.payload as usize <= size);
        }
        if meta.kind != KIND_FUNCTION
            || self.comparison_can_fail(function)
            || self.comparison_can_fail(key)
        {
            return None;
        }
        if meta.shape != 0
            && size <= LINEAR_SIZE
            && key_meta.kind == KIND_STRING
            && key_meta.shape != 0
        {
            let pos = self.shape_fields
                [(meta.shape as usize - 1) * KEY_STRIDE + (key_meta.shape as usize - 1)];
            return Some(pos != MISSING_FIELD);
        }
        let keys = self.words(meta.payload as usize, size);
        if meta.flags & IS_INT_RUN != 0 && key_meta.kind == KIND_INT {
            let position = i64::from(key_meta.payload) - i64::from(self.meta(keys[0]).payload);
            return Some(position >= 0 && position < size as i64);
        }
        if size > LINEAR_SIZE {
            return None;
        }
        if keys.contains(&key) {
            return Some(true);
        }
        let is_of_kind = key_meta.kind <= KIND_STRING
            && self.meta(keys[0]).kind == key_meta.kind
            && self.meta(keys[size - 1]).kind == key_meta.kind;
        is_of_kind.then_some(false)
    }

    /// Whether a key is in a function's domain, as [`Self::find_in_domain`] or, where no
    /// comparison of the key with the function's own can fail, by a search of them, which is the
    /// one [`Self::is_member`] makes of [`Self::domain_of`]. Elsewhere, `None`.
    pub fn search_domain(&mut self, function: Id, key: Id) -> Option<bool> {
        if let Some(found) = self.find_in_domain(function, key) {
            return Some(found);
        }
        if self.kind_of(function) != KIND_FUNCTION
            || self.size_of(function) == 0
            || !self.is_key_comparable(function, key)
        {
            return None;
        }
        self.find_in_block(function, key)
            .ok()
            .map(|position| position != -1)
    }

    pub fn domain_of(&mut self, function: Id) -> Id {
        let size = self.size_of(function);
        let mut keys = self.take_scratch(size as usize);
        for index in 0..size {
            keys[index as usize] = self.get_key(function, index);
        }
        let id = self.intern_block(KIND_SET, &keys[..size as usize], size);
        self.scratch = keys;
        id
    }

    /// Nat, Int or STRING as a value, by [`NAT`], [`INT`] or [`STRINGS`].
    pub fn any(&mut self) -> Id {
        self.intern_scalar(KIND_ANY, 0)
    }

    pub fn infinite_set(&mut self, name: i32) -> Id {
        self.intern_scalar(KIND_INFINITE_SET, name)
    }

    /// Which of Nat, Int and STRING a value of that kind is: [`NAT`], [`INT`] or [`STRINGS`].
    pub fn infinite_name_of(&self, id: Id) -> i32 {
        self.meta(id).payload
    }

    // Membership in Nat, Int or STRING held as a value (`Naturals.member`, `Integers.member`,
    // `Strings.member`): an untyped model value is in none, and any other value of another kind
    // fails.
    fn is_member_of_infinite(&self, element: Id, set: Id) -> Outcome<bool> {
        let (name, kind) = (self.meta(set).payload, self.kind_of(element));
        let (holds, reason) = match name {
            NAT => (
                kind == KIND_INT && self.int_of(element) >= 0,
                "a mistyped membership in Nat",
            ),
            INT => (kind == KIND_INT, "a mistyped membership in Int"),
            _ => (kind == KIND_STRING, "a mistyped membership in STRING"),
        };
        let is_typed = if name == STRINGS {
            kind == KIND_STRING
        } else {
            kind == KIND_INT
        };
        if is_typed || kind == KIND_MODEL && self.get_model_type(element) == 0 {
            Ok(holds)
        } else {
            Err(Bail(reason))
        }
    }

    /// A function TLC keeps lazy, by its number among those a machine keeps.
    pub fn lazy_function(&mut self, index: u32) -> Id {
        self.intern_scalar(KIND_LAZY_FUNCTION, index as i32)
    }

    /// A function TLC keeps lazy over a value that isn't a set, by its number among those a
    /// machine keeps.
    pub fn lazy_function_over_non_set(&mut self, index: u32) -> Id {
        self.intern_scalar(KIND_LAZY_FUNCTION, (index | LAZY_OVER_NON_SET) as i32)
    }

    /// The number among those a machine keeps of a function TLC keeps lazy.
    pub fn lazy_index_of(&self, id: Id) -> u32 {
        self.meta(id).payload as u32 & !LAZY_OVER_NON_SET
    }

    /// Whether a value is a function TLC keeps lazy over a value that isn't a set.
    pub fn is_lazy_over_non_set(&self, id: Id) -> bool {
        let meta = self.meta(id);
        meta.kind == KIND_LAZY_FUNCTION && meta.payload as u32 & LAZY_OVER_NON_SET != 0
    }

    // Why comparing two values stops where one is a function TLC keeps lazy: TLC's failure where
    // one is over a value that isn't a set and the other no model value (`ModelValue.equals`
    // answers FALSE), the engine's limit otherwise.
    fn lazy_comparison(&self, left: Id, right: Id) -> Bail {
        let is_non_set = self.is_lazy_over_non_set(left) || self.is_lazy_over_non_set(right);
        if is_non_set && self.kind_of(left) != KIND_MODEL && self.kind_of(right) != KIND_MODEL {
            NON_SET_LAZY_FUNCTION
        } else {
            LAZY_FUNCTION
        }
    }

    /// Whether a value holds a function TLC keeps lazy, or Nat, Int or STRING as a value, at any
    /// depth: what TLC can't fingerprint.
    pub fn holds_lazy_function(&self, id: Id) -> bool {
        held_flags(self.meta(id)) != 0
    }

    /// Whether a value holds, below itself, a record of more than one field among its elements,
    /// keys or values, as far as the store enumerates it.
    pub fn holds_inner_record(&self, id: Id) -> bool {
        let meta = self.meta(id);
        let length = match meta.kind {
            KIND_SET | KIND_TUPLE => meta.size as usize,
            KIND_FUNCTION => 2 * meta.size as usize,
            _ => return false,
        };
        (0..length).any(|index| {
            let inner = self.word(meta.payload as usize + index);
            (self.is_record(inner) && self.meta(inner).size > 1) || self.holds_inner_record(inner)
        })
    }

    /// Whether a value, or a value it holds among its elements, keys or values as far as the store
    /// enumerates it, is one `is_found` finds.
    pub fn holds_found(&self, id: Id, is_found: &dyn Fn(Id) -> bool) -> bool {
        if is_found(id) {
            return true;
        }
        let meta = self.meta(id);
        let length = match meta.kind {
            KIND_SET | KIND_TUPLE => meta.size as usize,
            KIND_FUNCTION => 2 * meta.size as usize,
            _ => return false,
        };
        (0..length)
            .any(|index| self.holds_found(self.word(meta.payload as usize + index), is_found))
    }

    /// Whether a value is `needle` or holds it among its elements, keys or values, as far as the
    /// store enumerates it.
    pub fn holds_value(&self, id: Id, needle: Id) -> bool {
        if id == needle {
            return true;
        }
        let meta = self.meta(id);
        let length = match meta.kind {
            KIND_SET | KIND_TUPLE => meta.size as usize,
            KIND_FUNCTION => 2 * meta.size as usize,
            _ => return false,
        };
        (0..length).any(|index| self.holds_value(self.word(meta.payload as usize + index), needle))
    }

    /// The elements of a tuple from position `from` up to `to`, as Tail takes them.
    pub fn slice_tuple(&mut self, tuple: Id, from: u32, to: u32) -> Id {
        if to <= from {
            return EMPTY_TUPLE;
        }
        let offset = self.offset_of(tuple) as usize;
        let length = (to - from) as usize;
        let mut words = self.take_scratch(length);
        words[..length].copy_from_slice(self.words(offset + from as usize, length));
        self.scratch = words;
        self.intern_scratch(KIND_TUPLE, length, length as u32)
    }

    pub fn concat_tuples(&mut self, left: Id, right: Id) -> Id {
        let (left_size, right_size) = (self.size_of(left) as usize, self.size_of(right) as usize);
        if right_size == 0 {
            return left;
        }
        if left_size == 0 {
            return right;
        }
        let length = left_size + right_size;
        let (left_offset, right_offset) = (
            self.offset_of(left) as usize,
            self.offset_of(right) as usize,
        );
        let mut words = self.take_scratch(length);
        words[..left_size].copy_from_slice(self.words(left_offset, left_size));
        words[left_size..length].copy_from_slice(self.words(right_offset, right_size));
        self.scratch = words;
        self.intern_scratch(KIND_TUPLE, length, length as u32)
    }

    pub fn append_tuple(&mut self, tuple: Id, element: Id) -> Id {
        let size = self.size_of(tuple) as usize;
        let offset = self.offset_of(tuple) as usize;
        let mut words = self.take_scratch(size + 1);
        words[..size].copy_from_slice(self.words(offset, size));
        words[size] = element;
        self.scratch = words;
        self.intern_scratch(KIND_TUPLE, size + 1, size as u32 + 1)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Merge {
    Union,
    Intersection,
    Difference,
}

#[inline(always)]
fn prefetch<T>(value: &T) {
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
fn probe(
    table: &[[u32; 2]],
    mask: usize,
    hash: u32,
    is_match: &impl Fn(Id) -> bool,
) -> Result<Id, usize> {
    let mut slot = hash as usize & mask;
    loop {
        let [stored_hash, id] = table[slot];
        if id == EMPTY_SLOT {
            return Err(slot);
        }
        if stored_hash == hash && is_match(id) {
            return Ok(id);
        }
        slot = (slot + 1) & mask;
    }
}

/// Whether two functions of one size hold the same keys in the same order: two tuples, whose
/// keys are their positions, or two records of one shape. Keys of either never fail to compare.
#[inline(always)]
fn are_keys_same(left: &Meta, right: &Meta) -> bool {
    match (left.kind, right.kind) {
        (KIND_TUPLE, KIND_TUPLE) => left.size <= SMALL_INT_MAX as u32,
        (KIND_FUNCTION, KIND_FUNCTION) => left.shape != 0 && left.shape == right.shape,
        _ => false,
    }
}

#[inline(always)]
fn is_same(left: &[u32], right: &[u32]) -> bool {
    left.len() == right.len() && left.iter().zip(right).all(|(left, right)| left == right)
}

/// How TLC prints Nat, Int or STRING held as a value.
pub fn infinite_set_name(name: i32) -> &'static str {
    match name {
        NAT => "Nat",
        INT => "Int",
        _ => "STRING",
    }
}

/// Whether a value of this kind is a set the store tests membership in.
pub fn is_tested_set_kind(kind: u8) -> bool {
    kind == KIND_SET || kind == KIND_INFINITE_SET || kind == KIND_ANY
}

pub fn is_function_kind(kind: u8) -> bool {
    kind == KIND_FUNCTION || kind == KIND_TUPLE
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_scan_finds_the_position_of_every_id_and_none_of_others() {
        for length in 0..40 {
            let words: Vec<Id> = (0..length).map(|index| 3 * index + 1).collect();
            for (index, &word) in words.iter().enumerate() {
                assert_eq!(position_of(&words, word), Some(index));
            }
            for missing in [0, 2, 3 * length + 1, Id::MAX] {
                assert_eq!(position_of(&words, missing), None);
            }
        }
    }

    #[test]
    fn any_membership_does_not_imply_reflexive_equality() {
        let mut store = Store::new();
        let any = store.any();
        let one = store.int(1).unwrap();
        assert_eq!(store.is_member(one, any), Ok(true));
        assert_eq!(store.is_member(any, any), Ok(true));
        let tuple = store.tuple_of(&[any]);
        let function = store.function_of_sorted(&[one], &[any]);
        let set = store.set_of(&[any]).unwrap();
        for value in [any, tuple, function, set] {
            assert!(store.equals(value, value).is_err());
            assert!(store.compare(value, value).is_err());
        }
        assert_eq!(crate::print::format_value(&store, any).unwrap(), "ANY");
    }

    #[test]
    fn any_set_normalization_uses_the_inserted_values_comparison() {
        let mut store = Store::new();
        let any = store.any();
        let model = store.model(&"A_x".encode_utf16().collect::<Vec<_>>());
        assert_eq!(store.equals(any, model), Ok(false));
        assert!(store.equals(model, any).is_err());
        assert!(store.set_of(&[any, model]).is_err());
        let set = store.set_of(&[model, any]).unwrap();
        assert_eq!(store.set_elements(set), &[model, any]);
    }

    #[test]
    fn an_overlays_table_grows_with_its_own_values() {
        let mut base = Store::new();
        let held: Vec<Id> = (10_000..60_000)
            .map(|value| base.int(value).unwrap())
            .collect();
        let mut overlay = Store::overlay(Arc::new(base));
        let own = overlay.int(70_000).unwrap();
        assert_eq!(overlay.int(10_000).unwrap(), held[0]);
        assert_eq!(overlay.int(70_000).unwrap(), own);
        assert_eq!(overlay.table.len(), INITIAL_CAPACITY * 2);
    }

    #[test]
    fn imports_nested_blocks_with_stable_and_remapped_parts() {
        fn build(store: &mut Store) -> Id {
            let any = store.any();
            let lazy = store.lazy_function(3);
            let pair = store.tuple_of(&[any, lazy]);
            store.mark_built_as_function(pair);
            store.tuple_of(&[pair; 128])
        }

        let base = Arc::new(Store::new());
        let mut overlay = Store::overlay(base.clone());
        let source = build(&mut overlay);
        overlay.detach();
        for displaced in [false, true] {
            let mut store = base.snapshot();
            if displaced {
                store.int(10_000).unwrap();
            }
            let mut expected = store.snapshot();
            let mut imported = Vec::new();
            let id = store.import(&overlay, source, &mut imported);
            assert_eq!(id, build(&mut expected));
            assert_eq!(store.value_count(), expected.value_count());
            assert_eq!(store.tuple_elements(id), expected.tuple_elements(id));
            assert!(store.is_built_as_function(store.tuple_elements(id)[0]));
            assert!(store.holds_any(id));
            assert!(store.is_kept_lazy(id));
            assert_eq!(build(&mut store), id);
        }
    }

    #[test]
    fn keeps_a_tuple_built_as_a_function_marked_across_overlays() {
        let mut base = Store::new();
        let (one, two, three) = (
            base.int(1).unwrap(),
            base.int(2).unwrap(),
            base.int(3).unwrap(),
        );
        let held = base.tuple_of(&[one, two]);
        let base = Arc::new(base);
        let (mut first, mut second) = (Store::overlay(base.clone()), Store::overlay(base.clone()));
        first.mark_built_as_function(held);
        let built = first.function_of_sorted(&[one, two], &[three, three]);
        first.mark_built_as_function(built);
        let excepted = first.except(built, one, two).unwrap();
        assert!(first.is_built_as_function(excepted));
        assert!(!second.is_built_as_function(held));
        first.detach();
        second.detach();
        let mut base = Arc::into_inner(base).expect("the store");
        let mut imported = Vec::new();
        let built = base.import(&first, built, &mut imported);
        assert!(base.is_built_as_function(built));
        base.take_marks(&first);
        assert!(base.is_built_as_function(held));
        let other = base.tuple_of(&[two, one]);
        assert!(!base.is_built_as_function(other));
        second.attach(Arc::new(base));
        assert!(second.is_built_as_function(held));
        assert!(second.is_built_as_function(built));
    }

    #[test]
    fn reattaching_overlay_drops_unadopted_marks_and_rollback_clears_base_marks() {
        let mut base = Store::new();
        let (one, two) = (base.int(1).unwrap(), base.int(2).unwrap());
        let first = base.tuple_of(&[one, one]);
        let second = base.tuple_of(&[one, two]);
        let marks = base.mark_count();
        base.mark_built_as_function(first);
        assert!(base.is_built_as_function(first));
        base.rollback_marks(marks);
        assert!(!base.is_built_as_function(first));
        assert_eq!(base.mark_count(), marks);

        let base = Arc::new(base);
        let mut overlay = Store::overlay(base.clone());
        overlay.mark_built_as_function(first);
        assert!(overlay.is_built_as_function(first));
        assert!(overlay.has_new_marks());
        overlay.detach();
        let mut base = Arc::into_inner(base).expect("the store");
        base.mark_built_as_function(second);
        overlay.attach(Arc::new(base));
        assert!(!overlay.is_built_as_function(first));
        assert!(overlay.is_built_as_function(second));
        assert!(!overlay.has_new_marks());
    }

    #[test]
    fn holds_nat_and_int_as_elements_as_tlc_does() {
        let mut store = Store::new();
        let (nat, int, strings) = (
            store.infinite_set(NAT),
            store.infinite_set(INT),
            store.infinite_set(STRINGS),
        );
        assert_eq!(store.compare(nat, int), Ok(-1));
        assert_eq!(store.equals(nat, int), Ok(false));
        let (of_nat, of_int) = (store.set_of(&[nat]).unwrap(), store.set_of(&[int]).unwrap());
        let both = store.set_of(&[of_int, of_nat]).unwrap();
        assert_eq!(store.set_elements(both), [of_nat, of_int]);
        assert!(store.compare(nat, strings).is_err());
        let (minus_one, text) = (store.int(-1).unwrap(), store.str(&[97]));
        assert_eq!(store.is_member(minus_one, nat), Ok(false));
        assert_eq!(store.is_member(minus_one, int), Ok(true));
        assert_eq!(store.is_member(text, strings), Ok(true));
        assert_eq!(
            store.is_member(text, nat),
            Err(Bail("a mistyped membership in Nat"))
        );
        assert!(store.holds_lazy_function(both));
        assert_eq!(
            crate::print::format_value(&store, both).unwrap(),
            "{{Nat}, {Int}}"
        );
    }

    #[test]
    fn knows_what_a_value_holds_as_a_walk_of_it_finds() {
        fn walk(store: &Store, id: Id, is_found: &dyn Fn(u8) -> bool) -> bool {
            let parts = match store.kind_of(id) {
                KIND_SET | KIND_TUPLE | KIND_FUNCTION => store.block(id),
                _ => &[],
            };
            is_found(store.kind_of(id)) || parts.iter().any(|&part| walk(store, part, is_found))
        }
        fn check(store: &Store, id: Id) -> bool {
            let can_fail = |kind| matches!(kind, KIND_LAZY_FUNCTION | KIND_ANY | KIND_TABLE);
            let holds = walk(store, id, &|kind| {
                can_fail(kind) || kind == KIND_INFINITE_SET
            });
            assert_eq!(store.holds_lazy_function(id), holds);
            assert_eq!(store.comparison_can_fail(id), walk(store, id, &can_fail));
            holds
        }

        let mut seed = 0x2545_f491_u32;
        let mut next = move |bound: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 17;
            seed ^= seed << 5;
            seed as usize % bound
        };
        let mut base = Store::new();
        let mut values: Vec<Id> = (1..=20).map(|value| base.int(value).unwrap()).collect();
        let keys = ["a", "b", "c"].map(|name| base.str(&name.encode_utf16().collect::<Vec<_>>()));
        values.extend(keys);
        values.push(base.model(&"m".encode_utf16().collect::<Vec<_>>()));
        let odd = [base.infinite_set(NAT), base.lazy_function(3), base.any()];
        let shape = base.create_record_shape(&keys);
        let mut grow = |store: &mut Store, values: &mut Vec<Id>| {
            let mut held = [0; 2];
            for _ in 0..3000 {
                let mut parts: [Id; 3] = std::array::from_fn(|_| values[next(values.len())]);
                if next(5) == 0 {
                    parts[next(3)] = odd[next(3)];
                }
                let id = match next(6) {
                    0 => Ok(store.tuple_of(&parts)),
                    1 => store.set_of(&parts),
                    2 => store.function_of(&parts[..1], &parts[1..2]),
                    3 => Ok(store.record_of(&shape, &parts)),
                    4 => {
                        let record = store.record_of(&shape, &parts);
                        store.except(record, keys[next(3)], parts[0])
                    }
                    _ => {
                        let record = store.record_of(&shape, &parts);
                        Ok(store.record_with_values(record, &[parts[2], parts[0], parts[1]]))
                    }
                };
                let Ok(id) = id else { continue };
                let holds = check(store, id);
                held[usize::from(holds)] += 1;
                // Few that hold one stay, or soon every value would.
                if !holds || next(20) == 0 {
                    values.push(id);
                }
            }
            assert!(held.iter().all(|&count| count > 100), "{held:?}");
        };
        grow(&mut base, &mut values);
        let base = Arc::new(base);
        let mut overlay = Store::overlay(base.clone());
        grow(&mut overlay, &mut values);
        overlay.detach();
        let mut store = base.snapshot();
        let mut imported = Vec::new();
        for value in values {
            let id = store.import(&overlay, value, &mut imported);
            check(&store, id);
        }
    }

    #[test]
    #[should_panic(expected = "an overlay laid on an overlay")]
    fn rejects_detached_overlay_as_attach_base() {
        let mut base = Store::new();
        let one = base.int(1).unwrap();
        let _tuple = base.tuple_of(&[one, one]);
        let base = Arc::new(base);
        let mut overlay = Store::overlay(base);
        overlay.detach();
        let _nested = Store::overlay(Arc::new(overlay));
    }

    #[test]
    fn record_shape_lookup_except_and_overlay_attach() {
        let utf16 = |s: &str| s.encode_utf16().collect::<Vec<u16>>();
        let mut base = Store::new();
        let [a, b, c, extra] = ["a", "b", "c", "extra"].map(|name| base.str(&utf16(name)));
        let [one, two, three] = [1, 2, 3].map(|n| base.int(n).unwrap());
        let shape_ab = base.create_record_shape(&[a, b]);
        let shape_bc = base.create_record_shape(&[b, c]);
        let r_ab = base.record_of(&shape_ab, &[one, two]);
        let r_bc = base.record_of(&shape_bc, &[two, three]);
        assert_ne!(base.record_shape_id(r_ab), 0);
        assert_ne!(base.record_shape_id(r_bc), 0);
        assert_ne!(base.record_shape_id(r_ab), base.record_shape_id(r_bc));

        let mut hint = 0;
        assert_eq!(base.apply_field(r_ab, b, &mut hint), Ok(two));
        assert_eq!(base.apply_field(r_bc, b, &mut hint), Ok(two));
        assert_eq!(base.field_by_id(r_ab, c, &mut hint), None);
        assert_eq!(base.find_in_domain(r_ab, b), Some(true));
        assert_eq!(base.find_in_domain(r_ab, c), Some(false));

        let patched = base.except(r_ab, b, three).unwrap();
        assert_eq!(base.record_shape_id(patched), base.record_shape_id(r_ab));
        assert_eq!(base.record_with_values(r_ab, &[one, three]), patched);

        let base_arc = Arc::new(base);
        let mut overlay = Store::overlay(base_arc.clone());
        let shape_extra = overlay.create_record_shape(&[a, extra]);
        let r_extra = overlay.record_of(&shape_extra, &[one, two]);
        assert_eq!(overlay.apply_field(r_extra, extra, &mut hint), Ok(two));
        overlay.attach(base_arc);
        assert_eq!(overlay.find_in_domain(r_ab, extra), Some(false));
        assert_eq!(overlay.apply_field(r_ab, a, &mut hint), Ok(one));
    }

    #[test]
    fn reattach_replaces_conflicting_overlay_shapes_and_invalidates_overlay_handles() {
        let utf16 = |s: &str| s.encode_utf16().collect::<Vec<u16>>();
        let mut base = Store::new();
        let [a, b, c] = ["a", "b", "c"].map(|name| base.str(&utf16(name)));
        let [one, two, three] = [1, 2, 3].map(|n| base.int(n).unwrap());
        let shape_abc = base.create_record_shape(&[a, b, c]);
        let _r_abc = base.record_of(&shape_abc, &[one, two, three]);
        let base_arc = Arc::new(base);
        let mut overlay = Store::overlay(base_arc.clone());
        // Overlay creates [a, b] before detach and [a, c] after detach; retain both across reattach.
        let retained_ab = overlay.create_record_shape(&[a, b]);
        let _r_ab = overlay.record_of(&retained_ab, &[one, two]);
        overlay.detach();
        let retained_ac_detached = overlay.create_record_shape(&[a, c]);

        // Base independently creates [b, c] (shape #2) and [c, d] (shape #3), colliding with
        // both the attached (#2) and detached (#3) overlay-local handles.
        let mut base = Arc::into_inner(base_arc).expect("unique base");
        let d = base.str(&utf16("d"));
        let shape_bc = base.create_record_shape(&[b, c]);
        let r_bc = base.record_of(&shape_bc, &[two, three]);
        let shape_cd = base.create_record_shape(&[c, d]);
        let _r_cd = base.record_of(&shape_cd, &[three, one]);
        let base_arc = Arc::new(base);

        // Reattach must truncate overlay shapes and copy base shape #2 ([b, c]).
        overlay.attach(base_arc);
        let mut hint = 0;
        assert_eq!(overlay.apply_field(r_bc, b, &mut hint), Ok(two));
        assert_eq!(overlay.apply_field(r_bc, c, &mut hint), Ok(three));

        // Building records with retained overlay-local handles (attached or detached) must not
        // misread fields or panic on EXCEPT.
        let rebuilt = overlay.record_of(&retained_ab, &[one, two]);
        let updated = overlay.except(rebuilt, b, three).unwrap();
        assert_eq!(overlay.apply_field(updated, b, &mut hint), Ok(three));
        let rebuilt_ac = overlay.record_of(&retained_ac_detached, &[one, three]);
        assert_eq!(overlay.apply_field(rebuilt_ac, a, &mut hint), Ok(one));
        assert_eq!(overlay.apply_field(rebuilt_ac, c, &mut hint), Ok(three));
    }

    #[test]
    fn reattach_clears_key_slots_assigned_while_detached() {
        let utf16 = |s: &str| s.encode_utf16().collect::<Vec<u16>>();
        let mut base = Store::new();
        let [a, c, d] = ["a", "c", "d"].map(|name| base.str(&utf16(name)));
        let one = base.int(1).unwrap();
        let shape_a = base.create_record_shape(&[a]);
        let _r_a = base.record_of(&shape_a, &[one]);
        let base_arc = Arc::new(base);
        let mut overlay = Store::overlay(base_arc.clone());
        overlay.detach();
        let _shape_c = overlay.create_record_shape(&[c]);

        let mut base = Arc::into_inner(base_arc).expect("unique base");
        let shape_d = base.create_record_shape(&[d]);
        let r_d = base.record_of(&shape_d, &[one]);
        let base_arc = Arc::new(base);

        overlay.attach(base_arc);
        let mut hint = 0;
        assert!(overlay.apply_field(r_d, c, &mut hint).is_err());
        assert_eq!(overlay.apply_field(r_d, d, &mut hint), Ok(one));
    }

    #[test]
    fn a_store_made_with_texts_ranked_holds_what_a_reset_one_does() {
        let texts: Vec<Vec<u16>> = ["b", "a", "b", "c"]
            .iter()
            .map(|text| text.encode_utf16().collect())
            .collect();
        let order = || texts.iter().map(Vec::as_slice);
        let mut reset = Store::new();
        reset.reset(order());
        let mut ranked = Store::ranked(order());
        assert_eq!(ranked.meta.len(), reset.meta.len());
        assert_eq!(ranked.small_ints, reset.small_ints);
        for text in ["a", "b", "c", "d"] {
            let units: Vec<u16> = text.encode_utf16().collect();
            assert_eq!(
                ranked.get_string_rank(&units),
                reset.get_string_rank(&units)
            );
        }
    }

    #[test]
    fn large_record_shape_lookup_preserves_unordered_string_bail() {
        let utf16 = |s: &str| s.encode_utf16().collect::<Vec<u16>>();
        let mut store = Store::new();
        let mut keys = Vec::new();
        for i in 0..16 {
            keys.push(store.str(&utf16(&format!("k{i:02}"))));
        }
        store.freeze_string_order();
        let late = store.str(&utf16("z_late"));
        keys.push(late);
        store.rank_text(&utf16("z_late"));
        let vals: Vec<Id> = (0..17).map(|i| store.int(i).unwrap()).collect();
        let shape = store.create_record_shape(&keys);
        let rec = store.record_of(&shape, &vals);
        let mut hint = 0;
        assert!(store.apply_field(rec, late, &mut hint).is_err());
        assert_eq!(store.field_by_id(rec, late, &mut hint), None);
    }
}
