//! TLC's 64-bit fingerprints (FP64 with the polynomial `-fp` picks) of values and states, as
//! `src/tlc/fingerprint.ts` and `src/engine/fingerprint.ts` compute them with `-fp 0`.
//!
//! TLC fingerprints a state by extending FP64 over the bytes of its values. Extending is linear
//! over GF(2), so extending a fingerprint by the bytes of a value v is `shift(fp, |v|) ^ F(v)`,
//! where F(v) extends zero by v and `shift` extends by |v| zero bytes, which multiplies by
//! x^(8|v|) modulo the polynomial. F and |v| are computed once per id, and a state's fingerprint
//! takes one shift and one xor per variable, or, from its parent's, a few per variable that
//! changed. Where the CPU multiplies carry-less, a shift is a product by x^(8|v|), computed once
//! per length; elsewhere it looks up a table of the length.

mod carryless;

use std::collections::HashMap;
use std::hash::{BuildHasher, Hasher};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, OnceLock, Weak};

use carryless::{CarryLess, Factor};

use crate::store::{
    Bail, EMPTY_SLOT, Id, KIND_ANY, KIND_BOOL, KIND_FUNCTION, KIND_INFINITE_SET, KIND_INT,
    KIND_LAZY_FUNCTION, KIND_MODEL, KIND_SET, KIND_STRING, KIND_TABLE, KIND_TUPLE, Outcome, Store,
    TRUE,
};

/// Why a value has no fingerprint here: it holds, at any depth, a function TLC keeps lazy or
/// Nat, Int or STRING, which TLC fails to fingerprint with an error the engine doesn't model.
pub const ANY_FINGERPRINT: Bail = Bail("fingerprinting ANY");

pub const UNFINGERPRINTABLE: Bail =
    Bail("unsupported: fingerprinting a function TLC keeps lazy, or Nat, Int or STRING");

pub const TABLE_FINGERPRINT: Bail = Bail("unsupported: fingerprinting an operator's table");

const BOOL_VALUE: u8 = 0;
const INT_VALUE: u8 = 1;
pub const STRING_VALUE: u8 = 3;
const SET_ENUM_VALUE: u8 = 5;
const FCN_RCD_VALUE: u8 = 9;
pub const MODEL_VALUE: u8 = 21;

/// FP64.Polys, the irreducible polynomials `-fp` picks one of to fingerprint with.
pub const POLYNOMIALS: [u64; 131] = [
    0x911498ae0e66bad6,
    0xda8a0ba66dae0181,
    0xc02f176b8f268d9f,
    0xd617bb1220fc7812,
    0xc6fd951ad34f9f74,
    0xdd1897bd991704d4,
    0xf5394c541cbfd343,
    0xb1dded37b5c7b8f7,
    0xb713ff61039dc632,
    0xdfb340cb2fb03d43,
    0xbc3e7e4c5ecb76a3,
    0xdbb4b1349cd7058a,
    0xf53e9dcb9e915cdf,
    0xca5f58e90dd01848,
    0x80e7ff4406891aa1,
    0xab541bf881fa8571,
    0xbf274e07ac5499d5,
    0x939b1ea933040a4e,
    0xb791a595448d75b1,
    0x8bf88d6ef85563a2,
    0xecb33ec339513a53,
    0xfa2d3e722db5208a,
    0xb4e2058aac479d24,
    0xafbd6474e7213b82,
    0x98c1694d14ffaeef,
    0xe188fb5c0a125e24,
    0xfa71cc3865487d80,
    0x891135f7c1c94569,
    0xcf77cdd16d22e3e6,
    0xeb5e3a1d2e2bb4b5,
    0x92f7f5b69cd00c55,
    0xa9fbbe40ca3b9ae9,
    0x84a7b33d85295bde,
    0xebd4680dbb6fdee2,
    0xa31fc46a0583b4d0,
    0xa792c94f15de3e49,
    0xd9d60a9feff4521a,
    0x9227ba31dfdda04b,
    0xfb4c89c607ce162d,
    0xa89b3b2e01479cc0,
    0xb35a0c2a28b89f7d,
    0x91d0b700b99d9ec2,
    0xf0646bbda05020b0,
    0xcb5d5f63ce043056,
    0xd276b6a04f42a1b8,
    0xbc1a7a7dbfeb47a3,
    0xe138acff7a963036,
    0xed860223c1557ee7,
    0x9b2491e980150ab6,
    0xe7e03dd8a5b4e59e,
    0xaaa3f5eac516783c,
    0xfe78cc267a724180,
    0xc22519a21edfac64,
    0xcdb2941933fec60f,
    0xc5f485551ef38aa1,
    0xa19293d250bd3335,
    0xa4d4c215a50b7afe,
    0xc1155176406a5070,
    0xecadaa8200e123ec,
    0xbacfe629d58b2f08,
    0xded991082148cb42,
    0x9a0ccbe5deaa88db,
    0x9a83246f342061bb,
    0xb71482842297ab05,
    0xf2407eeb997592bd,
    0xb7b43d4b5c4c4bcc,
    0xb339a2568221ffe7,
    0xdb4b6b379446ef9e,
    0xe43c205bb5c0b2b6,
    0xe8e1d141f19d6db0,
    0xd19e8710a4ea1c86,
    0x9704cecfa8d6d07b,
    0xb0a35716162c3f26,
    0xa2a68c0cf56390ac,
    0xe4a74bc601c95b46,
    0xe668fff675595e56,
    0xe0ea77ebe06fabbb,
    0xa8bb94f585279523,
    0xbeb667b42b684f21,
    0xd7b65410189e28af,
    0x85722037beffc5b9,
    0xe7e7c5f773426204,
    0xa5fd0cc8e060c6f4,
    0xb8f91ee9065dcf95,
    0xb4047008040f8b50,
    0xecb9ab6291c8cfcc,
    0xe08bb9b70caad6df,
    0xd6e086a301d95d56,
    0xf6a808f5f3fb9da3,
    0xfa74b8a8ef86fbc5,
    0xa0b6b33ba9e6381c,
    0x8c78703427873dbb,
    0xc5516ea423011021,
    0xb075cce8528ae7e2,
    0x92e4a37979e2b13b,
    0xafc9ab000ed81026,
    0xf1873f2a861a518a,
    0xf885d6b35770192c,
    0xd2a82f27f71f5f7e,
    0xd5e7a4dd8beb2d9f,
    0xbab9e7e65dc23e0f,
    0xd5fc877c0bdf5b85,
    0xab428169b9f31c02,
    0xb7b1351f9266d3ea,
    0xfad564914328f635,
    0x9623ecb1000db9bd,
    0x88d371ec6644c892,
    0xd0a71270573e271c,
    0xbd200d763f9d81b4,
    0x8484fd96374bf2ea,
    0xe0d0810749432294,
    0x8ebe9dadc88658ba,
    0xf6268c58993ae542,
    0xd6cc88fed0d359c9,
    0xbcaddb8d40a16690,
    0x92817c6db421cbf6,
    0xac63721120a371b5,
    0xd6cc137fdced0820,
    0xf1c5fbaebb617bd7,
    0xac35d78c765237a5,
    0xbd0a471fa9a23116,
    0x943a7031b946a5ae,
    0xe4e83520cb1aaebb,
    0xe92a4b73246dd124,
    0xafc1e070787c4c86,
    0xdfe84d42cf06286b,
    0x8b29ec962e4b964b,
    0x807eb5de812ede0f,
    0xa3cd71299c8b3bfd,
    0x845b8031ef886f35,
    0x91f5a5fa9c5515a5,
];

/// x^0 as a fingerprint holds it: multiplying by it extends by no bytes.
const ONE: u64 = 1 << 63;

/// An irreducible polynomial of FP64.Polys, with the table FP64.Init builds of it and what
/// multiplying modulo it takes.
pub struct Polynomial {
    value: u64,
    // FP64's ByteModTable: entry b is the fingerprint from zero of byte b, the sum of x^(71 - k)
    // mod the polynomial for each bit k of b, with x^0 in a fingerprint's top bit.
    byte_mod: [u64; 256],
    // Entry k is x^(8 2^k) mod the polynomial: extending by 2^k zero bytes multiplies by it.
    squares: [u64; 64],
    carryless: Option<CarryLess>,
    tables: Tables,
}

impl Polynomial {
    /// FP64.Polys[index] and its table, built the first time it is asked for.
    pub fn get(index: usize) -> &'static Polynomial {
        static BUILT: [OnceLock<Polynomial>; POLYNOMIALS.len()] =
            [const { OnceLock::new() }; POLYNOMIALS.len()];
        BUILT[index].get_or_init(|| Polynomial::build(POLYNOMIALS[index]))
    }

    fn build(value: u64) -> Polynomial {
        let mut byte_mod = [0u64; 256];
        let mut power: u64 = 1 << 63;
        for exponent in 1..72 {
            let is_reduced = power & 1 != 0;
            power = (power >> 1) ^ if is_reduced { value } else { 0 };
            if exponent >= 64 {
                let bit = 1usize << (71 - exponent);
                for (byte, entry) in byte_mod.iter_mut().enumerate() {
                    if byte & bit != 0 {
                        *entry ^= power;
                    }
                }
            }
        }
        let mut polynomial = Polynomial {
            value,
            byte_mod,
            squares: [0; 64],
            carryless: CarryLess::detect(value, get_quotient(value)),
            tables: Tables {
                powers: [const { OnceLock::new() }; 64],
                lengths: Mutex::default(),
            },
        };
        for exponent in 0..64 {
            polynomial.squares[exponent] = match exponent {
                0 => ONE >> 8,
                _ => {
                    let half = polynomial.squares[exponent - 1];
                    polynomial.multiply(half, half)
                }
            };
        }
        polynomial
    }

    /// The polynomial, which a fingerprint starts as (`FP64.New`).
    pub fn value(&self) -> u64 {
        self.value
    }

    /// a b modulo the polynomial, bit by bit.
    pub fn multiply(&self, a: u64, b: u64) -> u64 {
        let (mut product, mut a) = (0, a);
        for bit in (0..64).rev() {
            if b >> bit & 1 == 1 {
                product ^= a;
            }
            a = (a >> 1) ^ if a & 1 != 0 { self.value } else { 0 };
        }
        product
    }

    #[inline(always)]
    pub fn extend_byte(&self, fingerprint: u64, byte: u8) -> u64 {
        (fingerprint >> 8) ^ self.byte_mod[((u64::from(byte) ^ fingerprint) & 0xff) as usize]
    }

    /// Extends by the four bytes of a word, lowest first.
    #[inline(always)]
    pub fn extend_int(&self, fingerprint: u64, word: i32) -> u64 {
        (word as u32)
            .to_le_bytes()
            .into_iter()
            .fold(fingerprint, |fingerprint, byte| {
                self.extend_byte(fingerprint, byte)
            })
    }

    fn get_int(&self, value: i32) -> u64 {
        self.extend_int(self.extend_byte(0, INT_VALUE), value)
    }

    pub fn of_bool(&self, value: bool) -> (u64, u64) {
        let byte = if value { b't' } else { b'f' };
        (self.extend_byte(self.extend_byte(0, BOOL_VALUE), byte), 2)
    }

    pub fn of_int(&self, value: i32) -> (u64, u64) {
        (self.get_int(value), 5)
    }

    pub fn of_string(&self, text: &[u16]) -> (u64, u64) {
        let start = self.extend_int(self.extend_byte(0, STRING_VALUE), text.len() as i32);
        let fingerprint = text.iter().fold(start, |fingerprint, &unit| {
            self.extend_byte(fingerprint, unit as u8)
        });
        (fingerprint, 5 + text.len() as u64)
    }

    /// F and length of a model value, by the rank of its name.
    pub fn of_model(&self, rank: i32) -> (u64, u64) {
        (
            self.extend_int(self.extend_byte(0, MODEL_VALUE), rank + 1),
            5,
        )
    }

    fn get_power(&'static self, exponent: usize) -> &'static ShiftTable {
        self.tables.powers[exponent].get_or_init(|| match exponent {
            0 => ShiftTable::build(|fingerprint| self.extend_byte(fingerprint, 0)),
            _ => {
                let half = self.get_power(exponent - 1);
                ShiftTable::build(|fingerprint| half.shift(half.shift(fingerprint)))
            }
        })
    }

    fn shift_by_powers(&'static self, mut fingerprint: u64, length: u64) -> u64 {
        for exponent in 0..u64::BITS - length.leading_zeros() {
            if length >> exponent & 1 == 1 {
                fingerprint = self.get_power(exponent as usize).shift(fingerprint);
            }
        }
        fingerprint
    }

    /// The table that shifts by `length`, which every cache that holds it shares.
    #[cold]
    fn get_length_table(&'static self, length: u64) -> Arc<SharedTable> {
        if let Some(table) = self
            .tables
            .lock_lengths()
            .tables
            .get(&length)
            .and_then(Weak::upgrade)
        {
            return table;
        }
        let built = Arc::new(SharedTable(ShiftTable::build(|fingerprint| {
            self.shift_by_powers(fingerprint, length)
        })));
        let mut lengths = self.tables.lock_lengths();
        if let Some(table) = lengths.tables.get(&length).and_then(Weak::upgrade) {
            return table;
        }
        if lengths.tables.len() >= lengths.sweep_at {
            lengths.tables.retain(|_, table| table.strong_count() > 0);
            lengths.sweep_at = (2 * lengths.tables.len()).max(MAXIMUM_LENGTH_TABLES);
        }
        lengths.tables.insert(length, Arc::downgrade(&built));
        built
    }
}

/// x^128 div P less its x^64, as a fingerprint holds it, by long division with x^0 in bit 0.
fn get_quotient(value: u64) -> u64 {
    let low = u128::from(value.reverse_bits());
    let divisor = 1 << 64 | low;
    let (mut remainder, mut quotient) = (low << 64, 0u64);
    for bit in (0..64).rev() {
        if remainder >> (64 + bit) & 1 == 1 {
            remainder ^= divisor << bit;
            quotient |= 1 << bit;
        }
    }
    quotient.reverse_bits()
}

struct ShiftTable([[u64; 256]; 8]);

impl ShiftTable {
    fn build(shift: impl Fn(u64) -> u64) -> Box<ShiftTable> {
        let mut table = Box::new(ShiftTable([[0; 256]; 8]));
        for (position, row) in table.0.iter_mut().enumerate() {
            for bit in 0..8 {
                row[1 << bit] = shift(1 << (8 * position + bit));
            }
            for byte in 3..256usize {
                let lowest = byte.isolate_lowest_one();
                if lowest != byte {
                    row[byte] = row[lowest] ^ row[byte ^ lowest];
                }
            }
        }
        table
    }

    #[inline(always)]
    fn shift(&self, fingerprint: u64) -> u64 {
        self.0
            .iter()
            .enumerate()
            .fold(0, |shifted, (position, row)| {
                shifted ^ row[((fingerprint >> (8 * position)) & 0xff) as usize]
            })
    }
}

/// The tables that shift where the CPU doesn't multiply carry-less, which the caches of the
/// polynomial share: by 2^k bytes, and by each length a cache holds a table for, while one does.
struct Tables {
    powers: [OnceLock<Box<ShiftTable>>; 64],
    lengths: Mutex<Lengths>,
}

impl Tables {
    fn lock_lengths(&self) -> MutexGuard<'_, Lengths> {
        self.lengths
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }
}

// Keeps the 16 KiB table out of Arc's control block so Weak entries drop its payload immediately.
struct SharedTable(Box<ShiftTable>);

impl SharedTable {
    #[inline(always)]
    fn shift(&self, fingerprint: u64) -> u64 {
        self.0.shift(fingerprint)
    }
}

#[derive(Default)]
struct Lengths {
    tables: HashMap<u64, Weak<SharedTable>>,
    // How many tables, alive or not, it takes to forget those no cache holds.
    sweep_at: usize,
}

static NEXT_CACHE_ID: AtomicU64 = AtomicU64::new(1);

const MAXIMUM_LENGTH_TABLES: usize = 1024;
const UNKNOWN_TABLE: u16 = 0;
const NO_TABLE: u16 = u16::MAX;
const IDENTITY_SHIFT: u16 = u16::MAX - 1;
const TABLE_BITS: u32 = 16;
const OVERFLOW_LENGTH: u64 = (1 << (u64::BITS - TABLE_BITS)) - 1;

/// Why a value has no fingerprint here: its byte length overflows `u64`.
pub const LONG_FINGERPRINT: Bail =
    Bail("unsupported: fingerprinting a value of 2^64 bytes or more");

/// A value's F and length, with the number of the table that shifts by its length, in a cache.
/// Its length, which is never zero, is above the number; [`OVERFLOW_LENGTH`] marks an entry whose
/// full 64-bit length lives in the cache's overflow map.
#[derive(Clone, Copy, Default)]
pub struct ValueFingerprint {
    fingerprint: u64,
    length_and_table: u64,
}

impl ValueFingerprint {
    #[inline(always)]
    fn is_computed(self) -> bool {
        self.length_and_table != 0
    }

    #[inline(always)]
    fn raw_length(self) -> u64 {
        self.length_and_table >> TABLE_BITS
    }

    #[inline(always)]
    fn table(self) -> u16 {
        self.length_and_table as u16
    }

    #[inline(always)]
    fn with_table(self, table: u16) -> ValueFingerprint {
        ValueFingerprint {
            length_and_table: self.length_and_table & !u64::from(u16::MAX) | u64::from(table),
            ..self
        }
    }
}

/// What fingerprinting a state's successors from it needs: its fingerprint, and, by position in
/// the order its values are read, the length of the values after that value, with the table that
/// shifts by that length, and its fingerprint before that value, computed as far as a successor
/// first asks.
#[derive(Default)]
pub struct Parent {
    cache_id: u64,
    fingerprint: u64,
    overflows: bool,
    positions: Vec<usize>,
    tails: Vec<(u64, u16)>,
    prefixes: Vec<u64>,
}

/// Where a cache keeps the entries of the store's values: a search's own in [`Dense`], and a
/// parallel level's thread's in [`Overlaid`], which reads the search's in place. A search's cache
/// reads its entries as directly as it did before threads shared them.
pub trait Entries: Default {
    fn is_computed(&self, id: Id) -> bool;
    /// A computed value's entry.
    fn entry(&self, id: Id) -> ValueFingerprint;
    fn computed(&self, id: Id) -> Option<ValueFingerprint> {
        self.is_computed(id).then(|| self.entry(id))
    }
    #[inline(always)]
    fn length(&self, id: Id, entry: ValueFingerprint) -> u64 {
        let length = entry.raw_length();
        if length == OVERFLOW_LENGTH {
            self.long_length(id)
        } else {
            length
        }
    }
    fn long_length(&self, id: Id) -> u64;
    fn set(&mut self, id: Id, entry: ValueFingerprint, length: u64);
    /// Keeps the number of the table a computed value's length takes, where the entry is the
    /// cache's own.
    fn set_table(&mut self, id: Id, table: u16);
    fn clear(&mut self);
    /// Forgets the entries of the values from this id on.
    fn truncate(&mut self, id: Id);
}

/// The entries of a search's cache, by id.
#[derive(Default)]
pub struct Dense {
    values: Vec<ValueFingerprint>,
    long_lengths: HashMap<Id, u64>,
}

impl Entries for Dense {
    #[inline(always)]
    fn is_computed(&self, id: Id) -> bool {
        self.values
            .get(id as usize)
            .is_some_and(|entry| entry.is_computed())
    }

    #[inline(always)]
    fn entry(&self, id: Id) -> ValueFingerprint {
        self.values[id as usize]
    }

    #[cold]
    fn long_length(&self, id: Id) -> u64 {
        self.long_lengths[&id]
    }

    fn set(&mut self, id: Id, entry: ValueFingerprint, length: u64) {
        let index = id as usize;
        if index >= self.values.len() {
            self.values
                .resize((2 * (index + 1)).max(1024), ValueFingerprint::default());
        }
        self.values[index] = entry;
        if length >= OVERFLOW_LENGTH {
            self.long_lengths.insert(id, length);
        }
    }

    #[inline(always)]
    fn set_table(&mut self, id: Id, table: u16) {
        let entry = &mut self.values[id as usize];
        *entry = entry.with_table(table);
    }

    fn clear(&mut self) {
        self.values.clear();
        self.long_lengths.clear();
    }

    fn truncate(&mut self, id: Id) {
        self.values.truncate(id as usize);
        if !self.long_lengths.is_empty() {
            self.long_lengths.retain(|&stored, _| stored < id);
        }
    }
}

/// The fingerprints a search computed of its store's values, which the caches of a parallel
/// level's threads read in place while the store doesn't change.
pub struct SharedFingerprints {
    values: Arc<Vec<ValueFingerprint>>,
    long_lengths: Arc<HashMap<Id, u64>>,
}

/// The entries of a parallel level's thread's cache: those of the store's values below `bound`
/// in the search's, else in `misses` where the thread computed them, and of the thread's own
/// values from `bound` on.
#[derive(Default)]
pub struct Overlaid {
    values: Vec<ValueFingerprint>,
    bound: Id,
    base: Option<Arc<Vec<ValueFingerprint>>>,
    base_long_lengths: Option<Arc<HashMap<Id, u64>>>,
    misses: HashMap<Id, ValueFingerprint>,
    long_lengths: HashMap<Id, u64>,
}

impl Entries for Overlaid {
    #[inline(always)]
    fn computed(&self, id: Id) -> Option<ValueFingerprint> {
        let entry = self.entry(id);
        entry.is_computed().then_some(entry)
    }

    #[inline(always)]
    fn is_computed(&self, id: Id) -> bool {
        self.entry(id).is_computed()
    }

    #[inline(always)]
    fn entry(&self, id: Id) -> ValueFingerprint {
        match self.values.get(id.wrapping_sub(self.bound) as usize) {
            Some(&entry) => entry,
            None if id < self.bound => {
                let base = self.base.as_ref().and_then(|base| base.get(id as usize));
                match base.filter(|entry| entry.is_computed()) {
                    Some(entry) => entry.with_table(UNKNOWN_TABLE),
                    None => self.misses.get(&id).copied().unwrap_or_default(),
                }
            }
            None => ValueFingerprint::default(),
        }
    }

    #[cold]
    fn long_length(&self, id: Id) -> u64 {
        if let Some(&length) = self.long_lengths.get(&id) {
            return length;
        }
        self.base_long_lengths.as_ref().expect("base long lengths")[&id]
    }

    fn set(&mut self, id: Id, entry: ValueFingerprint, length: u64) {
        if length >= OVERFLOW_LENGTH {
            self.long_lengths.insert(id, length);
        }
        let Some(own) = id.checked_sub(self.bound) else {
            self.misses.insert(id, entry);
            return;
        };
        let index = own as usize;
        if index >= self.values.len() {
            self.values
                .resize((2 * (index + 1)).max(1024), ValueFingerprint::default());
        }
        self.values[index] = entry;
    }

    fn set_table(&mut self, id: Id, table: u16) {
        if let Some(entry) = id
            .checked_sub(self.bound)
            .and_then(|own| self.values.get_mut(own as usize))
        {
            *entry = entry.with_table(table);
        }
    }

    fn clear(&mut self) {
        self.values.clear();
        self.misses.clear();
        self.long_lengths.clear();
    }

    fn truncate(&mut self, id: Id) {
        self.values.truncate(id.saturating_sub(self.bound) as usize);
        if id < self.bound && !self.misses.is_empty() {
            self.misses.retain(|&stored, _| stored < id);
        }
        if !self.long_lengths.is_empty() {
            self.long_lengths.retain(|&stored, _| stored < id);
        }
    }
}

enum FingerprintStep {
    VisitParts,
    ComputeValue,
}

const SHORT_LENGTHS: usize = 1 << 12;

/// x^(8 length) mod the polynomial by length, as far as a cache that multiplies carry-less asked
/// for them.
#[derive(Default)]
struct Factors {
    short: Vec<Factor>,
    long: HashMap<u64, Factor, BuildLengthHasher>,
}

impl Factors {
    #[inline(always)]
    fn get(&mut self, carryless: CarryLess, polynomial: &Polynomial, length: u64) -> Factor {
        if length < SHORT_LENGTHS as u64
            && let Some(&factor) = self.short.get(length as usize)
            && factor.value != 0
        {
            return factor;
        }
        self.get_new(carryless, polynomial, length)
    }

    #[cold]
    fn get_new(&mut self, carryless: CarryLess, polynomial: &Polynomial, length: u64) -> Factor {
        let factor = || {
            let value = (0..u64::BITS - length.leading_zeros())
                .filter(|&bit| length >> bit & 1 == 1)
                .fold(ONE, |factor, bit| {
                    carryless.multiply(factor, polynomial.squares[bit as usize])
                });
            carryless.factor(value)
        };
        if length >= SHORT_LENGTHS as u64 {
            return *self.long.entry(length).or_insert_with(factor);
        }
        self.short.resize(SHORT_LENGTHS, Factor::default());
        self.short[length as usize] = factor();
        self.short[length as usize]
    }

    /// The factor of a length [`Factors::get`] was asked for.
    #[inline(always)]
    fn known(&self, length: u64) -> &Factor {
        if length < SHORT_LENGTHS as u64 {
            &self.short[length as usize]
        } else {
            &self.long[&length]
        }
    }
}

#[derive(Clone, Copy, Default)]
struct BuildLengthHasher;

impl BuildHasher for BuildLengthHasher {
    type Hasher = LengthHasher;

    fn build_hasher(&self) -> LengthHasher {
        LengthHasher(0)
    }
}

struct LengthHasher(u64);

impl Hasher for LengthHasher {
    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.write_u64(self.0 << 8 | u64::from(byte));
        }
    }

    fn write_u64(&mut self, length: u64) {
        self.0 = length.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }

    fn finish(&self) -> u64 {
        self.0 ^ self.0 >> 32
    }
}

/// F(v) and |v| of the store's values, computed as they are first asked for, and what shifts by
/// their lengths: where the CPU multiplies carry-less, x^(8|v|) mod the polynomial, else the
/// tables that shift by them.
pub struct Fingerprints<E = Dense> {
    cache_id: u64,
    polynomial: &'static Polynomial,
    carryless: Option<CarryLess>,
    generation: Option<u32>,
    values: E,
    factors: Factors,
    lengths: Vec<Arc<SharedTable>>,
    short_numbers: Vec<u16>,
    length_numbers: HashMap<u64, u16>,
    pending: Vec<(Id, FingerprintStep)>,
}

impl Fingerprints {
    pub fn new(polynomial: &'static Polynomial) -> Fingerprints {
        Fingerprints::with_entries(polynomial)
    }

    /// Lends the fingerprints computed so far to the caches of a parallel level's threads, until
    /// [`Fingerprints::take_back`].
    pub fn share(&mut self) -> SharedFingerprints {
        SharedFingerprints {
            values: Arc::new(std::mem::take(&mut self.values.values)),
            long_lengths: Arc::new(std::mem::take(&mut self.values.long_lengths)),
        }
    }

    /// Takes back what [`Fingerprints::share`] lent, once the threads' caches let go of it.
    pub fn take_back(&mut self, shared: SharedFingerprints) {
        self.values.values =
            Arc::into_inner(shared.values).expect("the fingerprints, once threads let go");
        self.values.long_lengths = Arc::into_inner(shared.long_lengths)
            .expect("the overflow lengths, once threads let go");
    }

    /// Adds what a thread's cache computed: the fingerprints of the store's values it computed,
    /// and of its own values, which `imported` gives the ids of in the store, by their position
    /// among them. What a value's fingerprint is doesn't depend on which cache computed it.
    pub fn absorb(&mut self, overlay: &Fingerprints<Overlaid>, imported: &[Id]) {
        let entries = &overlay.values;
        let own = imported
            .iter()
            .copied()
            .enumerate()
            .zip(&entries.values)
            .filter(|&((_, id), _)| id != EMPTY_SLOT)
            .map(|((offset, id), entry)| (entries.bound + offset as Id, id, entry));
        let misses = entries.misses.iter().map(|(&id, entry)| (id, id, entry));
        for (source_id, target_id, entry) in own.chain(misses) {
            if entry.is_computed() && !self.values.is_computed(target_id) {
                let length = entries.length(source_id, *entry);
                self.values
                    .set(target_id, entry.with_table(UNKNOWN_TABLE), length);
            }
        }
    }
}

impl Fingerprints<Overlaid> {
    /// Makes this the cache of a thread whose overlay is laid on a store of `bound` values, whose
    /// fingerprints so far are `shared`, forgetting what it computed before.
    pub fn attach(&mut self, shared: &SharedFingerprints, bound: Id) {
        self.values.clear();
        self.values.bound = bound;
        self.values.base = Some(Arc::clone(&shared.values));
        self.values.base_long_lengths = Some(Arc::clone(&shared.long_lengths));
    }

    /// Lets go of what [`Fingerprints::attach`] lent, keeping what this cache computed.
    pub fn detach(&mut self) {
        self.values.base = None;
        self.values.base_long_lengths = None;
    }
}

impl<E: Entries> Fingerprints<E> {
    pub fn with_entries(polynomial: &'static Polynomial) -> Fingerprints<E> {
        Fingerprints {
            cache_id: NEXT_CACHE_ID.fetch_add(1, Ordering::Relaxed),
            polynomial,
            carryless: polynomial.carryless,
            generation: None,
            values: E::default(),
            factors: Factors::default(),
            lengths: Vec::new(),
            short_numbers: Vec::new(),
            length_numbers: HashMap::new(),
            pending: Vec::new(),
        }
    }

    /// A cache that shifts by tables even where the CPU multiplies carry-less, as one does on
    /// wasm32 and on CPUs without it.
    pub fn with_tables(polynomial: &'static Polynomial) -> Fingerprints<E> {
        Fingerprints {
            carryless: None,
            ..Fingerprints::with_entries(polynomial)
        }
    }

    pub fn polynomial(&self) -> &'static Polynomial {
        self.polynomial
    }

    /// Forgets every value's fingerprint, as `resetFingerprints` does. The fingerprints also
    /// forget them when the store they were computed from is reset.
    pub fn reset(&mut self) {
        self.values.clear();
    }

    /// Forgets the fingerprints of the values from this id on, which an overlay has let go of.
    pub fn forget_from(&mut self, id: Id) {
        self.values.truncate(id);
    }

    #[inline(always)]
    fn get_factor(&mut self, carryless: CarryLess, length: u64) -> Factor {
        self.factors.get(carryless, self.polynomial, length)
    }

    fn get_length_table(&mut self, length: u64) -> u16 {
        self.get_table_under(length, MAXIMUM_LENGTH_TABLES)
    }

    /// The number of the table that shifts by `length`, where the cache shifts by tables and has
    /// fewer than `cap`.
    fn get_table_under(&mut self, length: u64, cap: usize) -> u16 {
        if length == 0 {
            return IDENTITY_SHIFT;
        }
        if self.carryless.is_some() {
            return UNKNOWN_TABLE;
        }
        let is_short = length < SHORT_LENGTHS as u64;
        let known = if is_short {
            self.short_numbers.get(length as usize).copied()
        } else {
            self.length_numbers.get(&length).copied()
        };
        if let Some(number) = known.filter(|&number| number != UNKNOWN_TABLE) {
            return number;
        }
        if self.lengths.len() >= cap {
            return NO_TABLE;
        }
        self.lengths.push(self.polynomial.get_length_table(length));
        let number = self.lengths.len() as u16;
        if is_short {
            self.short_numbers.resize(SHORT_LENGTHS, UNKNOWN_TABLE);
            self.short_numbers[length as usize] = number;
        } else {
            self.length_numbers.insert(length, number);
        }
        number
    }

    /// Shifts by `length`, which, where the cache shifts by tables, table `number` shifts by.
    #[inline(always)]
    fn shift_by_table(&mut self, number: u16, fingerprint: u64, length: u64) -> u64 {
        if let Some(carryless) = self.carryless {
            carryless.multiply_by(fingerprint, &self.get_factor(carryless, length))
        } else if number == IDENTITY_SHIFT {
            fingerprint
        } else if number == NO_TABLE {
            self.polynomial.shift_by_powers(fingerprint, length)
        } else {
            self.lengths[number as usize - 1].shift(fingerprint)
        }
    }

    pub fn shift(&mut self, fingerprint: u64, length: u64) -> u64 {
        let number = self.get_length_table(length);
        self.shift_by_table(number, fingerprint, length)
    }

    fn check_generation(&mut self, store: &Store) {
        if self.generation != Some(store.generation()) {
            self.generation = Some(store.generation());
            self.values.clear();
        }
    }

    #[inline(always)]
    fn extend_known(&mut self, fingerprint: u64, id: Id, entry: ValueFingerprint) -> u64 {
        let length = self.values.length(id, entry);
        let number = if self.carryless.is_none() && entry.table() == UNKNOWN_TABLE {
            let number = self.get_length_table(length);
            self.values.set_table(id, number);
            number
        } else {
            entry.table()
        };
        self.shift_by_table(number, fingerprint, length) ^ entry.fingerprint
    }

    fn for_each_part(store: &Store, id: Id, mut visit: impl FnMut(Option<Id>, u32)) {
        let kind = store.kind_of(id);
        if kind < KIND_SET {
            return;
        }
        for index in 0..store.size_of(id) {
            if kind == KIND_SET {
                visit(Some(store.element_at(id, index)), index);
            } else {
                visit(store.peek_key(id, index), index);
                visit(Some(store.get_range_value(id, index)), index);
            }
        }
    }

    /// F(v) and the encoded byte length |v| of `id`.
    pub fn get_value(&mut self, store: &Store, id: Id) -> Outcome<(u64, u64)> {
        self.check_generation(store);
        let entry = self.compute(store, id)?;
        Ok((entry.fingerprint, self.values.length(id, entry)))
    }

    #[inline(always)]
    fn compute(&mut self, store: &Store, id: Id) -> Outcome<ValueFingerprint> {
        if let Some(entry) = self.values.computed(id) {
            return Ok(entry);
        }
        self.compute_new(store, id)?;
        Ok(self.values.entry(id))
    }

    #[inline(never)]
    fn compute_new(&mut self, store: &Store, id: Id) -> Outcome<()> {
        let mut pending = std::mem::take(&mut self.pending);
        pending.clear();
        pending.push((id, FingerprintStep::VisitParts));
        let computed = self.compute_pending(store, &mut pending);
        self.pending = pending;
        computed
    }

    fn compute_pending(
        &mut self,
        store: &Store,
        pending: &mut Vec<(Id, FingerprintStep)>,
    ) -> Outcome<()> {
        while let Some((id, step)) = pending.pop() {
            if self.values.is_computed(id) {
                continue;
            }
            match step {
                FingerprintStep::VisitParts => {
                    pending.push((id, FingerprintStep::ComputeValue));
                    Self::for_each_part(store, id, |part, _| {
                        if let Some(part) = part {
                            pending.push((part, FingerprintStep::VisitParts));
                        }
                    });
                }
                FingerprintStep::ComputeValue => {
                    let (computed, length) = self.compute_one(store, id)?;
                    self.values.set(id, computed, length);
                }
            }
        }
        Ok(())
    }

    fn compute_one(&mut self, store: &Store, id: Id) -> Outcome<(ValueFingerprint, u64)> {
        let (fingerprint, length) = match store.kind_of(id) {
            KIND_BOOL => self.polynomial.of_bool(id == TRUE),
            KIND_INT => self.polynomial.of_int(store.int_of(id)),
            KIND_STRING => self.polynomial.of_string(store.text_of(id)),
            KIND_MODEL => self.polynomial.of_model(store.text_rank_of(id)),
            KIND_ANY => return Err(ANY_FINGERPRINT),
            KIND_LAZY_FUNCTION | KIND_INFINITE_SET => return Err(UNFINGERPRINTABLE),
            KIND_TABLE => return Err(TABLE_FINGERPRINT),
            kind @ (KIND_SET | KIND_FUNCTION | KIND_TUPLE) => {
                let tag = if kind == KIND_SET {
                    SET_ENUM_VALUE
                } else {
                    FCN_RCD_VALUE
                };
                let polynomial = self.polynomial;
                let mut fingerprint =
                    polynomial.extend_int(polynomial.extend_byte(0, tag), store.size_of(id) as i32);
                let mut length: u64 = 5;
                let mut overflowed = false;
                if let Some(carryless) = self.carryless {
                    let (values, factors) = (&self.values, &mut self.factors);
                    Self::for_each_part(store, id, |part, _| {
                        let part_length = part.map_or(5, |part| {
                            let entry = values.entry(part);
                            values.length(part, entry)
                        });
                        factors.get(carryless, polynomial, part_length);
                        match length.checked_add(part_length) {
                            Some(sum) => length = sum,
                            None => overflowed = true,
                        }
                    });
                    if overflowed {
                        return Err(LONG_FINGERPRINT);
                    }
                    let parts = Self::map_parts(store, id, |part, index| {
                        let (length, value) = match part {
                            Some(part) => {
                                let entry = values.entry(part);
                                (values.length(part, entry), entry.fingerprint)
                            }
                            None => (5, polynomial.get_int(index as i32 + 1)),
                        };
                        (factors.known(length), value)
                    });
                    fingerprint = carryless.extend(fingerprint, parts, |_| {});
                } else {
                    Self::for_each_part(store, id, |part, index| match part {
                        Some(part) => {
                            let entry = self.values.entry(part);
                            let part_length = self.values.length(part, entry);
                            fingerprint = self.extend_known(fingerprint, part, entry);
                            match length.checked_add(part_length) {
                                Some(sum) => length = sum,
                                None => overflowed = true,
                            }
                        }
                        None => {
                            fingerprint =
                                self.shift(fingerprint, 5) ^ polynomial.get_int(index as i32 + 1);
                            match length.checked_add(5) {
                                Some(sum) => length = sum,
                                None => overflowed = true,
                            }
                        }
                    });
                    if overflowed {
                        return Err(LONG_FINGERPRINT);
                    }
                }
                (fingerprint, length)
            }
            _ => return Err(UNFINGERPRINTABLE),
        };
        let packed_length = length.min(OVERFLOW_LENGTH);
        Ok((
            ValueFingerprint {
                fingerprint,
                length_and_table: packed_length << TABLE_BITS | u64::from(UNKNOWN_TABLE),
            },
            length,
        ))
    }

    /// What `visit` makes of each part of a set, function or tuple, as [`Self::for_each_part`]
    /// visits them.
    fn map_parts<'s, T>(
        store: &'s Store,
        id: Id,
        mut visit: impl FnMut(Option<Id>, u32) -> T + 's,
    ) -> impl Iterator<Item = T> + 's {
        let stride = if store.kind_of(id) == KIND_SET { 1 } else { 2 };
        (0..store.size_of(id) * stride).map(move |part| {
            let index = part / stride;
            match (stride, part % 2) {
                (1, _) => visit(Some(store.element_at(id, index)), index),
                (_, 0) => visit(store.peek_key(id, index), index),
                _ => visit(Some(store.get_range_value(id, index)), index),
            }
        })
    }

    /// F and length of a set outside a store, from those of its elements in TLC's order, or of a
    /// function, from those of each key and its value in turn.
    pub fn of_parts(&mut self, is_set: bool, parts: &[(u64, u64)]) -> (u64, u64) {
        let (tag, size) = if is_set {
            (SET_ENUM_VALUE, parts.len())
        } else {
            (FCN_RCD_VALUE, parts.len() / 2)
        };
        let polynomial = self.polynomial;
        let start = (
            polynomial.extend_int(polynomial.extend_byte(0, tag), size as i32),
            5,
        );
        parts
            .iter()
            .fold(start, |(fingerprint, length), &(part, part_length)| {
                (
                    self.shift(fingerprint, part_length) ^ part,
                    length + part_length,
                )
            })
    }

    /// TLC's fingerprint of a state outside a store, from F and length of its values in TLC's
    /// order.
    pub fn of_state(&mut self, values: &[(u64, u64)]) -> u64 {
        values
            .iter()
            .fold(self.polynomial.value, |fingerprint, &(value, length)| {
                self.shift(fingerprint, length) ^ value
            })
    }

    /// TLC's fingerprint of one state, its values read in `order`.
    pub fn get_state(&mut self, store: &Store, state: &[Id], order: &[usize]) -> Outcome<u64> {
        self.check_generation(store);
        if let Some(carryless) = self.carryless {
            for &index in order {
                let id = state[index];
                let entry = self.compute(store, id)?;
                let length = self.values.length(id, entry);
                self.get_factor(carryless, length);
            }
            return Ok(self.extend_known_values(
                carryless,
                self.polynomial.value,
                state,
                order,
                |_| {},
            ));
        }
        order
            .iter()
            .try_fold(self.polynomial.value, |fingerprint, &index| {
                let id = state[index];
                let entry = self.compute(store, id)?;
                Ok(self.extend_known(fingerprint, id, entry))
            })
    }

    /// Extends `start` by the values of `state` at `order`, whose factors are known, calling
    /// `each` with the fingerprint after each.
    fn extend_known_values(
        &self,
        carryless: CarryLess,
        start: u64,
        state: &[Id],
        order: &[usize],
        each: impl FnMut(u64),
    ) -> u64 {
        let (values, factors) = (&self.values, &self.factors);
        let parts = order.iter().map(|&index| {
            let id = state[index];
            let entry = values.entry(id);
            (factors.known(values.length(id, entry)), entry.fingerprint)
        });
        carryless.extend(start, parts, each)
    }

    /// The TLC fingerprints of states stored one after another, each `width` ids, read in
    /// `order`, as `getStateFingerprints` computes them.
    ///
    /// A state's fingerprint is `shift(P, L)` xor the xor over its values v_j of
    /// `shift(F(v_j), S_j)`, where P is the polynomial, L the length of all its values and S_j
    /// that of the values after v_j. Where a state differs from its parent only in values of the
    /// same lengths, L and every S_j are the parent's, so its fingerprint is the parent's xor
    /// `shift(F(v_j) ^ F(v'_j), S_j)` for each value that changed. An initial state, which has no
    /// parent, follows from the state before it in the same way.
    pub fn get_states(
        &mut self,
        store: &Store,
        states: &[Id],
        width: usize,
        order: &[usize],
        parents: Option<&[i32]>,
    ) -> Outcome<Vec<u64>> {
        self.check_generation(store);
        let count = states.len().checked_div(width).unwrap_or(0);
        let mut fingerprints = Vec::with_capacity(count);
        let mut tails = vec![(u64::MAX, NO_TABLE); order.len()];
        for state in 0..count {
            let row = &states[state * width..(state + 1) * width];
            let parent = parents.map_or(-1, |parents| parents[state]);
            let earlier = if parent == -1 {
                state as i64 - 1
            } else {
                i64::from(parent)
            };
            let from_earlier = if earlier >= 0 && (earlier as usize) < state {
                let earlier = earlier as usize;
                let earlier_row = &states[earlier * width..(earlier + 1) * width];
                self.get_from_earlier(
                    store,
                    row,
                    earlier_row,
                    fingerprints[earlier],
                    order,
                    &mut tails,
                )?
            } else {
                None
            };
            let fingerprint = match from_earlier {
                Some(fingerprint) => fingerprint,
                None => self.get_state(store, row, order)?,
            };
            fingerprints.push(fingerprint);
        }
        Ok(fingerprints)
    }

    fn get_from_earlier(
        &mut self,
        store: &Store,
        row: &[Id],
        earlier_row: &[Id],
        earlier_fingerprint: u64,
        order: &[usize],
        tails: &mut [(u64, u16)],
    ) -> Outcome<Option<u64>> {
        let mut fingerprint = earlier_fingerprint;
        let mut tail: u64 = 0;
        for (position, &index) in order.iter().enumerate().rev() {
            let (id, earlier_id) = (row[index], earlier_row[index]);
            let value = self.compute(store, id)?;
            let value_length = self.values.length(id, value);
            if id != earlier_id {
                let earlier_value = self.compute(store, earlier_id)?;
                if value_length != self.values.length(earlier_id, earlier_value) {
                    return Ok(None);
                }
                if tails[position].0 != tail {
                    tails[position] = (tail, self.get_length_table(tail));
                }
                let changed = value.fingerprint ^ earlier_value.fingerprint;
                fingerprint ^= self.shift_by_table(tails[position].1, changed, tail);
            }
            let Some(next_tail) = tail.checked_add(value_length) else {
                return Ok(None);
            };
            tail = next_tail;
        }
        Ok(Some(fingerprint))
    }

    /// Makes `state`, its values read in `order` and its fingerprint `fingerprint`, the parent
    /// [`Fingerprints::get_child`] fingerprints successors from. `order` holds each of the
    /// state's positions once.
    pub fn set_parent(
        &mut self,
        store: &Store,
        state: &[Id],
        order: &[usize],
        fingerprint: u64,
        parent: &mut Parent,
    ) -> Outcome<()> {
        self.check_generation(store);
        if parent.cache_id != self.cache_id {
            parent.cache_id = self.cache_id;
            parent.tails.clear();
        }
        parent.fingerprint = fingerprint;
        parent.overflows = false;
        parent.positions.resize(state.len(), 0);
        parent.tails.resize(order.len(), (u64::MAX, NO_TABLE));
        parent.prefixes.clear();
        parent.prefixes.push(self.polynomial.value);
        let mut tail: u64 = 0;
        for (position, &index) in order.iter().enumerate().rev() {
            parent.positions[index] = position;
            let id = state[index];
            let entry = self.compute(store, id)?;
            let length = self.values.length(id, entry);
            if !parent.overflows {
                if parent.tails[position].0 != tail {
                    let table = self.get_table_under(tail, MAXIMUM_LENGTH_TABLES / 2);
                    parent.tails[position] = (tail, table);
                }
                match tail.checked_add(length) {
                    Some(next) => tail = next,
                    None => parent.overflows = true,
                }
            } else {
                parent.tails[position] = (u64::MAX, NO_TABLE);
            }
        }
        Ok(())
    }

    /// The fingerprint of a successor of the parent [`Fingerprints::set_parent`] last set, from
    /// the parent's.
    ///
    /// Where the cache multiplies carry-less, that takes a product or two for each value that
    /// changed: the fingerprint is P M_1 ... M_n + the sum of F_j M_(j+1) ... M_n, for each
    /// value's F_j and factor M_j in `order`, so replacing the last value that changed, at j, adds
    /// (S_j (M_j + M'_j) + F_j + F'_j) T_j, where S_j is the parent's fingerprint before the value
    /// and T_j the factor of the length of the values after it. Each value that changed before it
    /// then adds the same in turn, with T_j that of the successor's length after it. Where the
    /// cache shifts by tables, it takes one shift for each value that changed where every value
    /// that changed keeps its length and that length has a table (as [`Fingerprints::get_states`]
    /// computes it), and otherwise the successor's values from the first that changed, extended
    /// from the parent's fingerprint before it.
    pub fn get_child(
        &mut self,
        store: &Store,
        parent: &mut Parent,
        parent_state: &[Id],
        state: &[Id],
        order: &[usize],
    ) -> Outcome<u64> {
        self.check_generation(store);
        if parent.cache_id != self.cache_id {
            let fingerprint = self.get_state(store, parent_state, order)?;
            self.set_parent(store, parent_state, order, fingerprint, parent)?;
        }
        if let Some(carryless) = self.carryless {
            return self.get_child_carryless(carryless, store, parent, parent_state, state, order);
        }
        let mut fingerprint = parent.fingerprint;
        let mut first = order.len();
        let mut is_in_place = !parent.overflows;
        for (index, (&id, &parent_id)) in state.iter().zip(parent_state).enumerate() {
            if id == parent_id {
                continue;
            }
            let position = parent.positions[index];
            first = first.min(position);
            let value = self.compute(store, id)?;
            let parent_value = self.compute(store, parent_id)?;
            let (tail, table) = parent.tails[position];
            is_in_place &= self.values.length(id, value)
                == self.values.length(parent_id, parent_value)
                && table != NO_TABLE;
            if is_in_place {
                let changed = value.fingerprint ^ parent_value.fingerprint;
                fingerprint ^= self.shift_by_table(table, changed, tail);
            }
        }
        if is_in_place {
            return Ok(fingerprint);
        }
        let prefix = self.get_prefix(parent, parent_state, order, first);
        Ok(order[first..].iter().fold(prefix, |fingerprint, &index| {
            let id = state[index];
            self.extend_known(fingerprint, id, self.values.entry(id))
        }))
    }

    fn get_child_carryless(
        &mut self,
        carryless: CarryLess,
        store: &Store,
        parent: &mut Parent,
        parent_state: &[Id],
        state: &[Id],
        order: &[usize],
    ) -> Outcome<u64> {
        if parent.overflows {
            return self.get_child_forward_carryless(
                carryless,
                store,
                parent,
                parent_state,
                state,
                order,
            );
        }
        let mut fingerprint = parent.fingerprint;
        // How much longer the successor's values after the position are than the parent's.
        let mut growth: i128 = 0;
        for (position, &index) in order.iter().enumerate().rev() {
            let (id, parent_id) = (state[index], parent_state[index]);
            if id == parent_id {
                continue;
            }
            let value = match self.compute(store, id) {
                Ok(value) => value,
                Err(bail) => return self.get_first_error(store, parent_state, state, bail),
            };
            let parent_value = self.values.entry(parent_id);
            let value_length = self.values.length(id, value);
            let parent_length = self.values.length(parent_id, parent_value);
            let Ok(tail) = u64::try_from(i128::from(parent.tails[position].0) + growth) else {
                return self.get_child_forward_carryless(
                    carryless,
                    store,
                    parent,
                    parent_state,
                    state,
                    order,
                );
            };
            let tail = self.get_factor(carryless, tail);
            let mut change = value.fingerprint ^ parent_value.fingerprint;
            if value_length != parent_length {
                let prefix = self.get_prefix(parent, parent_state, order, position);
                let (factor, parent_factor) = (
                    self.get_factor(carryless, value_length),
                    self.get_factor(carryless, parent_length),
                );
                change ^= carryless.multiply_by(prefix, &factor)
                    ^ carryless.multiply_by(prefix, &parent_factor);
                growth += i128::from(value_length) - i128::from(parent_length);
            }
            fingerprint ^= carryless.multiply_by(change, &tail);
        }
        Ok(fingerprint)
    }

    #[cold]
    fn get_child_forward_carryless(
        &mut self,
        carryless: CarryLess,
        store: &Store,
        parent: &mut Parent,
        parent_state: &[Id],
        state: &[Id],
        order: &[usize],
    ) -> Outcome<u64> {
        let mut first = order.len();
        for (index, (&id, &parent_id)) in state.iter().zip(parent_state).enumerate() {
            if id != parent_id {
                first = first.min(parent.positions[index]);
                self.compute(store, id)?;
            }
        }
        if first == order.len() {
            return Ok(parent.fingerprint);
        }
        let prefix = self.get_prefix(parent, parent_state, order, first);
        for &index in &order[first..] {
            let id = state[index];
            let entry = self.values.entry(id);
            let length = self.values.length(id, entry);
            self.get_factor(carryless, length);
        }
        Ok(self.extend_known_values(carryless, prefix, state, &order[first..], |_| {}))
    }

    /// What fingerprinting the values of a successor that changed meets first, in their order in
    /// the state, as with tables, where it met `bail`.
    #[cold]
    fn get_first_error(
        &mut self,
        store: &Store,
        parent_state: &[Id],
        state: &[Id],
        bail: Bail,
    ) -> Outcome<u64> {
        for (&id, &parent_id) in state.iter().zip(parent_state) {
            if id != parent_id {
                self.compute(store, id)?;
            }
        }
        Err(bail)
    }

    /// The parent's fingerprint before the value at `position`.
    fn get_prefix(
        &mut self,
        parent: &mut Parent,
        parent_state: &[Id],
        order: &[usize],
        position: usize,
    ) -> u64 {
        let known = parent.prefixes.len() - 1;
        if let Some(carryless) = self.carryless
            && known < position
        {
            let order = &order[known..position];
            for &index in order {
                let id = parent_state[index];
                let entry = self.values.entry(id);
                let length = self.values.length(id, entry);
                self.get_factor(carryless, length);
            }
            let start = parent.prefixes[known];
            let prefixes = &mut parent.prefixes;
            self.extend_known_values(carryless, start, parent_state, order, |prefix| {
                prefixes.push(prefix)
            });
        }
        while parent.prefixes.len() <= position {
            let known = parent.prefixes.len() - 1;
            let id = parent_state[order[known]];
            let prefix = self.extend_known(parent.prefixes[known], id, self.values.entry(id));
            parent.prefixes.push(prefix);
        }
        parent.prefixes[position]
    }

    /// The fingerprints extended over every value of every state, multiplying bit by bit, which
    /// `TLA_NEXT_FINGERPRINT=reference` takes.
    pub fn get_states_reference(
        &mut self,
        store: &Store,
        states: &[Id],
        width: usize,
        order: &[usize],
    ) -> Outcome<Vec<u64>> {
        self.check_generation(store);
        if width == 0 {
            return Ok(Vec::new());
        }
        states
            .chunks_exact(width)
            .map(|row| {
                order
                    .iter()
                    .try_fold(self.polynomial.value, |fingerprint, &index| {
                        let (value, length) = self.get_value(store, row[index])?;
                        let factor = match self.carryless {
                            Some(carryless) => self.get_factor(carryless, length).value,
                            None => self.polynomial.shift_by_powers(ONE, length),
                        };
                        Ok(self.polynomial.multiply(fingerprint, factor) ^ value)
                    })
            })
            .collect()
    }
}
