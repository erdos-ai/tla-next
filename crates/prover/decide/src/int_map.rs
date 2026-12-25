use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};

/// A map for keys that are small integers, such as the indices of terms, or tuples of them. It
/// hashes each integer with a multiplication in place of the standard library's keyed hash. Other
/// keys work too, but a hostile input could make them collide.
pub type IntMap<K, V> = HashMap<K, V, BuildHasherDefault<IntHasher>>;
pub type IntSet<K> = HashSet<K, BuildHasherDefault<IntHasher>>;

const MULTIPLIER: u64 = 0x9e37_79b9_7f4a_7c15;

#[derive(Clone, Copy, Debug, Default)]
pub struct IntHasher(u64);

impl Hasher for IntHasher {
    /// A table takes its slot from the low bits of a hash and its tag from the high ones. The
    /// product mixes well only into its high half, so that half goes into the low one too.
    #[inline]
    fn finish(&self) -> u64 {
        self.0 ^ (self.0 >> 32)
    }

    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.write_u64(u64::from_le_bytes(word));
        }
    }

    #[inline]
    fn write_u8(&mut self, value: u8) {
        self.write_u64(u64::from(value));
    }

    #[inline]
    fn write_u32(&mut self, value: u32) {
        self.write_u64(u64::from(value));
    }

    #[inline]
    fn write_u64(&mut self, value: u64) {
        self.0 = (self.0.rotate_left(5) ^ value).wrapping_mul(MULTIPLIER);
    }

    #[inline]
    fn write_usize(&mut self, value: usize) {
        self.write_u64(value as u64);
    }
}

#[cfg(test)]
mod tests {
    use std::hash::{BuildHasher, Hash};

    use super::*;

    fn count_distinct<Key: Hash>(
        keys: impl Iterator<Item = Key>,
        get_part: impl Fn(u64) -> u64,
    ) -> usize {
        let hasher = BuildHasherDefault::<IntHasher>::default();
        keys.map(|key| get_part(hasher.hash_one(key)))
            .collect::<HashSet<u64>>()
            .len()
    }

    #[test]
    fn neighboring_keys_spread_over_slots_and_tags() {
        let slot = |hash: u64| hash & 0xfff;
        let tag = |hash: u64| hash >> 57;
        assert!(count_distinct(0..4096_i32, slot) > 2400);
        assert!(count_distinct((0..4096_i32).map(|key| key * 1024), slot) > 2400);
        assert!(count_distinct((0..4096_i32).map(|key| (key / 64, key % 64)), slot) > 2400);
        assert_eq!(count_distinct(0..4096_i32, tag), 128);
        assert_eq!(count_distinct((0..4096_i32).map(|key| (key, 0)), tag), 128);
        let tag_of_32_bits = |hash: u64| (hash >> 25) & 0x7f;
        assert_eq!(count_distinct(0..4096_i32, tag_of_32_bits), 128);
    }

    #[test]
    fn equal_keys_of_other_forms_are_found() {
        let mut map: IntMap<(i32, bool), i32> = IntMap::default();
        for key in -100..100 {
            map.insert((key, key % 2 == 0), key);
        }
        assert_eq!(map.len(), 200);
        assert!((-100..100).all(|key| map.get(&(key, key % 2 == 0)) == Some(&key)));
        assert_eq!(map.get(&(7, true)), None);
    }
}
