/// A set of small indices that forgets them all at once: an index is in the set while its stamp is
/// the current one.
#[derive(Clone, Debug)]
pub struct StampSet {
    stamps: Vec<u32>,
    stamp: u32,
}

impl Default for StampSet {
    fn default() -> Self {
        StampSet {
            stamps: Vec::new(),
            stamp: 1,
        }
    }
}

impl StampSet {
    pub fn clear(&mut self) {
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            self.stamps.fill(0);
            self.stamp = 1;
        }
    }

    pub fn contains(&self, index: u32) -> bool {
        self.stamps.get(index as usize) == Some(&self.stamp)
    }

    /// Whether the index is new to the set.
    pub fn insert(&mut self, index: u32) -> bool {
        let index = index as usize;
        if index >= self.stamps.len() {
            self.stamps.resize(index + 1, 0);
        }
        let is_new = self.stamps[index] != self.stamp;
        self.stamps[index] = self.stamp;
        is_new
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use super::StampSet;
    use crate::util::random_gen::RandomGen;

    #[test]
    fn holds_what_a_hash_set_holds_when_the_stamp_wraps_around() {
        let mut random = RandomGen::new(1);
        let mut set = StampSet {
            stamp: u32::MAX - 20,
            ..StampSet::default()
        };
        for _ in 0..40 {
            let mut expected = HashSet::new();
            for _ in 0..200 {
                let index = random.next() % 150;
                assert_eq!(set.contains(index), expected.contains(&index));
                assert_eq!(set.insert(index), expected.insert(index));
            }
            set.clear();
            assert!((0..150).all(|index| !set.contains(index)));
        }
    }
}
