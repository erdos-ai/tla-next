//! The order TLC takes the subsets of a normalized set in (`SubsetValue.elementsNormalized`), which
//! is the normalized order of the power set: by size, and those of one size by the positions of
//! their elements, the first differing one deciding.

/// The positions of each subset of a set of `length` elements, in that order.
pub struct Combinations {
    length: usize,
    positions: Vec<usize>,
    is_started: bool,
}

impl Combinations {
    pub fn new(length: usize) -> Combinations {
        Combinations {
            length,
            positions: Vec::with_capacity(length),
            is_started: false,
        }
    }

    /// The next subset's positions, ascending, until the whole set's were given.
    pub fn advance(&mut self) -> Option<&[usize]> {
        if !self.is_started {
            self.is_started = true;
            return Some(&self.positions);
        }
        let count = self.positions.len();
        for index in (0..count).rev() {
            if self.positions[index] < self.length - count + index {
                let from = self.positions[index] + 1;
                for (offset, position) in self.positions[index..].iter_mut().enumerate() {
                    *position = from + offset;
                }
                return Some(&self.positions);
            }
        }
        if count == self.length {
            return None;
        }
        self.positions.clear();
        self.positions.extend(0..=count);
        Some(&self.positions)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn gives_every_subset_once_by_size_and_then_by_positions() {
        for length in 0..=10 {
            let mut combinations = Combinations::new(length);
            let mut given = Vec::new();
            while let Some(positions) = combinations.advance() {
                given.push(positions.to_vec());
            }
            let mut expected: Vec<Vec<usize>> = (0..1usize << length)
                .map(|mask| (0..length).filter(|bit| mask & 1 << bit != 0).collect())
                .collect();
            expected.sort_by(|left, right| left.len().cmp(&right.len()).then(left.cmp(right)));
            assert_eq!(given, expected);
        }
    }
}
