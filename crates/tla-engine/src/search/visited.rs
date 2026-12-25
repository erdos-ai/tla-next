use super::table::Slot;
use super::{Advice, FingerprintSet, Pool, SpillTo};
use tla_values::Bail;
use tla_values::store::Outcome;

#[cfg(not(target_arch = "wasm32"))]
use super::table::{FILL_NEW, FILL_PREFETCH, FILL_SEEN};
#[cfg(not(target_arch = "wasm32"))]
use crate::fpset::Runs;

pub(super) const DISK_FAILURE: Bail = Bail("unsupported: fingerprint spill I/O failed");

pub(super) struct Visited {
    pub(super) memory: FingerprintSet,
    #[cfg(not(target_arch = "wasm32"))]
    directory: Option<std::path::PathBuf>,
    #[cfg(not(target_arch = "wasm32"))]
    limit: usize,
    #[cfg(not(target_arch = "wasm32"))]
    byte_budget: usize,
    #[cfg(not(target_arch = "wasm32"))]
    initial_capacity: usize,
    #[cfg(not(target_arch = "wasm32"))]
    runs: Runs,
}

impl Visited {
    pub(super) fn new(
        indexed: bool,
        advice: Option<Advice>,
        spill: Option<&SpillTo>,
        bytes: Option<usize>,
    ) -> Self {
        #[cfg(target_arch = "wasm32")]
        {
            let _ = (spill, bytes);
            Self {
                memory: FingerprintSet::new(indexed, advice),
            }
        }
        #[cfg(not(target_arch = "wasm32"))]
        {
            let byte_budget = spill
                .filter(|to| to.states.is_none())
                .map_or(usize::MAX, |_| bytes.unwrap_or(crate::spill::SPILL_BYTES));
            let limit = spill.map_or(usize::MAX, |to| {
                to.states
                    .unwrap_or_else(|| Self::entries_within(byte_budget, indexed))
                    .max(1)
            });
            let capacity =
                (limit.min(FingerprintSet::INITIAL_CAPACITY / 2) * 2).next_power_of_two();
            Self {
                memory: FingerprintSet::with_capacity(indexed, advice, capacity),
                directory: spill.map(|to| to.directory.clone()),
                limit,
                byte_budget,
                initial_capacity: capacity,
                runs: Runs::default(),
            }
        }
    }

    /// How many entries a table as large as a power of two of slots within the budget takes.
    #[cfg(not(target_arch = "wasm32"))]
    fn entries_within(byte_budget: usize, indexed: bool) -> usize {
        let width = size_of::<u64>() + if indexed { size_of::<u32>() } else { 0 };
        let slots = byte_budget / width;
        (1usize << slots.max(2).ilog2()) / 2
    }

    pub(super) fn entry_budget(&self) -> usize {
        #[cfg(not(target_arch = "wasm32"))]
        {
            self.limit
        }
        #[cfg(target_arch = "wasm32")]
        {
            usize::MAX
        }
    }

    pub(super) fn indexed(&self) -> bool {
        self.memory.is_indexed()
    }

    pub(super) fn forget_indices(&mut self) {
        self.memory.forget_indices();
        #[cfg(not(target_arch = "wasm32"))]
        if self.byte_budget != usize::MAX {
            self.limit = Self::entries_within(self.byte_budget, false).max(1);
        }
    }

    pub(super) fn touch(&self, fingerprint: u64) {
        self.memory.touch(fingerprint);
    }

    pub(super) fn find(&self, fingerprint: u64) -> Outcome<Result<u32, Slot>> {
        self.find_since(fingerprint, 0)
    }

    /// Finds a fingerprint in memory or among those that went to disk after the first `_flushes`
    /// times any did.
    #[inline(always)]
    fn find_since(&self, fingerprint: u64, _flushes: u64) -> Outcome<Result<u32, Slot>> {
        Ok(match self.memory.find(fingerprint) {
            Ok(slot) => Ok(self.memory.known_index(slot)),
            Err(slot) => {
                #[cfg(not(target_arch = "wasm32"))]
                if !self.runs.is_empty()
                    && let Some(index) = self
                        .runs
                        .find_since(fingerprint, _flushes)
                        .map_err(|_| DISK_FAILURE)?
                {
                    return Ok(Ok(index));
                }
                Err(slot)
            }
        })
    }

    pub(super) fn resident_count(&self) -> usize {
        self.memory.len + usize::from(self.memory.zero.is_some())
    }

    pub(super) fn for_each_in_memory(&self, visit: impl FnMut(u64)) {
        self.memory.for_each_fingerprint(visit);
    }

    pub(super) fn drain_partitioned(
        &mut self,
        partitions: usize,
        shift: u32,
        threads: usize,
    ) -> Vec<Vec<Vec<u64>>> {
        self.memory.drain_partitioned(partitions, shift, threads)
    }

    fn sorted_entries(&self) -> Vec<(u64, u32)> {
        let mut entries = Vec::with_capacity(self.resident_count());
        entries.extend(self.memory.entries());
        entries.sort_unstable_by_key(|&(fp, _)| fp);
        entries
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn flush(&mut self) -> Outcome<()> {
        let entries = self.sorted_entries();
        let directory = self.directory.as_ref().expect("a configured spill");
        self.runs
            .flush(directory, entries)
            .map_err(|_| DISK_FAILURE)?;
        if self.byte_budget != usize::MAX
            && (self.memory.shard_count() > 1 || self.memory.allocated_bytes() > self.byte_budget)
        {
            self.memory.reset(self.initial_capacity);
        } else {
            self.memory.clear();
        }
        Ok(())
    }

    pub(super) fn insert(&mut self, slot: Slot, fingerprint: u64, index: u32) -> Outcome<()> {
        #[cfg(not(target_arch = "wasm32"))]
        let slot = if self.resident_count() >= self.limit
            || (self.byte_budget != usize::MAX
                && self.memory.would_grow(slot)
                && self.memory.growth_bytes(slot, fingerprint) > self.byte_budget)
        {
            self.flush()?;
            self.memory.find(fingerprint).unwrap_err()
        } else {
            slot
        };
        self.memory.insert(slot, fingerprint, index);
        Ok(())
    }

    /// Adds the fingerprints in order, as `FingerprintSet::fill` does. The set must hold none of
    /// them on disk yet: each is of a state that a thread looked for in the set as it is now and
    /// didn't find.
    pub(super) fn fill(
        &mut self,
        runs: &[&[u64]],
        pool: &Pool,
        first_index: u32,
        resolve: bool,
    ) -> Outcome<(Vec<u8>, Vec<u32>)> {
        #[cfg(not(target_arch = "wasm32"))]
        {
            let count: usize = runs.iter().map(|run| run.len()).sum();
            if self.is_spilled()
                || count > self.limit - self.resident_count()
                || self.byte_budget != usize::MAX
                    && self.memory.fill_bytes(count) > self.byte_budget
            {
                let flushes = self.runs.flushes();
                debug_assert!(
                    runs.iter()
                        .flat_map(|run| run.iter())
                        .all(|&fp| !matches!(self.runs.find(fp), Ok(Some(_)))),
                    "a candidate the set holds on disk"
                );
                let mut statuses = Vec::with_capacity(count);
                let resolve = resolve && self.indexed();
                let mut indices = Vec::with_capacity(if resolve { count } else { 0 });
                let mut next = first_index;
                for &run in runs {
                    for (position, &fp) in run.iter().enumerate() {
                        if let Some(&ahead) = run.get(position + FILL_PREFETCH) {
                            self.touch(ahead);
                        }
                        let (status, index) = match self.find_since(fp, flushes)? {
                            Ok(index) => (FILL_SEEN, index),
                            Err(slot) => {
                                self.insert(slot, fp, next)?;
                                next += 1;
                                (FILL_NEW, next - 1)
                            }
                        };
                        statuses.push(status);
                        if resolve {
                            indices.push(index);
                        }
                    }
                }
                return Ok((statuses, indices));
            }
        }
        Ok(self.memory.fill(runs, pool, first_index, resolve))
    }

    pub(super) fn is_spilled(&self) -> bool {
        #[cfg(not(target_arch = "wasm32"))]
        {
            !self.runs.is_empty()
        }
        #[cfg(target_arch = "wasm32")]
        {
            false
        }
    }

    pub(super) fn visit_sorted(
        &self,
        visit: impl FnMut(u64) -> std::io::Result<()>,
    ) -> std::io::Result<()> {
        #[cfg(not(target_arch = "wasm32"))]
        {
            self.runs.visit_sorted(self.sorted_entries(), visit)
        }
        #[cfg(target_arch = "wasm32")]
        {
            self.sorted_entries()
                .into_iter()
                .map(|(fp, _)| fp)
                .try_for_each(visit)
        }
    }

    pub(super) fn disk_distance(&self) -> std::io::Result<Option<u64>> {
        if !self.is_spilled() {
            return Ok(None);
        }
        let mut previous: Option<u64> = None;
        let mut minimum = i64::MAX as u64;
        self.visit_sorted(|fp| {
            if let Some(low) = previous
                && (fp ^ low) >> 63 == 0
            {
                minimum = minimum.min(fp - low);
            }
            previous = Some(fp);
            Ok(())
        })?;
        Ok(Some(minimum))
    }
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::*;
    use std::fs;
    use std::path::PathBuf;

    fn directory(name: &str) -> PathBuf {
        let path = std::env::temp_dir().join(format!("tla-next-fps-{name}-{}", std::process::id()));
        fs::create_dir_all(&path).unwrap();
        path
    }

    #[test]
    fn finds_indices_across_pages_and_merges_and_exports_in_order() {
        let directory = directory("merge");
        let spill = SpillTo {
            directory: directory.clone(),
            states: Some(137),
        };
        let mut set = Visited::new(true, None, Some(&spill), None);
        let mut fingerprints: Vec<_> = (0..2_260u64)
            .map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15))
            .collect();
        for (i, &fp) in fingerprints.iter().enumerate() {
            assert_eq!(set.is_spilled(), i > 137);
            let slot = set.find(fp).unwrap().unwrap_err();
            set.insert(slot, fp, i as u32).unwrap();
            assert!(set.resident_count() <= 137);
        }
        std::thread::scope(|scope| {
            for offset in 0..4 {
                let set = &set;
                let fingerprints = &fingerprints;
                scope.spawn(move || {
                    for i in (offset..fingerprints.len()).step_by(4).rev() {
                        assert_eq!(set.find(fingerprints[i]).unwrap(), Ok(i as u32));
                    }
                });
            }
        });
        for fp in [1, u64::MAX, 1 << 63, (1 << 63) - 1] {
            assert!(set.find(fp).unwrap().is_err());
        }
        assert_eq!(fs::read_dir(&directory).unwrap().count(), 1);
        fingerprints.sort_unstable();
        let mut exported = Vec::new();
        set.visit_sorted(|fp| {
            exported.push(fp);
            Ok(())
        })
        .unwrap();
        assert_eq!(exported, fingerprints);
        let distance = fingerprints
            .windows(2)
            .filter(|p| (p[0] ^ p[1]) >> 63 == 0)
            .map(|p| p[1] - p[0])
            .min();
        assert_eq!(set.disk_distance().unwrap(), distance);
        drop(set);
        fs::remove_dir(directory).unwrap();
    }

    #[test]
    fn byte_budget_accounts_for_indices_and_empty_slots() {
        let directory = directory("bytes");
        let spill = SpillTo {
            directory: directory.clone(),
            states: None,
        };
        for (indexed, limit) in [(true, 4), (false, 8)] {
            let mut set = Visited::new(indexed, None, Some(&spill), Some(128));
            for fp in 1..=limit {
                let slot = set.find(fp).unwrap().unwrap_err();
                set.insert(slot, fp, fp as u32).unwrap();
            }
            assert!(!set.is_spilled());
            assert_eq!(fs::read_dir(&directory).unwrap().count(), 0);
            let slot = set.find(99).unwrap().unwrap_err();
            set.insert(slot, 99, 99).unwrap();
            assert!(set.is_spilled());
        }
        fs::remove_dir(directory).unwrap();
    }

    #[test]
    fn bounded_fill_preserves_the_order_and_indices_of_repeated_inputs() {
        let directory = directory("fill");
        let spill = SpillTo {
            directory: directory.clone(),
            states: Some(2),
        };
        let mut set = Visited::new(true, None, Some(&spill), None);
        let (statuses, indices) = set
            .fill(
                &[&[0, 8, 9, 8], &[88, 0, 99, 9]],
                &Pool::new(2, 1 << 20),
                17,
                true,
            )
            .unwrap();
        assert_eq!(
            statuses,
            [
                FILL_NEW, FILL_NEW, FILL_NEW, FILL_SEEN, FILL_NEW, FILL_SEEN, FILL_NEW, FILL_SEEN
            ]
        );
        assert_eq!(indices, [17, 18, 19, 18, 20, 17, 21, 19]);
        drop(set);
        fs::remove_dir(directory).unwrap();
    }
    #[test]
    fn budgeted_fill_on_threads_matches_inserting_in_order_and_stays_within_budget() {
        let directory = directory("fill-budget");
        let spill = SpillTo {
            directory: directory.clone(),
            states: None,
        };
        let mut random = 0x2545_f491_4f6c_dd1du64;
        let mut level = |count: usize| -> Vec<u64> {
            (0..count)
                .map(|_| {
                    random ^= random << 13;
                    random ^= random >> 7;
                    random ^= random << 17;
                    (random % 400_000).wrapping_mul(0x9e37_79b9_7f4a_7c15)
                })
                .collect()
        };
        let levels = [level(90_000), level(300_000), level(300_000)];
        for indexed in [false, true] {
            for budget in [1 << 20, 24 << 20, 1 << 30] {
                let mut sets = [1, 4].map(|threads| {
                    let set = Visited::new(indexed, None, Some(&spill), Some(budget));
                    (set, Pool::new(threads, 1 << 20))
                });
                let mut next = 0;
                let mut on_threads = Vec::new();
                for level in &levels {
                    let set = &sets[0].0;
                    let level: Vec<u64> = level
                        .iter()
                        .copied()
                        .filter(|&fp| set.find(fp).unwrap().is_err())
                        .collect();
                    let (first, rest) = level.split_at(level.len() / 3);
                    let mut expected = (Vec::new(), Vec::new());
                    let mut fresh = next;
                    for &fp in &level {
                        let (status, index) = match sets[0].0.find(fp).unwrap() {
                            Ok(index) => (FILL_SEEN, index),
                            Err(slot) => {
                                sets[0].0.insert(slot, fp, fresh).unwrap();
                                fresh += 1;
                                (FILL_NEW, fresh - 1)
                            }
                        };
                        expected.0.push(status);
                        if indexed {
                            expected.1.push(index);
                        }
                    }
                    let (set, pool) = &mut sets[1];
                    let bound = set.memory.fill_bytes(level.len());
                    on_threads.push(bound <= budget);
                    let filled = set.fill(&[first, rest], pool, next, true).unwrap();
                    assert!(filled == expected, "indexed {indexed}, budget {budget}");
                    assert!(set.memory.allocated_bytes() <= budget.min(bound));
                    next = fresh;
                }
                let expected = [budget > 1 << 20, budget == 1 << 30, budget == 1 << 30];
                assert_eq!(on_threads, expected);
                assert_eq!(sets[0].0.is_spilled(), sets[1].0.is_spilled());
                assert_eq!(sets[1].0.is_spilled(), budget == 1 << 20);
            }
        }
        fs::remove_dir(directory).unwrap();
    }

    #[test]
    fn forgetting_indices_gives_their_room_to_entries() {
        let directory = directory("forget");
        let spill = SpillTo {
            directory: directory.clone(),
            states: None,
        };
        let budget = 10 << 20;
        let mut set = Visited::new(true, None, Some(&spill), Some(budget));
        assert_eq!(set.entry_budget(), 1 << 18);
        set.forget_indices();
        assert_eq!(set.entry_budget(), 1 << 19);
        for fp in (1..=1u64 << 19).map(|fp| fp.wrapping_mul(0x9e37_79b9_7f4a_7c15)) {
            let slot = set.find(fp).unwrap().unwrap_err();
            set.insert(slot, fp, 0).unwrap();
            assert!(set.memory.allocated_bytes() <= budget);
        }
        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn rejects_unwritable_runs_and_unreadable_pages() {
        let directory = directory("io");
        let mut spill = SpillTo {
            directory: directory.join("missing"),
            states: Some(1),
        };
        let mut set = Visited::new(true, None, Some(&spill), None);
        let first = set.find(42).unwrap().unwrap_err();
        set.insert(first, 42, 1).unwrap();
        let next = set.find(44).unwrap().unwrap_err();
        assert_eq!(set.insert(next, 44, 2), Err(DISK_FAILURE));
        assert_eq!(set.find(42).unwrap(), Ok(1));
        assert!(!set.is_spilled());
        spill.directory = directory.clone();
        let mut set = Visited::new(true, None, Some(&spill), None);
        for fp in [42, 44] {
            let slot = set.find(fp).unwrap().unwrap_err();
            set.insert(slot, fp, 0).unwrap();
        }
        let file = fs::read_dir(&directory)
            .unwrap()
            .next()
            .unwrap()
            .unwrap()
            .path();
        fs::OpenOptions::new()
            .write(true)
            .open(file)
            .unwrap()
            .set_len(0)
            .unwrap();
        assert_eq!(set.find(42), Err(DISK_FAILURE));
        assert!(set.disk_distance().is_err());
        drop(set);
        fs::remove_dir(directory).unwrap();
    }

    #[test]
    fn shard_growth_respects_byte_budget_before_spill() {
        let dir = directory("budget-growth");
        let spill = SpillTo {
            directory: dir.clone(),
            states: None,
        };
        let budget = 4 << 20;
        let mut set = Visited::new(false, None, Some(&spill), Some(budget));
        // Insert 230,000 entries (past shard 0's 2 MiB limit of 229,376, before entry limit
        // 262,144): Visited must flush and reset before splitting past the 4 MiB byte budget.
        let mut inserted = Vec::with_capacity(230_000);
        for candidate in 1..=230_000u64 {
            let slot = set.find(candidate).unwrap().unwrap_err();
            set.insert(slot, candidate, inserted.len() as u32).unwrap();
            assert!(
                set.memory.allocated_bytes() <= budget,
                "allocated {} > budget {budget} at entry {}",
                set.memory.allocated_bytes(),
                inserted.len()
            );
            inserted.push(candidate);
        }
        assert!(set.is_spilled());
        assert_eq!(set.memory.shard_count(), 1);
        for &fp in inserted.iter().step_by(997) {
            assert!(set.find(fp).unwrap().is_ok());
        }
        drop(set);

        // Also verify a 1-element `fill` right at the 2 MiB shard limit spills before splitting.
        let dir_fill = directory("budget-growth-fill");
        let spill_fill = SpillTo {
            directory: dir_fill.clone(),
            states: None,
        };
        let mut set_fill = Visited::new(false, None, Some(&spill_fill), Some(budget));
        for candidate in 1..=229_376u64 {
            let slot = set_fill.find(candidate).unwrap().unwrap_err();
            set_fill.insert(slot, candidate, candidate as u32).unwrap();
        }
        assert!(!set_fill.is_spilled());
        let pool = Pool::new(2, 1 << 20);
        let (statuses, _) = set_fill.fill(&[&[229_377]], &pool, 229_377, false).unwrap();
        assert_eq!(statuses, [FILL_NEW]);
        assert!(set_fill.is_spilled());
        assert!(
            set_fill.memory.allocated_bytes() <= budget,
            "fill allocated {} > budget {budget}",
            set_fill.memory.allocated_bytes()
        );
        assert!(set_fill.find(229_377).unwrap().is_ok());
        drop(set_fill);
        fs::remove_dir(dir_fill).unwrap();
        fs::remove_dir(dir).unwrap();
    }
}
