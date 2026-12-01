//! The fingerprint status table used by TLC's depth-first iterative-deepening checker.
//!
//! TLC stores the discovery iteration and two bits per fingerprint (FPIntSet and
//! MemFPIntSet). The leveled bit alternates each iteration, avoiding a table-wide reset.

use std::collections::HashMap;

const DONE: u32 = 1;
const LEVELED: u32 = 2;

#[derive(Default)]
pub struct Statuses {
    values: HashMap<u64, u32>,
    level: u32,
    leveled: u32,
}

impl Statuses {
    pub fn new() -> Self {
        Self {
            level: 1,
            ..Self::default()
        }
    }

    pub fn next_level(&mut self) {
        self.level += 1;
        self.leveled ^= LEVELED;
    }

    /// Insert a fingerprint, or return its old status. Zero means newly inserted.
    pub fn insert(&mut self, fp: u64) -> u32 {
        match self.values.entry(fp) {
            std::collections::hash_map::Entry::Occupied(entry) => *entry.get(),
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert((self.level << 2) | self.leveled);
                0
            }
        }
    }

    pub fn status(&self, fp: u64) -> u32 {
        self.values.get(&fp).copied().unwrap_or(0)
    }

    pub fn completed(&self, status: u32) -> bool {
        status & LEVELED == self.leveled || status & DONE != 0
    }

    pub fn leaf(&self, status: u32) -> bool {
        status == 0 || status >> 2 == self.level
    }

    pub fn discovery_level(status: u32) -> u32 {
        status >> 2
    }

    pub fn done(&mut self, fp: u64) {
        *self.values.get_mut(&fp).expect("inserted fingerprint") |= DONE;
    }

    pub fn levelled(&mut self, fp: u64) {
        let status = self.values.get_mut(&fp).expect("inserted fingerprint");
        *status = (*status & !LEVELED) | self.leveled;
    }

    pub fn is_done(status: u32) -> bool {
        status & DONE != 0
    }
}

#[cfg(test)]
mod tests {
    use super::Statuses;

    #[test]
    fn statuses_follow_tlc_iterations() {
        let mut statuses = Statuses::new();
        assert_eq!(statuses.insert(1), 0);
        assert!(statuses.completed(statuses.status(1)));
        statuses.next_level();
        assert!(!statuses.completed(statuses.status(1)));
        assert!(!statuses.leaf(statuses.status(1)));
        assert_eq!(statuses.insert(2), 0);
        assert!(statuses.leaf(statuses.status(2)));
        statuses.levelled(1);
        assert!(statuses.completed(statuses.status(1)));
        statuses.done(2);
        statuses.next_level();
        assert!(!statuses.completed(statuses.status(1)));
        assert!(statuses.completed(statuses.status(2)));
        assert!(Statuses::is_done(statuses.status(2)));
    }
}

/// The worker's result at a level. Multiple eligible paths require TLC's independently seeded
/// worker random generator, so the caller must decline if its choice can affect output.
#[derive(Debug, PartialEq, Eq)]
pub enum LevelResult<E> {
    Finished { more: bool },
    Ambiguous,
    Stopped(E),
}

/// Run one `DFIDWorker` iteration. `expand` checks a state's successors, updates their statuses,
/// and returns the successors that were incomplete when generated and whether all were non-leaves.
pub fn run_level<S: Clone + PartialEq, E>(
    statuses: &mut Statuses,
    mut initial: &[(u64, S)],
    limit: u32,
    independent_initials: bool,
    mut expand: impl FnMut(&[S], u32, bool, &mut Statuses) -> Result<(Vec<(u64, S)>, bool), E>,
) -> LevelResult<E> {
    statuses.next_level();
    let mut more = false;
    while let Some(((fp, state), rest)) = initial.split_first() {
        // A completed initial stays completed for this iteration. One whose walk reaches a
        // leaf may still be incomplete, so try it again before advancing.
        if statuses.completed(statuses.status(*fp)) {
            initial = rest;
            continue;
        }
        if !independent_initials
            && rest.iter().any(|(other, value)| {
                !statuses.completed(statuses.status(*other)) && (other != fp || value != state)
            })
        {
            return LevelResult::Ambiguous;
        }
        let mut path = vec![state.clone()];
        let mut fingerprints = vec![*fp];
        loop {
            let depth = path.len() as u32;
            let leaf = depth >= limit;
            let (next, nonleaf) = match expand(&path, depth, leaf, statuses) {
                Ok(result) => result,
                Err(error) => return LevelResult::Stopped(error),
            };
            more |= !nonleaf;
            if leaf {
                break;
            }
            let mut choices = next.into_iter().filter(|(fp, _)| {
                let status = statuses.status(*fp);
                !statuses.completed(status) && depth < Statuses::discovery_level(status)
            });
            let Some((fp, state)) = choices.next() else {
                // Every eligible sibling on this path was a duplicate of the chosen child.
                // Levelling the child leaves its parent with no eligible successors either.
                for fp in fingerprints.into_iter().rev() {
                    statuses.levelled(fp);
                }
                break;
            };
            if choices.any(|(other, value)| other != fp || value != state) {
                return LevelResult::Ambiguous;
            }
            fingerprints.push(fp);
            path.push(state);
        }
    }
    LevelResult::Finished { more }
}

#[cfg(test)]
mod traversal_tests {
    use super::{LevelResult, Statuses, run_level};

    #[test]
    fn backtracks_over_duplicate_choices_but_declines_different_states() {
        for second in [1, 2] {
            let mut statuses = Statuses::new();
            statuses.next_level();
            statuses.insert(0);
            statuses.insert(1);
            let mut paths = Vec::new();
            let result: LevelResult<()> =
                run_level(&mut statuses, &[(0, 0)], 3, false, |path, _, _, _| {
                    paths.push(path.to_vec());
                    let next = if path == [0] {
                        vec![(1, 1), (1, second)]
                    } else {
                        Vec::new()
                    };
                    Ok((next, true))
                });
            if second == 1 {
                assert_eq!(result, LevelResult::Finished { more: false });
                assert_eq!(paths, [vec![0], vec![0, 1]]);
                assert!(statuses.completed(statuses.status(0)));
                assert!(statuses.completed(statuses.status(1)));
            } else {
                assert_eq!(result, LevelResult::Ambiguous);
                assert_eq!(paths, [vec![0]]);
            }
        }
    }

    #[test]
    fn repeats_the_cycle_at_each_limit() {
        let mut statuses = Statuses::new();
        statuses.insert(0);
        let mut generated = 1;
        let initial = [(0, 0u64)];
        let mut counts = Vec::new();
        for level in 2..=4 {
            counts.push(generated);
            let result: LevelResult<()> = run_level(
                &mut statuses,
                &initial,
                level,
                false,
                |path, _, leaf, statuses| {
                    let state = path.last().unwrap();
                    generated += 1;
                    let successor = (state + 1) % 3;
                    let old = statuses.insert(successor);
                    let all_done = Statuses::is_done(old);
                    let all_nonleaf = !statuses.leaf(old);
                    let next = if statuses.completed(old) {
                        Vec::new()
                    } else {
                        vec![(successor, successor)]
                    };
                    if all_done || (leaf && all_nonleaf) {
                        statuses.done(*state);
                    }
                    Ok((next, all_nonleaf))
                },
            );
            assert_eq!(result, LevelResult::Finished { more: level < 4 });
        }
        assert_eq!(counts, [1, 2, 4]);
        assert_eq!(generated, 7);
    }
}
