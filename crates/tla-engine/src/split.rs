use crate::machine::Machine;
use tla_values::store::{Bail, Outcome};

/// Where a walk of the initial predicate probing for a split reaches a loop it would share.
pub(crate) const DIVERTED: Bail = Bail("an initial predicate shared among threads");

/// The place of a loop's element on a walk: the loop's number among those the walk entered while
/// it was shared, and the element's position in it.
pub(crate) type Step = (u32, u32);

/// How a thread walks its share of the initial predicate. Every thread walks the same loops until
/// their elements are many enough to share out, then takes the blocks of elements that fall to it,
/// walking each block alone; the steps to a block order what it finds as one thread would.
pub(crate) struct Split {
    part: u64,
    // The number of threads, or 0 for a walk that only looks for a loop to share.
    count: u64,
    shares: u64,
    product: u64,
    combined: u64,
    entered: u32,
    path: Vec<Step>,
    is_owned: bool,
    is_fresh: bool,
}

impl Split {
    /// A walk that stops with [`DIVERTED`] at a loop past which it walks `shares` elements.
    pub(crate) fn probe(shares: u64) -> Split {
        Split::share(0, 0, shares)
    }

    /// The walk of the thread `part` of `count`, which shares out `shares` blocks per thread.
    pub(crate) fn share(part: u64, count: u64, shares: u64) -> Split {
        Split {
            part,
            count,
            shares,
            product: 1,
            combined: 0,
            entered: 0,
            path: Vec::new(),
            is_owned: false,
            is_fresh: false,
        }
    }

    /// Where a state the walk completed comes in order, if it is this thread's to keep: the path
    /// that begins its run of states, or `None` for a state that continues the run before it.
    pub(crate) fn complete(&mut self) -> Option<Option<Vec<Step>>> {
        if self.is_owned {
            let fresh = std::mem::take(&mut self.is_fresh);
            return Some(fresh.then(|| self.path.clone()));
        }
        let entered = self.entered;
        self.entered += 1;
        (self.combined % self.count == self.part).then(|| {
            let mut path = self.path.clone();
            path.push((entered, 0));
            Some(path)
        })
    }
}

impl Machine<'_> {
    /// Whether the walk of the initial predicate shares the loop it enters.
    #[inline(always)]
    pub(crate) fn is_split(&self) -> bool {
        self.split.as_ref().is_some_and(|split| !split.is_owned)
    }
}

/// Runs `body` for this thread's elements of a loop over `size` of them, in order, where
/// [`Machine::is_split`].
pub(crate) fn split_loop(
    machine: &mut Machine<'_>,
    size: u32,
    body: &mut dyn FnMut(&mut Machine<'_>, u32) -> Outcome<()>,
) -> Outcome<()> {
    let split = machine.split.as_deref_mut().expect("a shared walk");
    let (outer, combined) = (split.product, split.combined);
    let length = u64::from(size);
    let product = outer.saturating_mul(length.max(1));
    if split.count == 0 {
        if product >= split.shares {
            return Err(DIVERTED);
        }
        split.product = product;
        let result = (0..size).try_for_each(|position| body(machine, position));
        if let Some(split) = machine.split.as_deref_mut() {
            split.product = outer;
        }
        return result;
    }
    let entered = split.entered;
    split.entered += 1;
    let (part, count) = (split.part, split.count);
    let shares = split.shares.saturating_mul(count);
    let result = if product < shares {
        (0..size).try_for_each(|position| {
            let split = machine.split.as_deref_mut().expect("a shared walk");
            split.path.push((entered, position));
            (split.product, split.combined) = (product, combined * length + u64::from(position));
            let result = body(machine, position);
            machine
                .split
                .as_deref_mut()
                .expect("a shared walk")
                .path
                .pop();
            result
        })
    } else {
        let block = length.div_ceil(shares.div_ceil(outer).clamp(1, length));
        let blocks = length.div_ceil(block);
        (0..blocks)
            .filter(|&index| (combined * blocks + index) % count == part)
            .try_for_each(|index| {
                let start = index * block;
                let split = machine.split.as_deref_mut().expect("a shared walk");
                split.path.push((entered, start as u32));
                (split.is_owned, split.is_fresh) = (true, true);
                let result = (start..length.min(start + block))
                    .try_for_each(|position| body(machine, position as u32));
                let split = machine.split.as_deref_mut().expect("a shared walk");
                split.is_owned = false;
                split.path.pop();
                result
            })
    };
    if let Some(split) = machine.split.as_deref_mut() {
        (split.product, split.combined) = (outer, combined);
    }
    result
}
