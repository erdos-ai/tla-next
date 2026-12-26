use super::*;
use crate::split::{Split, Step};
use std::sync::atomic::AtomicBool;

/// The elements a walk of the initial predicate reaches before the threads share it.
const SHARED_INITIAL: u64 = 1 << 10;

/// The blocks of a shared loop's elements each thread takes, to even out their work.
const SHARES: u64 = 16;

const OUT: u8 = 0;
const NEW: u8 = 1;
const SEEN: u8 = 2;

const SHARE_FAILED: Bail = Bail("an initial state another thread failed before");

/// What a thread's share of the initial predicate found, in the order it found it: each state
/// outside the model, new to the thread, or one it found before, with the ids of the new ones.
#[derive(Default)]
struct Found {
    statuses: Vec<u8>,
    fingerprints: Vec<u64>,
    ids: Vec<Id>,
    keys: Vec<Id>,
    runs: Vec<(Vec<Step>, usize)>,
}

/// Whether a state holds a function the engine keeps lazy, which no state may hold, or, where
/// fingerprinting the state wouldn't refuse it, anything else TLC can't fingerprint.
pub(super) fn holds_lazy(machine: &Machine<'_>, context: &EngineContext, is_lambda: bool) -> bool {
    let is_any_refused = is_lambda || context.view.is_some();
    machine.current().iter().any(|&value| {
        if is_any_refused {
            machine.store.holds_lazy_function(value)
        } else {
            machine.store.is_kept_lazy(value)
        }
    })
}

/// The fingerprint of the current state, or of its key: its least permutation under SYMMETRY, or
/// its VIEW, which `key` is left holding.
fn state_key<E: Entries>(
    machine: &mut Machine<'_>,
    context: &EngineContext,
    (fingerprints, canonicalizer): (&mut Fingerprints<E>, &mut Option<Canonicalizer>),
    key: &mut Vec<Id>,
    (is_keyed, order): (bool, &[usize]),
) -> Outcome<u64> {
    if !is_keyed {
        return fingerprints.get_state(&machine.store, machine.current(), order);
    }
    key.clear();
    key.extend_from_slice(machine.current());
    if let Some(canonicalizer) = canonicalizer {
        canonicalizer.canonicalize(&mut machine.store, key)?;
    }
    if let Some(view) = &context.view {
        let value = if canonicalizer.is_some() {
            let epoch = machine.epoch();
            let state = machine.current().to_vec();
            machine.set_current(key, 0);
            let value = view(machine);
            machine.set_current(&state, epoch);
            value?
        } else {
            view(machine)?
        };
        key.clear();
        key.push(value);
    }
    fingerprints.get_state(&machine.store, key, order)
}

/// Each thread makes its own worker: buffers one thread made for all would lie side by side, and
/// threads that write to one cache line wait for each other.
#[inline(never)]
pub(super) fn new_workers<'p>(
    pool: &Pool,
    program: &'p Program,
    machine: &Machine<'p>,
    canonicalizer: Option<&Canonicalizer>,
    memo_entries: usize,
) -> Vec<Worker<'p>> {
    let count = pool.threads();
    let bound = machine.store.value_count() as Id;
    let shapes = machine.assigned_shapes.as_ref().map(Vec::len);
    pool.scope(|scope| {
        let round = scope.post((0..count).map(|_| {
            let canonicalizer = canonicalizer.map(Canonicalizer::fresh);
            move || {
                let mut machine = Machine::new(program, Store::placeholder());
                machine.limit_memo(memo_entries / count);
                machine.assigned_shapes =
                    shapes.map(|count| (0..count).map(|_| ShapeJoin::default()).collect());
                Worker {
                    machine,
                    fingerprints: Fingerprints::with_entries(program.polynomial()),
                    canonicalizer,
                    bound,
                    imported: Vec::new(),
                    spare: Spare::default(),
                }
            }
        }));
        round.join()
    })
}

struct Walk<'s> {
    context: &'s EngineContext,
    order: &'s [usize],
    key_width: Option<usize>,
    stores_keys: bool,
    is_verified: bool,
    is_lambda: bool,
    is_class_read: bool,
    failed: &'s AtomicBool,
}

fn walk_share(worker: &mut Worker<'_>, walk: &Walk<'_>, part: usize, count: usize) -> Found {
    let Walk {
        context,
        order,
        key_width,
        stores_keys,
        is_verified,
        is_lambda,
        is_class_read,
        failed,
    } = *walk;
    let machine = &mut worker.machine;
    let (fingerprints, canonicalizer) = (&mut worker.fingerprints, &mut worker.canonicalizer);
    let mut found = Found::default();
    let mut seen = FingerprintSet::with_capacity(false, None, FingerprintSet::INITIAL_CAPACITY);
    let mut key = Vec::with_capacity(key_width.unwrap_or(0));
    let unassigned = vec![UNASSIGNED; context.width];
    machine.set_current(&unassigned, 0);
    machine.set_next(&unassigned);
    machine.reset_assigned();
    machine.is_before_initial_state = true;
    machine.split = Some(Box::new(Split::share(part as u64, count as u64, SHARES)));
    let result = (|| {
        let zero = machine.store.int(0)?;
        machine.set_slot(LEVEL_SLOT, zero);
        (context.init)(machine, &mut |machine: &mut Machine<'_>| {
            if failed.load(Ordering::Relaxed) {
                return Err(SHARE_FAILED);
            }
            let split = machine.split.as_deref_mut().expect("a shared walk");
            let Some(run) = split.complete() else {
                return Ok(());
            };
            machine.is_before_initial_state = false;
            if machine.current().contains(&UNASSIGNED) {
                return Err(SHARE_FAILED);
            }
            let one = machine.store.int(1)?;
            machine.set_slot(LEVEL_SLOT, one);
            let mut is_in_model = true;
            for constraint in &context.constraints {
                if !crate::context::holds(machine, &constraint.eval)? {
                    is_in_model = false;
                    break;
                }
            }
            let mut status = OUT;
            let mut fingerprint = 0;
            if is_in_model {
                if holds_lazy(machine, context, is_lambda) {
                    return Err(LAZY_FUNCTION_HELD);
                }
                fingerprint = state_key(
                    machine,
                    context,
                    (fingerprints, canonicalizer),
                    &mut key,
                    (key_width.is_some(), order),
                )?;
                status = match seen.find(fingerprint) {
                    Ok(_) if !is_verified => SEEN,
                    Ok(_) => NEW,
                    Err(slot) => {
                        seen.insert(slot, fingerprint, 0);
                        NEW
                    }
                };
            }
            if status != SEEN {
                for property in context.initial_invariants.iter() {
                    if !crate::context::holds(machine, property)? {
                        return Err(SHARE_FAILED);
                    }
                }
                for property in context.initial_predicates.iter() {
                    if !crate::context::holds(machine, property)? {
                        return Err(SHARE_FAILED);
                    }
                }
            }
            if let Some(path) = run {
                found.runs.push((path, found.statuses.len()));
            }
            found.statuses.push(status);
            found.fingerprints.push(fingerprint);
            if status == NEW {
                found.ids.extend_from_slice(machine.current());
                if stores_keys {
                    found.keys.extend_from_slice(&key);
                }
            }
            let zero = machine.store.int(0)?;
            machine.set_slot(LEVEL_SLOT, zero);
            Ok(())
        })
    })();
    machine.split = None;
    machine.is_before_initial_state = false;
    if result.is_err()
        || !machine.output.is_empty()
        || is_class_read && machine.store.has_new_marks()
    {
        failed.store(true, Ordering::Relaxed);
    }
    found
}

impl Search<'_, States> {
    /// Computes the initial states on this thread, or, `is_probed`, gives `false` and leaves the
    /// search as it was where the threads should share them.
    #[inline(never)]
    pub(super) fn walk_initial(
        &mut self,
        machine: &mut Machine<'_>,
        context: &EngineContext,
        is_probed: bool,
    ) -> Outcome<bool> {
        let unassigned = vec![UNASSIGNED; context.width];
        let reset = |machine: &mut Machine<'_>| -> Outcome<()> {
            machine.set_current(&unassigned, 0);
            machine.set_next(&unassigned);
            machine.reset_assigned();
            let zero = machine.store.int(0)?;
            machine.set_slot(LEVEL_SLOT, zero);
            machine.is_before_initial_state = true;
            Ok(())
        };
        reset(machine)?;
        let marks = machine.store.mark_count();
        let onces = is_probed.then(|| machine.onces.clone());
        let deep_onces = is_probed.then(|| machine.deep_onces.clone());
        let is_past_walk = machine.is_past_walk;
        let is_membership_unsafe = machine.is_membership_unsafe;
        if is_probed {
            machine.split = Some(Box::new(Split::probe(SHARED_INITIAL)));
        }
        let printed = machine.output.len();
        let walked = (context.init)(machine, &mut |machine: &mut Machine<'_>| {
            machine.split = None;
            machine.is_before_initial_state = false;
            self.visit_initial(machine, context)
        });
        machine.split = None;
        if walked == Err(crate::split::DIVERTED) {
            // The threads compute again what the probe did before diverting.
            machine.output.truncate(printed);
            machine.store.rollback_marks(marks);
            if let Some(onces) = onces {
                machine.onces = onces;
            }
            if let Some(deep_onces) = deep_onces {
                machine.deep_onces = deep_onces;
            }
            for join in machine.assigned_shapes.iter_mut().flatten() {
                *join = ShapeJoin::default();
            }
            machine.is_past_walk = is_past_walk;
            machine.is_membership_unsafe = is_membership_unsafe;
            machine.clear_caches();
            reset(machine)?;
            return Ok(false);
        }
        walked.map(|()| true)
    }

    /// Computes the initial states on the threads as one thread would, or leaves the search as it
    /// was and gives `false` where a thread met what only one thread can compute as TLC does: an
    /// error, a violation, or anything printed.
    #[inline(never)]
    pub(super) fn share_initial(
        &mut self,
        machine: &mut Machine<'_>,
        workers: &mut [Worker<'_>],
        pool: &Pool,
        context: &EngineContext,
    ) -> Outcome<bool> {
        let count = workers.len();
        let store = Arc::new(std::mem::replace(&mut machine.store, Store::placeholder()));
        let fingerprints = self.fingerprints.share();
        let onces = (&machine.onces[..], &machine.deep_onces[..]);
        let failed = AtomicBool::new(false);
        let walk = Walk {
            context,
            order: self.states.order(),
            key_width: self.states.key_width,
            stores_keys: self.states.stores_keys,
            is_verified: self.states.is_verified,
            is_lambda: self.is_lambda_built,
            is_class_read: machine.program.reads_tuple_class,
            failed: &failed,
        };
        let journal = tla_values::written::current();
        let found: Vec<Found> = pool.run(workers.iter_mut().enumerate().map(|(part, worker)| {
            let (walk, store, fingerprints, journal) = (&walk, &store, &fingerprints, &journal);
            move || {
                let _entered = journal.as_ref().map(tla_values::written::Journal::enter);
                worker.attach(store, fingerprints, onces);
                walk_share(worker, walk, part, count)
            }
        }));
        for worker in workers.iter_mut() {
            worker.machine.store.detach();
            worker.fingerprints.detach();
        }
        machine.store = Arc::into_inner(store).expect("the store, once the threads let go of it");
        self.fingerprints.take_back(fingerprints);
        if failed.load(Ordering::Relaxed) {
            for worker in workers.iter_mut() {
                for join in worker.machine.assigned_shapes.iter_mut().flatten() {
                    *join = ShapeJoin::default();
                }
            }
            return Ok(false);
        }
        for worker in workers.iter() {
            machine.store.take_marks(&worker.machine.store);
        }
        let mut runs: Vec<(&[Step], usize, usize, usize)> = found
            .iter()
            .enumerate()
            .flat_map(|(thread, found)| {
                found
                    .runs
                    .iter()
                    .enumerate()
                    .map(move |(run, (path, start))| {
                        let end = found
                            .runs
                            .get(run + 1)
                            .map_or(found.statuses.len(), |next| next.1);
                        (&path[..], thread, *start, end)
                    })
            })
            .collect();
        runs.sort_unstable_by(|a, b| a.0.cmp(b.0));
        let (width, stored_key_width) = (self.states.width, self.states.stored_key_width());
        let key_width = stored_key_width.unwrap_or(0);
        // A thread found its states in the order of their runs, so its new ones come in order.
        let mut new_before = vec![0; found.len()];
        let is_verified = self.states.is_verified;
        let filled = if is_verified {
            None
        } else {
            let mut fingerprints = Vec::new();
            for &(_, thread, start, end) in &runs {
                let found = &found[thread];
                fingerprints.extend(
                    (start..end)
                        .filter(|&index| found.statuses[index] == NEW)
                        .map(|index| found.fingerprints[index]),
                );
            }
            let before = self.states.count() as u32;
            Some(
                self.states
                    .set
                    .fill(&[&fingerprints], pool, before, false)?
                    .0,
            )
        };
        let mut filled = filled.iter().flatten();
        let (mut state, mut key) = (Vec::with_capacity(width), Vec::with_capacity(key_width));
        for &(_, thread, start, end) in &runs {
            let found = &found[thread];
            let worker = &mut workers[thread];
            let overlay = &worker.machine.store;
            for index in start..end {
                let generated = self.initial_generated;
                if generated > 1 && generated.is_power_of_two() {
                    if machine.output.is_empty() {
                        self.reporter.initial_states_progress(generated);
                    } else {
                        machine.output.push(Printed::InitialStates(generated));
                    }
                }
                self.generated += 1;
                self.initial_generated += 1;
                let status = found.statuses[index];
                if status != NEW {
                    continue;
                }
                let fingerprint = found.fingerprints[index];
                let at = new_before[thread];
                new_before[thread] += 1;
                let ids = &found.ids[at * width..][..width];
                let keys = &found.keys[at * key_width..][..key_width];
                let mut import = |ids: &[Id], into: &mut Vec<Id>| {
                    into.clear();
                    into.extend(
                        ids.iter()
                            .map(|&id| machine.store.import(overlay, id, &mut worker.imported)),
                    );
                };
                if is_verified {
                    let slot = if self.states.key_width.is_some() {
                        import(keys, &mut key);
                        match self.states.find(&key, fingerprint)? {
                            Ok(_) => continue,
                            Err(slot) => {
                                import(ids, &mut state);
                                slot
                            }
                        }
                    } else {
                        import(ids, &mut state);
                        key.clear();
                        match self.states.find(&state, fingerprint)? {
                            Ok(_) => continue,
                            Err(slot) => slot,
                        }
                    };
                    self.states
                        .add(&state, &key, fingerprint, slot, -1, generated)?;
                } else {
                    if filled.next() != Some(&FILL_NEW) {
                        continue;
                    }
                    import(ids, &mut state);
                    if stored_key_width.is_some() {
                        import(keys, &mut key);
                    }
                    self.states.push(&state, &key, fingerprint, -1, generated);
                }
                if let Some(graph) = &mut self.graph {
                    graph.initial_counts.push(self.initial_generated);
                }
                self.depth = 1;
            }
        }
        adopt_effects(machine, workers);
        for worker in workers.iter() {
            self.fingerprints
                .absorb(&worker.fingerprints, &worker.imported);
            machine.is_past_walk |= worker.machine.is_past_walk;
            machine.is_membership_unsafe |= worker.machine.is_membership_unsafe;
        }
        Ok(true)
    }
}
