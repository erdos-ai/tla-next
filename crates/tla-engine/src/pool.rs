use std::cell::{Cell, UnsafeCell};
use std::marker::PhantomData;
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicU8, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError, TryLockError};
use std::thread::{JoinHandle, Thread};
use std::time::{Duration, Instant};

const SPIN: Duration = Duration::from_micros(50);

const SIGNAL_IDLE: u8 = 0;
const SIGNAL_WORK: u8 = 1;
const SIGNAL_STOP: u8 = 2;

#[repr(align(64))]
struct WorkerSignal(AtomicU8);

/// Where the threads find a round's jobs: `run` runs the job of an index of the jobs at `data`.
struct Header {
    run: unsafe fn(*const (), usize),
    data: *const (),
}

struct Shared {
    workers: Box<[WorkerSignal]>,
    count: AtomicUsize,
    caller_first: AtomicBool,
    header: AtomicPtr<Header>,
    remaining: AtomicUsize,
    // The thread that waits for the rounds of the scope the pool runs.
    waiter: Mutex<Option<Thread>>,
}

pub struct Pool {
    shared: Arc<Shared>,
    threads: Vec<JoinHandle<()>>,
    scoped: Mutex<()>,
}

impl Pool {
    pub fn new(threads: usize, stack_bytes: usize) -> Self {
        let workers = (0..threads)
            .map(|_| WorkerSignal(AtomicU8::new(SIGNAL_IDLE)))
            .collect();
        let shared = Arc::new(Shared {
            workers,
            count: AtomicUsize::new(0),
            caller_first: AtomicBool::new(false),
            header: AtomicPtr::new(std::ptr::null_mut()),
            remaining: AtomicUsize::new(0),
            waiter: Mutex::new(None),
        });
        let threads = (0..threads)
            .map(|index| {
                let shared = shared.clone();
                std::thread::Builder::new()
                    .stack_size(stack_bytes)
                    .spawn(move || serve(&shared, index, threads))
                    .expect("a thread for the search")
            })
            .collect();
        Self {
            shared,
            threads,
            scoped: Mutex::new(()),
        }
    }

    pub fn threads(&self) -> usize {
        self.threads.len()
    }

    /// Runs the jobs, job `i` on thread `i % threads`, and returns what each gave, in order, once
    /// every job is done. Where there are no more jobs than threads, the caller runs the first
    /// itself. A job that panics makes this panic, after the round's other jobs are done. The
    /// jobs may borrow from the caller: none outlives this call.
    pub fn run<'env, R, F>(&self, jobs: impl IntoIterator<Item = F>) -> Vec<R>
    where
        R: Send + 'env,
        F: FnOnce() -> R + Send + 'env,
    {
        self.scope(|scope| scope.run(jobs))
    }

    /// Runs `f` with a scope that posts rounds of jobs to the pool, as `std::thread::scope` does
    /// with threads: every job is done before this returns, so a job may borrow anything that
    /// outlives the call, and a borrow of a value made inside `f` is rejected. A pool runs one
    /// scope at a time.
    pub fn scope<'env, F, T>(&self, f: F) -> T
    where
        F: for<'scope> FnOnce(&'scope Scope<'scope, 'env>) -> T,
    {
        let scoped = match self.scoped.try_lock() {
            Ok(scoped) => scoped,
            Err(TryLockError::Poisoned(poisoned)) => poisoned.into_inner(),
            Err(TryLockError::WouldBlock) => panic!("a pool runs one scope at a time"),
        };
        *self
            .shared
            .waiter
            .lock()
            .unwrap_or_else(PoisonError::into_inner) = Some(std::thread::current());
        let scope = Scope {
            pool: self,
            is_posting: Cell::new(false),
            active_raw: Cell::new(std::ptr::null()),
            deferred_drop: Cell::new(None),
            _scoped: scoped,
            scope: PhantomData,
        };
        let _joining = Joining(&scope);
        f(&scope)
    }
}

type DeferredDrop = (*mut (), unsafe fn(*mut ()));

/// A scope that posts rounds of jobs to a pool ([`Pool::scope`]).
pub struct Scope<'scope, 'env: 'scope> {
    pool: &'scope Pool,
    is_posting: Cell<bool>,
    active_raw: Cell<*const ()>,
    deferred_drop: Cell<Option<DeferredDrop>>,
    _scoped: MutexGuard<'scope, ()>,
    scope: PhantomData<&'scope mut &'env ()>,
}

struct ResetPosting<'a>(&'a Cell<bool>);

impl Drop for ResetPosting<'_> {
    fn drop(&mut self) {
        self.0.set(false);
    }
}

struct Joining<'s, 'scope, 'env>(&'s Scope<'scope, 'env>);

impl Drop for Joining<'_, '_, '_> {
    fn drop(&mut self) {
        self.0.wait();
    }
}

/// The jobs of a round and what each gave, by index. Each index is run by one thread only, and
/// what it gave is read once the round is done.
struct Jobs<F, R> {
    header: Header,
    jobs: Box<[UnsafeCell<Option<F>>]>,
    results: Box<[UnsafeCell<Option<std::thread::Result<R>>>]>,
}

trait Results<R> {
    fn take(&mut self) -> Vec<std::thread::Result<R>>;
}

impl<F, R> Results<R> for Jobs<F, R> {
    fn take(&mut self) -> Vec<std::thread::Result<R>> {
        self.results
            .iter_mut()
            .map(|result| result.get_mut().take().expect("a result of each job"))
            .collect()
    }
}

/// Drops a boxed `Jobs<F, R>` after its round finishes when the `Round` handle was dropped early.
///
/// # Safety
///
/// `data` must have been produced by `Box::into_raw(Box::new(Jobs<F, R>))`, no worker thread may
/// still access it, and it must be called at most once.
unsafe fn drop_jobs<F, R>(data: *mut ()) {
    // SAFETY: the caller's contract.
    drop(unsafe { Box::from_raw(data.cast::<Jobs<F, R>>()) });
}

/// Runs the job of an index of a round's jobs.
///
/// # Safety
///
/// `data` is a live `Jobs<F, R>`, and no other thread runs this index of it.
unsafe fn run_job<F: FnOnce() -> R, R>(data: *const (), index: usize) {
    // SAFETY: the caller's contract.
    let jobs = unsafe { &*data.cast::<Jobs<F, R>>() };
    // SAFETY: only this thread reads or writes this index while the round runs.
    let job = unsafe { (*jobs.jobs[index].get()).take() }.expect("a job run once");
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(job));
    // SAFETY: as above.
    unsafe { *jobs.results[index].get() = Some(result) };
}

impl<'scope, 'env> Scope<'scope, 'env> {
    /// Runs the jobs, job `i` on thread `i % threads`, and returns what each gave, in order, once
    /// every job is done. Where there are no more jobs than threads, the caller runs the first
    /// itself. A job that panics makes this panic, after the round's other jobs are done.
    pub fn run<R, F>(&'scope self, jobs: impl IntoIterator<Item = F>) -> Vec<R>
    where
        R: Send + 'env,
        F: FnOnce() -> R + Send + 'env,
    {
        self.install(jobs, true).join()
    }

    /// Starts a round of jobs, job `i` on thread `i % threads`, and returns it to join: the
    /// caller may do its own work while the jobs run. A round posted while the one before it
    /// still runs waits for it first, so a pool runs one round at a time, and the scope joins
    /// the round whether or not it is joined here. The jobs are all taken from the iterator
    /// before the wait, so an iterator that posts rounds of its own posts them before this one.
    pub fn post<R, F>(&'scope self, jobs: impl IntoIterator<Item = F>) -> Round<'scope, 'env, R>
    where
        R: Send + 'env,
        F: FnOnce() -> R + Send + 'env,
    {
        self.install(jobs, false)
    }

    fn install<R, F>(
        &'scope self,
        jobs: impl IntoIterator<Item = F>,
        may_run_first: bool,
    ) -> Round<'scope, 'env, R>
    where
        R: Send + 'env,
        F: FnOnce() -> R + Send + 'env,
    {
        let jobs: Box<[UnsafeCell<Option<F>>]> = jobs
            .into_iter()
            .map(|job| UnsafeCell::new(Some(job)))
            .collect();
        let count = jobs.len();
        // Keep the allocation boxed until `wait()` finishes, so a panic in a deferred result
        // destructor drops the incoming jobs rather than leaking them.
        let posted = Box::new(Jobs {
            header: Header {
                run: run_job::<F, R>,
                data: std::ptr::null(),
            },
            results: (0..count).map(|_| UnsafeCell::new(None)).collect(),
            jobs,
        });
        assert!(
            !self.is_posting.replace(true),
            "a round posted while another is installed"
        );
        let posting = ResetPosting(&self.is_posting);
        self.wait();
        // The threads reach the jobs through this pointer, so they stay out of any `Box` until the
        // round or scope drops them after completion.
        let posted = Box::into_raw(posted);
        // SAFETY: `posted` is live and no thread reads it yet.
        let header = unsafe {
            (*posted).header.data = posted.cast_const().cast();
            &raw const (*posted).header
        };
        let shared = &self.pool.shared;
        let threads = self.pool.threads.len();
        let is_caller_first = may_run_first && (1..=threads).contains(&count);
        if count != 0 {
            self.active_raw.set(posted.cast_const().cast());
            shared.remaining.store(count, Ordering::Relaxed);
            shared.header.store(header.cast_mut(), Ordering::Relaxed);
            shared.count.store(count, Ordering::Relaxed);
            shared
                .caller_first
                .store(is_caller_first, Ordering::Relaxed);
            let woken = usize::from(is_caller_first)..count.min(threads);
            for index in woken {
                shared.workers[index]
                    .0
                    .store(SIGNAL_WORK, Ordering::Release);
                self.pool.threads[index].thread().unpark();
            }
        }
        drop(posting);
        let round = Round {
            scope: self,
            raw: posted.cast(),
            drop_raw: drop_jobs::<F, R>,
            results: Some(posted),
        };
        if is_caller_first {
            // SAFETY: the round's first job is the caller's, which no thread of the pool runs.
            unsafe { run_job::<F, R>(posted.cast_const().cast(), 0) };
            finish(shared);
        }
        round
    }

    fn wait(&self) {
        let shared = &self.pool.shared;
        let at = Instant::now();
        while shared.remaining.load(Ordering::Acquire) != 0 {
            if at.elapsed() < SPIN {
                std::hint::spin_loop();
            } else {
                std::thread::park();
            }
        }
        self.active_raw.set(std::ptr::null());
        if let Some((raw, drop_raw)) = self.deferred_drop.take() {
            // SAFETY: `remaining == 0` with Acquire guarantees every worker finished touching
            // `raw`, and `deferred_drop` is taken once.
            unsafe { drop_raw(raw) };
        }
    }
}

/// A round of jobs a scope posted, joined for what they gave.
pub struct Round<'scope, 'env, R> {
    scope: &'scope Scope<'scope, 'env>,
    raw: *mut (),
    drop_raw: unsafe fn(*mut ()),
    // The round's jobs, freed once they are done (or handed to the scope on early drop).
    results: Option<*mut (dyn Results<R> + 'env)>,
}

impl<R> Round<'_, '_, R> {
    /// What each job gave, in order, once every job is done. A job that panicked makes this
    /// panic, after the round's other jobs are done.
    pub fn join(mut self) -> Vec<R> {
        let results = self.results.take().expect("a round joined once");
        if self.raw.cast_const() == self.scope.active_raw.get() {
            self.scope.wait();
        }
        // SAFETY: the jobs of this round are done, so no thread reads them any longer.
        let taken = unsafe { (*results).take() };
        // SAFETY: `self.results` was taken above, so `Drop` will not free it again.
        drop(unsafe { Box::from_raw(results) });
        taken
            .into_iter()
            .map(|result| result.unwrap_or_else(|panic| std::panic::resume_unwind(panic)))
            .collect()
    }
}

impl<R> Drop for Round<'_, '_, R> {
    fn drop(&mut self) {
        let Some(results) = self.results.take() else {
            return;
        };
        let is_current = self.raw.cast_const() == self.scope.active_raw.get();
        if is_current && self.scope.pool.shared.remaining.load(Ordering::Acquire) != 0 {
            // Preserve non-blocking drop: the scope waits and frees `raw` before the next round or
            // before exiting the scope.
            let previous = self
                .scope
                .deferred_drop
                .replace(Some((self.raw, self.drop_raw)));
            debug_assert!(previous.is_none());
        } else {
            if is_current {
                self.scope.active_raw.set(std::ptr::null());
            }
            // SAFETY: this round is already complete, and `self` alone holds `results`.
            drop(unsafe { Box::from_raw(results) });
        }
    }
}

impl Drop for Pool {
    fn drop(&mut self) {
        let shared = &self.shared;
        for (index, thread) in self.threads.iter().enumerate() {
            shared.workers[index]
                .0
                .store(SIGNAL_STOP, Ordering::Release);
            thread.thread().unpark();
        }
        for thread in self.threads.drain(..) {
            let _ = thread.join();
        }
    }
}

fn finish(shared: &Shared) {
    if shared.remaining.fetch_sub(1, Ordering::AcqRel) == 1
        && let Some(waiter) = &*shared.waiter.lock().unwrap_or_else(PoisonError::into_inner)
    {
        waiter.unpark();
    }
}

fn serve(shared: &Shared, index: usize, threads: usize) {
    let signal = &shared.workers[index].0;
    loop {
        let at = Instant::now();
        let state = loop {
            let state = signal.load(Ordering::Acquire);
            if state != SIGNAL_IDLE {
                break state;
            }
            if at.elapsed() < SPIN {
                std::hint::spin_loop();
            } else {
                std::thread::park();
            }
        };
        if state == SIGNAL_STOP {
            return;
        }
        // Reset before completing our jobs: `finish` synchronizes with `Scope::wait`, so the next
        // round cannot publish `SIGNAL_WORK` here until after `finish` runs.
        signal.store(SIGNAL_IDLE, Ordering::Relaxed);
        let count = shared.count.load(Ordering::Relaxed);
        let caller_first = shared.caller_first.load(Ordering::Relaxed);
        let first = if index == 0 && caller_first {
            threads
        } else {
            index
        };
        // A thread with a job of the round keeps it from finishing, so its jobs stay where the
        // header points until this thread's last job is done.
        let header = shared.header.load(Ordering::Relaxed);
        for job in (first..count).step_by(threads) {
            // SAFETY: the header is the round's, which is live until its last job is done, and
            // the index is this thread's alone.
            unsafe { ((*header).run)((*header).data, job) };
            finish(shared);
        }
    }
}

/// A job may borrow only what outlives the scope: a value made inside it is rejected.
///
/// ```compile_fail,E0597
/// let pool = tla_engine::pool::Pool::new(1, 1 << 20);
/// pool.scope(|scope| {
///     let local = vec![1u64];
///     let round = scope.post([()].map(|_| || local.len()));
///     round.join()
/// });
/// ```
///
/// A round may not leave its scope.
///
/// ```compile_fail
/// let pool = tla_engine::pool::Pool::new(1, 1 << 20);
/// let data = vec![1u64];
/// let round = pool.scope(|scope| scope.post([()].map(|_| || data.len())));
/// round.join();
/// ```
#[cfg(doctest)]
pub struct ScopeBorrows;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn runs_each_job_on_its_thread_and_returns_in_order() {
        let pool = Pool::new(4, 1 << 20);
        let data = vec![10u64, 20, 30];
        assert_eq!(
            pool.run((0..3).map(|index| {
                let data = &data;
                move || data[index] * 2
            })),
            vec![20, 40, 60]
        );
        for round in 0..200u64 {
            let value = round;
            assert_eq!(
                pool.run([1, 2].map(|add| move || value + add)),
                vec![round + 1, round + 2]
            );
        }
    }

    #[test]
    fn runs_more_jobs_than_threads_in_order() {
        let pool = Pool::new(3, 1 << 20);
        let threads: Vec<std::thread::ThreadId> =
            pool.run((0..8).map(|_| || std::thread::current().id()));
        assert_eq!(threads.len(), 8);
        assert_eq!(threads[0], threads[3]);
        assert_eq!(threads[1], threads[7]);
        assert_ne!(threads[0], threads[1]);
        assert_eq!(
            pool.run((0..10u32).map(|i| move || i * i)),
            (0..10).map(|i| i * i).collect::<Vec<_>>()
        );
    }

    #[test]
    fn a_job_writes_through_a_borrow_the_scope_holds() {
        let pool = Pool::new(2, 1 << 20);
        let mut counts = vec![0usize; 2];
        {
            let (left, right) = counts.split_at_mut(1);
            pool.run([left, right].map(|count| move || count[0] += 5));
        }
        assert_eq!(counts, vec![5, 5]);
    }

    #[test]
    #[ignore]
    fn times_a_round_against_scoped_threads() {
        for threads in [4, 16] {
            let pool = Pool::new(threads, 64 << 20);
            let rounds = 1000u32;
            let at = Instant::now();
            for _ in 0..rounds {
                pool.run((0..threads).map(|i| move || i));
            }
            let pool_round = at.elapsed() / rounds;
            let at = Instant::now();
            for _ in 0..rounds {
                std::thread::scope(|scope| {
                    let handles: Vec<_> = (0..threads)
                        .map(|i| {
                            std::thread::Builder::new()
                                .stack_size(64 << 20)
                                .spawn_scoped(scope, move || i)
                                .unwrap()
                        })
                        .collect();
                    for handle in handles {
                        handle.join().unwrap();
                    }
                });
            }
            let scope_round = at.elapsed() / rounds;
            eprintln!("{threads} threads: pool round {pool_round:?}, scoped round {scope_round:?}");
        }
    }

    #[test]
    fn a_posted_round_is_joined_after_the_caller_works() {
        let pool = Pool::new(2, 1 << 20);
        let counter = AtomicUsize::new(0);
        let (mut given, own) = pool.scope(|scope| {
            let counter = &counter;
            let round = scope
                .post([1usize, 10].map(|add| move || counter.fetch_add(add, Ordering::AcqRel)));
            let own: u64 = (0..1000).sum();
            (round.join(), own)
        });
        given.sort_unstable();
        assert_eq!(counter.load(Ordering::Acquire), 11);
        assert!(
            given == vec![0, 1] || given == vec![0, 10],
            "{given:?} after summing to {own}"
        );
    }

    #[test]
    fn sequential_scopes_and_rounds_each_complete_their_own_jobs() {
        let pool = Pool::new(2, 1 << 20);
        let mut totals = Vec::new();
        for scope_number in 0..3u64 {
            let base = scope_number * 100;
            let total = pool.scope(|scope| {
                let first = scope.post((0..4u64).map(|i| {
                    move || {
                        std::thread::sleep(Duration::from_millis(2));
                        base + i
                    }
                }));
                let second = scope.post((0..3u64).map(|i| move || base + 10 + i));
                let second = second.join();
                let first = first.join();
                assert_eq!(first, vec![base, base + 1, base + 2, base + 3]);
                assert_eq!(second, vec![base + 10, base + 11, base + 12]);
                first.iter().sum::<u64>() + second.iter().sum::<u64>()
            });
            totals.push(total);
        }
        assert_eq!(totals, vec![39, 739, 1439]);
    }

    #[test]
    fn an_empty_round_still_waits_for_the_previous_round() {
        let pool = Pool::new(2, 1 << 20);
        let completed = AtomicUsize::new(0);
        pool.scope(|scope| {
            let first = scope.post((0..5).map(|_| || completed.fetch_add(1, Ordering::Relaxed)));
            assert!(scope.run(std::iter::empty::<fn()>()).is_empty());
            assert_eq!(completed.load(Ordering::Relaxed), 5);
            assert_eq!(scope.run([|| 7]), vec![7]);
            assert_eq!(first.join().len(), 5);
        });
    }

    #[test]
    fn an_iterator_that_posts_a_round_has_it_joined_before_its_own() {
        let pool = Pool::new(2, 1 << 20);
        let (inner_ran, outer_ran) = (AtomicUsize::new(0), AtomicUsize::new(0));
        pool.scope(|scope| {
            let (inner_ran, outer_ran) = (&inner_ran, &outer_ran);
            let jobs = std::iter::once(()).map(|()| {
                let inner = scope.post([()].map(|()| {
                    move || {
                        std::thread::sleep(Duration::from_millis(30));
                        inner_ran.fetch_add(1, Ordering::AcqRel);
                    }
                }));
                std::mem::forget(inner);
                move || {
                    outer_ran.fetch_add(1, Ordering::AcqRel);
                }
            });
            scope.run(jobs);
            assert_eq!(inner_ran.load(Ordering::Acquire), 1);
            assert_eq!(outer_ran.load(Ordering::Acquire), 1);
        });
        assert_eq!(inner_ran.load(Ordering::Acquire), 1);
    }

    #[test]
    fn a_forgotten_round_is_joined_as_its_scope_ends() {
        let pool = Pool::new(2, 1 << 20);
        let counter = AtomicUsize::new(0);
        pool.scope(|scope| {
            let round = scope.post((0..2).map(|_| {
                || {
                    std::thread::sleep(Duration::from_millis(5));
                    counter.fetch_add(1, Ordering::AcqRel);
                }
            }));
            std::mem::forget(round);
        });
        assert_eq!(counter.load(Ordering::Acquire), 2);
    }

    #[test]
    fn a_panic_in_a_job_reaches_the_caller_after_the_round() {
        let pool = Pool::new(2, 1 << 20);
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            pool.run((0..2u32).map(|i| move || if i == 1 { panic!("a job's panic") } else { i }))
        }));
        assert!(result.is_err());
        assert_eq!(pool.run([3u32].map(|i| move || i)), vec![3]);
    }

    #[test]
    fn dropping_a_posted_round_does_not_block_or_deadlock() {
        let pool = Pool::new(2, 1 << 20);
        let done = AtomicBool::new(false);
        pool.scope(|scope| {
            let (tx, rx) = std::sync::mpsc::channel::<()>();
            let done_ref = &done;
            let round = scope.post([move || {
                rx.recv().unwrap();
                done_ref.store(true, Ordering::Release);
            }]);
            drop(round);
            tx.send(()).unwrap();
        });
        assert!(done.load(Ordering::Acquire));
    }

    #[test]
    fn dropping_an_earlier_round_does_not_wait_for_a_later_round() {
        let pool = Pool::new(2, 1 << 20);
        pool.scope(|scope| {
            let first = scope.post([|| 1u32]);
            let (tx, rx) = std::sync::mpsc::channel::<()>();
            let second = scope.post([move || rx.recv().unwrap()]);
            drop(first);
            tx.send(()).unwrap();
            second.join();
        });
    }

    #[test]
    fn deferred_result_drop_panic_cleans_up_incoming_round_and_posting_flag() {
        struct PanicOnDrop;
        impl Drop for PanicOnDrop {
            fn drop(&mut self) {
                panic!("deferred result drop");
            }
        }
        struct DropFlag<'a>(&'a AtomicBool);
        impl Drop for DropFlag<'_> {
            fn drop(&mut self) {
                self.0.store(true, Ordering::Release);
            }
        }

        let pool = Pool::new(2, 1 << 20);
        let incoming_dropped = AtomicBool::new(false);
        pool.scope(|scope| {
            let (tx, rx) = std::sync::mpsc::channel::<()>();
            let first = scope.post([move || {
                rx.recv().unwrap();
                PanicOnDrop
            }]);
            drop(first);
            tx.send(()).unwrap();
            let flag = DropFlag(&incoming_dropped);
            let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let _ = scope.post([move || {
                    let _keep = &flag;
                    1u32
                }]);
            }));
            assert!(panicked.is_err());
            assert!(incoming_dropped.load(Ordering::Acquire));
            assert_eq!(scope.run([|| 42u32]), vec![42]);
        });
    }
}
