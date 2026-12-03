#[cfg(not(target_arch = "wasm32"))]
use std::cell::{Cell, RefCell};
#[cfg(not(target_arch = "wasm32"))]
use std::marker::PhantomData;
#[cfg(not(target_arch = "wasm32"))]
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
#[cfg(not(target_arch = "wasm32"))]
use std::sync::mpsc::{Receiver, Sender, channel};

/// The stack of the thread a check runs on, in the binary and in the native addon: the front end
/// recurses as deep as TLC's translation of a formula does before it reports TLC's stack overflow
/// or declines, 2,000 calls of a recursive operator, which a main thread's stack, 1 MiB on
/// Windows, doesn't hold; its level analysis of a chain of 2,250 definitions, where the expansion
/// of a formula through them declines, takes more than 64 MiB in a debug build. It is reserved,
/// not committed, as the search's is.
pub const RUN_STACK_BYTES: usize = 256 * 1024 * 1024;

#[cfg(not(target_arch = "wasm32"))]
const SEARCH_STACK_BYTES: usize = 256 * 1024 * 1024;

#[cfg(not(target_arch = "wasm32"))]
thread_local! {
    static ON_SEARCH_STACK: Cell<bool> = const { Cell::new(false) };
}

#[cfg(not(target_arch = "wasm32"))]
struct SearchStackGuard(bool);

#[cfg(not(target_arch = "wasm32"))]
impl SearchStackGuard {
    fn enter() -> Self {
        Self(ON_SEARCH_STACK.replace(true))
    }
}

#[cfg(not(target_arch = "wasm32"))]
impl Drop for SearchStackGuard {
    fn drop(&mut self) {
        ON_SEARCH_STACK.set(self.0);
    }
}

#[cfg(not(target_arch = "wasm32"))]
pub fn on_search_stack<T: Send>(work: impl FnOnce() -> T + Send) -> T {
    if ON_SEARCH_STACK.get() {
        return work();
    }
    alongside(work, || {})
}

#[cfg(target_arch = "wasm32")]
pub fn on_search_stack<T: Send>(work: impl FnOnce() -> T + Send) -> T {
    work()
}

#[cfg(not(target_arch = "wasm32"))]
pub fn alongside<T: Send>(work: impl FnOnce() -> T + Send, consume: impl FnOnce()) -> T {
    type Job = Box<dyn FnOnce() + Send + 'static>;

    struct SearchThread {
        jobs: Sender<Job>,
        done: Receiver<std::thread::Result<()>>,
    }

    let spawn = || {
        let (jobs, received) = channel::<Job>();
        let (answered, done) = channel();
        std::thread::Builder::new()
            .name("tla-next search".into())
            .stack_size(SEARCH_STACK_BYTES)
            .spawn(move || {
                let _on_stack = SearchStackGuard::enter();
                for job in received {
                    if answered.send(catch_unwind(AssertUnwindSafe(job))).is_err() {
                        break;
                    }
                }
            })
            .expect("a thread with the search's stack");
        SearchThread { jobs, done }
    };

    thread_local! {
        static SEARCH_THREAD: RefCell<Option<SearchThread>> = const { RefCell::new(None) };
    }

    let park = |thread: SearchThread| {
        let _ = SEARCH_THREAD.try_with(|cell| {
            if let Ok(mut slot) = cell.try_borrow_mut()
                && slot.is_none()
            {
                *slot = Some(thread);
            }
        });
    };

    struct WaitGuard<'a, F: FnOnce(SearchThread)> {
        thread: Option<SearchThread>,
        park: Option<F>,
        finished: bool,
        _borrow: PhantomData<&'a ()>,
    }

    impl<F: FnOnce(SearchThread)> WaitGuard<'_, F> {
        fn wait(mut self) -> std::thread::Result<()> {
            self.finished = true;
            let thread = self.thread.take().expect("search thread");
            let outcome = thread.done.recv().expect("search thread result");
            if outcome.is_ok()
                && let Some(park) = self.park.take()
            {
                park(thread);
            }
            outcome
        }
    }

    impl<F: FnOnce(SearchThread)> Drop for WaitGuard<'_, F> {
        fn drop(&mut self) {
            if self.finished {
                return;
            }
            if let Some(thread) = self.thread.take()
                && let Ok(Ok(())) = thread.done.recv()
                && let Some(park) = self.park.take()
            {
                park(thread);
            }
        }
    }

    let journal = tla_values::written::current();
    let mut result: Option<T> = None;
    {
        let result_slot = &mut result;
        let job: Box<dyn FnOnce() + Send + '_> = Box::new(move || {
            *result_slot = Some(tla_values::written::enter(journal.as_ref(), work));
        });
        // SAFETY: `WaitGuard` blocks on `done.recv()` before this scope exits or unwinds, so
        // `job` and every reference it captures stay valid until the worker finishes `job`.
        let job: Job = unsafe { std::mem::transmute(job) };
        let thread = SEARCH_THREAD
            .with_borrow_mut(Option::take)
            .unwrap_or_else(spawn);
        thread.jobs.send(job).expect("the search thread");
        let guard = WaitGuard {
            thread: Some(thread),
            park: Some(park),
            finished: false,
            _borrow: PhantomData,
        };
        consume();
        guard.wait().unwrap_or_else(|panic| resume_unwind(panic));
    }
    result.expect("search thread result")
}

#[cfg(target_arch = "wasm32")]
pub fn alongside<T: Send>(work: impl FnOnce() -> T + Send, consume: impl FnOnce()) -> T {
    let result = work();
    consume();
    result
}

#[cfg(not(target_arch = "wasm32"))]
pub fn map_on_threads<T: Send, U: Send>(
    items: impl Iterator<Item = T>,
    map: impl Fn(T) -> U + Sync,
) -> Vec<U> {
    let journal = tla_values::written::current();
    std::thread::scope(|scope| {
        let (map, journal) = (&map, &journal);
        let mapping: Vec<_> = items
            .map(|item| {
                scope.spawn(move || tla_values::written::enter(journal.as_ref(), || map(item)))
            })
            .collect();
        mapping
            .into_iter()
            .map(|thread| thread.join().unwrap_or_else(|panic| resume_unwind(panic)))
            .collect()
    })
}

#[cfg(target_arch = "wasm32")]
pub fn map_on_threads<T: Send, U: Send>(
    items: impl Iterator<Item = T>,
    map: impl Fn(T) -> U + Sync,
) -> Vec<U> {
    items.map(map).collect()
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::*;

    #[test]
    fn on_search_stack_avoids_double_spawning() {
        let outer_id = on_search_stack(|| {
            let first = std::thread::current().id();
            let nested = on_search_stack(|| std::thread::current().id());
            assert_eq!(first, nested);
            first
        });
        assert_ne!(outer_id, std::thread::current().id());

        let named_caller = std::thread::Builder::new()
            .name("tla-next check".into())
            .spawn(|| {
                let caller = std::thread::current().id();
                let worker = on_search_stack(|| std::thread::current().id());
                assert_ne!(caller, worker);
            })
            .expect("spawn named caller");
        named_caller.join().expect("named caller finished");
    }

    #[test]
    fn alongside_reuses_worker_and_recovers_from_panics() {
        let first = alongside(|| std::thread::current().id(), || {});
        let second = alongside(|| std::thread::current().id(), || {});
        assert_eq!(first, second);

        let panicked = catch_unwind(|| {
            alongside(|| panic!("work failed"), || {});
        });
        assert!(panicked.is_err());

        let recovered = alongside(|| std::thread::current().id(), || {});
        assert_ne!(recovered, first);

        let mut finished = false;
        let consume_panicked = catch_unwind(AssertUnwindSafe(|| {
            alongside(
                || {
                    finished = true;
                },
                || panic!("consume failed"),
            );
        }));
        assert!(consume_panicked.is_err());
        assert!(finished);
    }
}
