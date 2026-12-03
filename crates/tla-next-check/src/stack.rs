#[cfg(not(target_arch = "wasm32"))]
use std::panic::resume_unwind;

/// The stack of the thread a check runs on, in the binary and in the native addon: the front end
/// recurses as deep as TLC's translation of a formula does before it reports TLC's stack overflow
/// or declines, 2,000 calls of a recursive operator, which a main thread's stack, 1 MiB on
/// Windows, doesn't hold; its level analysis of a chain of 2,250 definitions, where the expansion
/// of a formula through them declines, takes more than 64 MiB in a debug build. It is reserved,
/// not committed, as the search's is.
pub const RUN_STACK_BYTES: usize = 256 * 1024 * 1024;

#[cfg(not(target_arch = "wasm32"))]
const SEARCH_STACK_BYTES: usize = 256 * 1024 * 1024;

pub fn on_search_stack<T: Send>(work: impl FnOnce() -> T + Send) -> T {
    alongside(work, || {})
}

#[cfg(not(target_arch = "wasm32"))]
pub fn alongside<T: Send>(work: impl FnOnce() -> T + Send, consume: impl FnOnce()) -> T {
    let journal = tla_values::written::current();
    std::thread::scope(|scope| {
        let working = std::thread::Builder::new()
            .stack_size(SEARCH_STACK_BYTES)
            .spawn_scoped(scope, move || {
                tla_values::written::enter(journal.as_ref(), work)
            })
            .expect("a thread with the search's stack");
        consume();
        working.join().unwrap_or_else(|panic| resume_unwind(panic))
    })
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
