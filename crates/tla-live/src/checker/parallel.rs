use std::ops::Range;

/// `0..count` in up to `parts` consecutive ranges of about equal total weight.
pub(super) fn split(
    count: usize,
    parts: usize,
    weight: impl Fn(usize) -> usize,
) -> Vec<Range<usize>> {
    let parts = parts.max(1);
    let total: usize = (0..count).map(&weight).sum();
    let share = total.div_ceil(parts).max(1);
    let mut ranges = Vec::with_capacity(parts);
    let (mut start, mut sum) = (0, 0);
    for index in 0..count {
        sum += weight(index);
        if sum >= share * (ranges.len() + 1) && ranges.len() + 1 < parts {
            ranges.push(start..index + 1);
            start = index + 1;
        }
    }
    if start < count || ranges.is_empty() {
        ranges.push(start..count);
    }
    ranges
}

/// `0..count` in up to `parts` consecutive ranges of about equal length.
pub(super) fn even(count: usize, parts: usize) -> Vec<Range<usize>> {
    let share = count.div_ceil(parts.max(1)).max(1);
    let mut ranges: Vec<Range<usize>> = (0..count)
        .step_by(share)
        .map(|start| start..(start + share).min(count))
        .collect();
    if ranges.is_empty() {
        ranges.push(0..0);
    }
    ranges
}

/// `run` of each item, in their order, each on a thread of its own where there are several.
pub(super) fn each<S: Send, T: Send>(items: Vec<S>, run: impl Fn(S) -> T + Sync) -> Vec<T> {
    #[cfg(not(target_arch = "wasm32"))]
    if items.len() > 1 {
        let run = &run;
        return std::thread::scope(|scope| {
            let handles: Vec<_> = items
                .into_iter()
                .map(|item| {
                    std::thread::Builder::new()
                        .stack_size(super::STACK_BYTES)
                        .spawn_scoped(scope, move || run(item))
                        .expect("a thread for the liveness checker")
                })
                .collect();
            handles
                .into_iter()
                .map(|handle| {
                    handle
                        .join()
                        .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
                })
                .collect()
        });
    }
    items.into_iter().map(run).collect()
}

/// `run` of each range, in their order, each on a thread of its own where there are several.
pub(super) fn run<T: Send>(
    ranges: &[Range<usize>],
    run: impl Fn(Range<usize>) -> T + Sync,
) -> Vec<T> {
    each(ranges.to_vec(), run)
}

/// The first index below `count` whose `test` finds something, with what it found: the indices
/// are tested on up to `threads` threads, and those past one found may go untested.
pub(super) fn first<T: Send>(
    count: usize,
    threads: usize,
    test: impl Fn(usize) -> Option<T> + Sync,
) -> Option<(usize, T)> {
    #[cfg(not(target_arch = "wasm32"))]
    if threads.min(count) > 1 {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let (next, best) = (AtomicUsize::new(0), AtomicUsize::new(usize::MAX));
        let found = each(vec![(); threads.min(count)], |()| {
            loop {
                let index = next.fetch_add(1, Ordering::Relaxed);
                if index >= count || index > best.load(Ordering::Relaxed) {
                    return None;
                }
                if let Some(found) = test(index) {
                    best.fetch_min(index, Ordering::Relaxed);
                    return Some((index, found));
                }
            }
        });
        return found.into_iter().flatten().min_by_key(|&(index, _)| index);
    }
    let _ = threads;
    (0..count).find_map(|index| test(index).map(|found| (index, found)))
}
