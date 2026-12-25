// The binary's allocator. Spec trees, exact values and proofs are millions of small blocks that
// live and die on one thread, which a general malloc serves slowly. Each thread keeps free lists
// by size class here and takes no lock to use them. Blocks freed on another thread than their own,
// and the lists of a thread that ends, go to pools that every thread draws on. Large blocks, which
// hold the search's tables, go to the system allocator as before.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::ptr;
use std::sync::atomic::{AtomicBool, AtomicPtr, Ordering};

const ALIGNMENT: usize = 16;
const FINE_LIMIT: usize = 512;
const FINE_CLASSES: usize = FINE_LIMIT / ALIGNMENT;
const LARGEST: usize = 32 << 10;
const CLASSES: usize = FINE_CLASSES + 4 * (LARGEST / FINE_LIMIT).ilog2() as usize;
const CHUNK_BYTES: usize = 1 << 20;
const BATCH_BYTES: usize = 32 << 10;

pub struct Allocator;

/// A free block. `next` links a list; `batch` links the first blocks of the batches in a pool.
struct Block {
    next: *mut Block,
    batch: *mut Block,
}

struct Class {
    free: Cell<*mut Block>,
    /// How many more blocks `free` takes before it is a batch. Never more than there is room for.
    room: Cell<usize>,
    /// A whole batch or none, so a thread that frees and allocates around a batch's end moves
    /// nothing to or from a pool.
    spare: Cell<*mut Block>,
}

struct Cache {
    classes: [Class; CLASSES],
    chunk: Cell<*mut u8>,
    left: Cell<usize>,
    returns_on_exit: Cell<bool>,
}

struct Pool {
    is_locked: AtomicBool,
    batches: AtomicPtr<Block>,
}

/// Gives a thread's lists back when it ends.
struct Exit;

thread_local! {
    static CACHE: Cache = const { Cache::new() };
    static EXIT: Exit = const { Exit };
}

static POOLS: [Pool; CLASSES] = [const { Pool::new() }; CLASSES];
/// Chunks that threads left unfinished.
static RESTS: Pool = Pool::new();

const fn is_small(layout: Layout) -> bool {
    layout.size() <= LARGEST && layout.align() <= ALIGNMENT
}

const fn class_of(size: usize) -> usize {
    if size <= FINE_LIMIT {
        return (size - 1) / ALIGNMENT;
    }
    let doubling = (size - 1).ilog2();
    let quarter = ((size - 1) >> (doubling - 2)) & 3;
    FINE_CLASSES + 4 * (doubling - FINE_LIMIT.ilog2()) as usize + quarter
}

const fn size_of_class(class: usize) -> usize {
    if class < FINE_CLASSES {
        return (class + 1) * ALIGNMENT;
    }
    let coarse = class - FINE_CLASSES;
    (5 + coarse % 4) << (FINE_LIMIT.ilog2() as usize - 2 + coarse / 4)
}

const fn batch_of_class(class: usize) -> usize {
    let blocks = BATCH_BYTES / size_of_class(class);
    if blocks > 128 {
        128
    } else if blocks < 2 {
        2
    } else {
        blocks
    }
}

impl Class {
    const fn new(batch: usize) -> Self {
        Self {
            free: Cell::new(ptr::null_mut()),
            room: Cell::new(batch),
            spare: Cell::new(ptr::null_mut()),
        }
    }
}

impl Cache {
    const fn new() -> Self {
        let mut classes = [const { Class::new(0) }; CLASSES];
        let mut class = 0;
        while class < CLASSES {
            classes[class] = Class::new(batch_of_class(class));
            class += 1;
        }
        Self {
            classes,
            chunk: Cell::new(ptr::null_mut()),
            left: Cell::new(0),
            returns_on_exit: Cell::new(false),
        }
    }

    #[inline]
    fn take(&self, index: usize) -> *mut u8 {
        let class = &self.classes[index];
        let block = class.free.get();
        if block.is_null() {
            return self.take_new(index);
        }
        // SAFETY: a block on a list is free and holds the link `give` wrote.
        class.free.set(unsafe { (*block).next });
        class.room.set(class.room.get() + 1);
        block.cast()
    }

    #[inline]
    fn take_new(&self, index: usize) -> *mut u8 {
        let size = size_of_class(index);
        // Freed blocks come before new memory, or a run of short threads would never use them.
        if self.classes[index].spare.get().is_null()
            && POOLS[index].is_empty()
            && self.left.get() >= size
        {
            return self.carve(size);
        }
        self.refill(index)
    }

    /// The chunk has at least `size` bytes left.
    #[inline]
    fn carve(&self, size: usize) -> *mut u8 {
        let block = self.chunk.get();
        // SAFETY: the end of the block is inside the chunk or at its end.
        self.chunk.set(unsafe { block.add(size) });
        self.left.set(self.left.get() - size);
        block
    }

    #[cold]
    fn refill(&self, index: usize) -> *mut u8 {
        self.return_on_exit();
        let class = &self.classes[index];
        if !class.free.get().is_null() {
            return self.take(index);
        }
        let mut batch = class.spare.replace(ptr::null_mut());
        if batch.is_null() {
            batch = POOLS[index].take();
        }
        if !batch.is_null() {
            // A batch of a thread that ended can be short: `room` then counts too little, and the
            // list is handed on early.
            class.free.set(batch);
            class.room.set(0);
            return self.take(index);
        }
        if self.left.get() >= size_of_class(index) {
            // Another thread took the pool's last batch.
            return self.carve(size_of_class(index));
        }
        // What the old chunk has left is less than one block of this class, and is lost.
        let rest = RESTS.take();
        if !rest.is_null() {
            // SAFETY: the pool holds only what `return_all` put there.
            self.left.set(unsafe { (*rest).next }.addr());
            self.chunk.set(rest.cast());
            return self.carve(size_of_class(index));
        }
        // SAFETY: the size is not zero and the alignment is a power of two.
        let chunk =
            unsafe { System.alloc(Layout::from_size_align_unchecked(CHUNK_BYTES, ALIGNMENT)) };
        if chunk.is_null() {
            return chunk;
        }
        self.chunk.set(chunk);
        self.left.set(CHUNK_BYTES);
        self.carve(size_of_class(index))
    }

    /// # Safety
    /// `block` came from `take(index)`, on any thread, and nothing uses it any more.
    #[inline]
    unsafe fn give(&self, index: usize, block: *mut u8) {
        let class = &self.classes[index];
        let block = block.cast::<Block>();
        let next = class.free.get();
        // SAFETY: the block is the caller's, and every class holds a `Block` at its alignment.
        unsafe { (*block).next = next };
        class.free.set(block);
        let room = class.room.get();
        if room <= 1 || (next.is_null() && !self.returns_on_exit.get()) {
            self.settle(index);
        } else {
            class.room.set(room - 1);
        }
    }

    #[cold]
    fn settle(&self, index: usize) {
        self.return_on_exit();
        let class = &self.classes[index];
        if class.room.get() > 1 {
            class.room.set(class.room.get() - 1);
            return;
        }
        let full = class.spare.replace(class.free.replace(ptr::null_mut()));
        class.room.set(batch_of_class(index));
        if !full.is_null() {
            POOLS[index].give(full);
        }
    }

    /// Registering a thread's exit can allocate, so callers do it before they read a list.
    fn return_on_exit(&self) {
        if !self.returns_on_exit.replace(true) {
            // While the thread ends there is nothing left to register, and what it still frees
            // stays on its lists.
            let _ = EXIT.try_with(|_| ());
        }
    }

    fn return_all(&self) {
        for (class, pool) in self.classes.iter().zip(&POOLS) {
            for list in [&class.free, &class.spare] {
                let batch = list.replace(ptr::null_mut());
                if !batch.is_null() {
                    pool.give(batch);
                }
            }
        }
        if self.left.get() >= LARGEST {
            let rest = self.chunk.get().cast::<Block>();
            // SAFETY: the chunk is this thread's and has room for a block, whose `next` holds how
            // much of the chunk is left.
            unsafe { (*rest).next = ptr::without_provenance_mut(self.left.get()) };
            RESTS.give(rest);
        }
        self.left.set(0);
    }
}

impl Drop for Exit {
    fn drop(&mut self) {
        CACHE.with(Cache::return_all);
    }
}

impl Pool {
    const fn new() -> Self {
        Self {
            is_locked: AtomicBool::new(false),
            batches: AtomicPtr::new(ptr::null_mut()),
        }
    }

    /// Whether the pool is now the caller's, which then calls `unlock`. std's Mutex allocates on
    /// some platforms. A pool is held for a few instructions only, so one that stays locked belongs
    /// to a thread that Windows ended with the process, and the last thread must not wait for it.
    fn lock(&self) -> bool {
        for _ in 0..100_000 {
            if !self.is_locked.swap(true, Ordering::Acquire) {
                return true;
            }
            std::thread::yield_now();
        }
        false
    }

    fn unlock(&self) {
        self.is_locked.store(false, Ordering::Release);
    }

    fn give(&self, batch: *mut Block) {
        if !self.lock() {
            return;
        }
        // SAFETY: the batch is the caller's until the pool holds it.
        unsafe { (*batch).batch = self.batches.load(Ordering::Relaxed) };
        self.batches.store(batch, Ordering::Relaxed);
        self.unlock();
    }

    fn is_empty(&self) -> bool {
        self.batches.load(Ordering::Relaxed).is_null()
    }

    fn take(&self) -> *mut Block {
        if self.is_empty() || !self.lock() {
            return ptr::null_mut();
        }
        let batch = self.batches.load(Ordering::Relaxed);
        if !batch.is_null() {
            // SAFETY: a batch in the pool is free and holds the link `give` wrote.
            self.batches
                .store(unsafe { (*batch).batch }, Ordering::Relaxed);
        }
        self.unlock();
        batch
    }
}

// SAFETY: a small block comes from a list or a chunk and is then on no list until it is given
// back, its class holds its size at 16 bytes' alignment, and the layout alone says which side it
// came from. Everything else is the system allocator's.
unsafe impl GlobalAlloc for Allocator {
    // Copied into every caller, these make the shipped binary a sixth larger.
    #[inline(never)]
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if is_small(layout) {
            CACHE.with(|cache| cache.take(class_of(layout.size())))
        } else {
            unsafe { System.alloc(layout) }
        }
    }

    #[inline(never)]
    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if is_small(layout) {
            CACHE.with(|cache| unsafe { cache.give(class_of(layout.size()), block) });
        } else {
            unsafe { System.dealloc(block, layout) }
        }
    }

    #[inline(never)]
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        if !is_small(layout) {
            return unsafe { System.alloc_zeroed(layout) };
        }
        let block = unsafe { self.alloc(layout) };
        if !block.is_null() {
            unsafe { block.write_bytes(0, layout.size()) };
        }
        block
    }

    #[inline(never)]
    unsafe fn realloc(&self, block: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        let moved = unsafe { Layout::from_size_align_unchecked(size, layout.align()) };
        match (is_small(layout), is_small(moved)) {
            (false, false) => return unsafe { System.realloc(block, layout, size) },
            (true, true) if class_of(layout.size()) == class_of(size) => return block,
            _ => {}
        }
        let target = unsafe { self.alloc(moved) };
        if !target.is_null() {
            unsafe {
                target.copy_from_nonoverlapping(block, layout.size().min(size));
                self.dealloc(block, layout);
            }
        }
        target
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;
    use std::sync::mpsc;

    #[test]
    fn every_size_has_the_smallest_class_that_holds_it() {
        for size in 1..=LARGEST {
            let class = class_of(size);
            assert!(size_of_class(class) >= size, "{size}");
            assert!(class == 0 || size_of_class(class - 1) < size, "{size}");
        }
        assert_eq!(class_of(LARGEST), CLASSES - 1);
        assert!((0..CLASSES).all(|class| size_of_class(class).is_multiple_of(ALIGNMENT)));
    }

    struct Held {
        block: *mut u8,
        layout: Layout,
        mark: u8,
    }

    // SAFETY: a block may be used and freed on any thread.
    unsafe impl Send for Held {}

    impl Held {
        fn new(size: usize, mark: u8, is_zeroed: bool) -> Self {
            let layout = Layout::from_size_align(size, 1 << (mark % 7)).unwrap();
            let block = unsafe {
                if is_zeroed {
                    Allocator.alloc_zeroed(layout)
                } else {
                    Allocator.alloc(layout)
                }
            };
            assert_eq!(block.addr() % layout.align(), 0);
            let bytes = unsafe { std::slice::from_raw_parts_mut(block, size) };
            assert!(!is_zeroed || bytes.iter().all(|byte| *byte == 0));
            bytes.fill(mark);
            Self {
                block,
                layout,
                mark,
            }
        }

        fn check(&self, length: usize) {
            let bytes = unsafe { std::slice::from_raw_parts(self.block, length) };
            assert!(bytes.iter().all(|byte| *byte == self.mark));
        }

        fn resize(&mut self, size: usize) {
            let old = self.layout;
            self.block = unsafe { Allocator.realloc(self.block, old, size) };
            self.layout = Layout::from_size_align(size, old.align()).unwrap();
            assert_eq!(self.block.addr() % old.align(), 0);
            self.check(size.min(old.size()));
            unsafe { self.block.write_bytes(self.mark, size) };
        }

        fn free(self) {
            self.check(self.layout.size());
            unsafe { Allocator.dealloc(self.block, self.layout) };
        }
    }

    #[test]
    fn blocks_never_overlap_when_threads_free_each_others() {
        let (senders, receivers): (Vec<_>, Vec<_>) = (0..4).map(|_| mpsc::channel()).unzip();
        std::thread::scope(|scope| {
            for (thread, receiver) in receivers.into_iter().enumerate() {
                let senders = senders.clone();
                scope.spawn(move || {
                    let mut random = 0x9e37_79b9_u64 * (thread as u64 + 1);
                    let mut held: Vec<Held> = Vec::new();
                    for _ in 0..60_000 {
                        random ^= random << 13;
                        random ^= random >> 7;
                        random ^= random << 17;
                        let limit = [64, 700, 5_000, 50_000][(random >> 8) as usize % 4];
                        let size = 1 + (random >> 16) as usize % limit;
                        let index = (random >> 40) as usize % held.len().max(1);
                        match random % 8 {
                            0..=3 => held.push(Held::new(size, random as u8, random & 64 == 0)),
                            4 if !held.is_empty() => held[index].resize(size),
                            5 if !held.is_empty() => {
                                let block = held.swap_remove(index);
                                senders[(random >> 60) as usize % 4].send(block).unwrap();
                            }
                            _ if !held.is_empty() => held.swap_remove(index).free(),
                            _ => {}
                        }
                        while let Ok(block) = receiver.try_recv() {
                            block.free();
                        }
                    }
                    drop(senders);
                    held.into_iter().for_each(Held::free);
                    receiver.into_iter().for_each(Held::free);
                });
            }
            drop(senders);
        });
    }

    #[test]
    fn threads_reuse_what_earlier_threads_freed() {
        let mut seen: HashSet<usize> = HashSet::new();
        for _ in 0..100 {
            let used = std::thread::spawn(|| {
                // Never freed, so no pool has one and the thread has new memory at hand.
                let _ = Held::new(9_000, 0, false);
                let blocks: Vec<Held> = (0..100).map(|_| Held::new(200, 0, false)).collect();
                let used: Vec<usize> = blocks.iter().map(|held| held.block.addr()).collect();
                blocks.into_iter().for_each(Held::free);
                used
            });
            seen.extend(used.join().unwrap());
        }
        // The other tests hold some of these blocks meanwhile.
        assert!(
            seen.len() < 1_000,
            "{} blocks for 100 at a time",
            seen.len()
        );
    }
}
