// The binary's allocator. Spec trees, exact values and proofs are millions of small blocks that
// live and die on one thread, which a general malloc serves slowly. Each thread keeps free lists
// by size class here and takes no lock to use them. Lists that grow long go to pools that every
// thread draws on, but not before it has used up a first chunk: threads that write to small blocks
// side by side slow each other down, and the buffers a thread writes most are its first. A thread
// that ends leaves all it has to one that starts. Blocks over 1 KB, the search's tables among
// them, go to the system allocator as before: they are few, and at the even distances of a size
// class they would compete for the same cache lines.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::ptr;
use std::sync::atomic::{AtomicBool, AtomicPtr, Ordering};

const ALIGNMENT: usize = 16;
const LARGEST: usize = 1 << 10;
const CLASSES: usize = LARGEST / ALIGNMENT;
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
    is_started: Cell<bool>,
    /// Whether the thread still uses a first chunk that no other had, and so stays off the pools.
    /// One that took over a chunk doesn't: a run of short threads would use up chunk after chunk.
    is_new: Cell<bool>,
}

/// What a thread that ended had. A pool links it by its first field.
#[repr(C)]
struct Estate {
    link: Block,
    cache: Cache,
}

struct Pool {
    is_locked: AtomicBool,
    batches: AtomicPtr<Block>,
}

/// Leaves what a thread has to others when it ends.
struct Exit;

thread_local! {
    static CACHE: Cache = const { Cache::new() };
    static EXIT: Exit = const { Exit };
}

static POOLS: [Pool; CLASSES] = [const { Pool::new() }; CLASSES];
static ESTATES: Pool = Pool::new();

const fn is_small(layout: Layout) -> bool {
    layout.size() <= LARGEST && layout.align() <= ALIGNMENT
}

const fn class_of(size: usize) -> usize {
    (size - 1) / ALIGNMENT
}

const fn size_of_class(class: usize) -> usize {
    (class + 1) * ALIGNMENT
}

const fn batch_of_class(class: usize) -> usize {
    let blocks = BATCH_BYTES / size_of_class(class);
    if blocks > 128 { 128 } else { blocks }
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
            is_started: Cell::new(false),
            is_new: Cell::new(true),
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
        if self.classes[index].spare.get().is_null()
            && (self.is_new.get() || POOLS[index].is_empty())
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
        self.start();
        let class = &self.classes[index];
        let size = size_of_class(index);
        loop {
            if !class.free.get().is_null() {
                return self.take(index);
            }
            let mut batch = class.spare.replace(ptr::null_mut());
            if batch.is_null() && !self.is_new.get() {
                batch = POOLS[index].take();
            }
            if !batch.is_null() {
                // A batch of a thread that ended can be short: `room` then counts too little, and
                // the list is handed on early.
                class.free.set(batch);
                class.room.set(0);
                return self.take(index);
            }
            if self.left.get() >= size {
                return self.carve(size);
            }
            if self.is_new.get() && !self.chunk.get().is_null() {
                self.is_new.set(false);
                continue;
            }
            // What the chunk has left is less than one block of this class, and is lost.
            let Some(estate) = Self::take_estate() else {
                break;
            };
            self.is_new.set(false);
            self.chunk.swap(&estate.chunk);
            self.left.swap(&estate.left);
            estate.share();
        }
        // SAFETY: the size is not zero and the alignment is a power of two.
        let chunk =
            unsafe { System.alloc(Layout::from_size_align_unchecked(CHUNK_BYTES, ALIGNMENT)) };
        if chunk.is_null() {
            return chunk;
        }
        self.chunk.set(chunk);
        self.left.set(CHUNK_BYTES);
        self.carve(size)
    }

    /// # Safety
    /// `block` came from `take(index)`, on any thread, and nothing uses it any more.
    #[inline]
    unsafe fn give(&self, index: usize, block: *mut u8) {
        let class = &self.classes[index];
        let block = block.cast::<Block>();
        if class.free.get().is_null() && !self.is_started.get() {
            self.start();
        }
        // SAFETY: the block is the caller's, and every class holds a `Block` at its alignment.
        unsafe { (*block).next = class.free.get() };
        class.free.set(block);
        let room = class.room.get();
        if room <= 1 {
            self.settle(index);
        } else {
            class.room.set(room - 1);
        }
    }

    #[cold]
    fn settle(&self, index: usize) {
        let class = &self.classes[index];
        let full = class.spare.replace(class.free.replace(ptr::null_mut()));
        class.room.set(batch_of_class(index));
        if !full.is_null() {
            POOLS[index].give(full);
        }
    }

    /// Takes over what a thread that ended left. Registering this thread's own end can allocate, so
    /// callers do it before they read a list.
    #[cold]
    fn start(&self) {
        if !self.is_started.replace(true) {
            if let Some(estate) = Self::take_estate() {
                self.is_new.set(false);
                self.swap(&estate);
            }
            // While the thread ends there is nothing left to register, and what it still frees
            // stays on its lists.
            let _ = EXIT.try_with(|_| ());
        }
    }

    fn swap(&self, other: &Self) {
        for (class, others) in self.classes.iter().zip(&other.classes) {
            class.free.swap(&others.free);
            class.room.swap(&others.room);
            class.spare.swap(&others.spare);
        }
        self.chunk.swap(&other.chunk);
        self.left.swap(&other.left);
    }

    fn take_estate() -> Option<Self> {
        let estate = ESTATES.take().cast::<Estate>();
        if estate.is_null() {
            return None;
        }
        // SAFETY: the pool holds only what `leave` put there, which is the caller's now.
        unsafe {
            let cache = ptr::read(&raw const (*estate).cache);
            System.dealloc(estate.cast(), Layout::new::<Estate>());
            Some(cache)
        }
    }

    fn leave(&self) {
        // SAFETY: the size is not zero.
        let estate = unsafe { System.alloc(Layout::new::<Estate>()) }.cast::<Estate>();
        if estate.is_null() {
            return self.share();
        }
        let cache = Self::new();
        self.swap(&cache);
        let link = Block {
            next: ptr::null_mut(),
            batch: ptr::null_mut(),
        };
        // SAFETY: the allocation above is an `Estate`'s, and nothing else knows it yet.
        unsafe { estate.write(Estate { link, cache }) };
        ESTATES.give(estate.cast());
    }

    /// Gives every list to the pools.
    fn share(&self) {
        for (class, pool) in self.classes.iter().zip(&POOLS) {
            for list in [&class.free, &class.spare] {
                let batch = list.replace(ptr::null_mut());
                if !batch.is_null() {
                    pool.give(batch);
                }
            }
        }
    }
}

impl Drop for Exit {
    fn drop(&mut self) {
        CACHE.with(Cache::leave);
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
    use std::sync::{Barrier, Mutex, mpsc};

    /// Tests share the pools, so those that look at which blocks they get take turns.
    static TURN: Mutex<()> = Mutex::new(());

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
        let _turn = TURN.lock();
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
    fn a_thread_starts_with_memory_no_other_uses() {
        let _turn = TURN.lock();
        let count = 4 * batch_of_class(class_of(48));
        let blocks: Vec<Held> = (0..count).map(|_| Held::new(48, 0, false)).collect();
        let freed: HashSet<usize> = blocks.iter().map(|held| held.block.addr()).collect();
        blocks.into_iter().for_each(Held::free);
        assert!(!POOLS[class_of(48)].is_empty());
        while Cache::take_estate().is_some() {}
        let all = Barrier::new(16);
        let new = std::thread::scope(|scope| {
            let threads: Vec<_> = (0..16)
                .map(|_| {
                    scope.spawn(|| {
                        let held = Held::new(48, 0, false);
                        let is_new = !freed.contains(&held.block.addr());
                        all.wait();
                        held.free();
                        is_new
                    })
                })
                .collect();
            threads
                .into_iter()
                .map(|thread| usize::from(thread.join().unwrap()))
                .sum::<usize>()
        });
        // The few threads of tests that end meanwhile leave theirs to some of these.
        assert!(new >= 8, "{new} of 16 threads");
    }

    #[test]
    fn threads_reuse_what_earlier_threads_freed() {
        let _turn = TURN.lock();
        let mut seen: HashSet<usize> = HashSet::new();
        for _ in 0..100 {
            let used = std::thread::spawn(|| {
                // Never freed, so no pool has one and the thread has new memory at hand.
                let _ = Held::new(900, 0, false);
                let blocks: Vec<Held> = (0..100).map(|_| Held::new(200, 0, false)).collect();
                let used: Vec<usize> = blocks.iter().map(|held| held.block.addr()).collect();
                blocks.into_iter().for_each(Held::free);
                used
            });
            seen.extend(used.join().unwrap());
        }
        assert!(
            seen.len() < 1_000,
            "{} blocks for 100 at a time",
            seen.len()
        );
    }

    #[test]
    fn threads_reuse_what_another_freed_for_earlier_ones() {
        let _turn = TURN.lock();
        let mut seen: HashSet<usize> = HashSet::new();
        let mut kept = Vec::new();
        for _ in 0..100 {
            let made = std::thread::spawn(|| {
                let blocks: Vec<Held> = (0..2_000).map(|_| Held::new(48, 0, false)).collect();
                (Held::new(200, 0, false), blocks)
            });
            let (one, blocks) = made.join().unwrap();
            kept.push(one);
            seen.extend(blocks.iter().map(|held| held.block.addr()));
            blocks.into_iter().for_each(Held::free);
        }
        kept.into_iter().for_each(Held::free);
        assert!(
            seen.len() < 10_000,
            "{} blocks for 2,000 at a time",
            seen.len()
        );
    }
}
