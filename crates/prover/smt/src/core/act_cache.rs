//! Ported from Z3 (src/ast/act_cache.cpp, src/util/chashtable.h), MIT license.

use crate::core::ast::{AstManager, Expr};
use crate::util::error::SmtError;

const INIT_SLOTS: usize = 8;
const INIT_CELLAR: usize = 2;
const MIN_MAX_UNUSED: usize = 1024;
const NO_CELL: i32 = -1;
const FREE_CELL: i32 = -2;

#[derive(Clone, Copy, Debug)]
struct Cell {
    key: Expr,
    offset: u32,
    value: Expr,
    next: i32,
    is_used: bool,
}

const EMPTY_CELL: Cell = Cell {
    key: 0,
    offset: 0,
    value: 0,
    next: FREE_CELL,
    is_used: false,
};

#[derive(Clone, Debug)]
pub struct ActCache {
    slots: usize,
    capacity: usize,
    cells: Vec<Cell>,
    /// The table before the last expansion, whose allocation serves an expansion after a reset.
    spare_cells: Vec<Cell>,
    next_cell: usize,
    free_cell: i32,
    size: usize,
    queue: Vec<(Expr, u32)>,
    qhead: usize,
    num_unused: usize,
    max_unused: usize,
}

impl ActCache {
    pub fn new(max_unused: i64) -> ActCache {
        let mut cache = ActCache {
            slots: INIT_SLOTS,
            capacity: INIT_SLOTS + INIT_CELLAR,
            cells: Vec::new(),
            spare_cells: Vec::new(),
            next_cell: INIT_SLOTS,
            free_cell: NO_CELL,
            size: 0,
            queue: Vec::new(),
            qhead: 0,
            num_unused: 0,
            max_unused: usize::try_from(max_unused).unwrap_or(0).max(MIN_MAX_UNUSED),
        };
        cache.init_table(INIT_SLOTS, INIT_CELLAR);
        cache
    }

    fn init_table(&mut self, slots: usize, cellar: usize) {
        self.slots = slots;
        self.capacity = slots + cellar;
        self.cells.clear();
        self.cells.resize(self.capacity, EMPTY_CELL);
        self.next_cell = slots;
        self.free_cell = NO_CELL;
        self.size = 0;
    }

    fn get_hash(m: &AstManager, key: Expr, offset: u32) -> u32 {
        m.hashes[key as usize].wrapping_add(offset)
    }

    fn get_slot(&self, m: &AstManager, key: Expr, offset: u32) -> usize {
        (Self::get_hash(m, key, offset) as usize) & (self.slots - 1)
    }

    fn find_cell(&self, m: &AstManager, key: Expr, offset: u32) -> i32 {
        let mut cell = self.get_slot(m, key, offset) as i32;
        if self.cells[cell as usize].next == FREE_CELL {
            return NO_CELL;
        }
        while cell != NO_CELL {
            let entry = &self.cells[cell as usize];
            if entry.key == key && entry.offset == offset {
                return cell;
            }
            cell = entry.next;
        }
        NO_CELL
    }

    fn get_free_cell(&mut self) -> usize {
        if self.free_cell != NO_CELL {
            let cell = self.free_cell as usize;
            self.free_cell = self.cells[cell].next;
            return cell;
        }
        let cell = self.next_cell;
        self.next_cell += 1;
        cell
    }

    fn expand_table(&mut self, m: &AstManager) {
        let old_slots = self.slots;
        let old_cells = std::mem::replace(&mut self.cells, std::mem::take(&mut self.spare_cells));
        let size = self.size;
        let mut cellar = (self.capacity - self.slots) * 2;
        loop {
            self.init_table(old_slots * 2, cellar);
            let mut is_copied = true;
            let mut slot = 0;
            while slot < old_slots && is_copied {
                if old_cells[slot].next != FREE_CELL {
                    let mut cell = slot as i32;
                    while cell != NO_CELL {
                        let source = old_cells[cell as usize];
                        let target = self.get_slot(m, source.key, source.offset);
                        let mut next = NO_CELL;
                        if self.cells[target].next != FREE_CELL {
                            if self.next_cell == self.capacity {
                                is_copied = false;
                                break;
                            }
                            self.cells[self.next_cell] = self.cells[target];
                            next = self.next_cell as i32;
                            self.next_cell += 1;
                        }
                        self.cells[target] = Cell { next, ..source };
                        cell = source.next;
                    }
                }
                slot += 1;
            }
            if is_copied {
                break;
            }
            cellar *= 2;
        }
        self.size = size;
        self.spare_cells = old_cells;
    }

    fn del_unused(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        while self.qhead < self.queue.len() {
            let (key, offset) = self.queue[self.qhead];
            self.qhead += 1;
            let cell = self.find_cell(m, key, offset);
            if cell == NO_CELL {
                return Err(SmtError::Invariant(
                    "an entry of the cache's queue is not in its table".into(),
                ));
            }
            let entry = self.cells[cell as usize];
            if !entry.is_used {
                self.num_unused -= 1;
                self.erase(m, key, offset);
                m.dec_ref(key)?;
                m.dec_ref(entry.value)?;
                break;
            }
        }
        if self.qhead == self.queue.len() {
            self.queue.clear();
            self.qhead = 0;
        } else if self.qhead > self.max_unused {
            self.queue.drain(..self.qhead);
            self.qhead = 0;
        }
        Ok(())
    }

    fn erase(&mut self, m: &AstManager, key: Expr, offset: u32) {
        let mut cell = self.get_slot(m, key, offset);
        let mut prev = NO_CELL;
        while self.cells[cell].key != key || self.cells[cell].offset != offset {
            prev = cell as i32;
            cell = self.cells[cell].next as usize;
        }
        self.size -= 1;
        let next = self.cells[cell].next;
        if prev == NO_CELL {
            if next == NO_CELL {
                self.cells[cell].next = FREE_CELL;
            } else {
                self.cells[cell] = self.cells[next as usize];
                self.recycle_cell(next as usize);
            }
        } else {
            self.cells[prev as usize].next = next;
            self.recycle_cell(cell);
        }
    }

    fn recycle_cell(&mut self, cell: usize) {
        self.cells[cell].next = self.free_cell;
        self.free_cell = cell as i32;
    }

    pub fn insert(
        &mut self,
        m: &mut AstManager,
        key: Expr,
        offset: u32,
        value: Expr,
    ) -> Result<(), SmtError> {
        if self.num_unused >= self.max_unused {
            self.del_unused(m)?;
        }
        if self.free_cell == NO_CELL && self.next_cell >= self.capacity {
            self.expand_table(m);
        }
        let slot = self.get_slot(m, key, offset);
        let mut next = NO_CELL;
        if self.cells[slot].next != FREE_CELL {
            let mut cell = slot as i32;
            while cell != NO_CELL {
                let index = cell as usize;
                let entry = self.cells[index];
                if entry.key == key && entry.offset == offset {
                    if entry.value != value {
                        m.inc_ref(value);
                        m.dec_ref(entry.value)?;
                        self.cells[index].value = value;
                        self.cells[index].is_used = false;
                    }
                    return Ok(());
                }
                cell = entry.next;
            }
            let moved = self.get_free_cell();
            self.cells[moved] = self.cells[slot];
            next = moved as i32;
        }
        m.inc_ref(key);
        m.inc_ref(value);
        self.queue.push((key, offset));
        self.num_unused += 1;
        self.size += 1;
        self.cells[slot] = Cell {
            key,
            offset,
            value,
            next,
            is_used: false,
        };
        Ok(())
    }

    pub fn find(&mut self, m: &AstManager, key: Expr, offset: u32) -> Option<Expr> {
        let cell = self.find_cell(m, key, offset);
        if cell == NO_CELL {
            return None;
        }
        let entry = &mut self.cells[cell as usize];
        if !entry.is_used {
            entry.is_used = true;
            self.num_unused -= 1;
        }
        Some(entry.value)
    }

    /// reset: releases the entries in the table's order.
    pub fn reset(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        let mut slot = 0;
        while slot < self.slots && self.size > 0 {
            if self.cells[slot].next != FREE_CELL {
                let mut cell = slot as i32;
                while cell != NO_CELL {
                    let entry = self.cells[cell as usize];
                    m.dec_ref(entry.key)?;
                    m.dec_ref(entry.value)?;
                    cell = entry.next;
                }
            }
            slot += 1;
        }
        if self.size > 0 {
            self.init_table(INIT_SLOTS, INIT_CELLAR);
        }
        self.queue.clear();
        self.qhead = 0;
        self.num_unused = 0;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use prove_decide::Limits;

    use super::ActCache;
    use crate::core::ast::{AstManager, Expr, SORT_BOOL};
    use crate::util::random_gen::RandomGen;
    use crate::util::rlimit::ResourceLimit;

    /// The order in which a table releases its entries decides the ids of later terms, so a table
    /// that keeps its allocations has to end up like a new one.
    #[test]
    fn a_reset_cache_fills_up_like_a_new_one() {
        let limits = Limits::new(f64::INFINITY, None, None);
        let mut m = AstManager::new(ResourceLimit::new(&limits));
        let exprs: Vec<Expr> = (0..600)
            .map(|_| {
                let expr = m.mk_fresh_const(None, SORT_BOOL).unwrap();
                m.inc_ref(expr);
                expr
            })
            .collect();
        let mut random = RandomGen::new(7);
        let mut reused = ActCache::new(0);
        for num_steps in [2000, 5, 90, 5000, 0, 700] {
            let mut fresh = ActCache::new(0);
            let mut expected = HashMap::new();
            for _ in 0..num_steps {
                let key = exprs[random.next() as usize % exprs.len()];
                let offset = random.next() % 4;
                if random.next().is_multiple_of(2) {
                    let value = exprs[random.next() as usize % exprs.len()];
                    reused.insert(&mut m, key, offset, value).unwrap();
                    fresh.insert(&mut m, key, offset, value).unwrap();
                    expected.insert((key, offset), value);
                } else {
                    let found = reused.find(&m, key, offset);
                    assert_eq!(found, fresh.find(&m, key, offset));
                    assert!(found.is_none() || found == expected.get(&(key, offset)).copied());
                }
            }
            assert_eq!(format!("{:?}", reused.cells), format!("{:?}", fresh.cells));
            assert_eq!(reused.size, fresh.size);
            reused.reset(&mut m).unwrap();
            fresh.reset(&mut m).unwrap();
        }
        assert!(exprs.iter().all(|expr| m.get_ref_count(*expr) == 1));
    }
}
