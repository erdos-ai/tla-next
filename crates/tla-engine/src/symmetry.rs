use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};

use tla_values::store::{
    Bail, KIND_BOOL, KIND_FUNCTION, KIND_INT, KIND_MODEL, KIND_SET, KIND_STRING, KIND_TUPLE,
    Outcome,
};
use tla_values::{Id, Store};

const NONE: Id = u32::MAX;

const IDENTITY: u32 = 0;

#[derive(Default)]
pub(crate) struct IntegerHasher(u64);

impl Hasher for IntegerHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.write_u64(u64::from(byte));
        }
    }

    fn write_usize(&mut self, value: usize) {
        self.write_u64(value as u64);
    }

    fn write_u32(&mut self, value: u32) {
        self.write_u64(u64::from(value));
    }

    fn write_u64(&mut self, value: u64) {
        self.0 = (self.0.rotate_left(5) ^ value).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
    }
}

const SHAPE_MASK: u32 = 0x00ff_ffff;
const UNSAFE: u32 = 0x00ff_fffe;
const UNKNOWN: u32 = 0x00ff_ffff;
const ORBIT_OVERFLOW: u8 = 0x80;

const SHAPE_ANY: u32 = 0;
const SHAPE_BOOL: u32 = 1;
const SHAPE_INT: u32 = 2;
const SHAPE_STR: u32 = 3;
const SHAPE_EMPTY_FUNCTION: u32 = 4;

#[inline(always)]
fn pack_info(shape: u32, orbits: u8) -> u32 {
    (u32::from(orbits) << 24) | (shape & SHAPE_MASK)
}

#[inline(always)]
fn info_shape(info: u32) -> u32 {
    info & SHAPE_MASK
}

#[inline(always)]
fn info_orbits(info: u32) -> u8 {
    (info >> 24) as u8
}

/// What comparing a value with another of its shape meets, from TLC's `compareTo`, as the store
/// follows it: two values of shapes that join compare without failing. A comparison pairs a set's
/// elements by their order, a function's keys and its values by theirs, which a permutation moves,
/// but a record's values by key and a tuple's by position, which it doesn't. A permutation that
/// keeps model values' types keeps a value's shape, so the images of a value of a shape compare
/// with each other without failing.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Shape {
    Any,
    // Untyped model values, which compare with any value, with values of the inner shape. TLC
    // compares a function with keys of such a mix with one over an interval only where the keys
    // are integers (`FcnRcdValue.compareOtherInterval`), failing at a model value, so keys of
    // untyped model values mixed with integers make no shape.
    Untyped(u32),
    Bool,
    Int,
    Str,
    Model(u16),
    Set(u32),
    Record(Vec<(Id, u32)>),
    Tuple(Vec<u32>),
    // One with integer keys takes in tuples, as which the store holds functions over 1..n.
    Function(u32, u32),
    // An empty function or tuple, which compares with any other by its size.
    EmptyFunction,
}

/// A symmetry group, each permutation as the model values it moves, each to its image.
pub type Group = Vec<HashMap<Id, Id>>;

/// A symmetry group, each permutation as the names of the model values it moves, each with its
/// image's.
pub type NamedGroup = Vec<Vec<(Vec<u16>, Vec<u16>)>>;

pub struct Canonicalizer {
    permutations: Vec<HashMap<Id, Id>>,
    // TLC sorts each image, which fails where it mixes model values of different types; the images
    // of a group that can mix them are built, so that the engine fails there too.
    is_type_preserving: bool,
    model_orbits: Vec<u8>,
    perm_orbits: Vec<u8>,
    orbit_actions: Vec<Vec<u32>>,
    orbit_reps: Vec<Vec<usize>>,
    action_state: Vec<u8>,
    images: Table,
    larger_than: Table,
    order: Vec<usize>,
    parts: Vec<Id>,
    perm_scratch: Vec<Id>,
    marks: Vec<u32>,
    positions: Vec<u32>,
    stamp: u32,
    marked_smallest: Id,
    marked_smallest_stamp: u32,
    smallest: Vec<Id>,
    survivors: Vec<Vec<u32>>,
    survivor_indices: HashMap<Vec<u32>, u32>,
    steps: Steps,
    bound: Id,
    dirty_steps: Vec<u64>,
    kept: Vec<u32>,
    value_shapes: Vec<u32>,
    shapes: Vec<Shape>,
    shape_indices: HashMap<Shape, u32>,
    shape_joins: HashMap<u64, u32, BuildHasherDefault<IntegerHasher>>,
}

fn step_key(id: Id, survivors: u32) -> u64 {
    u64::from(survivors) << 32 | u64::from(id)
}

fn join_key(left: u32, right: u32) -> u64 {
    let (low, high) = (left.min(right), left.max(right));
    u64::from(low) | u64::from(high) << 32
}

/// The steps of the search for a representative, each by its key (`step_key`): a table of keys
/// and steps side by side, probed linearly, so a lookup reads one place.
struct Steps {
    slots: Vec<(u64, Id, u32)>,
    mask: usize,
    len: usize,
}

const NO_STEP: u64 = u64::MAX;

impl Default for Steps {
    fn default() -> Self {
        Steps {
            slots: vec![(NO_STEP, 0, 0); 64],
            mask: 63,
            len: 0,
        }
    }
}

impl Steps {
    #[inline(always)]
    fn home(&self, key: u64) -> usize {
        (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as usize & self.mask
    }

    #[inline(always)]
    fn get(&self, key: u64) -> Option<(Id, u32)> {
        let mut slot = self.home(key);
        loop {
            let (stored, image, left) = self.slots[slot];
            if stored == key {
                return Some((image, left));
            }
            if stored == NO_STEP {
                return None;
            }
            slot = (slot + 1) & self.mask;
        }
    }

    fn insert(&mut self, key: u64, (image, left): (Id, u32)) {
        if 2 * (self.len + 1) > self.slots.len() {
            let capacity = 2 * self.slots.len();
            let slots = std::mem::replace(&mut self.slots, vec![(NO_STEP, 0, 0); capacity]);
            self.mask = self.slots.len() - 1;
            self.len = 0;
            for (stored, image, left) in slots {
                if stored != NO_STEP {
                    self.insert(stored, (image, left));
                }
            }
        }
        let mut slot = self.home(key);
        while self.slots[slot].0 != NO_STEP && self.slots[slot].0 != key {
            slot = (slot + 1) & self.mask;
        }
        if self.slots[slot].0 == NO_STEP {
            self.len += 1;
        }
        self.slots[slot] = (key, image, left);
    }

    fn remove(&mut self, key: u64) {
        let mut slot = self.home(key);
        loop {
            match self.slots[slot].0 {
                NO_STEP => return,
                stored if stored == key => break,
                _ => slot = (slot + 1) & self.mask,
            }
        }
        self.len -= 1;
        let mut hole = slot;
        let mut next = (slot + 1) & self.mask;
        while self.slots[next].0 != NO_STEP {
            let home = self.home(self.slots[next].0);
            if (next.wrapping_sub(home) & self.mask) >= (next.wrapping_sub(hole) & self.mask) {
                self.slots[hole] = self.slots[next];
                hole = next;
            }
            next = (next + 1) & self.mask;
        }
        self.slots[hole].0 = NO_STEP;
    }

    fn retain(&mut self, keep: impl Fn(u64, Id) -> bool) {
        let kept: Vec<(u64, Id, u32)> = self
            .slots
            .iter()
            .copied()
            .filter(|&(stored, image, _)| stored != NO_STEP && keep(stored, image))
            .collect();
        self.slots.fill((NO_STEP, 0, 0));
        self.len = 0;
        for (stored, image, left) in kept {
            self.insert(stored, (image, left));
        }
    }
}

struct Table {
    width: usize,
    rows: Vec<u32>,
    cells: Vec<Id>,
    free_rows: Vec<u32>,
    bound: Id,
    own_rows: Vec<Id>,
    dirty_base_cells: Vec<usize>,
}

impl Table {
    fn new(width: usize) -> Self {
        Table {
            width,
            rows: Vec::new(),
            cells: Vec::new(),
            free_rows: Vec::new(),
            bound: 0,
            own_rows: Vec::new(),
            dirty_base_cells: Vec::new(),
        }
    }

    fn set_bound(&mut self, bound: Id) {
        self.bound = bound;
    }

    #[inline(always)]
    fn get(&self, id: Id, index: usize) -> Id {
        match self.rows.get(id as usize) {
            Some(&row) if row != NONE => self.cells[row as usize * self.width + index],
            _ => NONE,
        }
    }

    fn row(&mut self, id: Id, fill: Id, count: usize) -> usize {
        if id as usize >= self.rows.len() {
            self.rows
                .resize((count * 2).max(1024).max(id as usize + 1), NONE);
        }
        if self.rows[id as usize] == NONE {
            let row = if let Some(reused) = self.free_rows.pop() {
                if fill != NONE {
                    let start = reused as usize * self.width;
                    self.cells[start..start + self.width].fill(fill);
                }
                reused
            } else {
                let row = (self.cells.len() / self.width) as u32;
                self.cells.resize(self.cells.len() + self.width, fill);
                row
            };
            self.rows[id as usize] = row;
            if self.bound != 0 && id >= self.bound {
                self.own_rows.push(id);
            }
        }
        self.rows[id as usize] as usize
    }

    fn put(&mut self, id: Id, index: usize, value: Id, count: usize) {
        let row = self.row(id, NONE, count);
        let cell = row * self.width + index;
        let existing = self.cells[cell];
        if self.bound != 0
            && id < self.bound
            && value >= self.bound
            && (existing == NONE || existing < self.bound)
        {
            self.dirty_base_cells.push(cell);
        }
        self.cells[cell] = value;
    }

    fn forget_from(&mut self, bound: Id) {
        if self.bound != 0 && bound == self.bound {
            for cell in self.dirty_base_cells.drain(..) {
                self.cells[cell] = NONE;
            }
            for id in self.own_rows.drain(..) {
                if let Some(&row) = self.rows.get(id as usize)
                    && row != NONE
                {
                    let start = row as usize * self.width;
                    self.cells[start..start + self.width].fill(NONE);
                    self.free_rows.push(row);
                }
            }
            self.rows.truncate(bound as usize);
            return;
        }
        self.dirty_base_cells.clear();
        self.own_rows.clear();
        let kept = (bound as usize).min(self.rows.len());
        for &row in &self.rows[kept..] {
            if row != NONE {
                let start = row as usize * self.width;
                self.cells[start..start + self.width].fill(NONE);
                self.free_rows.push(row);
            }
        }
        self.rows.truncate(bound as usize);
        for &row in self.rows.iter().filter(|row| **row != NONE) {
            let start = row as usize * self.width;
            for cell in &mut self.cells[start..start + self.width] {
                if *cell >= bound {
                    *cell = NONE;
                }
            }
        }
    }
}

/// The group by the names of the model values each permutation moves, for a reader with another
/// store.
pub fn name_group(store: &Store, group: &[HashMap<Id, Id>]) -> NamedGroup {
    group
        .iter()
        .map(|permutation| {
            let mut pairs: Vec<(Vec<u16>, Vec<u16>)> = permutation
                .iter()
                .map(|(&id, &image)| (store.text_of(id).to_vec(), store.text_of(image).to_vec()))
                .collect();
            pairs.sort_unstable();
            pairs
        })
        .collect()
}

/// Why the group can't be built of a function that maps a value that isn't a model value, or to
/// one.
pub const NOT_MODEL_VALUES: &str = "a symmetry function of values that aren't model values";

/// The permutations a SYMMETRY definition's value lists (`Tool.getSymmetryPerms`), each as the
/// model values it moves, each to its image. A value that isn't a set of functions of model values,
/// which TLC reports, is the interpreter's to report.
pub fn get_permutations(store: &mut Store, value: Id) -> Outcome<Group> {
    if store.kind_of(value) != KIND_SET {
        return Err(Bail("a symmetry that isn't a set of functions"));
    }
    (0..store.size_of(value))
        .map(|index| {
            let function = store.element_at(value, index);
            if !matches!(store.kind_of(function), KIND_FUNCTION | KIND_TUPLE) {
                return Err(Bail("a symmetry value that isn't a function"));
            }
            let mut permutation = HashMap::new();
            for position in 0..store.size_of(function) {
                let key = store.get_key(function, position);
                let image = store.get_range_value(function, position);
                if !store.is_model_id(key) || !store.is_model_id(image) {
                    return Err(Bail(NOT_MODEL_VALUES));
                }
                if key != image {
                    permutation.insert(key, image);
                }
            }
            Ok(permutation)
        })
        .collect()
}

/// The group the permutations generate, without the identity, as `symmetry.ts`'s
/// `getSymmetryGroup` closes it: the generators, then each composition of a generator with a
/// member found in the round before.
pub fn close_group(permutations: Group) -> Group {
    let mut moved: Vec<Id> = permutations
        .iter()
        .flat_map(|permutation| permutation.iter().flat_map(|(&id, &image)| [id, image]))
        .collect();
    moved.sort_unstable();
    moved.dedup();
    let place = |id: Id| moved.binary_search(&id).expect("a moved model value");
    let mut seen = HashSet::new();
    let mut images: Vec<Vec<usize>> = Vec::new();
    let mut group = Group::new();
    for permutation in permutations {
        let mut image: Vec<usize> = (0..moved.len()).collect();
        for (&id, &to) in &permutation {
            image[place(id)] = place(to);
        }
        if !permutation.is_empty() && seen.insert(image.clone()) {
            images.push(image);
            group.push(permutation);
        }
    }
    let generators = images.clone();
    let largest = largest_group(&generators, moved.len());
    let mut start = 0;
    'rounds: while start < images.len() {
        let end = images.len();
        for generator in &generators {
            for index in start..end {
                if Some(images.len() + 1) == largest {
                    break 'rounds;
                }
                let member = &images[index];
                let composed: Vec<usize> = generator.iter().map(|&at| member[at]).collect();
                if !is_identity(&composed) && !seen.contains(&composed) {
                    seen.insert(composed.clone());
                    images.push(composed);
                }
            }
        }
        start = end;
    }
    group.extend(images[group.len()..].iter().map(|image| {
        let pairs = image.iter().enumerate().filter(|&(at, &to)| at != to);
        pairs.map(|(at, &to)| (moved[at], moved[to])).collect()
    }));
    group
}

fn is_identity(image: &[usize]) -> bool {
    image.iter().enumerate().all(|(at, &to)| at == to)
}

/// The size, with the identity, of the largest group whose members keep each value in its orbit
/// under the generators, as every member of the group they generate does: one that reaches it is
/// closed. `None` where a generator is no permutation, or past `usize`.
fn largest_group(generators: &[Vec<usize>], count: usize) -> Option<usize> {
    fn root(orbits: &[usize], mut at: usize) -> usize {
        while orbits[at] != at {
            at = orbits[at];
        }
        at
    }
    let mut orbits: Vec<usize> = (0..count).collect();
    for generator in generators {
        let mut is_image = vec![false; count];
        for (at, &to) in generator.iter().enumerate() {
            if std::mem::replace(&mut is_image[to], true) {
                return None;
            }
            let (from, into) = (root(&orbits, at), root(&orbits, to));
            orbits[from] = into;
        }
    }
    let mut sizes = vec![0_usize; count];
    (0..count).try_fold(1_usize, |product, at| {
        let size = &mut sizes[root(&orbits, at)];
        *size += 1;
        product.checked_mul(*size)
    })
}

impl Canonicalizer {
    /// A canonicalizer for the group, each permutation as the model values it moves, each to its
    /// image.
    pub fn new(store: &Store, permutations: Group, order: Vec<usize>) -> Self {
        let is_type_preserving = permutations.iter().all(|permutation| {
            permutation
                .iter()
                .all(|(&id, &image)| store.get_model_type(id) == store.get_model_type(image))
        });
        Self::with(permutations, is_type_preserving, order)
    }

    fn with(permutations: Group, is_type_preserving: bool, order: Vec<usize>) -> Self {
        let group: Vec<u32> = (IDENTITY..=permutations.len() as u32).collect();
        let mut images = Table::new(permutations.len());
        let mut moved_set = HashSet::new();
        for (index, permutation) in permutations.iter().enumerate() {
            for (&id, &image) in permutation {
                let row = images.row(id, id, id as usize + 1);
                images.cells[row * images.width + index] = image;
                if id != image {
                    moved_set.insert(id);
                    moved_set.insert(image);
                }
            }
        }
        let mut moved: Vec<Id> = moved_set.into_iter().collect();
        moved.sort_unstable();
        let max_moved = moved.last().copied().map_or(0, |id| id as usize + 1);
        let mut model_orbits = vec![0u8; max_moved];
        let mut orbit_actions = Vec::new();
        let mut orbit_reps = Vec::new();
        if !moved.is_empty() {
            let mut parent: Vec<usize> = (0..moved.len()).collect();
            let find = |parent: &mut [usize], mut x: usize| {
                while parent[x] != x {
                    parent[x] = parent[parent[x]];
                    x = parent[x];
                }
                x
            };
            for permutation in &permutations {
                for (&id, &image) in permutation {
                    if id != image
                        && let (Ok(left), Ok(right)) =
                            (moved.binary_search(&id), moved.binary_search(&image))
                    {
                        let left_root = find(&mut parent, left);
                        let right_root = find(&mut parent, right);
                        if left_root != right_root {
                            parent[right_root] = left_root;
                        }
                    }
                }
            }
            let mut grouped: HashMap<usize, Vec<Id>> = HashMap::new();
            for (index, &id) in moved.iter().enumerate() {
                let root = find(&mut parent, index);
                grouped.entry(root).or_default().push(id);
            }
            let mut orbits: Vec<Vec<Id>> = grouped.into_values().collect();
            orbits.sort_unstable_by_key(|orbit| orbit[0]);
            for (orbit_index, orbit) in orbits.iter().enumerate() {
                let bit = if orbit_index < 7 {
                    1u8 << orbit_index
                } else {
                    ORBIT_OVERFLOW
                };
                for &id in orbit {
                    model_orbits[id as usize] = bit;
                }
            }
            if orbits.len() > 1 {
                for orbit in orbits.iter().take(7) {
                    let mut action_ids: HashMap<Vec<Id>, u32> = HashMap::new();
                    action_ids.insert(orbit.clone(), 0);
                    let mut reps = vec![usize::MAX];
                    let mut actions = Vec::with_capacity(permutations.len() + 1);
                    actions.push(0);
                    for (perm_index, permutation) in permutations.iter().enumerate() {
                        let image: Vec<Id> = orbit
                            .iter()
                            .map(|&id| permutation.get(&id).copied().unwrap_or(id))
                            .collect();
                        let action = match action_ids.get(&image) {
                            Some(&existing) => existing,
                            None => {
                                let next = u32::try_from(reps.len())
                                    .expect("orbit action count fits in u32");
                                reps.push(perm_index);
                                action_ids.insert(image, next);
                                next
                            }
                        };
                        actions.push(action);
                    }
                    orbit_actions.push(actions);
                    orbit_reps.push(reps);
                }
            }
        }
        let perm_orbits: Vec<u8> = permutations
            .iter()
            .map(|permutation| {
                permutation
                    .iter()
                    .filter(|&(&id, &image)| id != image)
                    .fold(ORBIT_OVERFLOW, |mask, (&id, _)| {
                        mask | model_orbits[id as usize]
                    })
            })
            .collect();
        let base_shapes = vec![
            Shape::Any,
            Shape::Bool,
            Shape::Int,
            Shape::Str,
            Shape::EmptyFunction,
        ];
        let shape_indices: HashMap<Shape, u32> = base_shapes
            .iter()
            .cloned()
            .enumerate()
            .map(|(index, shape)| (shape, index as u32))
            .collect();
        Canonicalizer {
            images,
            larger_than: Table::new(permutations.len()),
            permutations,
            is_type_preserving,
            model_orbits,
            perm_orbits,
            orbit_actions,
            orbit_reps,
            action_state: Vec::new(),
            parts: Vec::new(),
            perm_scratch: Vec::new(),
            marks: Vec::new(),
            positions: Vec::new(),
            stamp: 0,
            marked_smallest: NONE,
            marked_smallest_stamp: 0,
            smallest: vec![NONE; order.len()],
            order,
            survivor_indices: HashMap::from([(group.clone(), 0)]),
            survivors: vec![group],
            steps: Steps::default(),
            bound: 0,
            dirty_steps: Vec::new(),
            kept: Vec::new(),
            value_shapes: Vec::new(),
            shapes: base_shapes,
            shape_indices,
            shape_joins: HashMap::default(),
        }
    }

    /// The group, each permutation as the model values it moves, each to its image.
    pub fn group(&self) -> &[HashMap<Id, Id>] {
        &self.permutations
    }

    /// A canonicalizer for the same group that has permuted nothing yet, for another thread.
    pub fn fresh(&self) -> Canonicalizer {
        Self::with(
            self.permutations.clone(),
            self.is_type_preserving,
            self.order.clone(),
        )
    }

    /// Sets the overlay base watermark so `forget_from` clears only overlay writes in O(batch).
    pub fn set_bound(&mut self, bound: Id) {
        self.bound = bound;
        self.images.set_bound(bound);
        self.larger_than.set_bound(bound);
    }

    /// Forgets the images of ids from `bound` on, and the images that are such ids, which the
    /// store has let go of. The shapes of the ids below it stay, as they would on one thread.
    pub fn forget_from(&mut self, bound: Id) {
        self.images.forget_from(bound);
        self.larger_than.forget_from(bound);
        if self.bound != 0 && bound == self.bound {
            for key in self.dirty_steps.drain(..) {
                self.steps.remove(key);
            }
        } else {
            self.dirty_steps.clear();
            self.steps
                .retain(|key, image| (key as Id) < bound && image < bound);
        }
        self.value_shapes.truncate(bound as usize);
        self.marked_smallest = NONE;
    }

    #[inline(always)]
    fn orbits_of(&mut self, store: &mut Store, id: Id) -> u8 {
        let kind = store.kind_of(id);
        if kind < KIND_MODEL {
            return 0;
        }
        if kind == KIND_MODEL {
            return self.model_orbits.get(id as usize).copied().unwrap_or(0);
        }
        if let Some(&known) = self.value_shapes.get(id as usize)
            && info_shape(known) != UNKNOWN
        {
            return info_orbits(known);
        }
        info_orbits(self.compute_info(store, id, kind))
    }

    #[inline(always)]
    fn canonical_perm(&self, orbits: u8, index: usize) -> Option<usize> {
        if orbits & self.perm_orbits[index] == 0 {
            return None;
        }
        if !self.orbit_actions.is_empty() && orbits < ORBIT_OVERFLOW && orbits.is_power_of_two() {
            let orbit = orbits.trailing_zeros() as usize;
            let action = self.orbit_actions[orbit][index + 1];
            if action == 0 {
                return None;
            }
            return Some(self.orbit_reps[orbit][action as usize]);
        }
        Some(index)
    }

    fn remember(&mut self, store: &Store, id: Id, index: usize, image: Id) {
        self.images.put(id, index, image, store.value_count());
    }

    fn permute(&mut self, store: &mut Store, id: Id, index: usize) -> Outcome<Id> {
        let kind = store.kind_of(id);
        if kind < KIND_MODEL {
            return Ok(id);
        }
        if kind == KIND_MODEL {
            let image = self.images.get(id, index);
            return Ok(if image == NONE { id } else { image });
        }
        if kind != KIND_SET && kind != KIND_FUNCTION && kind != KIND_TUPLE {
            return Ok(id);
        }
        let orbits = self.orbits_of(store, id);
        let Some(index) = self.canonical_perm(orbits, index) else {
            return Ok(id);
        };
        let known = self.images.get(id, index);
        if known != NONE {
            return Ok(known);
        }
        let size = store.size_of(id);
        let mut is_moved = false;
        let result = if kind == KIND_SET || kind == KIND_TUPLE {
            let at = self.perm_scratch.len();
            self.perm_scratch.reserve(size as usize);
            for position in 0..size {
                let element = if kind == KIND_SET {
                    store.element_at(id, position)
                } else {
                    store.get_range_value(id, position)
                };
                let image = match self.permute(store, element, index) {
                    Ok(image) => image,
                    Err(bail) => {
                        self.perm_scratch.truncate(at);
                        return Err(bail);
                    }
                };
                is_moved |= image != element;
                self.perm_scratch.push(image);
            }
            let built = match (is_moved, kind) {
                (false, _) => Ok(id),
                (true, KIND_SET) => store.set_of_range(&self.perm_scratch[at..]),
                // TLC's permutation keeps the function's class.
                (true, _) if store.is_built_as_function(id) => {
                    let image = store.tuple_of(&self.perm_scratch[at..]);
                    Ok(store.mark_built_as_function(image))
                }
                (true, _) => Ok(store.tuple_of(&self.perm_scratch[at..])),
            };
            self.perm_scratch.truncate(at);
            built?
        } else if store.record_shape_id(id) != 0 && !store.has_unordered_strings() {
            let at = self.perm_scratch.len();
            self.perm_scratch.reserve(size as usize);
            for position in 0..size {
                let value = store.get_range_value(id, position);
                let image = match self.permute(store, value, index) {
                    Ok(image) => image,
                    Err(bail) => {
                        self.perm_scratch.truncate(at);
                        return Err(bail);
                    }
                };
                is_moved |= image != value;
                self.perm_scratch.push(image);
            }
            let built = if is_moved {
                store.record_with_values(id, &self.perm_scratch[at..])
            } else {
                id
            };
            self.perm_scratch.truncate(at);
            built
        } else {
            let at = self.perm_scratch.len();
            let count = size as usize;
            self.perm_scratch.resize(at + 2 * count, 0);
            let mut keys_moved = false;
            for position in 0..size {
                let key = store.get_key(id, position);
                let value = store.get_range_value(id, position);
                let key_image = match self.permute(store, key, index) {
                    Ok(image) => image,
                    Err(bail) => {
                        self.perm_scratch.truncate(at);
                        return Err(bail);
                    }
                };
                let value_image = match self.permute(store, value, index) {
                    Ok(image) => image,
                    Err(bail) => {
                        self.perm_scratch.truncate(at);
                        return Err(bail);
                    }
                };
                self.perm_scratch[at + position as usize] = key_image;
                self.perm_scratch[at + count + position as usize] = value_image;
                keys_moved |= key_image != key;
                is_moved |= key_image != key || value_image != value;
            }
            let built = if !is_moved {
                Ok(id)
            } else if !keys_moved
                && !store.has_unordered_strings()
                && !store.comparison_can_fail(id)
            {
                Ok(store.function_of_sorted(
                    &self.perm_scratch[at..at + count],
                    &self.perm_scratch[at + count..at + 2 * count],
                ))
            } else {
                store.function_of(
                    &self.perm_scratch[at..at + count],
                    &self.perm_scratch[at + count..at + 2 * count],
                )
            };
            self.perm_scratch.truncate(at);
            built?
        };
        self.remember(store, id, index, result);
        Ok(result)
    }

    fn mark(&mut self, store: &Store, id: Id) {
        if id as usize >= self.marks.len() {
            let capacity = (id as usize + 1).max(store.value_count()) * 2;
            self.marks.resize(capacity.max(1024), 0);
            self.positions.resize(capacity.max(1024), 0);
        }
        self.marks[id as usize] = self.stamp;
    }

    fn is_marked(&self, id: Id) -> bool {
        self.marks.get(id as usize) == Some(&self.stamp)
    }

    fn next_stamp(&mut self) {
        if self.stamp == u32::MAX {
            self.marks.fill(0);
            self.stamp = 0;
        }
        self.stamp += 1;
    }

    fn part(store: &mut Store, kind: u8, id: Id, position: u32) -> Id {
        if kind == KIND_SET {
            store.element_at(id, position)
        } else {
            store.get_key(id, position)
        }
    }

    fn compare_parts(
        &mut self,
        store: &mut Store,
        size: u32,
        smallest: Id,
        kind: u8,
    ) -> Outcome<i32> {
        self.next_stamp();
        for position in 0..size {
            let part = Self::part(store, kind, smallest, position);
            self.mark(store, part);
        }
        let mut least = NONE;
        for position in 0..size as usize {
            let part = self.parts[position];
            if !self.is_marked(part) && (least == NONE || store.compare(part, least)? < 0) {
                least = part;
            }
        }
        if least == NONE {
            return Ok(0);
        }
        self.next_stamp();
        for position in 0..size as usize {
            let part = self.parts[position];
            self.mark(store, part);
        }
        let mut position = 0;
        while self.is_marked(Self::part(store, kind, smallest, position)) {
            position += 1;
        }
        let other = Self::part(store, kind, smallest, position);
        store.compare(least, other)
    }

    fn compare_unbuilt_small_set(
        &mut self,
        store: &mut Store,
        id: Id,
        index: usize,
        smallest: Id,
        size: u32,
    ) -> Outcome<i32> {
        if size == 0 {
            return Ok(0);
        }
        if self.marked_smallest != smallest || self.marked_smallest_stamp != self.stamp {
            self.next_stamp();
            for position in 0..size {
                let element = store.element_at(smallest, position);
                self.mark(store, element);
                self.positions[element as usize] = position;
            }
            self.marked_smallest = smallest;
            self.marked_smallest_stamp = self.stamp;
        }
        let mut hit_mask: u64 = 0;
        let mut least_unmarked = NONE;
        for position in 0..size {
            let image = self.permute(store, store.element_at(id, position), index)?;
            if self.is_marked(image) {
                hit_mask |= 1u64 << self.positions[image as usize];
            } else if least_unmarked == NONE || store.compare(image, least_unmarked)? < 0 {
                least_unmarked = image;
            }
        }
        if least_unmarked == NONE {
            return Ok(0);
        }
        let first_missing = (!hit_mask).trailing_zeros();
        let other = store.element_at(smallest, first_missing);
        store.compare(least_unmarked, other)
    }

    fn compare_unbuilt(
        &mut self,
        store: &mut Store,
        id: Id,
        index: usize,
        smallest: Id,
    ) -> Outcome<i32> {
        let kind = store.kind_of(id);
        let size = store.size_of(id);
        if kind == KIND_SET && size <= 64 {
            return self.compare_unbuilt_small_set(store, id, index, smallest, size);
        }
        if kind == KIND_TUPLE {
            for position in 0..size {
                let image = self.permute(store, store.get_range_value(id, position), index)?;
                let comparison = store.compare(image, store.get_range_value(smallest, position))?;
                if comparison != 0 {
                    return Ok(comparison);
                }
            }
            return Ok(0);
        }
        if kind == KIND_FUNCTION && !store.has_unordered_strings() {
            let shape = store.record_shape_id(id);
            if shape != 0 && shape == store.record_shape_id(smallest) {
                for position in 0..size {
                    let image = self.permute(store, store.get_range_value(id, position), index)?;
                    let comparison =
                        store.compare(image, store.get_range_value(smallest, position))?;
                    if comparison != 0 {
                        return Ok(comparison);
                    }
                }
                return Ok(0);
            }
        }
        self.marked_smallest = NONE;
        self.parts.clear();
        for position in 0..size {
            let part = Self::part(store, kind, id, position);
            let image = self.permute(store, part, index)?;
            self.parts.push(image);
        }
        let comparison = self.compare_parts(store, size, smallest, kind)?;
        if comparison != 0 || kind == KIND_SET {
            return Ok(comparison);
        }
        for position in 0..size {
            let part = self.parts[position as usize];
            self.positions[part as usize] = position;
        }
        for position in 0..size {
            let key = store.get_key(smallest, position);
            let at = self.positions[key as usize];
            let image = self.permute(store, store.get_range_value(id, at), index)?;
            let comparison = store.compare(image, store.get_range_value(smallest, position))?;
            if comparison != 0 {
                return Ok(comparison);
            }
        }
        Ok(0)
    }

    fn compare_image(
        &mut self,
        store: &mut Store,
        id: Id,
        index: usize,
        smallest: Id,
    ) -> Outcome<i32> {
        let kind = store.kind_of(id);
        if kind < KIND_MODEL {
            return store.compare(id, smallest);
        }
        if kind != KIND_SET && kind != KIND_FUNCTION && kind != KIND_TUPLE {
            let image = self.permute(store, id, index)?;
            return store.compare(image, smallest);
        }
        let orbits = self.orbits_of(store, id);
        let Some(index) = self.canonical_perm(orbits, index) else {
            return store.compare(id, smallest);
        };
        if !self.is_type_preserving || self.images.get(id, index) != NONE {
            let image = self.permute(store, id, index)?;
            return store.compare(image, smallest);
        }
        let known = self.larger_than.get(id, index);
        if known == smallest {
            return Ok(1);
        }
        if known != NONE {
            let image = self.permute(store, id, index)?;
            return store.compare(image, smallest);
        }
        let comparison = self.compare_unbuilt(store, id, index, smallest)?;
        if comparison > 0 {
            self.larger_than
                .put(id, index, smallest, store.value_count());
        }
        if comparison == 0 {
            self.remember(store, id, index, smallest);
        }
        Ok(comparison)
    }

    fn intern_shape(&mut self, shape: Shape) -> u32 {
        if let Some(&index) = self.shape_indices.get(&shape) {
            return index;
        }
        let Ok(index) = u32::try_from(self.shapes.len()) else {
            return UNSAFE;
        };
        if index >= UNSAFE {
            return UNSAFE;
        }
        self.shapes.push(shape.clone());
        self.shape_indices.insert(shape, index);
        index
    }

    fn function_shape(&mut self, key: u32, value: u32) -> u32 {
        if key == UNSAFE || value == UNSAFE {
            return UNSAFE;
        }
        if let Shape::Untyped(SHAPE_INT) = self.shapes[key as usize] {
            return UNSAFE;
        }
        self.intern_shape(Shape::Function(key, value))
    }

    fn join(&mut self, left: u32, right: u32) -> u32 {
        if left == right || left == UNSAFE || right == UNSAFE {
            return if left == UNSAFE { left } else { right };
        }
        if left == SHAPE_ANY {
            return right;
        }
        if right == SHAPE_ANY {
            return left;
        }
        let key = join_key(left, right);
        if let Some(&cached) = self.shape_joins.get(&key) {
            return cached;
        }
        let result = self.join_uncached(left, right);
        self.shape_joins.insert(key, result);
        result
    }

    fn join_uncached(&mut self, left: u32, right: u32) -> u32 {
        let joined = match (&self.shapes[left as usize], &self.shapes[right as usize]) {
            (Shape::Any, _) => return right,
            (_, Shape::Any) => return left,
            (&Shape::Untyped(left), &Shape::Untyped(right)) => {
                Shape::Untyped(self.join(left, right))
            }
            (&Shape::Untyped(inner), _) => Shape::Untyped(self.join(inner, right)),
            (_, &Shape::Untyped(inner)) => Shape::Untyped(self.join(left, inner)),
            (Shape::EmptyFunction, Shape::Record(_) | Shape::Tuple(_) | Shape::Function(..)) => {
                return right;
            }
            (Shape::Record(_) | Shape::Tuple(_) | Shape::Function(..), Shape::EmptyFunction) => {
                return left;
            }
            (&Shape::Set(left), &Shape::Set(right)) => {
                let element = self.join(left, right);
                Shape::Set(element)
            }
            (&Shape::Function(left_key, left_value), &Shape::Function(right_key, right_value)) => {
                let key = self.join(left_key, right_key);
                let value = self.join(left_value, right_value);
                return self.function_shape(key, value);
            }
            (Shape::Tuple(positions), &Shape::Function(key, value))
            | (&Shape::Function(key, value), Shape::Tuple(positions)) => {
                let positions = positions.clone();
                let key = self.join(key, SHAPE_INT);
                let value = positions
                    .iter()
                    .fold(value, |value, &position| self.join(value, position));
                return self.function_shape(key, value);
            }
            (Shape::Tuple(left), Shape::Tuple(right)) => {
                let (left, right) = (left.clone(), right.clone());
                let length = left.len().max(right.len());
                let positions = (0..length)
                    .map(|at| match (left.get(at), right.get(at)) {
                        (Some(&left), Some(&right)) => self.join(left, right),
                        (Some(&only), None) | (None, Some(&only)) => only,
                        (None, None) => unreachable!("a position of neither tuple"),
                    })
                    .collect();
                Shape::Tuple(positions)
            }
            (Shape::Record(left), Shape::Record(right)) => {
                let mut fields = left.clone();
                for &(key, right) in &right.clone() {
                    match fields.binary_search_by_key(&key, |&(key, _)| key) {
                        Ok(at) => fields[at].1 = self.join(fields[at].1, right),
                        Err(at) => fields.insert(at, (key, right)),
                    }
                }
                Shape::Record(fields)
            }
            _ => return UNSAFE,
        };
        let is_unsafe = match &joined {
            Shape::Set(element) | Shape::Untyped(element) => *element == UNSAFE,
            Shape::Tuple(positions) => positions.contains(&UNSAFE),
            Shape::Record(fields) => fields.iter().any(|&(_, shape)| shape == UNSAFE),
            _ => false,
        };
        if is_unsafe {
            UNSAFE
        } else {
            self.intern_shape(joined)
        }
    }

    #[inline(always)]
    fn info_of(&mut self, store: &mut Store, id: Id) -> u32 {
        let kind = store.kind_of(id);
        if kind == KIND_BOOL {
            return pack_info(SHAPE_BOOL, 0);
        }
        if kind == KIND_INT {
            return pack_info(SHAPE_INT, 0);
        }
        if let Some(&known) = self.value_shapes.get(id as usize)
            && info_shape(known) != UNKNOWN
        {
            return known;
        }
        self.compute_info(store, id, kind)
    }

    #[cfg(test)]
    fn shape_of(&mut self, store: &mut Store, id: Id) -> u32 {
        info_shape(self.info_of(store, id))
    }

    #[inline(never)]
    fn compute_info(&mut self, store: &mut Store, id: Id, kind: u8) -> u32 {
        let size = store.size_of(id);
        let (shape, orbits) = match kind {
            KIND_BOOL => (SHAPE_BOOL, 0),
            KIND_INT => (SHAPE_INT, 0),
            KIND_STRING | KIND_MODEL if !store.is_text_ordered(id) => (UNSAFE, ORBIT_OVERFLOW),
            KIND_STRING => (SHAPE_STR, 0),
            KIND_MODEL => {
                let orbits = self.model_orbits.get(id as usize).copied().unwrap_or(0);
                let shape = match store.get_model_type(id) {
                    0 => self.intern_shape(Shape::Untyped(SHAPE_ANY)),
                    model_type => self.intern_shape(Shape::Model(model_type)),
                };
                (shape, orbits)
            }
            KIND_SET => {
                let mut element = SHAPE_ANY;
                let mut orbits = 0u8;
                for position in 0..size {
                    let info = self.info_of(store, store.element_at(id, position));
                    orbits |= info_orbits(info);
                    element = self.join(element, info_shape(info));
                    if element == UNSAFE {
                        break;
                    }
                }
                if element == UNSAFE {
                    (UNSAFE, ORBIT_OVERFLOW)
                } else {
                    (self.intern_shape(Shape::Set(element)), orbits)
                }
            }
            KIND_FUNCTION | KIND_TUPLE if size == 0 => (SHAPE_EMPTY_FUNCTION, 0),
            KIND_TUPLE => {
                let mut positions = Vec::with_capacity(size as usize);
                let mut is_unsafe = false;
                let mut orbits = 0u8;
                for position in 0..size {
                    let info = self.info_of(store, store.get_range_value(id, position));
                    orbits |= info_orbits(info);
                    let part = info_shape(info);
                    if part == UNSAFE {
                        is_unsafe = true;
                        break;
                    }
                    positions.push(part);
                }
                if is_unsafe {
                    (UNSAFE, ORBIT_OVERFLOW)
                } else {
                    (self.intern_shape(Shape::Tuple(positions)), orbits)
                }
            }
            KIND_FUNCTION if store.is_record(id) => {
                // Records of different keys compare by their keys, which must be ordered.
                let mut fields = Vec::with_capacity(size as usize);
                let mut is_unsafe = false;
                let mut orbits = 0u8;
                for position in 0..size {
                    let key = store.get_key(id, position);
                    let value = store.get_range_value(id, position);
                    let shape = if info_shape(self.info_of(store, key)) == UNSAFE {
                        UNSAFE
                    } else {
                        let value_info = self.info_of(store, value);
                        orbits |= info_orbits(value_info);
                        info_shape(value_info)
                    };
                    if shape == UNSAFE {
                        is_unsafe = true;
                        break;
                    }
                    fields.push((key, shape));
                }
                if is_unsafe {
                    (UNSAFE, ORBIT_OVERFLOW)
                } else {
                    fields.sort_unstable_by_key(|&(key, _)| key);
                    (self.intern_shape(Shape::Record(fields)), orbits)
                }
            }
            KIND_FUNCTION => {
                let (mut key, mut value) = (SHAPE_ANY, SHAPE_ANY);
                let mut orbits = 0u8;
                for position in 0..size {
                    let key_id = store.get_key(id, position);
                    let key_info = self.info_of(store, key_id);
                    orbits |= info_orbits(key_info);
                    key = self.join(key, info_shape(key_info));
                    let value_info = self.info_of(store, store.get_range_value(id, position));
                    orbits |= info_orbits(value_info);
                    value = self.join(value, info_shape(value_info));
                    if key == UNSAFE || value == UNSAFE {
                        break;
                    }
                }
                let shape = self.function_shape(key, value);
                if shape == UNSAFE {
                    (UNSAFE, ORBIT_OVERFLOW)
                } else {
                    (shape, orbits)
                }
            }
            _ => (UNSAFE, ORBIT_OVERFLOW),
        };
        let packed = pack_info(shape, orbits);
        if id as usize >= self.value_shapes.len() {
            let count = store.value_count();
            self.value_shapes
                .resize((count * 2).max(1024).max(id as usize + 1), UNKNOWN);
        }
        self.value_shapes[id as usize] = packed;
        packed
    }

    /// Replaces the state with its representative.
    pub fn canonicalize(&mut self, store: &mut Store, state: &mut [Id]) -> Outcome<()> {
        if !self.is_type_preserving
            || state
                .iter()
                .any(|&value| info_shape(self.info_of(store, value)) == UNSAFE)
        {
            return self.canonicalize_in_order(store, state);
        }
        let mut survivors = 0;
        for at in 0..self.order.len() {
            let variable = self.order[at];
            let members = &self.survivors[survivors as usize];
            if members == &[IDENTITY] {
                return Ok(());
            }
            if members.len() == 1 {
                let index = members[0] as usize - 1;
                let perm_mask = self.perm_orbits[index];
                for rest in at..self.order.len() {
                    let variable = self.order[rest];
                    let value = state[variable];
                    if self.orbits_of(store, value) & perm_mask != 0 {
                        state[variable] = self.permute(store, value, index)?;
                    }
                }
                return Ok(());
            }
            let value = state[variable];
            if self.orbits_of(store, value) == 0 {
                continue;
            }
            let key = step_key(value, survivors);
            let (image, left) = match self.steps.get(key) {
                Some(step) => step,
                None => {
                    let step = self.step(store, value, survivors)?;
                    self.steps.insert(key, step);
                    if self.bound != 0 && (value >= self.bound || step.0 >= self.bound) {
                        self.dirty_steps.push(key);
                    }
                    step
                }
            };
            state[variable] = image;
            survivors = left;
        }
        Ok(())
    }

    fn step(&mut self, store: &mut Store, id: Id, survivors: u32) -> Outcome<(Id, u32)> {
        let members = std::mem::take(&mut self.survivors[survivors as usize]);
        let least = self.least_image(store, id, &members);
        self.survivors[survivors as usize] = members;
        let least = least?;
        let left = match self.survivor_indices.get(&self.kept) {
            Some(&index) => index,
            None => {
                let index = self.survivors.len() as u32;
                self.survivors.push(self.kept.clone());
                self.survivor_indices.insert(self.kept.clone(), index);
                index
            }
        };
        Ok((least, left))
    }

    fn least_image(&mut self, store: &mut Store, id: Id, members: &[u32]) -> Outcome<Id> {
        self.kept.clear();
        let orbits = self.orbits_of(store, id);
        if orbits == 0 {
            self.kept.extend_from_slice(members);
            return Ok(id);
        }
        let mut least = NONE;
        if !self.orbit_actions.is_empty() && orbits < ORBIT_OVERFLOW && orbits.is_power_of_two() {
            let orbit = orbits.trailing_zeros() as usize;
            let action_count = self.orbit_reps[orbit].len();
            self.action_state.clear();
            self.action_state.resize(action_count, 0);
            let mut has_winner = false;
            for &member in members {
                let action = self.orbit_actions[orbit][member as usize];
                let state = self.action_state[action as usize];
                if state == 1 {
                    continue;
                }
                if state == 2 {
                    self.kept.push(member);
                    continue;
                }
                let comparison = if action == 0 {
                    if least == NONE {
                        least = id;
                        -1
                    } else {
                        let cmp = store.compare(id, least)?;
                        if cmp < 0 {
                            least = id;
                        }
                        cmp
                    }
                } else {
                    let rep_index = self.orbit_reps[orbit][action as usize];
                    if least == NONE {
                        least = self.permute(store, id, rep_index)?;
                        -1
                    } else {
                        let cmp = self.compare_image(store, id, rep_index, least)?;
                        if cmp < 0 {
                            least = self.permute(store, id, rep_index)?;
                        }
                        cmp
                    }
                };
                if comparison < 0 {
                    if has_winner {
                        for slot in &mut self.action_state {
                            if *slot == 2 {
                                *slot = 1;
                            }
                        }
                    }
                    self.action_state[action as usize] = 2;
                    has_winner = true;
                    self.kept.clear();
                    self.kept.push(member);
                } else if comparison == 0 {
                    self.action_state[action as usize] = 2;
                    self.kept.push(member);
                } else {
                    self.action_state[action as usize] = 1;
                }
            }
            return Ok(least);
        }
        for &member in members {
            if member == IDENTITY {
                least = id;
                self.kept.push(member);
                continue;
            }
            let index = member as usize - 1;
            if least == NONE {
                least = self.permute(store, id, index)?;
                self.kept.push(member);
                continue;
            }
            let comparison = self.compare_image(store, id, index, least)?;
            if comparison < 0 {
                least = self.permute(store, id, index)?;
                self.kept.clear();
            }
            if comparison <= 0 {
                self.kept.push(member);
            }
        }
        Ok(least)
    }

    // TLC's own search for the representative, permutation by permutation.
    fn canonicalize_in_order(&mut self, store: &mut Store, state: &mut [Id]) -> Outcome<()> {
        let mut smallest = std::mem::take(&mut self.smallest);
        smallest.copy_from_slice(state);
        for index in 0..self.permutations.len() {
            let mut comparison = 0;
            let mut at = 0;
            while at < self.order.len() && comparison == 0 {
                let variable = self.order[at];
                comparison =
                    match self.compare_image(store, state[variable], index, smallest[variable]) {
                        Ok(comparison) => comparison,
                        Err(bail) => {
                            self.smallest = smallest;
                            return Err(bail);
                        }
                    };
                at += 1;
            }
            if comparison >= 0 {
                continue;
            }
            for rest in at - 1..self.order.len() {
                let variable = self.order[rest];
                smallest[variable] = match self.permute(store, state[variable], index) {
                    Ok(image) => image,
                    Err(bail) => {
                        self.smallest = smallest;
                        return Err(bail);
                    }
                };
            }
        }
        state.copy_from_slice(&smallest);
        self.smallest = smallest;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn model(store: &mut Store, name: &str) -> Id {
        store.model(&name.encode_utf16().collect::<Vec<u16>>())
    }

    fn function(store: &mut Store, pairs: &[(&str, &str)]) -> Id {
        let keys: Vec<Id> = pairs.iter().map(|(key, _)| model(store, key)).collect();
        let images: Vec<Id> = pairs.iter().map(|(_, image)| model(store, image)).collect();
        store.function_of(&keys, &images).expect("a function")
    }

    #[test]
    fn closes_the_group_the_permutations_generate() {
        let mut store = Store::new();
        let swaps = [
            function(&mut store, &[("a", "b"), ("b", "a"), ("c", "c")]),
            function(&mut store, &[("a", "a"), ("b", "c"), ("c", "b")]),
            function(&mut store, &[("a", "a"), ("b", "b"), ("c", "c")]),
        ];
        let set = store.set_of(&swaps).expect("a set");
        let permutations = get_permutations(&mut store, set).expect("permutations");
        assert_eq!(permutations.len(), 3);
        assert_eq!(close_group(permutations).len(), 5);
    }

    #[test]
    fn closes_a_group_as_composing_every_pair_does() {
        fn compose(first: &HashMap<Id, Id>, second: &HashMap<Id, Id>) -> HashMap<Id, Id> {
            let ids = first.keys().chain(second.keys());
            ids.filter_map(|&id| {
                let image = first.get(&id).copied().unwrap_or(id);
                let image = second.get(&image).copied().unwrap_or(image);
                (image != id).then_some((id, image))
            })
            .collect()
        }
        fn close_by_pairs(permutations: Group) -> Group {
            let mut group = Group::new();
            for permutation in permutations {
                if !permutation.is_empty() && !group.contains(&permutation) {
                    group.push(permutation);
                }
            }
            let generators = group.clone();
            let mut start = 0;
            while start < group.len() {
                let end = group.len();
                for generator in &generators {
                    for index in start..end {
                        let composed = compose(generator, &group[index]);
                        if !composed.is_empty() && !group.contains(&composed) {
                            group.push(composed);
                        }
                    }
                }
                start = end;
            }
            group
        }
        // Every permutation of the ids, in the order a swap of each prefix gives.
        fn permutations(ids: &[Id]) -> Group {
            let mut images = vec![Vec::new()];
            for &id in ids {
                images = images
                    .iter()
                    .flat_map(|image: &Vec<Id>| {
                        (0..=image.len()).map(move |at| {
                            let mut image = image.clone();
                            image.insert(at, id);
                            image
                        })
                    })
                    .collect();
            }
            let moves = |image: Vec<Id>| {
                let pairs = ids.iter().copied().zip(image);
                pairs.filter(|(id, to)| id != to).collect()
            };
            images.into_iter().map(moves).collect()
        }

        let whole = permutations(&[10, 11, 12, 13]);
        assert_eq!(close_group(whole.clone()), close_by_pairs(whole.clone()));
        assert_eq!(close_group(whole.clone()).len(), 23);
        let mut union = whole.clone();
        union.extend(permutations(&[20, 21, 22]));
        assert_eq!(close_group(union.clone()), close_by_pairs(union.clone()));
        assert_eq!(close_group(union.clone()).len(), 24 * 6 - 1);
        assert!(close_group(vec![HashMap::new(); 2]).is_empty());

        let mut seed = 5_u64;
        let mut next = |bound: usize| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) as usize % bound
        };
        for round in 0..300 {
            let mut listed: Group = (0..1 + next(4))
                .map(|_| union[next(union.len())].clone())
                .collect();
            if round % 5 == 0 {
                // Functions that aren't permutations, which TLC composes too.
                listed.push(HashMap::from([(10 + next(4) as Id, 20)]));
            }
            assert_eq!(close_group(listed.clone()), close_by_pairs(listed));
        }
    }

    #[test]
    fn picks_the_representative_tlc_picks_permutation_by_permutation() {
        let mut store = Store::new();
        let replicas = ["r1", "r2", "r3"].map(|name| model(&mut store, name));
        let values = ["v1", "v2"].map(|name| model(&mut store, name));
        let generators = [
            function(&mut store, &[("r1", "r2"), ("r2", "r1"), ("r3", "r3")]),
            function(&mut store, &[("r1", "r1"), ("r2", "r3"), ("r3", "r2")]),
            function(&mut store, &[("v1", "v2"), ("v2", "v1")]),
        ];
        let set = store.set_of(&generators).expect("a set");
        let group = close_group(get_permutations(&mut store, set).expect("permutations"));
        assert_eq!(group.len(), 11);
        let mut canonicalizer = Canonicalizer::new(&store, group, vec![2, 0, 1]);
        let mut seed = 7_u64;
        let mut next = |bound: usize| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) as usize % bound
        };
        let mut representatives = HashSet::new();
        for _ in 0..2000 {
            let ballots: Vec<Id> = (0..3)
                .map(|_| store.int(next(3) as i64).expect("an int"))
                .collect();
            let ballots = store.function_of(&replicas, &ballots).expect("a function");
            let messages: Vec<Id> = (0..next(5))
                .map(|_| store.tuple_of(&[replicas[next(3)], values[next(2)]]))
                .collect();
            let messages = store.set_of(&messages).expect("a set");
            let chosen = [values[0], values[1], replicas[0]][next(3)];
            let state = [ballots, messages, chosen];
            let mut in_order = state;
            canonicalizer
                .canonicalize_in_order(&mut store, &mut in_order)
                .expect("a representative");
            let mut by_variable = state;
            canonicalizer
                .canonicalize(&mut store, &mut by_variable)
                .expect("a representative");
            assert_eq!(by_variable, in_order);
            // TLC keeps the least of the state's images, the identity's included, comparing
            // variable by variable in its order (`TLCStateMut#fingerPrint`).
            let order = [2, 0, 1];
            let mut images = vec![state];
            for index in 0..canonicalizer.permutations.len() {
                images.push(state.map(|value| {
                    canonicalizer
                        .permute(&mut store, value, index)
                        .expect("an image")
                }));
            }
            assert!(images.contains(&by_variable));
            for image in images {
                let comparison = order
                    .iter()
                    .map(|&variable| {
                        store
                            .compare(by_variable[variable], image[variable])
                            .expect("a comparison")
                    })
                    .find(|&comparison| comparison != 0)
                    .unwrap_or(0);
                assert!(comparison <= 0);
            }
            representatives.insert(in_order);
        }
        assert!(representatives.len() < 1000);
    }

    #[test]
    fn fails_where_tlc_fails_comparing_images() {
        let mut store = Store::new();
        let [a, b, c] = ["a", "b", "c"].map(|name| model(&mut store, name));
        let swaps = vec![
            HashMap::from([(a, b), (b, a)]),
            HashMap::from([(b, c), (c, b)]),
        ];
        let mut canonicalizer = Canonicalizer::new(&store, close_group(swaps), vec![0, 1]);
        // The first permutation leaves x as it is, so TLC compares the images of y, which hold
        // values at a key it can't compare: 1 and FALSE, say.
        let text = |name: &str| name.encode_utf16().collect::<Vec<u16>>();
        let one = store.int(1).expect("an int");
        let one_tuple = store.tuple_of(&[one]);
        let field = store.str(&text("f"));
        let record = store.function_of(&[field], &[one]).expect("a record");
        let incomparable = [
            (one, store.bool(false)),
            (store.str(&text("s")), one),
            (store.tuple_of(&[]), store.set_of(&[]).expect("a set")),
            (one_tuple, store.set_of(&[one]).expect("a set")),
            (
                record,
                store.function_of(&[a, b], &[one, one]).expect("a function"),
            ),
            (model(&mut store, "A_1"), one),
        ];
        for (first, second) in incomparable {
            let y = store
                .function_of(&[a, b, c], &[first, second, a])
                .expect("a function");
            let mut in_order = [c, y];
            assert!(
                canonicalizer
                    .canonicalize_in_order(&mut store, &mut in_order)
                    .is_err()
            );
            let mut state = [c, y];
            assert!(canonicalizer.canonicalize(&mut store, &mut state).is_err());
        }
    }

    #[test]
    fn joins_records_by_field_whatever_order_their_keys_were_made_in() {
        let mut store = Store::new();
        let text = |name: &str| name.encode_utf16().collect::<Vec<u16>>();
        let names = [text("f"), text("g"), text("h")];
        store.rank_strings(names.iter().map(Vec::as_slice));
        let [h, f, g] = ["h", "f", "g"].map(|name| store.str(&text(name)));
        let [a, b, c] = ["a", "b", "c"].map(|name| model(&mut store, name));
        let swaps = vec![
            HashMap::from([(a, b), (b, a)]),
            HashMap::from([(b, c), (c, b)]),
        ];
        let mut canonicalizer = Canonicalizer::new(&store, close_group(swaps), vec![0, 1]);
        let one = store.int(1).expect("an int");
        let records: Vec<Id> = [a, b, c]
            .into_iter()
            .zip([one, store.bool(false), a])
            .map(|(model, value)| {
                store
                    .function_of(&[f, g, h], &[model, value, one])
                    .expect("a record")
            })
            .collect();
        let messages = store.set_of(&records).expect("a set");
        let mut in_order = [c, messages];
        assert!(
            canonicalizer
                .canonicalize_in_order(&mut store, &mut in_order)
                .is_err()
        );
        let mut state = [c, messages];
        assert!(canonicalizer.canonicalize(&mut store, &mut state).is_err());
    }

    #[test]
    fn fails_where_tlc_fails_comparing_record_keys_ranked_late() {
        let mut store = Store::new();
        let [a, b, c] = ["a", "b", "c"].map(|name| model(&mut store, name));
        let swaps = vec![
            HashMap::from([(a, b), (b, a)]),
            HashMap::from([(b, c), (c, b)]),
        ];
        let mut canonicalizer = Canonicalizer::new(&store, close_group(swaps), vec![0, 1]);
        // Keys ranked after the order is frozen, as ToString's are, which TLC's order may not
        // follow: comparing records of different keys bails.
        store.freeze_string_order();
        let text = |name: &str| name.encode_utf16().collect::<Vec<u16>>();
        let [f, g] = ["f", "g"].map(|name| {
            store.rank_text(&text(name));
            store.str(&text(name))
        });
        let one = store.int(1).expect("an int");
        let records = [f, g].map(|key| store.function_of(&[key], &[one]).expect("a record"));
        let y = store
            .function_of(&[a, b, c], &[records[0], records[1], a])
            .expect("a function");
        let mut in_order = [c, y];
        assert!(
            canonicalizer
                .canonicalize_in_order(&mut store, &mut in_order)
                .is_err()
        );
        let mut state = [c, y];
        assert!(canonicalizer.canonicalize(&mut store, &mut state).is_err());
    }

    #[test]
    fn keeps_untyped_model_keys_from_mixing_with_other_keys() {
        // TLC compares a function with one over an interval by integer keys only
        // (`FcnRcdValue.compareOtherInterval`), failing at a model value, which the store's order
        // passes: functions whose keys could meet that way go to TLC's loop.
        let mut store = Store::new();
        let text: Vec<u16> = "s".encode_utf16().collect();
        store.rank_strings([text.as_slice()]);
        let [a, b, c] = ["a", "b", "c"].map(|name| model(&mut store, name));
        let typed = model(&mut store, "A_1");
        let swaps = vec![HashMap::from([(a, b), (b, a)])];
        let mut canonicalizer = Canonicalizer::new(&store, close_group(swaps), vec![0]);
        let [one, two] = [1, 2].map(|value| store.int(value).expect("an int"));
        let mixed = store
            .function_of(&[a, two], &[one, one])
            .expect("a function");
        let by_model = store.function_of(&[a], &[one]).expect("a function");
        let by_int = store.function_of(&[two], &[one]).expect("a function");
        let pair = store.tuple_of(&[one, two]);
        let ranging = store
            .function_of(&[a, b, c], &[by_model, by_int, a])
            .expect("a function");
        let of_models_and_tuples = store
            .function_of(&[a, b], &[by_model, pair])
            .expect("a function");
        for value in [mixed, ranging, of_models_and_tuples] {
            assert_eq!(canonicalizer.shape_of(&mut store, value), UNSAFE);
        }
        let text = store.str(&text);
        let by_text = store
            .function_of(&[a, text], &[one, one])
            .expect("a function");
        let of_text_and_tuples = store
            .function_of(&[a, b], &[by_text, pair])
            .expect("a function");
        assert_eq!(
            canonicalizer.shape_of(&mut store, of_text_and_tuples),
            UNSAFE
        );
        let of_tuples = store
            .function_of(&[a, b], &[by_int, pair])
            .expect("a function");
        for value in [by_text, of_tuples] {
            assert_ne!(canonicalizer.shape_of(&mut store, value), UNSAFE);
        }
        let by_models = store.function_of(&[a, b], &[one, two]).expect("a function");
        let by_any_models = store
            .function_of(&[a, typed], &[one, two])
            .expect("a function");
        let of_models = store.function_of(&[c], &[by_models]).expect("a function");
        for value in [by_models, by_any_models, of_models] {
            assert_ne!(canonicalizer.shape_of(&mut store, value), UNSAFE);
        }
    }

    fn mixed_value(
        store: &mut Store,
        next: &mut impl FnMut(usize) -> usize,
        depth: u32,
        kinds: usize,
    ) -> Option<Id> {
        let models = ["a", "b", "c"].map(|name| model(store, name));
        let text = |name: &str| name.encode_utf16().collect::<Vec<u16>>();
        let kind = next(if depth == 0 { 4 } else { kinds });
        let count = match kind {
            0 => return store.int(1 + next(2) as i64).ok(),
            1 => return Some(store.bool(next(2) == 0)),
            2 => return Some(store.str(&text(["s", "t", "u"][next(3)]))),
            3 => return Some(models[next(3)]),
            4 => next(4),
            5 => next(3),
            8..=10 => 1 + next(2),
            _ => 3,
        };
        let parts: Vec<Id> = (0..count)
            .map(|_| mixed_value(store, next, depth - 1, kinds))
            .collect::<Option<_>>()?;
        match kind {
            4 => store.set_of(&parts).ok(),
            5 => Some(store.tuple_of(&parts)),
            6 => store.function_of(&models, &parts).ok(),
            8..=10 => {
                let first = match kind {
                    8 => store.int(1 + next(2) as i64).ok()?,
                    _ => models[next(3)],
                };
                let second = match kind {
                    10 => store.str(&text(["f", "s"][next(2)])),
                    _ => store.int(3 - next(2) as i64).ok()?,
                };
                let keys = [first, second];
                if first == second {
                    return None;
                }
                store.function_of(&keys[..count], &parts).ok()
            }
            _ => {
                let keys = ["f", "g", "h"].map(|key| store.str(&text(key)));
                store.function_of(&keys, &parts).ok()
            }
        }
    }

    #[test]
    fn fails_or_not_as_tlc_does_on_values_of_mixed_kinds() {
        let mut store = Store::new();
        let text = |name: &str| name.encode_utf16().collect::<Vec<u16>>();
        store.rank_strings([text("f"), text("g"), text("h")].iter().map(Vec::as_slice));
        store.str(&text("h"));
        store.freeze_string_order();
        store.rank_text(&text("u"));
        let [a, b, c] = ["a", "b", "c"].map(|name| model(&mut store, name));
        let swaps = vec![
            HashMap::from([(a, b), (b, a)]),
            HashMap::from([(b, c), (c, b)]),
        ];
        let mut canonicalizer = Canonicalizer::new(&store, close_group(swaps), vec![1, 0]);
        let mut seed = 11_u64;
        let mut next = |bound: usize| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) as usize % bound
        };
        // Functions over integers, alone or beside a model value or a string, fail more often.
        for (kinds, rounds, share) in [(8, 5000, 1), (11, 20_000, 4)] {
            let (mut failures, mut successes) = (0, 0);
            for _ in 0..rounds {
                let (Some(first), Some(second)) = (
                    mixed_value(&mut store, &mut next, 2, kinds),
                    mixed_value(&mut store, &mut next, 2, kinds),
                ) else {
                    continue;
                };
                let mut in_order = [first, second];
                let expected = canonicalizer
                    .canonicalize_in_order(&mut store, &mut in_order)
                    .map(|()| in_order);
                let mut state = [first, second];
                let found = canonicalizer
                    .canonicalize(&mut store, &mut state)
                    .map(|()| state);
                assert_eq!(found.is_ok(), expected.is_ok());
                if let Ok(expected) = expected {
                    assert_eq!(found.ok(), Some(expected));
                    successes += 1;
                } else {
                    failures += 1;
                }
            }
            assert!(failures > 0 && share * successes > failures);
        }
    }

    #[test]
    fn leaves_a_value_that_isnt_a_set_of_permutations_to_the_interpreter() {
        let mut store = Store::new();
        let one = store.int(1).expect("an int");
        let a = model(&mut store, "a");
        let of_ints = store.function_of(&[one], &[a]).expect("a function");
        for value in [
            one,
            store.set_of(&[one]).expect("a set"),
            store.set_of(&[of_ints]).expect("a set"),
        ] {
            assert!(get_permutations(&mut store, value).is_err());
        }
    }

    #[test]
    fn forget_from_with_bound_preserves_multi_orbit_canonicalization() {
        use std::sync::Arc;

        let mut base = Store::new();
        let replicas = ["r1", "r2", "r3"].map(|name| model(&mut base, name));
        let values = ["v1", "v2"].map(|name| model(&mut base, name));
        let generators = [
            function(&mut base, &[("r1", "r2"), ("r2", "r1"), ("r3", "r3")]),
            function(&mut base, &[("r1", "r1"), ("r2", "r3"), ("r3", "r2")]),
            function(&mut base, &[("v1", "v2"), ("v2", "v1")]),
        ];
        let set = base.set_of(&generators).expect("a set");
        let group = close_group(get_permutations(&mut base, set).expect("permutations"));
        let mut canonicalizer = Canonicalizer::new(&base, group, vec![0, 1, 2]);
        let base_arc = Arc::new(base);
        let mut overlay = Store::overlay(base_arc.clone());
        let bound = base_arc.value_count() as Id;
        canonicalizer.set_bound(bound);

        let one = overlay.int(1).unwrap();
        let two = overlay.int(2).unwrap();
        for values_r in [[two, one, one], [one, two, two], [one, one, two]] {
            let fn_r = overlay.function_of(&replicas, &values_r).expect("fn");
            let pair = overlay.tuple_of(&[replicas[2], values[1]]);
            let msgs = overlay.set_of(&[pair]).expect("set");
            let state = [values[1], fn_r, msgs];
            let mut expected = state;
            canonicalizer
                .canonicalize_in_order(&mut overlay, &mut expected)
                .expect("in_order");
            let mut actual = state;
            canonicalizer
                .canonicalize(&mut overlay, &mut actual)
                .expect("canonicalize");
            assert_eq!(actual, expected);

            canonicalizer.forget_from(bound);
            canonicalizer.set_bound(bound);
            overlay.attach(base_arc.clone());
        }
    }

    #[test]
    fn symmetry_record_permutation_preserves_unordered_string_bail() {
        let utf16 = |s: &str| s.encode_utf16().collect::<Vec<u16>>();
        let mut store = Store::new();
        let m1 = model(&mut store, "m1");
        let m2 = model(&mut store, "m2");
        let generator = function(&mut store, &[("m1", "m2"), ("m2", "m1")]);
        let set = store.set_of(&[generator]).expect("set");
        let group = close_group(get_permutations(&mut store, set).expect("perms"));
        let mut canonicalizer = Canonicalizer::new(&store, group, vec![0]);

        let a = store.str(&utf16("a"));
        store.freeze_string_order();
        let b = store.str(&utf16("b"));
        store.rank_text(&utf16("b"));
        let shape = store.create_record_shape(&[a, b]);
        let rec = store.record_of(&shape, &[m2, m1]);
        let mut state = [rec];
        assert!(canonicalizer.canonicalize(&mut store, &mut state).is_err());
    }

    #[test]
    fn keeps_the_steps_a_map_keeps_through_inserts_removals_and_retains() {
        let mut steps = Steps::default();
        let mut expected: HashMap<u64, (Id, u32)> = HashMap::new();
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut random = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for round in 0..20_000u32 {
            let key = step_key((random() % 3_000) as Id, (random() % 4) as u32);
            match random() % 4 {
                0 => {
                    steps.remove(key);
                    expected.remove(&key);
                }
                _ => {
                    steps.insert(key, (round, round / 2));
                    expected.insert(key, (round, round / 2));
                }
            }
            if round % 5_000 == 4_999 {
                let bound = (random() % 3_000) as Id;
                steps.retain(|key, image| (key as Id) < bound && image < 15_000);
                expected.retain(|&key, &mut (image, _)| (key as Id) < bound && image < 15_000);
            }
        }
        assert_eq!(steps.len, expected.len());
        for id in 0..3_000 {
            for survivors in 0..4 {
                let key = step_key(id, survivors);
                assert_eq!(steps.get(key), expected.get(&key).copied());
            }
        }
    }
}
