//! The behavior graphs of a complete search built at once, where every answer the checker reads is
//! in the engine's tables: the checks read as programs over 64 states or steps at a time, the
//! tableau nodes of each state found with bit masks, and the graphs written on several threads.
//! The graphs are those adding the states one by one builds but for the numbers of their nodes,
//! which no search for a cycle reads.

use std::ops::Range;
use std::sync::Arc;

use super::{
    Behavior, Checker, NO_NODE, Orders, Shared, StepResults, UNWRITTEN, parallel, slot_order,
};
use crate::spill::Records;
use crate::tableau::{Kind, Solution, Tableau, TermId, Terms};
use crate::{Declined, Graph, Source, Verdict};

const LANES: usize = 64;

/// What is known of 64 lanes, and the value of those known.
type Bits = (u64, u64);

#[derive(Clone, Copy, PartialEq, Eq)]
enum At {
    Source,
    Real,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Leaf {
    State(u32, At),
    Action(u32),
}

/// A term in postfix order, as `read` evaluates it: a junction from left to right up to its first
/// operand that decides it or that is unknown.
#[derive(Clone, Copy)]
enum Op {
    Known(bool),
    Unknown,
    Leaf(u32),
    Action {
        answer: Option<u32>,
        enabled: Option<u32>,
    },
    Not,
    And(u32),
    Or(u32),
}

struct Programs<'t> {
    tables: &'t [Option<&'t [u8]>],
    leaves: Vec<Leaf>,
    ops: Vec<Op>,
    ends: Vec<usize>,
}

impl<'t> Programs<'t> {
    fn new(tables: &'t [Option<&'t [u8]>]) -> Self {
        Self {
            tables,
            leaves: Vec::new(),
            ops: Vec::new(),
            ends: vec![0],
        }
    }

    fn table(&self, atom: u32) -> Option<&'t [u8]> {
        self.tables.get(atom as usize).copied().flatten()
    }

    fn leaf(&mut self, leaf: Leaf) -> u32 {
        let position = self.leaves.iter().position(|&known| known == leaf);
        position.unwrap_or_else(|| {
            self.leaves.push(leaf);
            self.leaves.len() - 1
        }) as u32
    }

    fn state(&mut self, atom: u32, at: At) -> Option<u32> {
        self.table(atom).map(|_| self.leaf(Leaf::State(atom, at)))
    }

    fn compile(&mut self, terms: &Terms, term: TermId, at: At, is_stepped: bool) {
        let op = match terms.kind(term) {
            Kind::Boolean(value) => Op::Known(value),
            Kind::State(atom) | Kind::Enabled(atom) => {
                self.state(atom, at).map_or(Op::Unknown, Op::Leaf)
            }
            Kind::Action { atom, enabled } => Op::Action {
                answer: (is_stepped && self.table(atom).is_some())
                    .then(|| self.leaf(Leaf::Action(atom))),
                enabled: enabled.and_then(|enabled| self.state(enabled, at)),
            },
            Kind::Not => {
                self.compile(terms, terms.body(term), at, is_stepped);
                Op::Not
            }
            kind @ (Kind::And | Kind::Or) => {
                let operands = terms.children(term);
                for &operand in operands {
                    self.compile(terms, operand, at, is_stepped);
                }
                let count = operands.len() as u32;
                if kind == Kind::And {
                    Op::And(count)
                } else {
                    Op::Or(count)
                }
            }
            Kind::Next => {
                let at = if is_stepped { At::Real } else { at };
                return self.compile(terms, terms.body(term), at, false);
            }
            Kind::Always | Kind::Eventually => Op::Unknown,
        };
        self.ops.push(op);
    }

    fn add(&mut self, terms: &Terms, term: TermId, is_stepped: bool) {
        self.compile(terms, term, At::Source, is_stepped);
        self.ends.push(self.ops.len());
    }

    /// Whether every predicate holds, up to the first that doesn't, as a tableau node's
    /// consistency with a state reads them.
    fn add_all(&mut self, terms: &Terms, predicates: &[TermId]) {
        for &predicate in predicates {
            self.compile(terms, predicate, At::Source, false);
        }
        self.ops.push(Op::And(predicates.len() as u32));
        self.ends.push(self.ops.len());
    }

    fn leaves(&self, lanes: &Lanes, into: &mut Vec<Bits>) {
        into.clear();
        into.extend(self.leaves.iter().map(|&leaf| match leaf {
            Leaf::State(atom, at) => {
                let table = self.table(atom).unwrap_or_default();
                match (at, lanes.first_state) {
                    (_, Some(first)) => pack(table, first, lanes.count),
                    (At::Source, None) => broadcast(table, &lanes.sources),
                    (At::Real, None) => gather(table, &lanes.reals[..lanes.count]),
                }
            }
            Leaf::Action(atom) => pack(
                self.table(atom).unwrap_or_default(),
                lanes.first,
                lanes.count,
            ),
        }));
    }

    fn run(&self, program: usize, leaves: &[Bits], stack: &mut Vec<Bits>) -> Bits {
        stack.clear();
        for &op in &self.ops[self.ends[program]..self.ends[program + 1]] {
            let bits = match op {
                Op::Known(value) => (!0, if value { !0 } else { 0 }),
                Op::Unknown => (0, 0),
                Op::Leaf(leaf) => leaves[leaf as usize],
                Op::Action { answer, enabled } => {
                    let disabled = enabled.map_or(0, |leaf| {
                        let (known, value) = leaves[leaf as usize];
                        known & !value
                    });
                    let (known, value) = answer.map_or((0, 0), |leaf| leaves[leaf as usize]);
                    (disabled | known, !disabled & value)
                }
                Op::Not => {
                    let (known, value) = stack.pop().expect("an operand");
                    (known, known & !value)
                }
                Op::And(count) | Op::Or(count) => {
                    let is_and = matches!(op, Op::And(_));
                    let start = stack.len() - count as usize;
                    let (mut known, mut value) = (!0u64, if is_and { !0 } else { 0 });
                    for &(operand_known, operand_value) in &stack[start..] {
                        let (open, decided) = if is_and {
                            (known & value, known & !value)
                        } else {
                            (known & !value, known & value)
                        };
                        known = (open & operand_known) | decided;
                        value = if is_and {
                            open & operand_known & operand_value
                        } else {
                            decided | (open & operand_known & operand_value)
                        };
                    }
                    stack.truncate(start);
                    (known, value)
                }
            };
            stack.push(bits);
        }
        stack.pop().expect("a program's value")
    }
}

/// The states or steps a word of programs reads: from position `first`, `count` of them, and the
/// states they are of and those they reach: the states from `first_state` on where they are
/// contiguous, else the lanes of each state they are of and each state they reach.
struct Lanes {
    first: usize,
    count: usize,
    first_state: Option<usize>,
    sources: Vec<(u32, u64)>,
    reals: [u32; LANES],
}

impl Lanes {
    fn new() -> Self {
        Self {
            first: 0,
            count: 0,
            first_state: None,
            sources: Vec::new(),
            reals: [0; LANES],
        }
    }
}

fn broadcast(table: &[u8], sources: &[(u32, u64)]) -> Bits {
    let (mut known, mut value) = (0, 0);
    for &(state, lanes) in sources {
        match table.get(state as usize) {
            Some(0) => known |= lanes,
            Some(1) => {
                known |= lanes;
                value |= lanes;
            }
            _ => {}
        }
    }
    (known, value)
}

const UNKNOWN_BYTE: u8 = 2;
const BYTES_ONE: u64 = 0x0101_0101_0101_0101;
const BYTES_HIGH: u64 = 0x8080_8080_8080_8080;
const BYTES_LOW_SEVEN: u64 = 0x7f7f_7f7f_7f7f_7f7f;
// Moves bit 0 of byte j of a word of bytes 0 or 1 to bit 56 + j.
const GATHER_BYTES: u64 = 0x0102_0408_1020_4080;

/// The answers of 8 bytes, each 0 or 1 where known, as 8 bits each of known and value.
fn pack_eight(bytes: u64) -> (u64, u64) {
    let high = bytes & !BYTES_ONE;
    let nonzero = (((high & BYTES_LOW_SEVEN) + BYTES_LOW_SEVEN) | high) & BYTES_HIGH;
    let known = (!nonzero & BYTES_HIGH) >> 7;
    let value = known & bytes;
    (
        known.wrapping_mul(GATHER_BYTES) >> 56,
        value.wrapping_mul(GATHER_BYTES) >> 56,
    )
}

fn pack(table: &[u8], first: usize, count: usize) -> Bits {
    let answers = table.get(first..).unwrap_or_default();
    let answers = &answers[..count.min(answers.len())];
    let (mut known, mut value) = (0, 0);
    let (chunks, rest) = answers.as_chunks::<8>();
    for (at, chunk) in chunks.iter().enumerate() {
        let (chunk_known, chunk_value) = pack_eight(u64::from_le_bytes(*chunk));
        known |= chunk_known << (8 * at);
        value |= chunk_value << (8 * at);
    }
    let mut last = [UNKNOWN_BYTE; 8];
    last[..rest.len()].copy_from_slice(rest);
    let (rest_known, rest_value) = pack_eight(u64::from_le_bytes(last));
    let shift = 8 * chunks.len();
    if shift < 64 {
        known |= rest_known << shift;
        value |= rest_value << shift;
    }
    (known, value)
}

fn gather(table: &[u8], states: &[u32]) -> Bits {
    let (mut known, mut value) = (0, 0);
    for (lane, &state) in states.iter().enumerate() {
        let answer = table.get(state as usize).copied().unwrap_or(UNKNOWN_BYTE);
        known |= u64::from(answer < 2) << lane;
        value |= u64::from(answer == 1) << lane;
    }
    (known, value)
}

fn low_bits(count: usize) -> u64 {
    if count >= 64 { !0 } else { (1 << count) - 1 }
}

/// Transposes a 64 by 64 matrix of bits: bit j of word i becomes bit i of word j.
fn transpose(words: &mut [u64; LANES]) {
    let mut width = 32;
    let mut mask: u64 = 0x0000_0000_ffff_ffff;
    while width != 0 {
        for at in (0..LANES).filter(|at| at & width == 0) {
            let swapped = ((words[at] >> width) ^ words[at | width]) & mask;
            words[at] ^= swapped << width;
            words[at | width] ^= swapped;
        }
        width >>= 1;
        mask ^= mask << width;
    }
}

/// Writes each lane's values of the checks, `columns` by check, as a row of `stride` bits from
/// bit 0 of `rows`.
fn write_rows(columns: &[u64], stride: usize, rows: &mut [u64]) {
    if let ([column], 1) = (columns, stride) {
        rows[0] |= column;
        return;
    }
    if columns.len() <= 8 {
        for lane in 0..LANES {
            let row = columns.iter().enumerate().fold(0, |row, (check, &column)| {
                row | (column >> lane & 1) << check
            });
            let (word, shift) = StepResults::bit_position(stride, lane, 0);
            rows[word] |= row << shift;
        }
        return;
    }
    let mut block = [0u64; LANES];
    for (first, chunk) in columns.chunks(LANES).enumerate() {
        block[..chunk.len()].copy_from_slice(chunk);
        block[chunk.len()..].fill(0);
        transpose(&mut block);
        if stride >= 64 {
            let words = stride / 64;
            for (lane, &row) in block.iter().enumerate() {
                rows[lane * words + first] = row;
            }
        } else {
            for (lane, &row) in block.iter().enumerate() {
                let (word, shift) = StepResults::bit_position(stride, lane, 0);
                rows[word] |= row << shift;
            }
        }
    }
}

/// The results of the checks of the actions on every step and stuttering step, by their position
/// as `Graph::position` places them, read as `read` does: none where one is unknown on a step that
/// adding the states one by one checks.
fn step_rows(
    terms: &Terms,
    checks: &[TermId],
    graph: &Graph<'_>,
    tables: &[Option<&[u8]>],
    threads: usize,
) -> Option<StepResults> {
    let mut programs = Programs::new(tables);
    for &check in checks {
        programs.add(terms, check, true);
    }
    let mut steps = StepResults::new(checks.len());
    let stride = steps.stride;
    let (edges, expanded) = (graph.edges.len(), graph.expanded());
    let total = edges.checked_add(graph.count())?;
    let final_len = StepResults::words_len(total, stride)?;
    let last_edge = graph.edge_offsets[expanded] as usize;
    let offsets = &graph.edge_offsets[..=expanded];
    let programs = &programs;
    let words = total.div_ceil(LANES);
    let allocated = words.checked_mul(stride)?;
    let mut values = vec![0u64; allocated];
    if !checks.is_empty() && words > 0 {
        let ranges = parallel::even(words, threads);
        let mut rest = values.as_mut_slice();
        let mut slices = Vec::with_capacity(ranges.len());
        for range in ranges {
            let (head, tail) = rest.split_at_mut(range.len() * stride);
            slices.push((range, head));
            rest = tail;
        }
        let ok = parallel::each(slices, |(range, rows)| {
            let (mut leaves, mut stack) = (Vec::new(), Vec::new());
            let mut columns = vec![0u64; checks.len()];
            let mut lanes = Lanes::new();
            let first = range.start * LANES;
            let mut state = offsets.partition_point(|&offset| offset as usize <= first) - 1;
            for (at, word) in range.enumerate() {
                lanes.first = word * LANES;
                lanes.count = LANES.min(total - lanes.first);
                let mut needed = 0u64;
                lanes.sources.clear();
                lanes.first_state = (lanes.first >= edges).then(|| lanes.first - edges);
                for lane in 0..lanes.count {
                    let position = lanes.first + lane;
                    let (source, real, is_needed) = if position < last_edge {
                        while offsets[state + 1] as usize <= position {
                            state += 1;
                        }
                        let target = graph.edges[position];
                        (state as u32, target, target as usize != state)
                    } else if position < edges {
                        (0, 0, false)
                    } else {
                        let state = position - edges;
                        (state as u32, state as u32, state < expanded)
                    };
                    match lanes.sources.last_mut() {
                        Some((last, mask)) if *last == source => *mask |= 1 << lane,
                        _ => lanes.sources.push((source, 1 << lane)),
                    }
                    lanes.reals[lane] = real;
                    needed |= u64::from(is_needed) << lane;
                }
                programs.leaves(&lanes, &mut leaves);
                for (check, column) in columns.iter_mut().enumerate() {
                    let (known, value) = programs.run(check, &leaves, &mut stack);
                    if known & needed != needed {
                        return false;
                    }
                    *column = value & known;
                }
                write_rows(&columns, stride, &mut rows[at * stride..(at + 1) * stride]);
            }
            true
        });
        if ok.into_iter().any(|done| !done) {
            return None;
        }
    }
    values.truncate(final_len);
    steps.count = total;
    steps.values = values;
    Some(steps)
}

/// A bit mask of a tableau's nodes for each state, each as narrow as the tableau allows.
enum Masks {
    Eight(Vec<u8>),
    Sixteen(Vec<u16>),
    ThirtyTwo(Vec<u32>),
    SixtyFour(Vec<u64>),
}

impl Masks {
    fn new(nodes: usize, count: usize) -> Masks {
        match nodes {
            0..=8 => Masks::Eight(vec![0; count]),
            9..=16 => Masks::Sixteen(vec![0; count]),
            17..=32 => Masks::ThirtyTwo(vec![0; count]),
            _ => Masks::SixtyFour(vec![0; count]),
        }
    }

    fn len(&self) -> usize {
        match self {
            Masks::Eight(masks) => masks.len(),
            Masks::Sixteen(masks) => masks.len(),
            Masks::ThirtyTwo(masks) => masks.len(),
            Masks::SixtyFour(masks) => masks.len(),
        }
    }

    fn get(&self, state: usize) -> u64 {
        match self {
            Masks::Eight(masks) => u64::from(masks[state]),
            Masks::Sixteen(masks) => u64::from(masks[state]),
            Masks::ThirtyTwo(masks) => u64::from(masks[state]),
            Masks::SixtyFour(masks) => masks[state],
        }
    }

    /// Sets the state's mask, of no nodes past the width.
    fn set(&mut self, state: usize, mask: u64) {
        match self {
            Masks::Eight(masks) => masks[state] = mask as u8,
            Masks::Sixteen(masks) => masks[state] = mask as u16,
            Masks::ThirtyTwo(masks) => masks[state] = mask as u32,
            Masks::SixtyFour(masks) => masks[state] = mask,
        }
    }

    fn append(&mut self, other: Masks) {
        match (self, other) {
            (Masks::Eight(masks), Masks::Eight(other)) => masks.extend(other),
            (Masks::Sixteen(masks), Masks::Sixteen(other)) => masks.extend(other),
            (Masks::ThirtyTwo(masks), Masks::ThirtyTwo(other)) => masks.extend(other),
            (Masks::SixtyFour(masks), Masks::SixtyFour(other)) => masks.extend(other),
            _ => unreachable!("masks of one width"),
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn nodes(&self) -> usize {
        (0..self.len())
            .map(|state| self.get(state).count_ones() as usize)
            .sum()
    }
}

fn width(solution: &Solution) -> usize {
    solution
        .tableau
        .as_ref()
        .map_or(0, |tableau| tableau.nodes.len())
}

/// A solution's state checks on each state, a byte each, and each state's consistency with its
/// tableau's nodes, a bit each.
struct Reads {
    results: Vec<u8>,
    rows: Masks,
}

/// The reads of each solution, none where one is unknown that adding the states one by one reads.
fn state_reads(
    terms: &Terms,
    solutions: &[Solution],
    graph: &Graph<'_>,
    tables: &[Option<&[u8]>],
    threads: usize,
) -> Option<Vec<Reads>> {
    let mut programs = Programs::new(tables);
    for solution in solutions {
        for &check in &solution.state_checks {
            programs.add(terms, check, false);
        }
        for node in solution.tableau.iter().flat_map(|tableau| &tableau.nodes) {
            programs.add_all(terms, &node.state_predicates);
        }
    }
    let (count, expanded) = (graph.count(), graph.expanded());
    let programs = &programs;
    let parts = parallel::run(&parallel::even(count.div_ceil(LANES), threads), |range| {
        let states = range.start * LANES..(range.end * LANES).min(count);
        let mut reads: Vec<Reads> = solutions
            .iter()
            .map(|solution| Reads {
                results: vec![0; states.len() * solution.state_checks.len()],
                rows: Masks::new(width(solution), states.len()),
            })
            .collect();
        let (mut leaves, mut stack) = (Vec::new(), Vec::new());
        let mut lanes = Lanes::new();
        let mut columns = [0u64; LANES];
        for word in range {
            lanes.first = word * LANES;
            lanes.count = LANES.min(count - lanes.first);
            lanes.first_state = Some(lanes.first);
            let at = lanes.first - states.start;
            let all = low_bits(lanes.count);
            let checked = low_bits(expanded.saturating_sub(lanes.first).min(lanes.count));
            programs.leaves(&lanes, &mut leaves);
            let mut program = 0;
            for (solution, reads) in solutions.iter().zip(&mut reads) {
                let checks = solution.state_checks.len();
                for check in 0..checks {
                    let (known, value) = programs.run(program, &leaves, &mut stack);
                    program += 1;
                    if known & checked != checked {
                        return None;
                    }
                    for lane in 0..lanes.count {
                        reads.results[(at + lane) * checks + check] = (value >> lane & 1) as u8;
                    }
                }
                let Some(tableau) = &solution.tableau else {
                    continue;
                };
                for column in &mut columns[..tableau.nodes.len()] {
                    let (known, value) = programs.run(program, &leaves, &mut stack);
                    program += 1;
                    if known & all != all {
                        return None;
                    }
                    *column = value & known;
                }
                columns[tableau.nodes.len()..].fill(0);
                transpose(&mut columns);
                for (lane, &row) in columns[..lanes.count].iter().enumerate() {
                    reads.rows.set(at + lane, row);
                }
            }
        }
        Some(reads)
    });
    let mut all: Vec<Reads> = solutions
        .iter()
        .map(|solution| Reads {
            results: Vec::new(),
            rows: Masks::new(width(solution), 0),
        })
        .collect();
    for part in parts {
        for (all, part) in all.iter_mut().zip(part?) {
            all.results.extend(part.results);
            all.rows.append(part.rows);
        }
    }
    Some(all)
}

/// Where TLC's SetOfStates grows the capacity of the successor sets of the states as it adds them:
/// from each state on, the multiplier. A set grows where it has as many distinct steps as half its
/// capacity, which no state with fewer steps can have.
fn capacity_changes(graph: &Graph<'_>) -> Vec<(usize, usize)> {
    let mut changes = vec![(0, 1)];
    let mut multiplier = 1;
    let (mut entries, mut slots, mut order) = (Vec::new(), Vec::new(), Vec::new());
    for state in 0..graph.expanded() {
        let half = (super::SUCCESSOR_CAPACITY * multiplier) >> 1;
        let targets = graph.targets(state);
        if targets.len() < half {
            continue;
        }
        let distinct = if targets.len() <= 32 {
            (0..targets.len())
                .filter(|&at| !targets[..at].contains(&targets[at]))
                .count()
        } else {
            entries.clear();
            entries.extend(targets.iter().map(|&target| (target, target)));
            slot_order(&entries, graph.fingerprints, 1, &mut slots, &mut order);
            order.len()
        };
        if distinct >= half {
            multiplier += 1;
            changes.push((state + 1, multiplier));
        }
    }
    changes
}

impl Graph<'_> {
    fn targets(&self, state: usize) -> &[u32] {
        &self.edges[self.edge_offsets[state] as usize..self.edge_offsets[state + 1] as usize]
    }
}

/// The successor sets of states in TLC's order, as `Checker::successor_set` has them.
struct Successors<'g> {
    graph: &'g Graph<'g>,
    changes: &'g [(usize, usize)],
    entries: Vec<(u32, u32)>,
    slots: Vec<u32>,
    order: Vec<u32>,
}

impl<'g> Successors<'g> {
    fn new(graph: &'g Graph<'g>, changes: &'g [(usize, usize)]) -> Self {
        Self {
            graph,
            changes,
            entries: Vec::new(),
            slots: Vec::new(),
            order: Vec::new(),
        }
    }

    /// The steps from the state: each step's target and the position of its results.
    fn of(&mut self, state: usize, steps: &mut Vec<(u32, u32)>) {
        let graph = self.graph;
        let start = graph.edge_offsets[state] as usize;
        let targets = graph.targets(state);
        self.entries.clear();
        self.entries
            .extend(targets.iter().map(|&target| (target, target)));
        self.entries.push((state as u32, state as u32));
        let change = self.changes.partition_point(|&(at, _)| at <= state) - 1;
        let multiplier = self.changes[change].1;
        slot_order(
            &self.entries,
            graph.fingerprints,
            multiplier,
            &mut self.slots,
            &mut self.order,
        );
        let stutter = (
            state as u32,
            u32::try_from(graph.edges.len() + state).expect("stutter row fits in u32"),
        );
        steps.clear();
        steps.extend(self.order.iter().map(|&position| {
            let position = position as usize;
            match targets.get(position) {
                Some(&target) if target as usize != state => (target, (start + position) as u32),
                _ => stutter,
            }
        }));
    }
}

/// The tableau nodes of each state, by bit, and those of them TLC adds once it expanded the state,
/// which it expands late (`TableauLiveChecker#addNextState`), as adding the states one by one finds
/// them; with as many edges as the graph may have, at most.
struct Product {
    present: Masks,
    late: Masks,
    bound: usize,
}

fn simulate(graph: &Graph<'_>, rows: &Masks, tableau: &Tableau) -> Product {
    let (count, expanded) = (graph.count(), graph.expanded());
    let successors: Vec<u64> = tableau
        .nodes
        .iter()
        .map(|node| {
            node.successors
                .iter()
                .fold(0, |mask, &next| mask | 1 << next)
        })
        .collect();
    let nodes = tableau.nodes.len();
    let mut product = Product {
        present: Masks::new(nodes, count),
        late: Masks::new(nodes, count),
        bound: 0,
    };
    let initial = low_bits(tableau.initial_count);
    for (state, &parent) in graph.parents.iter().enumerate() {
        if parent == -1 {
            let present = product.present.get(state);
            product
                .present
                .set(state, present | rows.get(state) & initial);
        }
    }
    let mut pending: Vec<(u32, u64)> = Vec::new();
    for state in 0..expanded {
        let mut normal = product.present.get(state);
        while normal != 0 {
            let node = normal.trailing_zeros() as usize;
            normal &= normal - 1;
            for &target in graph.targets(state).iter().chain([&(state as u32)]) {
                product.reach(rows, &mut pending, state, target, successors[node]);
            }
        }
        while let Some((late, mut nodes)) = pending.pop() {
            while nodes != 0 {
                let node = nodes.trailing_zeros() as usize;
                nodes &= nodes - 1;
                product.reach(rows, &mut pending, state, late, successors[node]);
                for &target in graph.targets(late as usize) {
                    product.reach(rows, &mut pending, state, target, successors[node]);
                }
            }
        }
    }
    product
}

impl Product {
    /// Records the nodes of the target consistent with it, of those a step reaches: those new to
    /// a state already done are pending, to expand late.
    fn reach(
        &mut self,
        rows: &Masks,
        pending: &mut Vec<(u32, u64)>,
        done: usize,
        target: u32,
        nodes: u64,
    ) {
        let index = target as usize;
        let nodes = nodes & rows.get(index);
        self.bound += nodes.count_ones() as usize;
        let present = self.present.get(index);
        let new = nodes & !present;
        if new == 0 {
            return;
        }
        self.present.set(index, present | new);
        if index <= done {
            self.late.set(index, self.late.get(index) | new);
            pending.push((target, new));
        }
    }
}

/// A behavior graph as adding the states one by one writes it.
struct Built {
    nodes: Vec<[u32; 2]>,
    starts: Vec<usize>,
    counts: Vec<u32>,
    edges: Vec<[u32; 2]>,
    initial: Vec<u32>,
    size: usize,
}

/// Writes the nodes and edges of the states of a range in place, into its part of a graph's.
struct Writer<'a> {
    nodes: &'a mut [[u32; 2]],
    starts: &'a mut [usize],
    counts: &'a mut [u32],
    edges: &'a mut [[u32; 2]],
    edge_base: usize,
    node: usize,
    edge: usize,
    is_overrun: bool,
}

impl Writer<'_> {
    fn node(&mut self, record: [u32; 2]) {
        match self.nodes.get_mut(self.node) {
            Some(node) => *node = record,
            None => self.is_overrun = true,
        }
    }

    /// Adds an edge to the node of the target unless the node's edges from `from` on have one.
    fn edge(&mut self, from: usize, target: u32, row: u32) {
        if self.edges[from..self.edge]
            .iter()
            .any(|&[next, _]| next == target)
        {
            return;
        }
        match self.edges.get_mut(self.edge) {
            Some(edge) => {
                *edge = [target, row];
                self.edge += 1;
            }
            None => self.is_overrun = true,
        }
    }

    fn write(&mut self, begin: usize, is_written: bool) {
        if self.node >= self.starts.len() {
            self.is_overrun = true;
            return;
        }
        if is_written {
            self.starts[self.node] = self.edge_base + begin;
            self.counts[self.node] = (self.edge - begin) as u32;
        } else {
            self.starts[self.node] = UNWRITTEN;
            self.counts[self.node] = 0;
        }
        self.node += 1;
    }

    fn is_complete(&self) -> bool {
        !self.is_overrun && self.node == self.nodes.len() && self.edge == self.edges.len()
    }
}

/// The distinct states the steps from a state reach, the state itself first, as its successor set
/// has them.
fn reached(graph: &Graph<'_>, state: usize, into: &mut Vec<u32>) {
    into.clear();
    into.push(state as u32);
    let targets = graph.targets(state);
    if targets.len() <= 32 {
        for &target in targets {
            if !into.contains(&target) {
                into.push(target);
            }
        }
    } else {
        into.extend_from_slice(targets);
        into.sort_unstable();
        into.dedup();
    }
}

/// How a behavior graph is written: with a tableau, its nodes by the dense numbers of the nodes of
/// each state; without one, a node for each state.
enum Plan<'p> {
    Tableau {
        tableau: &'p Tableau,
        rows: &'p Masks,
        product: &'p Product,
        bases: Vec<u32>,
    },
    Plain {
        nodes: usize,
    },
}

impl Plan<'_> {
    fn tableau<'p>(
        rows: &'p Masks,
        tableau: &'p Tableau,
        product: &'p Product,
        threads: usize,
    ) -> Option<Plan<'p>> {
        let present = &product.present;
        let ranges = parallel::even(present.len(), threads);
        let totals = parallel::run(&ranges, |range| {
            range
                .map(|state| u64::from(present.get(state).count_ones()))
                .sum::<u64>()
        });
        let total: u64 = totals.iter().sum();
        if total >= u64::from(NO_NODE) {
            return None;
        }
        let mut firsts = Vec::with_capacity(totals.len());
        totals.iter().fold(0u64, |first, &count| {
            firsts.push(first as u32);
            first + count
        });
        let parts: Vec<(Range<usize>, u32)> = ranges.into_iter().zip(firsts).collect();
        let mut bases: Vec<u32> = parallel::each(parts, |(range, first)| {
            let mut base = first;
            range
                .map(|state| {
                    let at = base;
                    base += present.get(state).count_ones();
                    at
                })
                .collect::<Vec<u32>>()
        })
        .concat();
        bases.push(total as u32);
        Some(Plan::Tableau {
            tableau,
            rows,
            product,
            bases,
        })
    }

    fn id(bases: &[u32], present: &Masks, state: u32, node: u32) -> u32 {
        bases[state as usize] + (present.get(state as usize) & low_bits(node as usize)).count_ones()
    }

    fn has_nodes(&self, state: usize) -> bool {
        match self {
            Plan::Tableau { product, .. } => product.present.get(state) != 0,
            Plan::Plain { nodes } => state < *nodes,
        }
    }

    /// The nodes and edges of the state, the distinct states its steps reach given.
    fn size_at(&self, state: usize, expanded: usize, reached: &[u32]) -> (usize, usize) {
        match self {
            Plan::Plain { nodes } => (
                usize::from(state < *nodes),
                if state < expanded { reached.len() } else { 0 },
            ),
            Plan::Tableau {
                tableau,
                rows,
                product,
                ..
            } => {
                let present = product.present.get(state);
                let node_count = present.count_ones() as usize;
                if present == 0 || state >= expanded {
                    return (node_count, 0);
                }
                let mut edges = 0;
                let mut nodes = present;
                while nodes != 0 {
                    let node = nodes.trailing_zeros() as usize;
                    nodes &= nodes - 1;
                    let next = tableau.nodes[node]
                        .successors
                        .iter()
                        .fold(0u64, |mask, &next| mask | 1 << next);
                    edges += reached
                        .iter()
                        .map(|&target| (next & rows.get(target as usize)).count_ones() as usize)
                        .sum::<usize>();
                }
                (node_count, edges)
            }
        }
    }

    fn is_ordered(&self, state: usize, expanded: usize) -> bool {
        state < expanded
            && match self {
                Plan::Tableau { product, .. } => {
                    product.present.get(state) & !product.late.get(state) != 0
                }
                Plan::Plain { .. } => true,
            }
    }

    /// Writes the nodes of the state, the steps from it in TLC's order where it has any.
    fn write(&self, graph: &Graph<'_>, state: usize, steps: &[(u32, u32)], built: &mut Writer<'_>) {
        let expanded = graph.expanded();
        let (tableau, rows, product, bases) = match self {
            Plan::Plain { nodes } => {
                if state < *nodes {
                    built.node([state as u32, NO_NODE]);
                    let begin = built.edge;
                    if state < expanded {
                        for &(target, row) in steps {
                            built.edge(built.edge, target, row);
                        }
                    }
                    built.write(begin, state < expanded);
                }
                return;
            }
            Plan::Tableau {
                tableau,
                rows,
                product,
                bases,
            } => (tableau, rows, product, bases),
        };
        let present = &product.present;
        let id = |state: u32, node: u32| Self::id(bases, present, state, node);
        let stutter_row =
            u32::try_from(graph.edges.len() + state).expect("stutter row fits in u32");
        let mut nodes = present.get(state);
        let late = if state < expanded {
            product.late.get(state)
        } else {
            0
        };
        while nodes != 0 {
            let node = nodes.trailing_zeros();
            nodes &= nodes - 1;
            built.node([state as u32, node]);
            let next_nodes = &tableau.nodes[node as usize].successors;
            let begin = built.edge;
            if state >= expanded {
                built.write(begin, false);
            } else if late >> node & 1 == 0 {
                for &(target, row) in steps {
                    let from = built.edge;
                    let consistent = rows.get(target as usize);
                    for &next in next_nodes {
                        if consistent >> next & 1 == 1 {
                            built.edge(from, id(target, next), row);
                        }
                    }
                }
                built.write(begin, true);
            } else {
                let consistent = rows.get(state);
                for &next in next_nodes {
                    if consistent >> next & 1 == 1 {
                        built.edge(begin, id(state as u32, next), stutter_row);
                    }
                }
                let start = graph.edge_offsets[state] as usize;
                for (edge, &target) in graph.targets(state).iter().enumerate() {
                    let row = if target as usize == state {
                        stutter_row
                    } else {
                        (start + edge) as u32
                    };
                    let consistent = rows.get(target as usize);
                    for &next in next_nodes {
                        if consistent >> next & 1 == 1 {
                            built.edge(begin, id(target, next), row);
                        }
                    }
                }
                built.write(begin, built.edge > begin);
            }
        }
    }

    /// The initial nodes, in TLC's order, and TLC's count of the graph's states.
    fn finish(&self, graph: &Graph<'_>, initial_states: &[u32]) -> (Vec<u32>, usize) {
        let (count, expanded) = (graph.count(), graph.expanded());
        let initial_states = initial_states.iter().map(|&state| state as usize);
        match self {
            Plan::Plain { .. } => (initial_states.map(|state| state as u32).collect(), expanded),
            Plan::Tableau {
                tableau,
                rows,
                product,
                bases,
            } => {
                let mut initial = Vec::new();
                for state in initial_states {
                    let mut nodes = rows.get(state) & low_bits(tableau.initial_count);
                    while nodes != 0 {
                        let node = nodes.trailing_zeros();
                        initial.push(Self::id(bases, &product.present, state as u32, node));
                        nodes &= nodes - 1;
                    }
                }
                let size = expanded
                    + (expanded..count)
                        .filter(|&state| product.present.get(state) != 0)
                        .count();
                (initial, size)
            }
        }
    }
}

/// The behavior graphs of the plans, written on up to `threads` threads into place, each state's
/// steps put in TLC's order once for them all: none where a range writes other than it counted.
fn build(
    graph: &Graph<'_>,
    plans: &[Plan<'_>],
    changes: &[(usize, usize)],
    threads: usize,
) -> Option<Vec<Built>> {
    let (count, expanded) = (graph.count(), graph.expanded());
    let weight = |state: usize| {
        let steps = if state < expanded {
            graph.targets(state).len() + 1
        } else {
            0
        };
        plans
            .iter()
            .map(|plan| match plan {
                Plan::Tableau { product, .. } => product.present.get(state).count_ones() as usize,
                Plan::Plain { .. } => 1,
            })
            .sum::<usize>()
            * (steps + 1)
    };
    let ranges = if threads > 1 {
        let chunks = parallel::even(count, threads * 16);
        let weights = parallel::run(&parallel::even(chunks.len(), threads), |range| {
            chunks[range]
                .iter()
                .map(|chunk| chunk.clone().map(weight).sum::<usize>())
                .collect::<Vec<_>>()
        })
        .concat();
        parallel::split(chunks.len(), threads, |chunk| weights[chunk])
            .into_iter()
            .map(|range| chunks[range.start].start..chunks[range.end - 1].end)
            .collect()
    } else {
        parallel::even(count, 1)
    };
    let sizes: Vec<Vec<(usize, usize)>> = parallel::run(&ranges, |range| {
        let mut sizes = vec![(0, 0); plans.len()];
        let mut targets = Vec::new();
        for state in range {
            if state < expanded && plans.iter().any(|plan| plan.has_nodes(state)) {
                reached(graph, state, &mut targets);
            }
            for (plan, size) in plans.iter().zip(&mut sizes) {
                let (nodes, edges) = plan.size_at(state, expanded, &targets);
                size.0 += nodes;
                size.1 += edges;
            }
        }
        sizes
    });
    let mut built: Vec<Built> = (0..plans.len())
        .map(|plan| {
            let nodes = sizes.iter().map(|sizes| sizes[plan].0).sum();
            let edges = sizes.iter().map(|sizes| sizes[plan].1).sum();
            Built {
                nodes: vec![[0; 2]; nodes],
                starts: vec![0; nodes],
                counts: vec![0; nodes],
                edges: vec![[0; 2]; edges],
                initial: Vec::new(),
                size: 0,
            }
        })
        .collect();
    let mut writers: Vec<Vec<Writer<'_>>> = ranges.iter().map(|_| Vec::new()).collect();
    for (plan, built) in built.iter_mut().enumerate() {
        let (mut nodes, mut starts, mut counts, mut edges) = (
            &mut built.nodes[..],
            &mut built.starts[..],
            &mut built.counts[..],
            &mut built.edges[..],
        );
        let mut edge_base = 0;
        for (writers, sizes) in writers.iter_mut().zip(&sizes) {
            let (node_count, edge_count) = sizes[plan];
            let own_nodes;
            (own_nodes, nodes) = std::mem::take(&mut nodes).split_at_mut(node_count);
            let own_starts;
            (own_starts, starts) = std::mem::take(&mut starts).split_at_mut(node_count);
            let own_counts;
            (own_counts, counts) = std::mem::take(&mut counts).split_at_mut(node_count);
            let own_edges;
            (own_edges, edges) = std::mem::take(&mut edges).split_at_mut(edge_count);
            writers.push(Writer {
                nodes: own_nodes,
                starts: own_starts,
                counts: own_counts,
                edges: own_edges,
                edge_base,
                node: 0,
                edge: 0,
                is_overrun: false,
            });
            edge_base += edge_count;
        }
    }
    let parts: Vec<(Range<usize>, Vec<Writer<'_>>)> = ranges.into_iter().zip(writers).collect();
    let is_complete = parallel::each(parts, |(range, mut writers)| {
        let mut successors = Successors::new(graph, changes);
        let mut steps = Vec::new();
        for state in range {
            steps.clear();
            if plans.iter().any(|plan| plan.is_ordered(state, expanded)) {
                successors.of(state, &mut steps);
            }
            for (plan, writer) in plans.iter().zip(&mut writers) {
                plan.write(graph, state, &steps, writer);
            }
        }
        writers.iter().all(Writer::is_complete)
    });
    let is_complete = is_complete.into_iter().all(|is_complete| is_complete);
    debug_assert!(is_complete, "a range writes as it counted");
    if !is_complete {
        return None;
    }
    let initial_states: Vec<u32> = (0..count as u32)
        .filter(|&state| graph.parents[state as usize] == -1)
        .collect();
    for (plan, built) in plans.iter().zip(&mut built) {
        (built.initial, built.size) = plan.finish(graph, &initial_states);
    }
    Some(built)
}

/// The nodes adding the states one by one writes without a tableau: one for each state up to the
/// last that an expanded state is or steps to.
fn plain_nodes(graph: &Graph<'_>) -> usize {
    (0..graph.expanded())
        .map(|state| {
            let last = graph.targets(state).iter().copied().max().unwrap_or(0);
            last.max(state as u32) as usize + 1
        })
        .max()
        .unwrap_or(0)
}

impl Behavior {
    fn adopt(&mut self, built: Built, results: Vec<u8>) {
        self.nodes = Records::from_vec(built.nodes);
        self.edge_starts = built.starts;
        self.edge_counts = built.counts;
        self.edges = Records::from_vec(built.edges);
        self.initial = built.initial;
        self.size = built.size;
        self.state_results = results;
    }

    fn release(&mut self) {
        self.nodes = Records::default();
        self.edge_starts = Vec::new();
        self.edge_counts = Vec::new();
        self.edges = Records::default();
        self.initial = Vec::new();
        self.state_results = Vec::new();
    }
}

/// The behaviors in their order, as many together as `limit` records hold: none where one alone
/// takes more.
#[cfg(not(target_arch = "wasm32"))]
fn groups(records: &[usize], limit: usize) -> Option<Vec<Range<usize>>> {
    let mut groups = Vec::new();
    let (mut start, mut total) = (0, 0usize);
    for (position, &count) in records.iter().enumerate() {
        if count > limit {
            return None;
        }
        total = total.saturating_add(count);
        if total > limit {
            groups.push(start..position);
            (start, total) = (position, count);
        }
    }
    groups.push(start..records.len());
    Some(groups)
}

/// The check of a complete search on up to `threads` threads, where every answer the checker
/// reads is in the tables, the graph has no states told apart from those stored, no tableau node
/// accepts every behavior and each graph fits in memory: none where it isn't. Graphs that don't fit
/// together are built and searched in turn.
pub(super) fn check(
    checker: &mut Checker,
    source: &Source<'_>,
    properties: &[TermId],
    threads: usize,
) -> Option<Result<Verdict, Declined>> {
    let graph = source.graph;
    let tables = source.answers.tables()?;
    let tableaus = || {
        checker
            .solutions
            .iter()
            .filter_map(|solution| solution.tableau.as_ref())
    };
    let total_rows = graph.edges.len().checked_add(graph.count())?;
    if checker.is_effectful()
        || graph.reals.is_some()
        || graph.edge_offsets.len().saturating_sub(1) > graph.count()
        || u32::try_from(total_rows).is_err()
        || checker.may_accept()
        || tableaus().any(|tableau| tableau.nodes.len() > 64)
    {
        return None;
    }
    let of: Vec<usize> = checker
        .behaviors
        .iter()
        .map(|behavior| behavior.solution)
        .collect();
    let plain_count = of
        .iter()
        .filter(|&&solution| checker.solutions[solution].tableau.is_none())
        .count();
    let plain = if plain_count > 0 {
        plain_nodes(graph)
    } else {
        0
    };
    #[cfg(not(target_arch = "wasm32"))]
    if let Some(budget) = &checker.spill {
        let plain_edges = graph.edges.len().saturating_add(graph.expanded());
        let plain_records = plain.saturating_add(if budget.count_edges { plain_edges } else { 0 });
        if plain_count > 0 && plain_records > budget.limit {
            return None;
        }
    }
    let threads = threads.max(1);
    let reads = state_reads(&checker.terms, &checker.solutions, graph, tables, threads)?;
    let solutions = &checker.solutions;
    let reads_of = |solution: usize| &reads[solution];
    let products: Vec<Option<Product>> =
        parallel::run(&parallel::even(of.len(), threads), |range| {
            range
                .map(|behavior| {
                    let tableau = solutions[of[behavior]].tableau.as_ref()?;
                    Some(simulate(graph, &reads_of(of[behavior]).rows, tableau))
                })
                .collect::<Vec<_>>()
        })
        .into_iter()
        .flatten()
        .collect();
    let whole = vec![0..of.len(); 1];
    #[cfg(target_arch = "wasm32")]
    let groups = whole;
    #[cfg(not(target_arch = "wasm32"))]
    let groups = if let Some(budget) = &checker.spill {
        let plain = (plain, graph.edges.len().saturating_add(graph.expanded()));
        let records: Vec<usize> = products
            .iter()
            .map(|product| match product {
                Some(product) => product
                    .present
                    .nodes()
                    .saturating_add(if budget.count_edges { product.bound } else { 0 }),
                None => plain
                    .0
                    .saturating_add(if budget.count_edges { plain.1 } else { 0 }),
            })
            .collect();
        groups(&records, budget.limit)?
    } else {
        whole
    };
    let steps = step_rows(
        &checker.terms,
        &checker.action_terms,
        graph,
        tables,
        threads,
    )?;
    let changes = capacity_changes(graph);
    let (rows, mut results): (Vec<Masks>, Vec<Vec<u8>>) = reads
        .into_iter()
        .map(|reads| (reads.rows, reads.results))
        .unzip();
    let mut plans = Vec::with_capacity(of.len());
    for (&solution, product) in of.iter().zip(&products) {
        plans.push(match (&solutions[solution].tableau, product) {
            (Some(tableau), Some(product)) => {
                Plan::tableau(&rows[solution], tableau, product, threads)?
            }
            _ => Plan::Plain { nodes: plain },
        });
    }
    checker.shared = Some(Arc::new(Shared {
        steps,
        orders: Orders::default(),
    }));
    let (last, earlier) = groups.split_last().expect("a group of behaviors");
    if !earlier.is_empty() {
        for (behavior, plan) in checker.behaviors.iter_mut().zip(&plans) {
            behavior.size = plan.finish(graph, &[]).1;
        }
    }
    let mut adopt = |behaviors: &mut [Behavior], plans: &[Plan<'_>], group: &Range<usize>| {
        let built = build(graph, &plans[group.clone()], &changes, threads)?;
        for (behavior, built) in behaviors[group.clone()].iter_mut().zip(built) {
            let results = std::mem::take(&mut results[behavior.solution]);
            behavior.adopt(built, results);
        }
        Some(())
    };
    let abandon = |checker: &mut Checker| {
        checker.shared = None;
        for behavior in &mut checker.behaviors {
            behavior.release();
            behavior.size = 0;
        }
    };
    let mut found = Ok(None);
    for group in earlier {
        if adopt(&mut checker.behaviors, &plans, group).is_none() {
            abandon(checker);
            return None;
        }
        found = checker.first_violation_on(group.clone(), threads).1;
        if !matches!(found, Ok(None)) {
            break;
        }
        for behavior in &mut checker.behaviors[group.clone()] {
            behavior.release();
        }
    }
    if matches!(found, Ok(None)) {
        if adopt(&mut checker.behaviors, &plans, last).is_none() {
            abandon(checker);
            return None;
        }
        drop(plans);
        drop(products);
        drop(rows);
        found = checker.first_violation_on(last.clone(), threads).1;
    }
    Some(found.and_then(|found| {
        let Some((path, loop_start, is_cycle_constrained)) = found else {
            return Ok(Verdict::Holds);
        };
        Ok(Verdict::Lasso {
            violated: checker.violated(source, properties, &path, loop_start)?,
            path,
            loop_start,
            is_cycle_constrained,
        })
    }))
}

#[cfg(test)]
mod tests {
    use super::{LANES, transpose, write_rows};
    use crate::checker::{Behavior, Checker, SpillBudget, check};
    use crate::tableau::Terms;
    use crate::{Graph, Source, Tables, Term, Verdict, read_formula};

    struct Random(u64);

    impl Random {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }

        fn below(&mut self, bound: usize) -> usize {
            (self.next() % bound as u64) as usize
        }
    }

    const P: Term = Term::State(0);
    const Q: Term = Term::State(1);
    const A: Term = Term::Action {
        atom: 3,
        enabled: Some(4),
    };
    const B: Term = Term::Action {
        atom: 5,
        enabled: Some(6),
    };
    const C: Term = Term::Action {
        atom: 7,
        enabled: None,
    };

    fn weak(action: Term, enabled: u32) -> Vec<Term> {
        vec![
            Term::Always,
            Term::Eventually,
            Term::Or(2),
            Term::Not,
            Term::Enabled(enabled),
            action,
        ]
    }

    fn strong(action: Term, enabled: u32) -> Vec<Term> {
        vec![
            Term::Or(2),
            Term::Always,
            Term::Eventually,
            Term::Not,
            Term::Enabled(enabled),
            Term::Always,
            Term::Eventually,
            action,
        ]
    }

    fn properties() -> Vec<Vec<Term>> {
        vec![
            vec![Term::Always, Term::Eventually, P],
            vec![Term::Eventually, Term::Always, Q],
            vec![Term::Always, Term::Or(2), Term::Not, P, Term::Eventually, Q],
            vec![Term::Always, Term::Eventually, C],
            vec![Term::Eventually, Q],
            vec![
                Term::Always,
                Term::Or(2),
                Term::Not,
                P,
                Term::Eventually,
                Term::Always,
                Q,
            ],
            vec![Term::Always, Term::Or(2), P, Term::Next, Q],
            vec![
                Term::Always,
                Term::Eventually,
                Term::And(2),
                Term::State(2),
                A,
            ],
            vec![Term::Always, Term::Or(2), Term::Not, P, Term::Always, Q],
        ]
    }

    fn formula(random: &mut Random) -> Vec<Term> {
        let mut parts: Vec<Vec<Term>> = Vec::new();
        for (action, enabled) in [(A, 4), (B, 6)] {
            match random.below(3) {
                0 => parts.push(weak(action, enabled)),
                1 => parts.push(strong(action, enabled)),
                _ => {}
            }
        }
        let properties = properties();
        let count = 1 + random.below(2);
        let mut negated = vec![Term::Not];
        if count > 1 {
            negated.push(Term::And(count as u32));
        }
        for _ in 0..count {
            negated.extend(&properties[random.below(properties.len())]);
        }
        parts.push(negated);
        let mut formula = Vec::new();
        if parts.len() > 1 {
            formula.push(Term::And(parts.len() as u32));
        }
        formula.extend(parts.into_iter().flatten());
        formula
    }

    #[test]
    fn builds_at_once_the_graphs_adding_the_states_builds() {
        let mut random = Random(0x9e37_79b9_7f4a_7c15);
        let (mut compared, mut in_turn) = (0, 0);
        for round in 0..3000 {
            let count = 1 + random.below(if round % 16 == 0 { 300 } else { 24 });
            let expanded = if random.below(4) == 0 {
                random.below(count + 1)
            } else {
                count
            };
            let initial = 1 + random.below(count.min(3));
            let parents: Vec<i32> = (0..count)
                .map(|state| {
                    if state < initial {
                        -1
                    } else {
                        random.below(state) as i32
                    }
                })
                .collect();
            let mut offsets = vec![0u32];
            let mut edges = Vec::new();
            for state in 0..expanded {
                for _ in 0..random.below(5) {
                    let target = if random.below(5) == 0 {
                        state
                    } else {
                        random.below(count)
                    };
                    edges.push(target as u32);
                }
                offsets.push(edges.len() as u32);
            }
            let fingerprints: Vec<u64> = (0..count).map(|_| random.next()).collect();
            let unknown = if random.below(8) == 0 { 3 } else { 2 };
            let answer = |length: usize, random: &mut Random| -> Vec<u8> {
                (0..length)
                    .map(|_| match random.below(unknown * 8) {
                        16.. => 2,
                        value => (value % 2) as u8,
                    })
                    .collect()
            };
            let steps = edges.len() + count;
            let tables: Vec<Vec<u8>> = [count, count, count, steps, count, steps, count, steps]
                .iter()
                .map(|&length| answer(length, &mut random))
                .collect();
            let tables: Vec<Option<&[u8]>> = tables.iter().map(|table| Some(&table[..])).collect();
            let graph = Graph {
                parents: &parents,
                edge_offsets: &offsets,
                edges: &edges,
                fingerprints: &fingerprints,
                reals: None,
                diameters: None,
                levels: None,
            };
            let answers = Tables {
                tables: &tables,
                graph: &graph,
            };
            let source = Source {
                graph: &graph,
                answers: &answers,
            };
            let formula = formula(&mut random);
            let build = || {
                let mut terms = Terms::default();
                let root = read_formula(&mut terms, &formula).unwrap();
                let property = read_formula(&mut terms, &formula[1..]).ok();
                Checker::new(terms, root).map(|checker| (checker, property))
            };
            let Ok((mut checker, property)) = build() else {
                continue;
            };
            let properties: Vec<u32> = property.into_iter().collect();
            let expected = check(&mut checker, &source, &properties, &mut Vec::new());
            // Under a budget the graphs exceed together, they are searched in turn.
            let limits = [None, None, Some(8), Some(32), Some(128)];
            for (threads, limit) in [1, 3, 1, 3, 1].into_iter().zip(limits) {
                let (mut fast, _) = build().unwrap();
                fast.spill = limit.map(|limit| SpillBudget {
                    directory: std::path::PathBuf::new(),
                    limit,
                    count_edges: limit != 32,
                });
                let Some(found) = super::check(&mut fast, &source, &properties, threads) else {
                    continue;
                };
                compared += 1;
                in_turn += usize::from(limit.is_some_and(|limit| {
                    let records = |behavior: &Behavior| behavior.nodes.len() + behavior.edges.len();
                    checker.behaviors.iter().map(records).sum::<usize>() > limit
                }));
                assert_eq!(
                    found, expected,
                    "round {round}, {threads} threads: {formula:?}"
                );
                if matches!(found, Ok(Verdict::Holds | Verdict::Lasso { .. })) {
                    assert_eq!(fast.size(), checker.size(), "round {round}");
                }
            }
        }
        assert!(compared > 2000, "{compared} compared");
        assert!(in_turn > 500, "{in_turn} in turn");
    }

    #[test]
    fn packs_answers_as_reading_them_one_by_one_does() {
        let mut random = Random(0x2545_f491_4f6c_dd1d);
        for _ in 0..2000 {
            let table: Vec<u8> = (0..random.below(90))
                .map(|_| match random.below(5) {
                    0 | 1 => 0,
                    2 | 3 => 1,
                    _ => random.next() as u8,
                })
                .collect();
            let (first, count) = (random.below(80), 1 + random.below(64));
            let (known, value) = super::pack(&table, first, count);
            for lane in 0..64 {
                let answer = (lane < count).then(|| table.get(first + lane)).flatten();
                let expected = match answer {
                    Some(0) => (1, 0),
                    Some(1) => (1, 1),
                    _ => (0, 0),
                };
                assert_eq!((known >> lane & 1, value >> lane & 1), expected);
            }
        }
    }

    #[test]
    fn transposes_bit_matrices() {
        let mut words = [0u64; LANES];
        for (at, word) in words.iter_mut().enumerate() {
            *word = (at as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ (at as u64) << 7;
        }
        let mut transposed = words;
        transpose(&mut transposed);
        for (i, word) in words.iter().enumerate() {
            for (j, column) in transposed.iter().enumerate() {
                assert_eq!(column >> i & 1, word >> j & 1);
            }
        }
    }

    #[test]
    fn writes_rows_of_any_stride() {
        for checks in [1, 2, 3, 31, 33, 64, 65, 130] {
            let stride = super::StepResults::new(checks).stride;
            let columns: Vec<u64> = (0..checks)
                .map(|check| (check as u64 + 1).wrapping_mul(0x2545_f491_4f6c_dd1d))
                .collect();
            let mut rows = vec![0u64; stride];
            write_rows(&columns, stride, &mut rows);
            for lane in 0..LANES {
                for (check, &column) in columns.iter().enumerate() {
                    let bit = lane * stride + check;
                    assert_eq!(rows[bit / 64] >> (bit % 64) & 1, column >> lane & 1);
                }
            }
        }
    }

    #[test]
    fn step_results_word_arithmetic_avoids_bit_multiplication_overflow() {
        // 2^26 rows with stride 64 has 2^32 bits (overflowing 32-bit bit indices) yet only 2^26
        // 64-bit words (512 MiB). Word-based indexing must remain exact without allocating.
        let rows = 1usize << 26;
        assert_eq!(super::StepResults::words_len(rows, 64), Some(rows));
        assert_eq!(super::StepResults::words_len(rows, 128), Some(rows * 2));
        assert_eq!(super::StepResults::words_len(rows, 32), Some(rows / 2));
        assert_eq!(
            super::StepResults::words_len(rows + 1, 32),
            Some(rows / 2 + 1)
        );
        assert_eq!(super::StepResults::words_len(rows, 1), Some(rows / 64));
        assert_eq!(super::StepResults::words_len(usize::MAX, 128), None);
        assert_eq!(super::StepResults::bit_position(64, rows, 5), (rows, 5));
        assert_eq!(
            super::StepResults::bit_position(128, rows, 67),
            (rows * 2 + 1, 3)
        );
        assert_eq!(
            super::StepResults::bit_position(32, rows + 1, 7),
            (rows / 2, 39)
        );
    }
}
