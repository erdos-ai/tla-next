use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::{Arc, Mutex, PoisonError};

use tla_live::{Answers, Declined, Slot};
use tla_values::store::{FALSE, Outcome, TRUE};
use tla_values::{Id, NESTING_STACK_BYTES, Store};

use crate::compile::{DIAMETER_SLOT, LEVEL_SLOT, NEXT_LEVEL_SLOT};
use crate::context::{Atom, EnabledSteps, Split, SubscriptKey};
use crate::machine::{Eval, Machine, Printed, UNASSIGNED};
use crate::spill::Values;

pub const UNKNOWN: u8 = 2;

const MAXIMUM_DIAMETER_ANSWERS: usize = 1 << 26;

pub const ENABLED_DIFFERS: &str = "ENABLED from the steps the search took differs from ENABLED run";

pub const STEPS_DIFFER: &str = "an action the steps the search took answer differs from its run";

pub const SUBSCRIPT_DIFFERS: &str = "a subscript's variables on a step differ from its values";

/// The states of a search and its steps: those from state i between `edge_offsets[i]` and
/// `edge_offsets[i + 1]`, for the first `expanded` states, each labelled with the position of the
/// action that took it when the search took TLC's actions one by one.
pub struct LiveGraph<'g> {
    pub states: &'g [Id],
    pub width: usize,
    pub count: usize,
    pub expanded: usize,
    pub edge_offsets: &'g [u32],
    pub edges: &'g [u32],
    pub labels: Option<&'g [u32]>,
    /// Whether a state's steps are those TLC's ENABLED finds when it runs an action from it.
    pub is_enabled_exact: bool,
    /// Whether TLC's predicate evaluation of the next-state relation holds of every step but those
    /// of the partial state, without failing: no walk took the shortcut, and no comparison of a
    /// value a walk assigned can fail.
    pub is_next_taken: bool,
    /// The expanded state whose next states failed, whose steps are only those the next-state
    /// relation took before it failed: ENABLED and the actions are evaluated on it, not answered
    /// from them.
    pub partial: Option<usize>,
    /// Each step's bits of the action atoms made of pieces of Next whose pieces the walks that took
    /// it passed through, where the search recorded them, and how many bytes a step's are.
    pub pieces: Option<(&'g [u8], usize)>,
    /// The level TLC gives each state, where an atom reads TLCGet("level"): 1 for an initial
    /// state, else one past its parent's.
    pub levels: Option<&'g [u32]>,
    /// By atom, the answers on the first states from an earlier check of the same states, of each
    /// state predicate that answers a state the same in every check, which a check takes and
    /// extends.
    pub known: Option<&'g Mutex<Vec<Option<Vec<u8>>>>>,
    /// Whether no two of the states are equal and no comparison of two values of a variable can
    /// fail: a step then changes a tuple of every variable just where it reaches another state.
    pub is_distinct: bool,
    /// By atom, whether the checker may read it, where it reads only some.
    pub asked: Option<&'g [bool]>,
}

#[derive(Clone, Copy)]
enum Subscript<'a> {
    Value(&'a Eval),
    Slots(&'a [u32]),
    State,
}

impl<'a> Subscript<'a> {
    fn of(graph: &LiveGraph<'_>, eval: &'a Eval, slots: Option<&'a [u32]>) -> Subscript<'a> {
        match slots {
            Some(slots)
                if graph.is_distinct
                    && (0..graph.width as u32).all(|slot| slots.contains(&slot)) =>
            {
                Subscript::State
            }
            Some(slots) => Subscript::Slots(slots),
            None => Subscript::Value(eval),
        }
    }
}

// Whether a step leaves the variables of the slots unchanged, as TLC's `equals` of the two tuples
// finds: v' with v, element by element, up to the first pair that differs or fails to compare.
fn are_slots_unchanged(
    store: &mut Store,
    graph: &LiveGraph<'_>,
    slots: &[u32],
    index: usize,
    next: usize,
) -> Outcome<bool> {
    let before = &graph.states[index * graph.width..(index + 1) * graph.width];
    let after = &graph.states[next * graph.width..(next + 1) * graph.width];
    for &slot in slots {
        let (after, before) = (after[slot as usize], before[slot as usize]);
        if after != before || store.comparison_can_fail(after) {
            return store.equals(after, before);
        }
    }
    Ok(true)
}

enum Taken {
    All,
    Steps(Vec<bool>),
}

#[derive(Clone, Copy)]
enum Marks<'a> {
    Unknown,
    All,
    Labels {
        actions: &'a [bool],
        labels: &'a [u32],
    },
    Pieces {
        pieces: &'a [u8],
        width: usize,
        byte: usize,
        mask: u8,
    },
}

impl<'a> Marks<'a> {
    fn of(
        graph: &LiveGraph<'a>,
        is_next: bool,
        split: Option<&'a Split>,
        piece: Option<u32>,
    ) -> Marks<'a> {
        if !graph.is_next_taken {
            return Marks::Unknown;
        }
        if is_next || matches!(split, Some(Split::All)) {
            return Marks::All;
        }
        match (split, graph.labels, piece, graph.pieces) {
            (Some(Split::Some(actions)), Some(labels), _, _) => Marks::Labels { actions, labels },
            (_, _, Some(bit), Some((pieces, width))) => Marks::Pieces {
                pieces,
                width,
                byte: bit as usize / 8,
                mask: 1 << (bit % 8),
            },
            _ => Marks::Unknown,
        }
    }

    fn successors(&self, graph: &LiveGraph<'_>, index: usize, marked: &mut Vec<u32>) {
        let steps = graph.edge_offsets[index] as usize..graph.edge_offsets[index + 1] as usize;
        marked.clear();
        match *self {
            Marks::Unknown | Marks::All => return,
            Marks::Labels { actions, labels } => marked.extend(
                steps
                    .filter(|&edge| actions.get(labels[edge] as usize).copied().unwrap_or(false))
                    .map(|edge| graph.edges[edge]),
            ),
            Marks::Pieces {
                pieces,
                width,
                byte,
                mask,
            } => marked.extend(
                steps
                    .filter(|&edge| pieces[edge * width + byte] & mask != 0)
                    .map(|edge| graph.edges[edge]),
            ),
        }
        if marked.len() > SMALL_MARKED {
            marked.sort_unstable();
        }
    }

    /// Whether the step was taken, from the successors marked from its state where another step
    /// from it reaches the same state, else from its own mark.
    fn taken(
        &self,
        graph: &LiveGraph<'_>,
        edge: usize,
        marked: &[u32],
        is_repeated: bool,
    ) -> Option<bool> {
        match self {
            Marks::Unknown => None,
            Marks::All => Some(true),
            _ if is_repeated => Some(is_marked(marked, graph.edges[edge])),
            _ => Some(self.is_edge_marked(edge)),
        }
    }

    fn is_edge_marked(&self, edge: usize) -> bool {
        match *self {
            Marks::Unknown => false,
            Marks::All => true,
            Marks::Labels { actions, labels } => {
                actions.get(labels[edge] as usize).copied().unwrap_or(false)
            }
            Marks::Pieces {
                pieces,
                width,
                byte,
                mask,
            } => pieces[edge * width + byte] & mask != 0,
        }
    }
}

/// Whether two of the steps from an expanded state reach the same state.
fn is_target_repeated(graph: &LiveGraph<'_>, index: usize, sorted: &mut Vec<u32>) -> bool {
    let start = graph.edge_offsets[index] as usize;
    let targets = &graph.edges[start..graph.edge_offsets[index + 1] as usize];
    if targets.len() <= 32 {
        return (1..targets.len()).any(|at| targets[..at].contains(&targets[at]));
    }
    sorted.clear();
    sorted.extend_from_slice(targets);
    sorted.sort_unstable();
    sorted.windows(2).any(|pair| pair[0] == pair[1])
}

fn repeated_targets(graph: &LiveGraph<'_>) -> Vec<bool> {
    let mut sorted = Vec::new();
    (0..graph.expanded)
        .map(|index| is_target_repeated(graph, index, &mut sorted))
        .collect()
}

// The successors marked from a state, as `Marks::successors` leaves them: sorted where there are
// more than a few.
const SMALL_MARKED: usize = 16;

fn is_marked(marked: &[u32], target: u32) -> bool {
    if marked.len() > SMALL_MARKED {
        marked.binary_search(&target).is_ok()
    } else {
        marked.contains(&target)
    }
}

impl Taken {
    fn of<'r>(
        graph: &LiveGraph<'_>,
        marks: Marks<'_>,
        threads: usize,
        repeated: impl FnOnce() -> &'r [bool],
    ) -> Option<Taken> {
        match marks {
            Marks::Unknown => None,
            Marks::All => Some(Taken::All),
            marks => Some(Self::of_steps(graph, marks, threads, repeated())),
        }
    }

    fn of_steps(
        graph: &LiveGraph<'_>,
        marks: Marks<'_>,
        threads: usize,
        repeated: &[bool],
    ) -> Taken {
        let mut answers = vec![false; graph.edges.len()];
        let of_states = |states: std::ops::Range<usize>, answers: &mut [bool]| {
            let first = graph.edge_offsets[states.start] as usize;
            let mut marked = Vec::new();
            for index in states {
                if !repeated[index] {
                    let steps =
                        graph.edge_offsets[index] as usize..graph.edge_offsets[index + 1] as usize;
                    for edge in steps {
                        answers[edge - first] = marks.is_edge_marked(edge);
                    }
                    continue;
                }
                marks.successors(graph, index, &mut marked);
                if marked.is_empty() {
                    continue;
                }
                let steps =
                    graph.edge_offsets[index] as usize..graph.edge_offsets[index + 1] as usize;
                for edge in steps {
                    answers[edge - first] = is_marked(&marked, graph.edges[edge]);
                }
            }
        };
        let ends = split_states(graph.expanded, |_| 1, threads);
        if ends.len() < 2 {
            of_states(0..graph.expanded, &mut answers);
            return Taken::Steps(answers);
        }
        std::thread::scope(|scope| {
            let mut rest = &mut answers[..];
            let mut start = 0;
            for &end in &ends {
                let first = graph.edge_offsets[start] as usize;
                let last = graph.edge_offsets[end] as usize;
                let (own, left) = rest.split_at_mut(last - first);
                rest = left;
                let of_states = &of_states;
                scope.spawn(move || of_states(start..end, own));
                start = end;
            }
        });
        Taken::Steps(answers)
    }

    fn at(&self, edge: usize) -> bool {
        match self {
            Taken::All => true,
            Taken::Steps(answers) => answers[edge],
        }
    }
}

/// Whether each step is of an action the search's marks answer, by its state: unknown from a state
/// whose fairness's ENABLED is false, and false of a step that stays where `is_staying_unchanged`.
fn answers_from_marks<'r>(
    graph: &LiveGraph<'_>,
    marks: Marks<'_>,
    disabled: Option<&[u8]>,
    is_staying_unchanged: bool,
    repeated: impl FnOnce() -> &'r [bool],
) -> Vec<u8> {
    let steps = StepAnswers {
        graph,
        marks,
        disabled,
        is_staying_unchanged,
    };
    match marks {
        Marks::Unknown => unreachable!("steps the search's marks don't answer"),
        Marks::All => steps.collect(&[], |_| 1),
        Marks::Labels { actions, labels } => {
            let last = labels.iter().max().map_or(0, |&last| last as usize);
            let answers: Vec<u8> = (0..=last)
                .map(|label| u8::from(actions.get(label) == Some(&true)))
                .collect();
            steps.collect(repeated(), |edge| answers[labels[edge] as usize])
        }
        Marks::Pieces { .. } => {
            steps.collect(repeated(), |edge| u8::from(marks.is_edge_marked(edge)))
        }
    }
}

struct StepAnswers<'a> {
    graph: &'a LiveGraph<'a>,
    marks: Marks<'a>,
    disabled: Option<&'a [u8]>,
    is_staying_unchanged: bool,
}

impl StepAnswers<'_> {
    fn collect(&self, repeated: &[bool], mark: impl Fn(usize) -> u8) -> Vec<u8> {
        let graph = self.graph;
        let mut answers = Vec::with_capacity(graph.edges.len() + graph.count);
        let mut marked = Vec::new();
        for index in 0..graph.expanded {
            let start = graph.edge_offsets[index] as usize;
            let end = graph.edge_offsets[index + 1] as usize;
            if self.disabled.is_some_and(|disabled| disabled[index] == 0) {
                answers.extend((start..end).map(|_| UNKNOWN));
                continue;
            }
            let is_changed = |edge: usize| {
                u8::from(!self.is_staying_unchanged || graph.edges[edge] as usize != index)
            };
            if repeated.get(index) == Some(&true) {
                self.marks.successors(graph, index, &mut marked);
                answers.extend((start..end).map(|edge| {
                    u8::from(is_marked(&marked, graph.edges[edge])) & is_changed(edge)
                }));
            } else {
                answers.extend((start..end).map(|edge| mark(edge) & is_changed(edge)));
            }
        }
        answers
    }
}

struct Member<'a> {
    action: &'a Eval,
    subscript: Option<Subscript<'a>>,
    marks: Marks<'a>,
    disabled: Option<&'a [u8]>,
}

/// The answers to one atom: for a state predicate or ENABLED, one per state; for an action, one
/// per step, then one per state for its stuttering step.
pub struct Table {
    pub answers: Vec<u8>,
    /// For ENABLED, whether the steps the search took answer it.
    pub is_from_steps: bool,
    /// Why the engine doesn't answer the atom at all, if it doesn't.
    pub unknown: Option<String>,
    /// What evaluating the atom printed, by position, in the order of the positions.
    pub prints: Vec<(usize, Vec<Printed>)>,
}

impl Table {
    /// What evaluating the atom at the position printed.
    pub fn printed(&self, position: usize) -> &[Printed] {
        self.prints
            .binary_search_by_key(&position, |printed| printed.0)
            .map_or(&[], |found| &self.prints[found].1)
    }
}

fn keep_printed(
    machine: &mut Machine<'_>,
    prints: &mut Vec<(usize, Vec<Printed>)>,
    position: usize,
) {
    if !machine.output.is_empty() {
        prints.push((position, std::mem::take(&mut machine.output)));
    }
}

fn answer(value: Outcome<Id>) -> u8 {
    match value {
        Ok(TRUE) => 1,
        Ok(FALSE) => 0,
        _ => UNKNOWN,
    }
}

struct Evaluator<'m, 'p, 'g> {
    machine: &'m mut Machine<'p>,
    graph: &'g LiveGraph<'g>,
    unassigned: Vec<Id>,
    epochs: Vec<u64>,
    current: Option<usize>,
    is_checked: bool,
    differs: bool,
}

impl Evaluator<'_, '_, '_> {
    fn set_current(&mut self, index: usize) {
        if self.current == Some(index) {
            return;
        }
        if self.epochs[index] == 0 {
            self.epochs[index] = self.machine.next_epoch();
        }
        let graph = self.graph;
        self.machine.set_current(
            &graph.states[index * graph.width..(index + 1) * graph.width],
            self.epochs[index],
        );
        self.current = Some(index);
    }

    // An atom that reads TLCGet("level") on a state at a level, and the next state's on a step,
    // under an epoch of its own, which caches nothing the level decides across them.
    fn at_level(
        &mut self,
        index: usize,
        next: Option<usize>,
        levels: (u32, u32),
        eval: &Eval,
    ) -> u8 {
        let graph = self.graph;
        let epoch = self.machine.next_epoch();
        self.machine.set_current(
            &graph.states[index * graph.width..(index + 1) * graph.width],
            epoch,
        );
        self.current = None;
        match next {
            Some(next) => self
                .machine
                .set_next(&graph.states[next * graph.width..(next + 1) * graph.width]),
            None => self.machine.set_next(&self.unassigned),
        }
        let (Ok(level), Ok(next_level)) = (
            self.machine.store.int(i64::from(levels.0)),
            self.machine.store.int(i64::from(levels.1)),
        ) else {
            return UNKNOWN;
        };
        self.machine.set_slot(LEVEL_SLOT, level);
        self.machine.set_slot(NEXT_LEVEL_SLOT, next_level);
        answer(eval(self.machine))
    }

    fn evaluate_state(&mut self, index: usize, eval: &Eval) -> u8 {
        self.set_current(index);
        self.machine.set_next(&self.unassigned);
        answer(eval(self.machine))
    }

    fn subscript_value(
        &mut self,
        values: &mut [Id],
        subscript: &Eval,
        index: usize,
    ) -> Outcome<Id> {
        if values[index] != UNASSIGNED {
            return Ok(values[index]);
        }
        self.set_current(index);
        self.machine.set_next(&self.unassigned);
        let value = subscript(self.machine)?;
        values[index] = value;
        Ok(value)
    }

    // UNCHANGED v of a step, evaluating v' before v as the compiled UNCHANGED does.
    fn is_unchanged(
        &mut self,
        values: &mut [Id],
        subscript: Subscript<'_>,
        index: usize,
        next: usize,
    ) -> Outcome<bool> {
        match subscript {
            Subscript::State => Ok(index == next),
            Subscript::Slots(slots) => {
                are_slots_unchanged(&mut self.machine.store, self.graph, slots, index, next)
            }
            Subscript::Value(subscript) => {
                let after = self.subscript_value(values, subscript, next)?;
                let before = self.subscript_value(values, subscript, index)?;
                self.machine.store.equals(after, before)
            }
        }
    }

    fn is_step_unchanged(
        &mut self,
        values: &mut [Id],
        (subscript, eval): (Subscript<'_>, &Eval),
        index: usize,
        next: usize,
    ) -> Outcome<bool> {
        let unchanged = self.is_unchanged(values, subscript, index, next);
        if self.is_checked && !matches!(subscript, Subscript::Value(_)) {
            let valued = self.is_unchanged(values, Subscript::Value(eval), index, next);
            self.differs |= valued.ok() != unchanged.as_ref().ok().copied();
        }
        unchanged
    }

    fn action(
        &mut self,
        values: &mut [Id],
        action: &Eval,
        subscript: Option<(Subscript<'_>, &Eval)>,
        index: usize,
        next: usize,
        taken: Option<bool>,
    ) -> u8 {
        if let Some(subscript) = subscript {
            match self.is_step_unchanged(values, subscript, index, next) {
                Ok(true) => return 0,
                Ok(false) => {}
                Err(_) => return UNKNOWN,
            }
        }
        if let Some(taken) = taken {
            return u8::from(taken);
        }
        self.set_current(index);
        let graph = self.graph;
        self.machine
            .set_next(&graph.states[next * graph.width..(next + 1) * graph.width]);
        answer(action(self.machine))
    }

    fn changed_actions(
        &mut self,
        values: &mut [Id],
        subscript: (Subscript<'_>, &Eval),
        words: usize,
    ) -> (Vec<u64>, Vec<bool>) {
        let graph = self.graph;
        let mut changed = vec![0; graph.expanded * words];
        let mut failed = vec![false; graph.expanded];
        for (index, is_failed) in failed.iter_mut().enumerate() {
            let start = graph.edge_offsets[index] as usize;
            let end = graph.edge_offsets[index + 1] as usize;
            for edge in start..end {
                let label = graph.labels.map_or(0, |labels| labels[edge] as usize);
                let (word, bit) = (index * words + label / 64, 1 << (label % 64));
                if changed[word] & bit != 0 {
                    continue;
                }
                match self.is_step_unchanged(values, subscript, index, graph.edges[edge] as usize) {
                    Ok(false) => changed[word] |= bit,
                    Ok(true) => {}
                    Err(_) => *is_failed = true,
                }
            }
        }
        (changed, failed)
    }

    fn enabled_from_steps(&mut self, values: &mut [Id], steps: &EnabledSteps, index: usize) -> u8 {
        let graph = self.graph;
        let subscript = Subscript::of(graph, &steps.subscript, steps.slots.as_deref());
        let start = graph.edge_offsets[index] as usize;
        let end = graph.edge_offsets[index + 1] as usize;
        for edge in start..end {
            if let (Some(actions), Some(labels)) = (&steps.actions, graph.labels)
                && !actions.get(labels[edge] as usize).copied().unwrap_or(false)
            {
                continue;
            }
            match self.is_unchanged(values, subscript, index, graph.edges[edge] as usize) {
                Ok(false) => return 1,
                Ok(true) => {}
                Err(_) => return UNKNOWN,
            }
        }
        0
    }
}

struct Run<'m, 'p, 'g> {
    machine: &'m mut Machine<'p>,
    graph: &'g LiveGraph<'g>,
    start: usize,
    epochs: Vec<u64>,
    unassigned: Vec<Id>,
    subscripts: Vec<Id>,
    marked: Vec<u32>,
}

impl Run<'_, '_, '_> {
    fn set_current(&mut self, index: usize) {
        let epoch = match self.epochs.get_mut(index.wrapping_sub(self.start)) {
            Some(epoch) => {
                if *epoch == 0 {
                    *epoch = self.machine.next_epoch();
                }
                *epoch
            }
            None => self.machine.next_epoch(),
        };
        let graph = self.graph;
        self.machine.set_current(
            &graph.states[index * graph.width..(index + 1) * graph.width],
            epoch,
        );
    }

    fn subscript_value(&mut self, subscript: &Eval, index: usize) -> Outcome<Id> {
        if self.subscripts.is_empty() {
            self.subscripts.resize(self.graph.count, UNASSIGNED);
        }
        if self.subscripts[index] != UNASSIGNED {
            return Ok(self.subscripts[index]);
        }
        self.set_current(index);
        self.machine.set_next(&self.unassigned);
        let value = subscript(self.machine)?;
        self.subscripts[index] = value;
        Ok(value)
    }

    fn is_unchanged(
        &mut self,
        subscript: Subscript<'_>,
        index: usize,
        next: usize,
    ) -> Outcome<bool> {
        match subscript {
            Subscript::State => Ok(index == next),
            Subscript::Slots(slots) => {
                are_slots_unchanged(&mut self.machine.store, self.graph, slots, index, next)
            }
            Subscript::Value(subscript) => {
                let after = self.subscript_value(subscript, next)?;
                let before = self.subscript_value(subscript, index)?;
                self.machine.store.equals(after, before)
            }
        }
    }

    fn state(&mut self, index: usize, eval: &Eval) -> u8 {
        self.set_current(index);
        self.machine.set_next(&self.unassigned);
        answer(eval(self.machine))
    }

    fn action(
        &mut self,
        action: &Eval,
        subscript: Option<Subscript<'_>>,
        index: usize,
        next: usize,
        taken: Option<bool>,
    ) -> u8 {
        if let Some(subscript) = subscript {
            match self.is_unchanged(subscript, index, next) {
                Ok(true) => return 0,
                Ok(false) => {}
                Err(_) => return UNKNOWN,
            }
        }
        if let Some(taken) = taken {
            return u8::from(taken);
        }
        self.set_current(index);
        let graph = self.graph;
        self.machine
            .set_next(&graph.states[next * graph.width..(next + 1) * graph.width]);
        answer(action(self.machine))
    }

    fn changed_actions(
        &mut self,
        subscript: Subscript<'_>,
        index: usize,
        words: usize,
        (changed, failed): &mut (Vec<u64>, Vec<bool>),
    ) {
        let graph = self.graph;
        let at = changed.len();
        changed.resize(at + words, 0);
        let mut is_failed = false;
        let start = graph.edge_offsets[index] as usize;
        let end = graph.edge_offsets[index + 1] as usize;
        for edge in start..end {
            let label = graph.labels.map_or(0, |labels| labels[edge] as usize);
            let (word, bit) = (at + label / 64, 1 << (label % 64));
            if changed[word] & bit != 0 {
                continue;
            }
            match self.is_unchanged(subscript, index, graph.edges[edge] as usize) {
                Ok(false) => changed[word] |= bit,
                Ok(true) => {}
                Err(_) => is_failed = true,
            }
        }
        failed.push(is_failed);
    }
}

fn split_states(count: usize, weight: impl Fn(usize) -> usize, threads: usize) -> Vec<usize> {
    let total: usize = (0..count).map(&weight).sum();
    let share = total.div_ceil(threads.max(1)).max(1);
    let mut ends = Vec::with_capacity(threads);
    let mut sum = 0;
    for index in 0..count {
        sum += weight(index);
        if sum >= share * (ends.len() + 1) {
            ends.push(index + 1);
        }
    }
    ends.resize(threads.max(1), count);
    ends
}

fn on_helpers<T: Default + Send>(
    machine: &mut Machine<'_>,
    helpers: &mut [Machine<'_>],
    graph: &LiveGraph<'_>,
    count: usize,
    weight: impl Fn(usize) -> usize,
    answer: impl Fn(&mut Run<'_, '_, '_>, usize, &mut T) + Sync,
) -> Vec<T> {
    let ends = split_states(count, weight, helpers.len());
    let store = Arc::new(std::mem::take(&mut machine.store));
    // The values of the definitions TLC computed once at startup, which may have drawn or printed:
    // a helper reads them, as every evaluation after startup does, rather than computing them
    // again with its own generator.
    let onces = &machine.onces;
    let deep_onces = &machine.deep_onces;
    let journal = tla_values::written::current();
    let parts: Vec<T> = std::thread::scope(|scope| {
        let threads: Vec<_> = helpers
            .iter_mut()
            .zip(ends.iter().enumerate())
            .map(|(helper, (position, &end))| {
                let start = if position == 0 { 0 } else { ends[position - 1] };
                let (store, answer, journal) = (&store, &answer, &journal);
                std::thread::Builder::new()
                    .stack_size(NESTING_STACK_BYTES)
                    .spawn_scoped(scope, move || {
                        let _entered = journal.as_ref().map(tla_values::written::Journal::enter);
                        helper.forget_from(0);
                        helper.onces.clone_from(onces);
                        helper.deep_onces.clone_from(deep_onces);
                        helper.store.attach(store.clone());
                        let mut run = Run {
                            machine: helper,
                            graph,
                            start,
                            epochs: vec![0; end - start],
                            unassigned: vec![UNASSIGNED; graph.width],
                            subscripts: Vec::new(),
                            marked: Vec::new(),
                        };
                        let mut answers = T::default();
                        for index in start..end {
                            answer(&mut run, index, &mut answers);
                        }
                        run.machine.store.detach();
                        answers
                    })
                    .expect("a thread for the liveness checker's atoms")
            })
            .collect();
        threads
            .into_iter()
            .map(|thread| {
                thread
                    .join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
            })
            .collect()
    });
    machine.store = Arc::into_inner(store).expect("the store, once the helpers let go of it");
    parts
}

/// Each member's answers from the helpers' parts, the pieces `pieces` gives of each in turn
/// across the parts: joined on up to `threads` threads, a share of the members each.
fn join_parts<T: Sync>(
    parts: &[Vec<T>],
    members: usize,
    threads: usize,
    pieces: impl Fn(&T) -> [&[u8]; 2] + Sync,
) -> Vec<Vec<u8>> {
    let join = |member: usize| {
        let length = parts
            .iter()
            .filter_map(|part| part.get(member))
            .map(|part| pieces(part).iter().map(|piece| piece.len()).sum::<usize>())
            .sum();
        let mut answers = Vec::with_capacity(length);
        for piece in 0..2 {
            for part in parts.iter().filter_map(|part| part.get(member)) {
                answers.extend_from_slice(pieces(part)[piece]);
            }
        }
        answers
    };
    if threads < 2 || members < 2 {
        return (0..members).map(join).collect();
    }
    let share = members.div_ceil(threads);
    std::thread::scope(|scope| {
        let handles: Vec<_> = (0..members)
            .step_by(share)
            .map(|first| {
                let join = &join;
                scope.spawn(move || {
                    (first..(first + share).min(members))
                        .map(join)
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        handles
            .into_iter()
            .flat_map(|handle| {
                handle
                    .join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
            })
            .collect()
    })
}

/// The actions of TLC's that an ENABLED's steps are of, as a mask of their labels.
fn actions_mask(steps: &EnabledSteps, words: usize) -> Vec<u64> {
    match &steps.actions {
        Some(actions) => (0..words)
            .map(|word| {
                (0..64)
                    .filter(|bit| actions.get(word * 64 + bit) == Some(&true))
                    .fold(0, |mask, bit| mask | 1 << bit)
            })
            .collect(),
        None => vec![u64::MAX; words],
    }
}

/// ENABLED of each mask's actions from the steps: whether a step from a state changes one of
/// them, unknown where the state's steps are not all taken or failed to compare. On up to
/// `threads` threads where there are enough states to share.
fn changed_answers(
    graph: &LiveGraph<'_>,
    changed: &Changes,
    words: usize,
    masks: &[Vec<u64>],
    threads: usize,
) -> Vec<Vec<u8>> {
    const SHARED_STATES: usize = 1 << 16;
    let (actions, failed) = (&changed.actions, &changed.failed);
    let fill = |first: usize, parts: Vec<&mut [u8]>| {
        for (mask, answers) in masks.iter().zip(parts) {
            for (at, answer) in answers.iter_mut().enumerate() {
                let index = first + at;
                if index < graph.expanded && graph.partial != Some(index) && !failed[index] {
                    let row = &actions[index * words..(index + 1) * words];
                    *answer = u8::from(row.iter().zip(mask).any(|(row, mask)| row & mask != 0));
                }
            }
        }
    };
    let mut all: Vec<Vec<u8>> = masks.iter().map(|_| vec![UNKNOWN; graph.count]).collect();
    if threads < 2 || graph.count < SHARED_STATES {
        fill(0, all.iter_mut().map(|answers| &mut answers[..]).collect());
        return all;
    }
    let share = graph.count.div_ceil(threads);
    let mut chunks: Vec<_> = all
        .iter_mut()
        .map(|answers| answers.chunks_mut(share))
        .collect();
    std::thread::scope(|scope| {
        for part in 0..graph.count.div_ceil(share) {
            let parts: Vec<&mut [u8]> = chunks.iter_mut().filter_map(Iterator::next).collect();
            let fill = &fill;
            scope.spawn(move || fill(part * share, parts));
        }
    });
    all
}

struct Changes {
    values: Vec<Id>,
    actions: Vec<u64>,
    failed: Vec<bool>,
}

/// Which atoms read TLCGet("diameter"), and the last diameter of a complete search, which they are
/// answered for each diameter up to.
pub struct Diameters<'d> {
    pub atoms: &'d [bool],
    pub last: Option<u32>,
}

/// The answers to every atom, or the reason TLA_NEXT_LIVE_CHECK found the steps' answer to ENABLED
/// wrong. With helpers, the atoms that neither print nor read TLC's diameter are answered on them
/// too.
pub fn answer_atoms(
    machine: &mut Machine<'_>,
    graph: &LiveGraph<'_>,
    atoms: &[Atom],
    is_live_checked: bool,
    is_printing: bool,
    diameters: &Diameters<'_>,
    helpers: &mut [Machine<'_>],
) -> Result<Vec<Table>, &'static str> {
    let mut known = graph
        .known
        .map(|known| known.lock().unwrap_or_else(PoisonError::into_inner));
    let known: &mut [Option<Vec<u8>>] = match &mut known {
        Some(known) => known,
        None => &mut [],
    };
    let (diameter_atoms, last_diameter) = (diameters.atoms, diameters.last);
    // Where its atoms warn, TLC evaluates each on every step and state, as where they print.
    let is_collecting = machine.collecting_atom_warnings;
    let is_printing = is_printing || is_collecting;
    // The search walked each action it answers from each state, without a warning, so evaluating
    // one of those on a step, which reads no more than the engine's walk did, warns of nothing.
    // That holds only while the walk computes at once what TLC keeps lazy, such as a function over
    // SUBSET S. Any other atom is evaluated wherever TLC evaluates it, to find whether it warns.
    let is_watching = machine.watching_atom_warnings;
    let mut evaluator = Evaluator {
        machine,
        graph,
        unassigned: vec![UNASSIGNED; graph.width],
        epochs: vec![0; graph.count],
        current: None,
        is_checked: is_live_checked,
        differs: false,
    };
    let mut tables = Vec::with_capacity(atoms.len());
    let repeated_once = std::cell::OnceCell::new();
    let repeated = || repeated_once.get_or_init(|| repeated_targets(graph));
    let mut changes: HashMap<SubscriptKey, Changes> = HashMap::new();
    let mut from_steps: HashMap<usize, Vec<u8>> = HashMap::new();
    let mut pending: HashMap<usize, Table> = HashMap::new();
    let words = graph
        .labels
        .and_then(|labels| labels.iter().max())
        .map_or(1, |&last| last as usize / 64 + 1);
    let is_self_stepped = (0..graph.expanded).any(|index| {
        let start = graph.edge_offsets[index] as usize;
        let end = graph.edge_offsets[index + 1] as usize;
        graph.edges[start..end].contains(&(index as u32))
    });
    for (position, atom) in atoms.iter().enumerate() {
        evaluator.machine.has_atom_warned |= helpers.iter().any(|helper| helper.has_atom_warned);
        if is_watching && evaluator.machine.has_atom_warned {
            return Ok(tables);
        }
        if let Some(table) = pending.remove(&position) {
            tables.push(table);
            continue;
        }
        if graph
            .asked
            .is_some_and(|asked| asked.get(position) != Some(&true))
        {
            tables.push(Table {
                answers: Vec::new(),
                is_from_steps: false,
                unknown: Some("an atom the checker doesn't read".into()),
                prints: Vec::new(),
            });
            continue;
        }
        let is_diameter_read = diameter_atoms.get(position) == Some(&true);
        let is_too_deep = last_diameter.is_some_and(|last| {
            (graph.edges.len() + graph.count).saturating_mul(last as usize)
                > MAXIMUM_DIAMETER_ANSWERS
        });
        if is_diameter_read && (last_diameter.is_none() || is_too_deep) {
            tables.push(Table {
                answers: Vec::new(),
                is_from_steps: false,
                unknown: Some("TLCGet(\"diameter\") as the search goes".into()),
                prints: Vec::new(),
            });
            continue;
        }
        // Atoms that print, draw or read TLC's diameter are answered here in TLC's order.
        let is_shared = helpers.len() > 1 && !is_printing && !is_diameter_read && !is_live_checked;
        let rounds = match last_diameter {
            Some(last) if is_diameter_read => 1..=last,
            _ => 0..=0,
        };
        let mut whole: Option<Table> = None;
        for diameter in rounds {
            if diameter > 0 {
                let value = evaluator
                    .machine
                    .store
                    .int(i64::from(diameter))
                    .map_err(|_| "a diameter the store doesn't hold")?;
                evaluator.machine.set_slot(DIAMETER_SLOT, value);
                evaluator.epochs.fill(0);
                evaluator.current = None;
            }
            let mut values = vec![UNASSIGNED; graph.count];
            let mut prints = Vec::new();
            let table = match atom {
                // TLC keeps the successor a step back to its state generated, one level past it, as
                // the stuttering step's state, which the checker doesn't tell apart.
                Atom::LevelState(_) | Atom::LevelAction { .. }
                    if graph.levels.is_none()
                        || is_printing
                        || is_diameter_read
                        || is_self_stepped =>
                {
                    Table {
                        answers: Vec::new(),
                        is_from_steps: false,
                        unknown: Some(
                            "TLCGet(\"level\") without the levels, or with a step to its state"
                                .into(),
                        ),
                        prints,
                    }
                }
                // TLC evaluates a state predicate at the level of the state it adds, and of each
                // successor it generated, one past its source's (`TLCGet`): the states, then the
                // states each step reached.
                Atom::LevelState(eval) => {
                    let levels = graph.levels.expect("the levels");
                    let mut answers: Vec<u8> = (0..graph.count)
                        .map(|index| {
                            let level = levels[index];
                            evaluator.at_level(index, None, (level, level + 1), eval)
                        })
                        .collect();
                    for (index, &level) in levels[..graph.expanded].iter().enumerate() {
                        let level = level + 1;
                        let start = graph.edge_offsets[index] as usize;
                        let end = graph.edge_offsets[index + 1] as usize;
                        for edge in start..end {
                            let next = graph.edges[edge] as usize;
                            answers.push(evaluator.at_level(next, None, (level, level + 1), eval));
                        }
                    }
                    Table {
                        answers,
                        is_from_steps: false,
                        unknown: None,
                        prints,
                    }
                }
                // An action at its step's first state's level, and the next state's one past it,
                // but for the stuttering step, whose next state is the first.
                Atom::LevelAction { action, subscript } => {
                    let levels = graph.levels.expect("the levels");
                    let mut answers = Vec::with_capacity(graph.edges.len() + graph.count);
                    let steps = (0..graph.expanded).flat_map(|index| {
                        let start = graph.edge_offsets[index] as usize;
                        let end = graph.edge_offsets[index + 1] as usize;
                        (start..end).map(move |edge| (index, graph.edges[edge] as usize))
                    });
                    let stutters = (0..graph.count).map(|index| (index, index));
                    for (index, next) in steps.chain(stutters) {
                        let level = levels[index];
                        let next_level = if index == next { level } else { level + 1 };
                        let is_unchanged = subscript.as_ref().map(|subscript| {
                            let subscript = Subscript::Value(subscript);
                            evaluator.is_unchanged(&mut values, subscript, index, next)
                        });
                        answers.push(match is_unchanged {
                            Some(Ok(true)) => 0,
                            Some(Err(_)) => UNKNOWN,
                            _ => evaluator.at_level(index, Some(next), (level, next_level), action),
                        });
                    }
                    Table {
                        answers,
                        is_from_steps: false,
                        unknown: None,
                        prints,
                    }
                }
                Atom::Unknown(reason) => Table {
                    answers: Vec::new(),
                    is_from_steps: false,
                    unknown: Some(reason.clone()),
                    prints,
                },
                // Consecutive state predicates the helpers answer are answered together, each helper
                // evaluating them all on its states.
                Atom::State(_) if is_shared => {
                    let group: Vec<usize> = (position..atoms.len())
                        .take_while(|&at| {
                            at == position
                                || matches!(atoms[at], Atom::State(_))
                                    && graph.asked.is_none_or(|asked| asked.get(at) == Some(&true))
                                    && diameter_atoms.get(at) != Some(&true)
                        })
                        .collect();
                    let evals: Vec<&Eval> = group
                        .iter()
                        .map(|&at| match &atoms[at] {
                            Atom::State(eval) => eval,
                            _ => unreachable!("a state atom of the group"),
                        })
                        .collect();
                    let froms: Vec<usize> = group
                        .iter()
                        .map(|&at| {
                            known
                                .get(at)
                                .and_then(Option::as_ref)
                                .map_or(0, |known| known.len().min(graph.count))
                        })
                        .collect();
                    let (evals, froms) = (&evals, &froms);
                    let parts: Vec<Vec<Vec<u8>>> = if froms.iter().any(|&from| from < graph.count) {
                        on_helpers(
                            evaluator.machine,
                            helpers,
                            graph,
                            graph.count,
                            |index| froms.iter().filter(|&&from| index >= from).count(),
                            |run, index, answers: &mut Vec<Vec<u8>>| {
                                if answers.is_empty() {
                                    answers.resize_with(evals.len(), Vec::new);
                                }
                                for ((&eval, &from), answers) in
                                    evals.iter().zip(froms).zip(answers.iter_mut())
                                {
                                    if index >= from {
                                        answers.push(run.state(index, eval));
                                    }
                                }
                            },
                        )
                    } else {
                        Vec::new()
                    };
                    let mut own = None;
                    for (member, &at) in group.iter().enumerate() {
                        let mut answers = Vec::with_capacity(graph.count);
                        if let Some(Some(known)) = known.get(at) {
                            answers.extend_from_slice(&known[..froms[member]]);
                        }
                        for part in parts.iter().filter_map(|part| part.get(member)) {
                            answers.extend_from_slice(part);
                        }
                        if let Some(Some(known)) = known.get_mut(at) {
                            known.clone_from(&answers);
                        }
                        let table = Table {
                            answers,
                            is_from_steps: false,
                            unknown: None,
                            prints: Vec::new(),
                        };
                        if at == position {
                            own = Some(table);
                        } else {
                            pending.insert(at, table);
                        }
                    }
                    own.expect("the atom's own table")
                }
                Atom::State(eval) => {
                    let known = known.get_mut(position).and_then(Option::as_mut);
                    let from = known
                        .as_ref()
                        .map_or(0, |known| known.len().min(graph.count));
                    let mut answers = Vec::with_capacity(graph.count);
                    if let Some(known) = &known {
                        answers.extend_from_slice(&known[..from]);
                    }
                    if is_shared && from < graph.count {
                        let parts = on_helpers(
                            evaluator.machine,
                            helpers,
                            graph,
                            graph.count,
                            |index| usize::from(index >= from),
                            |run, index, answers: &mut Vec<u8>| {
                                if index >= from {
                                    answers.push(run.state(index, eval));
                                }
                            },
                        );
                        answers.extend(parts.concat());
                    } else if !is_shared {
                        answers.extend((from..graph.count).map(|index| {
                            let answer = evaluator.evaluate_state(index, eval);
                            keep_printed(evaluator.machine, &mut prints, index);
                            answer
                        }));
                    }
                    if let Some(known) = known {
                        known.clone_from(&answers);
                    }
                    Table {
                        answers,
                        is_from_steps: false,
                        unknown: None,
                        prints,
                    }
                }
                Atom::Action { key, .. } if is_shared => {
                    let group: Vec<usize> = (position..atoms.len())
                        .filter(|&at| match &atoms[at] {
                            Atom::Action {
                                key: other,
                                enabled,
                                ..
                            } => {
                                at == position
                                    || other == key
                                        && enabled.is_none_or(|enabled| enabled < position)
                                        && diameter_atoms.get(at) != Some(&true)
                            }
                            _ => false,
                        })
                        .collect();
                    let members: Vec<Member<'_>> = group
                        .iter()
                        .map(|&at| {
                            let Atom::Action {
                                action,
                                subscript,
                                slots,
                                enabled,
                                is_next,
                                split,
                                piece,
                                ..
                            } = &atoms[at]
                            else {
                                unreachable!("an action atom of the group");
                            };
                            let marks = Marks::of(graph, *is_next, split.as_ref(), *piece);
                            let disabled = enabled
                                .filter(|_| !is_watching || !matches!(marks, Marks::Unknown))
                                .and_then(|position| tables.get(position))
                                .filter(|table: &&Table| table.answers.len() == graph.count)
                                .map(|table| &table.answers[..]);
                            Member {
                                action,
                                subscript: subscript
                                    .as_ref()
                                    .map(|eval| Subscript::of(graph, eval, slots.as_deref())),
                                marks,
                                disabled,
                            }
                        })
                        .collect();
                    let members = &members;
                    let parts: Vec<Vec<(Vec<u8>, Vec<u8>)>> = on_helpers(
                        evaluator.machine,
                        helpers,
                        graph,
                        graph.count,
                        |index| {
                            graph
                                .edge_offsets
                                .get(index + 1)
                                .map_or(0, |&end| (end - graph.edge_offsets[index]) as usize)
                                + 1
                        },
                        |run, index, answers: &mut Vec<(Vec<u8>, Vec<u8>)>| {
                            if answers.is_empty() {
                                answers.resize_with(members.len(), Default::default);
                            }
                            let is_repeated = index < graph.expanded
                                && is_target_repeated(graph, index, &mut run.marked);
                            for (member, (steps, stutters)) in
                                members.iter().zip(answers.iter_mut())
                            {
                                let Member {
                                    action,
                                    subscript,
                                    marks,
                                    disabled,
                                } = *member;
                                let is_asked = disabled.is_none_or(|answers| answers[index] != 0);
                                if index < graph.expanded {
                                    let start = graph.edge_offsets[index] as usize;
                                    let end = graph.edge_offsets[index + 1] as usize;
                                    let marks = if graph.partial == Some(index) {
                                        Marks::Unknown
                                    } else {
                                        marks
                                    };
                                    if is_asked && is_repeated {
                                        marks.successors(graph, index, &mut run.marked);
                                    }
                                    for edge in start..end {
                                        steps.push(if is_asked {
                                            let next = graph.edges[edge] as usize;
                                            let taken =
                                                marks.taken(graph, edge, &run.marked, is_repeated);
                                            run.action(action, subscript, index, next, taken)
                                        } else {
                                            UNKNOWN
                                        });
                                    }
                                }
                                stutters.push(if is_asked {
                                    run.action(action, subscript, index, index, None)
                                } else {
                                    UNKNOWN
                                });
                            }
                        },
                    );
                    let joined = join_parts(&parts, group.len(), helpers.len(), |part| {
                        [&part.0[..], &part.1[..]]
                    });
                    let mut own = None;
                    for (&at, answers) in group.iter().zip(joined) {
                        let table = Table {
                            answers,
                            is_from_steps: false,
                            unknown: None,
                            prints: Vec::new(),
                        };
                        if at == position {
                            own = Some(table);
                        } else {
                            pending.insert(at, table);
                        }
                    }
                    own.expect("the atom's own table")
                }
                Atom::Action {
                    action,
                    subscript,
                    slots,
                    enabled,
                    is_next,
                    split,
                    piece,
                    ..
                } => {
                    let subscript = subscript
                        .as_ref()
                        .map(|eval| (Subscript::of(graph, eval, slots.as_deref()), eval));
                    let marks = if is_collecting {
                        Marks::Unknown
                    } else {
                        Marks::of(graph, *is_next, split.as_ref(), *piece)
                    };
                    // The checker asks about no step from a state where the ENABLED of the action's
                    // fairness is false, and the interpreter answers any it does; where the atom
                    // prints, it evaluates the action on every step TLC does.
                    let disabled = enabled
                        .filter(|_| {
                            !is_printing
                                && (!is_watching
                                    || !matches!(
                                        Marks::of(graph, *is_next, split.as_ref(), *piece),
                                        Marks::Unknown
                                    ))
                        })
                        .and_then(|position| tables.get(position))
                        .filter(|table: &&Table| table.answers.len() == graph.count)
                        .map(|table| &table.answers);
                    let is_asked =
                        |index: usize| disabled.is_none_or(|answers| answers[index] != 0);
                    // Where the steps the search took answer the action and its subscript is the
                    // whole state, a step is unchanged just where it stays, evaluating nothing.
                    let is_state_subscript = matches!(subscript, Some((Subscript::State, _)));
                    let is_from_marks = !matches!(marks, Marks::Unknown)
                        && !is_live_checked
                        && graph.partial.is_none()
                        && (subscript.is_none() || is_state_subscript)
                        && evaluator.machine.output.is_empty();
                    let (taken, mut answers) = if is_from_marks {
                        let answers = answers_from_marks(
                            graph,
                            marks,
                            disabled.map(Vec::as_slice),
                            is_state_subscript,
                            || &repeated()[..],
                        );
                        (None, answers)
                    } else {
                        (
                            Taken::of(graph, marks, helpers.len(), || &repeated()[..]),
                            Vec::with_capacity(graph.edges.len() + graph.count),
                        )
                    };
                    for index in (0..graph.expanded).filter(|_| !is_from_marks) {
                        let start = graph.edge_offsets[index] as usize;
                        let end = graph.edge_offsets[index + 1] as usize;
                        if !is_asked(index) {
                            answers.resize(answers.len() + end - start, UNKNOWN);
                            continue;
                        }
                        let is_partial = graph.partial == Some(index);
                        for edge in start..end {
                            let next = graph.edges[edge] as usize;
                            let is_taken = taken
                                .as_ref()
                                .filter(|_| !is_partial)
                                .map(|taken| taken.at(edge));
                            let answer = evaluator.action(
                                &mut values,
                                action,
                                subscript,
                                index,
                                next,
                                is_taken,
                            );
                            if is_taken.is_some() && is_live_checked {
                                let run = evaluator.action(
                                    &mut values,
                                    action,
                                    subscript,
                                    index,
                                    next,
                                    None,
                                );
                                if run != UNKNOWN && run != answer {
                                    return Err(STEPS_DIFFER);
                                }
                            }
                            answers.push(answer);
                            keep_printed(evaluator.machine, &mut prints, edge);
                        }
                    }
                    let is_stutter_unchanged = is_from_marks && is_state_subscript;
                    if is_stutter_unchanged {
                        answers.extend(
                            (0..graph.count).map(|index| if is_asked(index) { 0 } else { UNKNOWN }),
                        );
                    }
                    for index in (0..graph.count).filter(|_| !is_stutter_unchanged) {
                        answers.push(if is_asked(index) {
                            evaluator.action(&mut values, action, subscript, index, index, None)
                        } else {
                            UNKNOWN
                        });
                        keep_printed(evaluator.machine, &mut prints, graph.edges.len() + index);
                    }
                    Table {
                        answers,
                        is_from_steps: false,
                        unknown: None,
                        prints,
                    }
                }
                Atom::Enabled { run, steps } => {
                    // TLC's ENABLED walks what the shortcut evaluated, so only a search that took no
                    // shortcut past a walk found the successors ENABLED finds.
                    // Where it prints, TLC runs it on each state.
                    let steps = steps.as_ref().filter(|steps| {
                        !is_printing
                            && graph.is_enabled_exact
                            && (steps.actions.is_none() || graph.labels.is_some())
                    });
                    let mut changed = steps.map(|steps| {
                        let subscript =
                            Subscript::of(graph, &steps.subscript, steps.slots.as_deref());
                        changes.remove(&steps.key).unwrap_or_else(|| {
                            if is_shared {
                                let parts: Vec<(Vec<u64>, Vec<bool>)> = on_helpers(
                                    evaluator.machine,
                                    helpers,
                                    graph,
                                    graph.expanded,
                                    |index| {
                                        (graph.edge_offsets[index + 1] - graph.edge_offsets[index])
                                            as usize
                                            + 1
                                    },
                                    |run, index, changed: &mut (Vec<u64>, Vec<bool>)| {
                                        run.changed_actions(subscript, index, words, changed);
                                    },
                                );
                                let mut actions = Vec::with_capacity(graph.expanded * words);
                                let mut failed = Vec::with_capacity(graph.expanded);
                                for (words, states) in parts {
                                    actions.extend(words);
                                    failed.extend(states);
                                }
                                return Changes {
                                    values: std::mem::take(&mut values),
                                    actions,
                                    failed,
                                };
                            }
                            let (actions, failed) = evaluator.changed_actions(
                                &mut values,
                                (subscript, &steps.subscript),
                                words,
                            );
                            Changes {
                                values: std::mem::take(&mut values),
                                actions,
                                failed,
                            }
                        })
                    });
                    let mut answers;
                    if let (Some(steps), Some(changed)) = (steps, &mut changed) {
                        answers = match from_steps.remove(&position) {
                            Some(answers) => answers,
                            None => {
                                // The later ENABLED of the same subscript's steps are answered
                                // from them at once, but for the states whose steps failed to
                                // compare, which each evaluates in its turn.
                                let group: Vec<(usize, &EnabledSteps)> = (position..atoms.len())
                                    .filter_map(|at| match &atoms[at] {
                                        _ if at == position => Some((at, steps)),
                                        Atom::Enabled {
                                            steps: Some(other), ..
                                        } if !is_diameter_read
                                            && other.key == steps.key
                                            && (other.actions.is_none()
                                                || graph.labels.is_some())
                                            && graph.asked.is_none_or(|asked| {
                                                asked.get(at) == Some(&true)
                                            })
                                            && diameter_atoms.get(at) != Some(&true) =>
                                        {
                                            Some((at, other))
                                        }
                                        _ => None,
                                    })
                                    .collect();
                                let masks: Vec<Vec<u64>> = group
                                    .iter()
                                    .map(|&(_, steps)| actions_mask(steps, words))
                                    .collect();
                                let mut all =
                                    changed_answers(graph, changed, words, &masks, helpers.len())
                                        .into_iter();
                                let own = all.next().expect("the atom's own answers");
                                for (&(at, _), answers) in group.iter().skip(1).zip(all) {
                                    from_steps.insert(at, answers);
                                }
                                own
                            }
                        };
                        if changed.failed.contains(&true) {
                            for (index, answer) in answers[..graph.expanded].iter_mut().enumerate()
                            {
                                if graph.partial != Some(index) && changed.failed[index] {
                                    *answer = evaluator.enabled_from_steps(
                                        &mut changed.values,
                                        steps,
                                        index,
                                    );
                                }
                            }
                        }
                    } else {
                        answers = vec![UNKNOWN; graph.count];
                    }
                    match run {
                        Ok(eval) if is_shared && answers.contains(&UNKNOWN) => {
                            let asked = &answers;
                            let ran = on_helpers(
                                evaluator.machine,
                                helpers,
                                graph,
                                graph.count,
                                |index| usize::from(asked[index] == UNKNOWN),
                                |run, index, ran: &mut Vec<u8>| {
                                    ran.push(if asked[index] == UNKNOWN {
                                        run.state(index, eval)
                                    } else {
                                        UNKNOWN
                                    });
                                },
                            )
                            .concat();
                            for (answer, ran) in answers.iter_mut().zip(ran) {
                                if *answer == UNKNOWN {
                                    *answer = ran;
                                }
                            }
                        }
                        Ok(eval) if !is_shared => {
                            for (index, answer) in answers.iter_mut().enumerate() {
                                let from_steps = *answer;
                                let ran = if from_steps == UNKNOWN || is_live_checked {
                                    evaluator.evaluate_state(index, eval)
                                } else {
                                    UNKNOWN
                                };
                                keep_printed(evaluator.machine, &mut prints, index);
                                if from_steps != UNKNOWN && ran != UNKNOWN && from_steps != ran {
                                    return Err(ENABLED_DIFFERS);
                                }
                                if from_steps == UNKNOWN {
                                    *answer = ran;
                                }
                            }
                        }
                        _ => {}
                    }
                    if let (Some(steps), Some(changed)) = (steps, changed) {
                        changes.insert(steps.key, changed);
                    }
                    Table {
                        answers,
                        is_from_steps: steps.is_some(),
                        unknown: match (run, steps) {
                            (Err(reason), None) => Some(reason.clone()),
                            _ => None,
                        },
                        prints,
                    }
                }
            };
            whole = Some(match whole {
                None => table,
                Some(mut whole) => {
                    let offset = whole.answers.len();
                    whole.answers.extend(table.answers);
                    whole.prints.extend(
                        table
                            .prints
                            .into_iter()
                            .map(|(at, printed)| (at + offset, printed)),
                    );
                    whole
                }
            });
        }
        tables.push(whole.expect("an answer for each diameter"));
        if evaluator.differs {
            return Err(SUBSCRIPT_DIFFERS);
        }
    }
    evaluator.machine.has_atom_warned |= helpers.iter().any(|helper| helper.has_atom_warned);
    Ok(tables)
}

/// The atoms' answers as TLC evaluates them while it searches: each evaluated when the checker
/// asks, on the machine as it is then, so an atom reads the registers the search has set and the
/// search those the atom sets.
pub struct LiveAnswers<'m, 'p, 'g> {
    pub machine: RefCell<&'m mut Machine<'p>>,
    pub atoms: &'g [Atom],
    /// The states found so far, `width` ids each, and the steps taken.
    pub states: &'g Values,
    pub width: usize,
    pub edges: &'g [u32],
}

impl LiveAnswers<'_, '_, '_> {
    fn state(&self, index: u32) -> Cow<'_, [Id]> {
        self.states.read(index as usize)
    }

    fn of_state(&self, index: u32, eval: &Eval) -> Outcome<Id> {
        let machine = &mut **self.machine.borrow_mut();
        let epoch = machine.next_epoch();
        machine.set_current(&self.state(index), epoch);
        machine.set_next(&vec![UNASSIGNED; self.width]);
        eval(machine)
    }

    // `<<A>>_v` of a step as TLC's `LNAction#eval` evaluates it: v of each state, and A only
    // where they differ.
    fn of_step(
        &self,
        action: &Eval,
        subscript: Option<&Eval>,
        index: u32,
        next: u32,
    ) -> Outcome<Id> {
        if let Some(subscript) = subscript {
            let before = self.of_state(index, subscript)?;
            let after = self.of_state(next, subscript)?;
            if self.machine.borrow_mut().store.equals(before, after)? {
                return Ok(FALSE);
            }
        }
        let machine = &mut **self.machine.borrow_mut();
        let epoch = machine.next_epoch();
        machine.set_current(&self.state(index), epoch);
        machine.set_next(&self.state(next));
        action(machine)
    }
}

impl Answers for LiveAnswers<'_, '_, '_> {
    fn answer(&self, atom: u32, slot: Slot, _diameter: u32) -> Result<bool, Declined> {
        match self.evaluate(atom, slot)? {
            Ok(TRUE) => Ok(true),
            Ok(FALSE) => Ok(false),
            _ => Err(Declined::from(
                "a predicate the engine leaves to the interpreter",
            )),
        }
    }

    fn position(&self, _atom: u32, slot: Slot, _diameter: u32) -> usize {
        match slot {
            Slot::State(state) | Slot::Reached { state, .. } => state as usize,
            Slot::Step { edge, .. } => edge as usize,
            Slot::Stutter(state) => self.edges.len() + state as usize,
        }
    }
}

impl LiveAnswers<'_, '_, '_> {
    /// What evaluating the atom at the slot gives, or why the engine has no evaluation of it.
    pub fn evaluate(&self, atom: u32, slot: Slot) -> Result<Outcome<Id>, Declined> {
        Ok(match (self.atoms.get(atom as usize), slot) {
            (
                Some(Atom::State(eval) | Atom::Enabled { run: Ok(eval), .. }),
                Slot::State(index) | Slot::Reached { state: index, .. },
            ) => self.of_state(index, eval),
            (
                Some(Atom::Action {
                    action, subscript, ..
                }),
                Slot::Step { state, edge },
            ) => self.of_step(action, subscript.as_ref(), state, self.edges[edge as usize]),
            (
                Some(Atom::Action {
                    action, subscript, ..
                }),
                Slot::Stutter(state),
            ) => self.of_step(action, subscript.as_ref(), state, state),
            (
                Some(
                    Atom::Unknown(reason)
                    | Atom::Enabled {
                        run: Err(reason), ..
                    },
                ),
                _,
            ) => {
                return Err(Declined(reason.clone()));
            }
            _ => return Err(Declined::from("an atom the engine doesn't answer")),
        })
    }
}
