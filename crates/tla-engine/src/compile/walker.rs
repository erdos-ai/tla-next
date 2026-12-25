use std::cell::RefCell;
use std::collections::HashSet;
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, OnceLock};

use tla_ir::{Bound, Index, NodeId, NodeKind, Param, Pattern, Resolution, ScopeBinding, TextId};
use tla_values::store::{FALSE, KIND_SET, Outcome, TRUE};
use tla_values::{Bail, Id};

use super::lazy::{Lazy, Reference};
use super::nodes::{Binds, assign_bound};
use super::pieces::Pin;
use super::predicate::{Leaf, Predicate, Reject, Test};
use super::{
    Argument, Binding, CompileError, Compiled, Compiler, Compiling, Context, Definition,
    DefinitionForm, Operator, OperatorBody, OperatorKey, PRINT_SLOT, REGISTER_SLOT, Root,
    SEARCH_SLOTS, Scope, bind, decline, eval, leaf, lookup, pruned, unsupported,
};
use crate::footprint::Footprint;
use crate::machine::{Continue, Eval, Machine, Member, Printed, RuntimeWarning, Step, UNASSIGNED};

const FOUND: &str = "ENABLED found a successor";

pub(crate) const INFINITE_BOUND: &str = "enumerated a set TLC can't enumerate";

const HELD_STREAMED: &str =
    "unsupported: streaming a lazy set a variable or a bound name holds as TLC built it";

fn is_found(bail: &Bail) -> bool {
    bail.0 == FOUND
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct WalkOptions {
    pub is_init: bool,
    /// TLC evaluates the conjuncts left once every variable has a value, rather than walking
    /// them: for the initial predicate always, and for the next-state relation with warnings on.
    pub is_shortcut: bool,
}

#[derive(Clone, Copy)]
struct WalkContext<'c> {
    context: &'c Context,
    options: WalkOptions,
}

impl WalkContext<'_> {
    fn with_context(self, context: &Context) -> WalkContext<'_> {
        WalkContext {
            context,
            options: self.options,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct ActionOptions {
    pub is_init: bool,
    pub is_shortcut: bool,
    pub can_print: bool,
}

type Deferred = Result<Eval, Bail>;

type Unsorted = (Eval, Option<Reference>);

fn deferred(compiled: Compiling<Compiled>) -> Deferred {
    compiled.map(|compiled| compiled.eval).map_err(|error| {
        let reason = match error {
            CompileError::Bail(reason) | CompileError::Decline(reason) => reason,
        };
        Bail(Box::leak(reason.into_boxed_str()))
    })
}

fn run_deferred(machine: &mut Machine<'_>, deferred: &Deferred) -> Outcome<Id> {
    match deferred {
        Ok(evaluate) => evaluate(machine),
        Err(bail) => Err(*bail),
    }
}

fn step(
    walk: impl Fn(&mut Machine<'_>, &mut Continue<'_>) -> Outcome<()> + Send + Sync + 'static,
) -> Step {
    Arc::new(walk)
}

fn target<'m>(machine: &'m mut Machine<'_>, is_init: bool) -> &'m mut Vec<Id> {
    if is_init {
        &mut machine.cur
    } else {
        &mut machine.next
    }
}

pub(super) fn element_at(machine: &Machine<'_>, id: Id, position: u32) -> Id {
    if machine.store.kind_of(id) == KIND_SET {
        machine.store.element_at(id, position)
    } else {
        machine.store.get_range_value(id, position)
    }
}

#[derive(Clone)]
pub(super) struct Ordered {
    pub(super) eval: Eval,
    is_ordered: bool,
}

impl Ordered {
    pub(super) fn checked(self, set: Compiled) -> Ordered {
        let (inner, is_ordered) = (self.eval, self.is_ordered);
        Ordered {
            eval: eval(move |machine| {
                let id = inner(machine)?;
                if is_ordered || machine.store.kind_of(id) == KIND_SET {
                    let size = machine.store.size_of(id);
                    set.check_enumerated(machine, id, size)?;
                }
                Ok(id)
            }),
            is_ordered,
        }
    }

    pub(super) fn size(&self, machine: &Machine<'_>, id: Id) -> Outcome<u32> {
        if self.is_ordered || machine.store.kind_of(id) == KIND_SET {
            Ok(machine.store.size_of(id))
        } else {
            Err(Bail("an action quantified over a non-set"))
        }
    }
}

type Rest = Option<Step>;

pub(crate) struct WalkPartition {
    whole: Step,
    bound: Option<Level>,
    branches: Arc<[Rest]>,
}

impl crate::machine::Program {
    pub(crate) fn next_partitions(&self, next: &Step, count: usize) -> Option<Vec<Step>> {
        let plan = self.next_partition.as_ref()?;
        let count = if plan.bound.is_none() {
            count.min(plan.branches.len())
        } else {
            count
        };
        if count < 2 || !Arc::ptr_eq(next, &plan.whole) {
            return None;
        }
        Some((0..count).map(|part| plan.slice(part, count)).collect())
    }
}

impl WalkPartition {
    fn slice(&self, part: usize, count: usize) -> Step {
        let bound = self.bound.clone();
        let branches = Arc::clone(&self.branches);
        step(move |machine, on_complete| {
            let domain = match &bound {
                Some((set, ..)) => {
                    let id = (set.eval)(machine)?;
                    Some((id, set.size(machine, id)?))
                }
                None => None,
            };
            let width = branches.len() as u64;
            let total = width * domain.map_or(1, |(_, size)| u64::from(size));
            let at = |part: usize| {
                let (part, count) = (part as u64, count as u64);
                (total / count) * part + part.min(total % count)
            };
            let (mut start, end) = (at(part), at(part + 1));
            while start < end {
                let branch = start % width;
                let length = (width - branch).min(end - start);
                if let (Some((id, _)), Some((_, slots, binds))) = (domain, &bound) {
                    let element = machine.store.element_at(id, (start / width) as u32);
                    assign_bound(machine, slots, *binds, element)?;
                }
                for action in &branches[branch as usize..(branch + length) as usize] {
                    run_rest(action, machine, on_complete)?;
                }
                start += length;
            }
            Ok(())
        })
    }
}

#[inline(always)]
fn run_rest(rest: &Rest, machine: &mut Machine<'_>, on_complete: &mut Continue<'_>) -> Outcome<()> {
    match rest {
        Some(step) => step(machine, on_complete),
        None => on_complete(machine),
    }
}

const UNSET: u8 = 0;
const SET: u8 = 1;
const EITHER: u8 = 2;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Known {
    states: Vec<u8>,
    beyond: u8,
    sources: Vec<(u32, Assigned)>,
}

/// How the first assignment of a variable on a path built its value: TLC binds the variable to
/// the very value an expression built (`x' = e`), or to the element of the set it enumerates
/// (`x' \in S`, and `x' \subseteq S`, an element of SUBSET S), which a print of the variable later
/// in the conjunction prints as TLC built it (`Tool.getInitStates`, `Tool.getNextStates`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Assigned {
    Value(NodeId),
    Element(NodeId),
    Subset(NodeId),
}

/// Whether TLC's shortcut past the rest of a conjunction applies on a path, which it does where
/// every variable has a value (`registers.assigned` equals the width).
enum Shortcut {
    Never,
    Always,
    Maybe,
}

impl Known {
    fn start() -> Known {
        Known {
            states: Vec::new(),
            beyond: UNSET,
            sources: Vec::new(),
        }
    }

    fn unknown() -> Known {
        Known {
            states: Vec::new(),
            beyond: EITHER,
            sources: Vec::new(),
        }
    }

    fn get(&self, variable: u32) -> u8 {
        self.states
            .get(variable as usize)
            .copied()
            .unwrap_or(self.beyond)
    }

    fn with(&self, variable: u32, state: u8) -> Known {
        let mut known = self.clone();
        let index = variable as usize;
        if known.states.len() <= index {
            known.states.resize(index + 1, known.beyond);
        }
        known.states[index] = state;
        known.sources.retain(|&(assigned, _)| assigned != variable);
        known
    }

    fn with_source(&self, variable: u32, source: Option<Assigned>) -> Known {
        let mut known = self.with(variable, SET);
        if let Some(source) = source {
            known.sources.push((variable, source));
        }
        known
    }

    pub(crate) fn source(&self, variable: u32) -> Option<Assigned> {
        self.sources
            .iter()
            .find(|&&(assigned, _)| assigned == variable)
            .map(|&(_, source)| source)
    }

    fn opaque(&self) -> Known {
        Known {
            states: self
                .states
                .iter()
                .map(|&state| if state == SET { SET } else { EITHER })
                .collect(),
            beyond: EITHER,
            sources: self.sources.clone(),
        }
    }

    fn shortcut(&self, width: u32) -> Shortcut {
        let assigned = self.states.iter().filter(|&&state| state == SET).count() as u64;
        let either = if self.beyond == EITHER {
            u64::MAX
        } else {
            self.states.iter().filter(|&&state| state == EITHER).count() as u64
        };
        let width = u64::from(width);
        if either == 0 {
            if assigned == width {
                Shortcut::Always
            } else {
                Shortcut::Never
            }
        } else if assigned > width || assigned.saturating_add(either) < width {
            Shortcut::Never
        } else {
            Shortcut::Maybe
        }
    }
}

type Pins = Box<[(u32, Id)]>;

type Then<'t, 'a> = dyn FnMut(&mut Compiler<'a>, &Known) -> Compiling<Rest> + 't;

struct Shared<'s, 't, 'a> {
    then: &'s mut Then<'t, 'a>,
    compiled: Vec<(Known, Rest)>,
}

const SHARED_PATHS: usize = 4;

const WALK_SPECIALISATIONS: usize = 256;

impl<'s, 't, 'a> Shared<'s, 't, 'a> {
    fn new(then: &'s mut Then<'t, 'a>) -> Self {
        Shared {
            then,
            compiled: Vec::new(),
        }
    }

    fn call(&mut self, compiler: &mut Compiler<'a>, known: &Known) -> Compiling<Rest> {
        let known = if (self.compiled.len() >= SHARED_PATHS
            || compiler.specialisations >= WALK_SPECIALISATIONS)
            && !self.compiled.iter().any(|(seen, _)| seen == known)
        {
            Known::unknown()
        } else {
            known.clone()
        };
        if let Some((_, rest)) = self.compiled.iter().find(|(seen, _)| *seen == known) {
            return Ok(rest.clone());
        }
        compiler.specialisations += 1;
        let rest = (self.then)(compiler, &known)?;
        self.compiled.push((known, rest.clone()));
        Ok(rest)
    }
}

#[derive(Clone)]
enum Source {
    Value(Eval),
    Held(Eval, Option<Reference>, Arc<AtomicBool>),
    Current,
}

enum Op {
    Check(Eval, &'static str),
    Holds(Test),
    Assign(u32, Source),
    Test(u32, Source),
    Unchanged(u32, NodeId),
    /// TLC's shortcut passes a conjunct it would walk (`shortcuts.isPastWalk`).
    PastWalk,
}

#[inline(always)]
fn read_source(machine: &mut Machine<'_>, source: &Source, variable: u32) -> Outcome<Id> {
    match source {
        Source::Value(value) | Source::Held(value, ..) => value(machine),
        Source::Current => Ok(machine.cur[variable as usize]),
    }
}

struct Segment<const IS_INIT: bool> {
    ops: Box<[Op]>,
    assigns: Box<[u32]>,
    is_holding: bool,
    rest: Rest,
}

impl<const IS_INIT: bool> Segment<IS_INIT> {
    #[inline(always)]
    fn apply(&self, machine: &mut Machine<'_>, op: &Op) -> Outcome<bool> {
        match op {
            Op::Check(evaluate, reason) => match evaluate(machine)? {
                TRUE => Ok(true),
                FALSE => Ok(false),
                _ => Err(Bail(reason)),
            },
            Op::Holds(test) => test(machine),
            Op::Assign(variable, source) => {
                let value = read_source(machine, source, *variable)?;
                if let Source::Held(_, reference, is_streamed) = source
                    && is_streamed.load(Ordering::Relaxed)
                {
                    let lazy = match reference {
                        Some(reference) => Some(reference(machine)?),
                        None => None,
                    };
                    if lazy.as_ref().is_none_or(Lazy::may_stream_duplicates) {
                        machine.held[*variable as usize] = Some((value, lazy));
                    }
                }
                target(machine, IS_INIT)[*variable as usize] = value;
                machine.note_assigned(*variable as usize, value, IS_INIT);
                machine.assigned += 1;
                Ok(true)
            }
            Op::Test(variable, source) => {
                let value = read_source(machine, source, *variable)?;
                let current = target(machine, IS_INIT)[*variable as usize];
                Ok(current == value || machine.store.equals(current, value)?)
            }
            Op::Unchanged(variable, node) => {
                let current = machine.next[*variable as usize];
                let previous = machine.cur[*variable as usize];
                let equal = current == previous || machine.store.equals(current, previous)?;
                if !equal {
                    if machine.guarding_atom_warnings {
                        return Err(Bail(super::ATOM_WARNING));
                    }
                    machine
                        .output
                        .push(Printed::Warning(RuntimeWarning::Unchanged {
                            node: *node,
                            variable: *variable,
                        }));
                }
                Ok(equal)
            }
            Op::PastWalk => {
                machine.is_past_walk = true;
                Ok(true)
            }
        }
    }

    fn run(&self, machine: &mut Machine<'_>, on_complete: &mut Continue<'_>) -> Outcome<()> {
        let mut count = 0;
        let result = 'walk: {
            for op in &self.ops {
                match self.apply(machine, op) {
                    Ok(true) => count += usize::from(matches!(op, Op::Assign(..))),
                    Ok(false) => break 'walk Ok(()),
                    Err(bail) => break 'walk Err(bail),
                }
            }
            run_rest(&self.rest, machine, on_complete)
        };
        for &variable in self.assigns[..count].iter().rev() {
            target(machine, IS_INIT)[variable as usize] = UNASSIGNED;
            if self.is_holding
                && let Some(held) = machine.held.get_mut(variable as usize)
            {
                *held = None;
            }
        }
        machine.assigned -= count as u32;
        result
    }
}

fn guard(compiled: Compiled) -> Op {
    match &compiled.predicate {
        Some(predicate) => Op::Holds(predicate.build()),
        None => Op::Check(compiled.eval, "a conjunct that isn't a boolean"),
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Leading {
    variable: u32,
    slot: u32,
    constant: Id,
}

impl Leading {
    fn of(compiled: &Compiled) -> Option<Leading> {
        match &**compiled.predicate.as_ref()? {
            Predicate::Equal {
                left: Leaf::ApplyVar { variable, slot, .. },
                right: Leaf::Constant(constant),
                is_equal: true,
            } => Some(Leading {
                variable: *variable,
                slot: *slot,
                constant: *constant,
            }),
            _ => None,
        }
    }
}

fn step_address(step: &Step) -> usize {
    Arc::as_ptr(step).cast::<()>() as usize
}

fn segment(ops: Vec<Op>, rest: Rest, is_init: bool) -> Rest {
    if ops.is_empty() {
        return rest;
    }
    let assigns = ops
        .iter()
        .filter_map(|op| match op {
            Op::Assign(variable, _) => Some(*variable),
            _ => None,
        })
        .collect();
    let is_holding = ops
        .iter()
        .any(|op| matches!(op, Op::Assign(_, Source::Held(..))));
    let ops = ops.into_boxed_slice();
    Some(if is_init {
        let segment = Segment::<true> {
            ops,
            assigns,
            is_holding,
            rest,
        };
        step(move |machine, on_complete| segment.run(machine, on_complete))
    } else {
        let segment = Segment::<false> {
            ops,
            assigns,
            is_holding,
            rest,
        };
        step(move |machine, on_complete| segment.run(machine, on_complete))
    })
}

fn either_step(
    variable: u32,
    source: Source,
    rest: Rest,
    is_init: bool,
    warning: Option<NodeId>,
) -> Step {
    let index = variable as usize;
    step(move |machine, on_complete| {
        let value = read_source(machine, &source, variable)?;
        let current = target(machine, is_init)[index];
        if current == UNASSIGNED {
            target(machine, is_init)[index] = value;
            machine.note_assigned(index, value, is_init);
            machine.assigned += 1;
            let result = run_rest(&rest, machine, on_complete);
            target(machine, is_init)[index] = UNASSIGNED;
            machine.assigned -= 1;
            return result;
        }
        if current == value || machine.store.equals(current, value)? {
            return run_rest(&rest, machine, on_complete);
        }
        if let Some(node) = warning {
            if machine.guarding_atom_warnings {
                return Err(Bail(super::ATOM_WARNING));
            }
            machine
                .output
                .push(Printed::Warning(RuntimeWarning::Unchanged {
                    node,
                    variable,
                }));
        }
        Ok(())
    })
}

fn streams_unlike(
    machine: &mut Machine<'_>,
    lazy: Option<&Lazy>,
    is_itself: bool,
) -> Outcome<bool> {
    match lazy {
        None => Ok(true),
        Some(lazy) if is_itself => lazy.streams_unnormalized(machine),
        Some(lazy) => Ok(lazy.may_stream_duplicates()),
    }
}

fn deferred_eval(deferred: Deferred) -> Eval {
    match deferred {
        Ok(evaluate) => evaluate,
        Err(bail) => Arc::new(move |_: &mut Machine<'_>| Err(bail)),
    }
}

enum Shape {
    Assign(u32, NodeId),
    Unchanged(Vec<(u32, NodeId)>),
    Guard,
    Branch,
}

struct Item {
    node: NodeId,
    shape: Shape,
}

#[derive(Clone, Copy)]
struct ConjunctCursor<'i> {
    items: &'i [Item],
    index: usize,
    first_variable: usize,
}

impl<'i> ConjunctCursor<'i> {
    fn start(items: &'i [Item]) -> Self {
        Self {
            items,
            index: 0,
            first_variable: 0,
        }
    }

    fn remaining(self) -> &'i [Item] {
        &self.items[self.index..]
    }

    fn next(self) -> Self {
        Self {
            index: self.index + 1,
            first_variable: 0,
            ..self
        }
    }
}

struct WalkedForall {
    levels: Vec<(Ordered, u32)>,
    body: Step,
    guard: Option<Deferred>,
    is_init: bool,
    width: u32,
}

struct ForallRun {
    sets: Vec<(Id, u64, Id)>,
    count: u64,
}

impl WalkedForall {
    fn bind(&self, run: &ForallRun, machine: &mut Machine<'_>, index: u64) {
        let binding = if index == 0 { 0 } else { run.count - index };
        for (level, &(set, stride, _)) in run.sets.iter().enumerate() {
            let size = u64::from(machine.store.size_of(set));
            let position = ((binding / stride) % size) as u32;
            let element = element_at(machine, set, position);
            machine.locals[self.levels[level].1 as usize] = element;
        }
    }

    fn restore(&self, run: &ForallRun, machine: &mut Machine<'_>) {
        for (level, &(_, _, saved)) in run.sets.iter().enumerate() {
            machine.locals[self.levels[level].1 as usize] = saved;
        }
    }

    fn visit(
        &self,
        run: &ForallRun,
        machine: &mut Machine<'_>,
        index: u64,
        on_complete: &mut Continue<'_>,
    ) -> Outcome<()> {
        if index == run.count {
            self.restore(run, machine);
            return on_complete(machine);
        }
        if index > 0 && self.is_init && machine.assigned == self.width {
            let guard = self.guard.as_ref().expect("a guard for the shortcut");
            for rest in index..run.count {
                self.bind(run, machine, rest);
                let value = run_deferred(machine, guard)?;
                if value == FALSE {
                    return Ok(());
                }
                if value != TRUE {
                    return Err(Bail("a conjunct that isn't a boolean"));
                }
            }
            self.restore(run, machine);
            return on_complete(machine);
        }
        self.bind(run, machine, index);
        (self.body)(machine, &mut |machine: &mut Machine<'_>| {
            self.visit(run, machine, index + 1, on_complete)?;
            self.bind(run, machine, index);
            Ok(())
        })
    }

    fn run(&self, machine: &mut Machine<'_>, on_complete: &mut Continue<'_>) -> Outcome<()> {
        let mut sets = Vec::with_capacity(self.levels.len());
        let mut bindings = 1u64;
        for (set, slot) in &self.levels {
            let id = (set.eval)(machine)?;
            let size = set.size(machine, id)?;
            sets.push((id, bindings, machine.locals[*slot as usize]));
            bindings = bindings.checked_mul(u64::from(size)).ok_or(Bail(
                "an action quantified over more bindings than the engine counts",
            ))?;
        }
        let run = ForallRun {
            sets,
            count: bindings,
        };
        self.visit(&run, machine, 0, on_complete)
    }
}

pub(crate) struct WalkedFunction {
    body: NodeId,
    scope: Option<Rc<Scope>>,
    is_primed: bool,
    can_print: bool,
    is_init: bool,
    is_shortcut: bool,
    known: Known,
    slot: u32,
    walk: Arc<OnceLock<(Rest, u32)>>,
}

pub(crate) struct WalkedOperator {
    key: OperatorKey,
    _operator: Option<Rc<Operator>>,
    variables: Vec<Option<(u32, bool)>>,
    is_primed: bool,
    can_print: bool,
    is_init: bool,
    is_shortcut: bool,
    known: Known,
    slots: Vec<Option<u32>>,
    start: u32,
    walk: Arc<OnceLock<(Rest, u32)>>,
}

struct RecursiveApplication {
    key: OperatorKey,
    operator: Option<Rc<Operator>>,
    params: Vec<Param>,
    body: NodeId,
    base: Context,
}

struct LazyApplication<'a> {
    bounds: &'a [Bound],
    body: NodeId,
    base: Context,
    is_recursive: bool,
}

fn get_bound_slots(scope: &Option<Rc<Scope>>, slots: &mut Vec<u32>, seen: &mut HashSet<usize>) {
    let mut current = scope.clone();
    while let Some(node) = current {
        if !seen.insert(Rc::as_ptr(&node) as usize) {
            return;
        }
        match &node.binding {
            Binding::Slot(slot) => slots.push(*slot),
            Binding::Argument(argument) => {
                get_bound_slots(&super::argument_context(argument).scope, slots, seen)
            }
            Binding::Operator(operator) => {
                get_bound_slots(&super::operator_context(operator).scope, slots, seen)
            }
            _ => {}
        }
        current = node.parent.clone();
    }
}

#[derive(Clone)]
pub(crate) struct PrintSources {
    pub(crate) item: NodeId,
    pub(crate) is_init: bool,
    pub(crate) known: Known,
}

impl<'a> Compiler<'a> {
    fn walk_depth(&mut self) -> Compiling<()> {
        if self.depth > super::MAXIMUM_EXPANSION {
            return unsupported("expansion too deep");
        }
        Ok(())
    }

    fn operator_text(&self, node: NodeId) -> Option<(&'a str, &'a [NodeId], bool)> {
        match self.node(node).1 {
            NodeKind::Apply { name, args } => Some((self.text(name.text), args, name.is_local)),
            _ => None,
        }
    }

    pub(crate) fn resolve_action(
        &mut self,
        node: NodeId,
        context: &Context,
    ) -> Compiling<Option<(NodeId, Context)>> {
        self.resolve_operator(node, context, false)
    }

    fn resolve_operator(
        &mut self,
        node: NodeId,
        context: &Context,
        is_recursive_taken: bool,
    ) -> Compiling<Option<(NodeId, Context)>> {
        match self.node(node).1 {
            NodeKind::Identifier(name) => {
                if name.is_local
                    && let Some(found) = lookup(&context.scope, name.text)
                {
                    return Ok(match &found.binding {
                        // A name whose expression reads no state and may reach a startup
                        // definition that failed as TLC started compiles as the name
                        // (`compile_binding`), whose read declines where evaluating that
                        // definition again has an effect (`guard_retried_effects`): TLC's
                        // `getInitStatesAppl` and `getNextStates` evaluate the expression again
                        // at each read of the name.
                        Binding::Argument(argument)
                            if self.is_stateless_argument(argument, 0)
                                && self.reaches_startup_definition(argument) =>
                        {
                            None
                        }
                        Binding::Argument(argument) => Some((
                            argument.expression,
                            super::argument_context(argument)
                                .primed(argument.context.is_primed || context.is_primed),
                        )),
                        _ => None,
                    });
                }
                let Resolution::Definition(index) = name.resolution else {
                    return Ok(None);
                };
                let definition = self.definition(self.ir.definitions[index as usize]);
                // A definition TLC evaluates at startup keeps its value, so it isn't walked.
                Ok(match &definition.form {
                    DefinitionForm::Operator(params)
                        if params.is_empty()
                            && !self.ir.model.startup.definitions.contains(&index) =>
                    {
                        Some((definition.body, context.global(context.can_print)))
                    }
                    _ => None,
                })
            }
            NodeKind::Apply { name, args } => {
                if name.is_local
                    && let Some(found) = lookup(&context.scope, name.text)
                {
                    let Binding::Operator(operator) = &found.binding else {
                        return Ok(None);
                    };
                    let OperatorBody::Node(body) = operator.body else {
                        return Ok(None);
                    };
                    if operator.is_recursive && !is_recursive_taken {
                        return Ok(None);
                    }
                    let operator = Rc::clone(operator);
                    let base = super::operator_context(&operator)
                        .primed(context.is_primed || operator.context.is_primed);
                    let callee =
                        self.bind_arguments(&operator.params, args, Some(body), context, base)?;
                    return Ok(Some((body, callee)));
                }
                let Resolution::Definition(index) = name.resolution else {
                    return Ok(None);
                };
                let definition = self.definition(self.ir.definitions[index as usize]);
                let DefinitionForm::Operator(params) = &definition.form else {
                    return Ok(None);
                };
                if definition.flags & Definition::RECURSIVE != 0 && !is_recursive_taken {
                    return Ok(None);
                }
                // IOUtils's Serialize, which `Json.textSerialize` overrides: TLC evaluates the
                // Java method as the action's guard (`getNextStatesApplEvalAppl`), and walks no
                // body.
                if self.is_text_serialized(self.ir.definitions[index as usize], params.len()) {
                    return Ok(None);
                }
                let callee = self.bind_arguments(
                    params,
                    args,
                    Some(definition.body),
                    context,
                    context.global(context.can_print),
                )?;
                Ok(Some((definition.body, callee)))
            }
            _ => Ok(None),
        }
    }

    fn resolve_lazy_application(
        &mut self,
        node: NodeId,
        context: &Context,
    ) -> Compiling<Option<LazyApplication<'a>>> {
        let NodeKind::FunctionApplication { function, .. } = self.node(node).1 else {
            return Ok(None);
        };
        let (bounds, body, base, is_recursive) = match self.node(*function).1 {
            NodeKind::FunctionConstruction { bounds, body, .. } => {
                (bounds, *body, context.clone(), false)
            }
            NodeKind::Identifier(name) if name.is_local => {
                let Some(found) = lookup(&context.scope, name.text) else {
                    return Ok(None);
                };
                match &found.binding {
                    Binding::Recursive { definition, .. } => {
                        let definition = self.definition(*definition);
                        let DefinitionForm::Function(bounds) = &definition.form else {
                            return Ok(None);
                        };
                        (
                            bounds,
                            definition.body,
                            context.with_scope(Some(Rc::clone(&found))),
                            true,
                        )
                    }
                    Binding::Value {
                        lazy: Some(lazy), ..
                    } => {
                        let definition = self.definition(lazy.definition);
                        let DefinitionForm::Function(bounds) = &definition.form else {
                            return Ok(None);
                        };
                        (
                            bounds,
                            definition.body,
                            context.with_scope(lazy.context.scope.clone()),
                            false,
                        )
                    }
                    _ => return Ok(None),
                }
            }
            // A function a definition gives, which TLC keeps lazy unless it evaluated it at
            // startup.
            NodeKind::Identifier(name) => {
                let Resolution::Definition(index) = name.resolution else {
                    return Ok(None);
                };
                let node = self.ir.definitions[index as usize];
                if self.startup_definitions.contains_key(&node) {
                    return Ok(None);
                }
                let definition = self.definition(node);
                let DefinitionForm::Function(bounds) = &definition.form else {
                    return Ok(None);
                };
                let is_recursive =
                    definition.flags & (Definition::RECURSIVE | Definition::SELF_REFERENTIAL) != 0;
                let scope = is_recursive.then(|| self.global_function_scope(node));
                (
                    bounds,
                    definition.body,
                    context.global(context.can_print).with_scope(scope),
                    is_recursive,
                )
            }
            _ => return Ok(None),
        };
        Ok(Some(LazyApplication {
            bounds,
            body,
            base,
            is_recursive,
        }))
    }

    fn get_assignable(
        &mut self,
        node: NodeId,
        context: &Context,
        is_primed: bool,
        depth: u32,
    ) -> Compiling<Option<u32>> {
        if depth > 50 {
            return Ok(None);
        }
        let name = match self.node(node).1 {
            NodeKind::Prime(inner) if is_primed => {
                return self.get_assignable(*inner, context, false, depth + 1);
            }
            // TLC's getPrimedVar looks through a LET and a label to the primed variable.
            NodeKind::Let {
                definitions, body, ..
            } => {
                let inner = self.bind_let_definitions(definitions, *body, context, false)?;
                return self.get_assignable(*body, &inner, is_primed, depth + 1);
            }
            NodeKind::Label { body, .. } => {
                return self.get_assignable(*body, context, is_primed, depth + 1);
            }
            NodeKind::Identifier(name) => *name,
            _ => return Ok(None),
        };
        if name.is_local {
            return match self.resolve_action(node, context)? {
                Some((body, inner)) => self.get_assignable(body, &inner, is_primed, depth + 1),
                None => Ok(None),
            };
        }
        if let Resolution::Variable(index) = name.resolution {
            if is_primed {
                return Ok(None);
            }
            self.note_variable(index)?;
            return Ok(Some(index));
        }
        match self.resolve_action(node, context)? {
            Some((body, inner)) => self.get_assignable(body, &inner, is_primed, depth + 1),
            None => Ok(None),
        }
    }

    fn get_assignable_index(
        &mut self,
        node: NodeId,
        context: &Context,
        is_init: bool,
    ) -> Compiling<Option<u32>> {
        self.get_assignable(node, context, !is_init, 0)
    }

    pub(crate) fn get_unchanged_indices(
        &mut self,
        node: NodeId,
        context: &Context,
        depth: u32,
    ) -> Compiling<Option<Vec<(u32, NodeId)>>> {
        if depth > 50 {
            return Ok(None);
        }
        if let Some(variable) = self.get_assignable(node, context, false, depth)? {
            return Ok(Some(vec![(variable, node)]));
        }
        match self.node(node).1 {
            NodeKind::Tuple(elements) => {
                let mut indices = Vec::new();
                for &element in elements {
                    match self.get_unchanged_indices(element, context, depth + 1)? {
                        Some(found) => indices.extend(found),
                        None => return Ok(None),
                    }
                }
                Ok(Some(indices))
            }
            NodeKind::Identifier(name) => {
                if !name.is_local
                    && let Resolution::Variable(index) = name.resolution
                {
                    return Ok(Some(vec![(index, node)]));
                }
                match self.resolve_action(node, context)? {
                    Some((body, inner)) => self.get_unchanged_indices(body, &inner, depth + 1),
                    None => Ok(None),
                }
            }
            _ => Ok(None),
        }
    }

    fn is_possibly_assignable(&self, node: NodeId) -> bool {
        matches!(self.node(node).1, NodeKind::Let { .. })
    }

    fn compile_printing(
        &mut self,
        node: NodeId,
        walk: WalkContext<'_>,
        known: &Known,
    ) -> Compiling<Compiled> {
        let WalkContext { context, options } = walk;
        let sources = PrintSources {
            item: node,
            is_init: options.is_init,
            known: known.clone(),
        };
        let outer = self.print_sources.replace(sources);
        let compiled = self.compile(node, context);
        self.print_sources = outer;
        compiled
    }

    pub(crate) fn is_printed_variable(&self, variable: u32) -> bool {
        self.printed_variables
            .get_or_init(|| {
                let arena = &self.ir.nodes.arena;
                let mut variables = HashSet::new();
                let mut pending: Vec<NodeId> = arena
                    .iter()
                    .filter_map(|node| match &node.kind {
                        NodeKind::Apply { name, args }
                            if !name.is_local
                                && matches!(name.resolution, Resolution::Builtin(index)
                                if matches!(
                                    &*self.ir.texts[self.ir.builtins[index as usize].name as usize],
                                    "Print" | "PrintT"
                                )) =>
                        {
                            Some(args.clone())
                        }
                        _ => None,
                    })
                    .flatten()
                    .collect();
                let mut seen = HashSet::new();
                while let Some(node) = pending.pop() {
                    if !seen.insert(node) {
                        continue;
                    }
                    let kind = &arena[node as usize].kind;
                    if let NodeKind::Identifier(name) = kind
                        && !name.is_local
                        && let Resolution::Variable(variable) = name.resolution
                    {
                        variables.insert(variable);
                    }
                    pending.extend(kind.children());
                }
                variables
            })
            .contains(&variable)
    }

    fn is_guard(&mut self, node: NodeId, context: &Context, is_init: bool) -> Compiling<bool> {
        match self.node(node).1 {
            NodeKind::Label { .. }
            | NodeKind::And(_)
            | NodeKind::Or(_)
            | NodeKind::Exists { .. }
            | NodeKind::Forall { .. }
            | NodeKind::If { .. }
            | NodeKind::Case { .. }
            | NodeKind::Let { .. }
            | NodeKind::Unchanged(_)
            | NodeKind::BoxAction { .. }
            | NodeKind::AngleAction { .. }
            | NodeKind::FunctionApplication { .. } => Ok(false),
            NodeKind::Identifier(_) => Ok(self.resolve_action(node, context)?.is_none()),
            NodeKind::Apply { name, args } => {
                let operator = self.text(name.text);
                if operator == "=>" || (!name.is_local && operator == "$Nop") {
                    return Ok(false);
                }
                if matches!(operator, "=" | "\\in" | "\\subseteq") && !args.is_empty() {
                    if self
                        .get_assignable_index(args[0], context, is_init)?
                        .is_some()
                    {
                        return Ok(false);
                    }
                    if self.is_possibly_assignable(args[0]) {
                        return Ok(false);
                    }
                }
                Ok(self.resolve_action(node, context)?.is_none()
                    && !self.is_recursive_walk(node, context, is_init)?)
            }
            _ => Ok(true),
        }
    }

    pub(super) fn children(&self, node: NodeId) -> Vec<NodeId> {
        self.node(node).1.children()
    }

    fn has_walk(
        &mut self,
        node: NodeId,
        context: &Context,
        is_assigning: bool,
        is_init: bool,
        depth: u32,
    ) -> Compiling<bool> {
        if depth > 30 {
            return Ok(true);
        }
        let kind = self.node(node).1;
        let is_found = if is_assigning {
            matches!(kind, NodeKind::Prime(_) | NodeKind::Unchanged(_))
        } else {
            matches!(kind, NodeKind::Or(_) | NodeKind::Exists { .. })
        };
        if is_found {
            return Ok(true);
        }
        if is_assigning
            && is_init
            && let NodeKind::Apply { name, args } = kind
            && !name.is_local
            && matches!(self.text(name.text), "=" | "\\in")
            && self.get_assignable_index(args[0], context, true)?.is_some()
        {
            return Ok(true);
        }
        if matches!(kind, NodeKind::Apply { .. } | NodeKind::Identifier(_))
            && let Some((body, inner)) = self.resolve_action(node, context)?
            && self.has_walk(body, &inner, is_assigning, is_init, depth + 1)?
        {
            return Ok(true);
        }
        // TLC computes the initial states building a function at once, but a recursive one, so it
        // walks only a recursive function's body there.
        if matches!(kind, NodeKind::FunctionApplication { .. })
            && let Some(lazy) = self.resolve_lazy_application(node, context)?
            && (!is_init || lazy.is_recursive)
            && self.has_walk(lazy.body, &lazy.base, is_assigning, is_init, depth + 1)?
        {
            return Ok(true);
        }
        for child in self.children(node) {
            if self.has_walk(child, context, is_assigning, is_init, depth + 1)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn walk_recursive_application(
        &mut self,
        lazy: &LazyApplication<'a>,
        args: &[NodeId],
        walk: WalkContext<'_>,
        known: &Known,
        then: &mut Then<'_, 'a>,
    ) -> Compiling<Rest> {
        let WalkContext { context, options } = walk;
        let ([bound], [argument]) = (lazy.bounds, args) else {
            return unsupported("walking a recursive function of several arguments");
        };
        if !matches!(bound.pattern, Pattern::Name(_)) {
            return unsupported("walking a recursive function over a tuple pattern");
        }
        let argument = self.compile(*argument, context)?.eval;
        let set = self.compile(bound.set, &lazy.base)?;
        let member = self.member_test(&set);
        let is_walked = |walked: &&WalkedFunction| {
            walked.body == lazy.body
                && match (&walked.scope, &lazy.base.scope) {
                    (Some(walked), Some(scope)) => Rc::ptr_eq(walked, scope),
                    (walked, scope) => walked.is_none() && scope.is_none(),
                }
                && walked.is_primed == lazy.base.is_primed
                && walked.can_print == lazy.base.can_print
                && walked.is_init == options.is_init
                && walked.is_shortcut == options.is_shortcut
                && walked.known == *known
        };
        let found = self
            .walked_functions
            .iter()
            .find(is_walked)
            .map(|walked| (walked.slot, Arc::clone(&walked.walk)));
        let (slot, walk) = match found {
            Some(found) => found,
            None => {
                let binder = self.bind_bound(&bound.pattern, &lazy.base);
                let slot = binder.slots[0];
                let walk = Arc::new(OnceLock::new());
                self.walked_functions.push(WalkedFunction {
                    body: lazy.body,
                    scope: lazy.base.scope.clone(),
                    is_primed: lazy.base.is_primed,
                    can_print: lazy.base.can_print,
                    is_init: options.is_init,
                    is_shortcut: options.is_shortcut,
                    known: known.clone(),
                    slot,
                    walk: Arc::clone(&walk),
                });
                let body = self.walk(
                    lazy.body,
                    WalkContext {
                        context: &binder.context,
                        options,
                    },
                    known,
                    &mut |_, after: &Known| {
                        if after == known {
                            Ok(None)
                        } else {
                            unsupported("walking a recursive function that assigns")
                        }
                    },
                );
                let body = match body {
                    Ok(body) => body,
                    Err(error) => {
                        self.walked_functions
                            .retain(|walked| !Arc::ptr_eq(&walked.walk, &walk));
                        return Err(error);
                    }
                };
                let _ = walk.set((body, self.program.slot_count as u32));
                (slot, walk)
            }
        };
        let rest = then(self, known)?;
        Ok(Some(step(move |machine, on_complete| {
            let value = argument(machine)?;
            if !member(machine, value)? {
                return Err(Bail("applied a function outside its domain"));
            }
            let (body, end) = walk
                .get()
                .expect("a recursive function's walk run before it compiled");
            let slots = slot as usize..*end as usize;
            let caller = machine.locals[slots.clone()].to_vec();
            machine.locals[slot as usize] = value;
            let result = machine.nested(|machine| {
                run_rest(body, machine, &mut |machine| {
                    let callee = machine.locals[slots.clone()].to_vec();
                    machine.locals[slots.clone()].copy_from_slice(&caller);
                    let result = run_rest(&rest, machine, on_complete);
                    machine.locals[slots.clone()].copy_from_slice(&callee);
                    result
                })
            });
            machine.locals[slots].copy_from_slice(&caller);
            result
        })))
    }

    fn resolve_recursive_operator(
        &mut self,
        node: NodeId,
        context: &Context,
    ) -> Option<RecursiveApplication> {
        let NodeKind::Apply { name, .. } = self.node(node).1 else {
            return None;
        };
        if name.is_local
            && let Some(found) = lookup(&context.scope, name.text)
        {
            let Binding::Operator(operator) = &found.binding else {
                return None;
            };
            let OperatorBody::Node(body) = operator.body else {
                return None;
            };
            return operator.is_recursive.then(|| RecursiveApplication {
                key: OperatorKey::local(operator),
                operator: Some(Rc::clone(operator)),
                params: operator.params.clone(),
                body,
                base: super::operator_context(operator)
                    .primed(context.is_primed || operator.context.is_primed),
            });
        }
        let Resolution::Definition(index) = name.resolution else {
            return None;
        };
        let definition_node = self.ir.definitions[index as usize];
        let definition = self.definition(definition_node);
        let DefinitionForm::Operator(params) = &definition.form else {
            return None;
        };
        (definition.flags & Definition::RECURSIVE != 0).then(|| RecursiveApplication {
            key: OperatorKey::Global(definition_node),
            operator: None,
            params: params.clone(),
            body: definition.body,
            base: context.global(context.can_print),
        })
    }

    fn is_recursive_walk(
        &mut self,
        node: NodeId,
        context: &Context,
        is_init: bool,
    ) -> Compiling<bool> {
        match self.resolve_operator(node, context, true)? {
            Some((body, inner)) => self.is_walked_body(body, &inner, is_init),
            None => Ok(false),
        }
    }

    fn get_named_variable(
        &mut self,
        node: NodeId,
        context: &Context,
        depth: u32,
    ) -> Compiling<Option<(u32, bool)>> {
        if depth > 50 || context.is_primed {
            return Ok(None);
        }
        match self.node(node).1 {
            NodeKind::Prime(inner) => {
                Ok(match self.get_named_variable(*inner, context, depth + 1)? {
                    Some((variable, false)) => Some((variable, true)),
                    _ => None,
                })
            }
            NodeKind::Identifier(name) => {
                if name.is_local
                    && let Some(found) = lookup(&context.scope, name.text)
                {
                    return match &found.binding {
                        Binding::Argument(argument) => self.get_named_variable(
                            argument.expression,
                            &super::argument_context(argument),
                            depth + 1,
                        ),
                        _ => Ok(None),
                    };
                }
                let Resolution::Variable(index) = name.resolution else {
                    return Ok(None);
                };
                self.note_variable(index)?;
                Ok(Some((index, false)))
            }
            _ => Ok(None),
        }
    }

    fn walk_recursive_operator(
        &mut self,
        recursive: &RecursiveApplication,
        args: &[NodeId],
        walk: WalkContext<'_>,
        known: &Known,
        then: &mut Then<'_, 'a>,
    ) -> Compiling<Rest> {
        let WalkContext { context, options } = walk;
        if recursive.params.len() != args.len() {
            return unsupported("an operator applied to the wrong number of arguments");
        }
        if recursive.params.iter().any(|param| param.arity > 0) {
            return unsupported("walking a recursive higher-order operator");
        }
        let argument_context = context.without_print();
        let mut variables = Vec::with_capacity(args.len());
        let mut values = Vec::new();
        for &argument in args {
            let named = self.get_named_variable(argument, context, 0)?;
            if named.is_none() {
                if self
                    .get_assignable_index(argument, context, options.is_init)?
                    .is_some()
                    || self.get_unchanged_indices(argument, context, 0)?.is_some()
                {
                    return unsupported(
                        "walking a recursive operator whose argument names variables indirectly",
                    );
                }
                values.push(self.compile(argument, &argument_context)?.eval);
            }
            variables.push(named);
        }
        let is_walked = |walked: &&WalkedOperator, known: &Known| {
            walked.key == recursive.key
                && walked.variables == variables
                && walked.is_primed == recursive.base.is_primed
                && walked.can_print == recursive.base.can_print
                && walked.is_init == options.is_init
                && walked.is_shortcut == options.is_shortcut
                && walked.known == *known
        };
        let body_known = if self
            .walked_operators
            .iter()
            .filter(|walked| walked.key == recursive.key)
            .count()
            >= SHARED_PATHS
            && !self
                .walked_operators
                .iter()
                .any(|walked| is_walked(&walked, known))
        {
            Known::unknown()
        } else {
            known.clone()
        };
        let found = self
            .walked_operators
            .iter()
            .find(|walked| is_walked(walked, &body_known))
            .map(|walked| (walked.slots.clone(), walked.start, Arc::clone(&walked.walk)));
        let (slots, start, walk) = match found {
            Some(found) => found,
            None => {
                let start = self.program.slot_count as u32;
                let mut scope = recursive.base.scope.clone();
                let mut slots = Vec::with_capacity(args.len());
                for ((param, &argument), named) in recursive.params.iter().zip(args).zip(&variables)
                {
                    let binding = match named {
                        Some(_) => {
                            slots.push(None);
                            Binding::Argument(Rc::new(Argument {
                                expression: argument,
                                is_each_use_alike: false,
                                is_read_once: false,
                                reaches_startup: std::cell::Cell::new(false),
                                is_kept: false,
                                context: argument_context.clone(),
                                compiled: RefCell::new([None, None]),
                                own_scope: RefCell::new(std::rc::Weak::new()),
                                once_slot: None,
                                is_applied_function: false,
                                is_named_once: false,
                                is_built_alike: false,
                                is_read_again: false,
                                is_bound: std::cell::Cell::new(false),
                            }))
                        }
                        None => {
                            let slot = self.allocate_slot();
                            slots.push(Some(slot));
                            Binding::Slot(slot)
                        }
                    };
                    scope = bind(&scope, param.name, binding);
                }
                let walk = Arc::new(OnceLock::new());
                self.walked_operators.push(WalkedOperator {
                    key: recursive.key,
                    _operator: recursive.operator.clone(),
                    variables,
                    is_primed: recursive.base.is_primed,
                    can_print: recursive.base.can_print,
                    is_init: options.is_init,
                    is_shortcut: options.is_shortcut,
                    known: body_known.clone(),
                    slots: slots.clone(),
                    start,
                    walk: Arc::clone(&walk),
                });
                let body = self.walk(
                    recursive.body,
                    WalkContext {
                        context: &recursive.base.with_scope(scope),
                        options,
                    },
                    &body_known,
                    &mut |_, _| Ok(None),
                );
                let body = match body {
                    Ok(body) => body,
                    Err(error) => {
                        self.walked_operators
                            .retain(|walked| !Arc::ptr_eq(&walked.walk, &walk));
                        return Err(error);
                    }
                };
                let _ = walk.set((body, self.program.slot_count as u32));
                (slots, start, walk)
            }
        };
        let slots: Vec<u32> = slots.into_iter().flatten().collect();
        let rest = then(self, &known.opaque())?;
        Ok(Some(step(move |machine, on_complete| {
            let at = machine.stack.len();
            for value in &values {
                match value(machine) {
                    Ok(value) => machine.stack.push(value),
                    Err(bail) => {
                        machine.stack.truncate(at);
                        return Err(bail);
                    }
                }
            }
            let (body, end) = walk
                .get()
                .expect("a recursive operator's walk run before it compiled");
            let frame = start as usize..*end as usize;
            let caller = machine.locals[frame.clone()].to_vec();
            for (offset, &slot) in slots.iter().enumerate() {
                machine.locals[slot as usize] = machine.stack[at + offset];
            }
            machine.stack.truncate(at);
            let result = machine.nested(|machine| {
                run_rest(body, machine, &mut |machine| {
                    let callee = machine.locals[frame.clone()].to_vec();
                    machine.locals[frame.clone()].copy_from_slice(&caller);
                    let result = run_rest(&rest, machine, on_complete);
                    machine.locals[frame.clone()].copy_from_slice(&callee);
                    result
                })
            });
            machine.locals[frame].copy_from_slice(&caller);
            result
        })))
    }

    fn is_walked_body(
        &mut self,
        node: NodeId,
        context: &Context,
        is_init: bool,
    ) -> Compiling<bool> {
        Ok(self.has_walk(node, context, true, is_init, 0)?
            || self.has_walk(node, context, false, is_init, 0)?)
    }

    fn compile_streamed(
        &mut self,
        node: NodeId,
        context: &Context,
    ) -> Compiling<(Ordered, Option<Unsorted>)> {
        let set = self.compile(node, context)?;
        let first = set.unsorted_first.clone();
        let is_init = context.is_init;
        let mut streamed = Vec::new();
        let is_followed = self.stream_names(node, true, context, &mut streamed);
        let streams = |is_read: &dyn Fn(NodeId) -> bool| {
            if !is_followed {
                return Some(false);
            }
            let mut reads = streamed
                .iter()
                .filter(|(read, _)| is_read(*read))
                .peekable();
            reads.peek()?;
            Some(reads.any(|&(_, is_itself)| is_itself))
        };
        let variables = if is_init {
            &set.footprint.vars
        } else {
            &set.footprint.primes
        };
        let mut held = Vec::new();
        for &variable in variables {
            let Some(is_streamed) = self.held_streams.get(variable as usize) else {
                continue;
            };
            let is_variable = |read: NodeId| {
                let named = match self.node(read).1 {
                    NodeKind::Prime(inner) if !is_init => self.node(*inner).1,
                    kind if is_init => kind,
                    _ => return false,
                };
                matches!(named, NodeKind::Identifier(name) if !name.is_local
                    && name.resolution == Resolution::Variable(variable))
            };
            if let Some(is_itself) = streams(&is_variable) {
                is_streamed.store(true, Ordering::Relaxed);
                held.push((variable, is_itself));
            }
        }
        let mut unsorted = Vec::new();
        for slot in &set.footprint.slots {
            let Some((first, reference)) = self.unsorted_slots.get(slot) else {
                continue;
            };
            let is_slot = |read: NodeId| {
                matches!(self.node(read).1, NodeKind::Identifier(name) if name.is_local
                && lookup(&context.scope, name.text).is_some_and(
                    |found| matches!(found.binding, Binding::Slot(bound) if bound == *slot),
                ))
            };
            if let Some(is_itself) = streams(&is_slot) {
                unsorted.push((*slot, is_itself, first.clone(), reference.clone()));
            }
        }
        let ordered = self.order(set, node, context, true)?;
        if held.is_empty() && unsorted.is_empty() {
            return Ok((ordered, first));
        }
        let inner = ordered.eval;
        let ordered = Ordered {
            eval: eval(move |machine| {
                for &(variable, is_itself) in &held {
                    let value = target(machine, is_init)[variable as usize];
                    let Some((assigned, lazy)) = machine.held[variable as usize].clone() else {
                        continue;
                    };
                    if assigned == value && streams_unlike(machine, lazy.as_ref(), is_itself)? {
                        return Err(Bail(HELD_STREAMED));
                    }
                }
                for (slot, is_itself, first, reference) in &unsorted {
                    let value = machine.locals[*slot as usize];
                    let first = first(machine)?;
                    if value != first && !machine.store.equals(value, first)? {
                        continue;
                    }
                    let lazy = match reference {
                        Some(reference) => Some(reference(machine)?),
                        None => None,
                    };
                    if streams_unlike(machine, lazy.as_ref(), *is_itself)? {
                        return Err(Bail(HELD_STREAMED));
                    }
                }
                inner(machine)
            }),
            ..ordered
        };
        Ok((ordered, first))
    }

    fn sized_variable(&self, node: NodeId, is_init: bool) -> Option<u32> {
        let builtin = |node: NodeId| match self.node(node).1 {
            NodeKind::Apply { name, args } if !name.is_local => match name.resolution {
                Resolution::Builtin(index) => Some((self.builtin_name(index), &args[..])),
                _ => None,
            },
            _ => None,
        };
        let (comparison, operands) = builtin(node)?;
        if !matches!(comparison, "=" | "#" | "<" | ">" | "<=" | ">=") {
            return None;
        }
        operands.iter().find_map(|&operand| {
            let ("Cardinality", [set]) = builtin(operand)? else {
                return None;
            };
            let read = match self.node(*set).1 {
                NodeKind::Prime(inner) if !is_init => self.node(*inner).1,
                kind if is_init => kind,
                _ => return None,
            };
            let NodeKind::Identifier(name) = read else {
                return None;
            };
            match name.resolution {
                Resolution::Variable(variable)
                    if !name.is_local && self.held_streams.get(variable as usize).is_some() =>
                {
                    Some(variable)
                }
                _ => None,
            }
        })
    }

    fn stream_names(
        &self,
        node: NodeId,
        is_itself: bool,
        context: &Context,
        streamed: &mut Vec<(NodeId, bool)>,
    ) -> bool {
        let mut parts = |nodes: &mut dyn Iterator<Item = NodeId>, is_itself: bool| {
            for part in nodes {
                if !self.stream_names(part, is_itself, context, streamed) {
                    return false;
                }
            }
            true
        };
        match self.node(node).1 {
            NodeKind::Identifier(name) if name.is_local => {
                let is_slot = lookup(&context.scope, name.text)
                    .is_some_and(|found| matches!(found.binding, Binding::Slot(_)));
                if is_slot {
                    streamed.push((node, is_itself));
                }
                is_slot
            }
            NodeKind::Identifier(name) => match name.resolution {
                Resolution::Variable(_) => {
                    streamed.push((node, is_itself));
                    true
                }
                Resolution::Definition(_) => false,
                _ => true,
            },
            NodeKind::Prime(inner) => {
                let is_variable = matches!(self.node(*inner).1, NodeKind::Identifier(name)
                    if !name.is_local && matches!(name.resolution, Resolution::Variable(_)));
                if is_variable {
                    streamed.push((node, is_itself));
                }
                is_variable
            }
            NodeKind::Number(_)
            | NodeKind::WideNumber(_)
            | NodeKind::Decimal(_)
            | NodeKind::String(_)
            | NodeKind::SetEnumeration(_)
            | NodeKind::SetMap { .. }
            | NodeKind::Tuple(_)
            | NodeKind::Record(_)
            | NodeKind::FunctionConstruction { .. }
            | NodeKind::FunctionApplication { .. }
            | NodeKind::FieldAccess { .. } => true,
            NodeKind::If {
                consequent,
                alternative,
                ..
            } => parts(&mut [*consequent, *alternative].into_iter(), is_itself),
            NodeKind::Case { arms, other } => parts(
                &mut arms.iter().map(|&(_, arm)| arm).chain(*other),
                is_itself,
            ),
            NodeKind::Label { body, .. } => parts(&mut std::iter::once(*body), is_itself),
            NodeKind::SetFilter { bound, .. } => parts(&mut std::iter::once(bound.set), false),
            NodeKind::FunctionSet { range, .. } => parts(&mut std::iter::once(*range), false),
            NodeKind::RecordSet(fields) => {
                parts(&mut fields.iter().map(|&(_, field)| field), false)
            }
            NodeKind::Product(factors) => parts(&mut factors.iter().copied(), false),
            NodeKind::Apply { name, args } if !name.is_local => match name.resolution {
                Resolution::Builtin(index) => match self.builtin_name(index) {
                    "\\cup" | "\\cap" | "\\" => parts(&mut args.iter().copied(), false),
                    "UNION" => match self.node(args[0]).1 {
                        NodeKind::SetEnumeration(sets) => parts(&mut sets.iter().copied(), false),
                        _ => parts(&mut args.iter().copied(), false),
                    },
                    "$Nop" | "TLCEval" => parts(&mut args.iter().copied(), is_itself),
                    "Print" | "PrintT" => parts(&mut args.last().into_iter().copied(), is_itself),
                    _ => true,
                },
                _ => false,
            },
            _ => false,
        }
    }

    pub(super) fn order(
        &mut self,
        set: Compiled,
        node: NodeId,
        context: &Context,
        is_streamed: bool,
    ) -> Compiling<Ordered> {
        if set.infinite.is_some() {
            return Ok(Ordered {
                eval: eval(|_| Err(Bail(INFINITE_BOUND))),
                is_ordered: false,
            });
        }
        self.is_held_set_enumerated |= !set.footprint.vars.is_empty()
            && match &self.ir.nodes.arena[node as usize].kind {
                NodeKind::Identifier(name) => {
                    !name.is_local && matches!(name.resolution, Resolution::Variable(_))
                }
                NodeKind::FunctionApplication { .. } | NodeKind::FieldAccess { .. } => true,
                _ => false,
            };
        if set.is_normalized {
            return Ok(Ordered {
                eval: set.eval,
                is_ordered: false,
            });
        }
        let Some(reference) = super::reference_of(&set) else {
            let line = self.ir.nodes.arena[node as usize].line;
            return unsupported(format!(
                "enumerating a set TLC keeps lazy ({} at line {line})",
                self.describe_set(node, context)
            ));
        };
        let ordered = Compiled {
            is_costly: true,
            ..leaf(
                eval(move |machine| {
                    let lazy = reference(machine)?;
                    let elements = if is_streamed {
                        lazy.stream(machine)?
                    } else {
                        lazy.enumerate(machine)?
                    };
                    Ok(machine.store.tuple_of(&elements))
                }),
                set.footprint,
            )
        };
        // A constant definition TLC streams as built until the initial predicate completes a
        // state (`Compiler::initial_assignments`) streams anew until then, and is cached only
        // after.
        let is_built_initially = is_streamed
            && self
                .normalized_definitions()
                .values()
                .any(|&is_assigned| is_assigned);
        self.program.reads_initial_phase |= is_built_initially;
        let uncached = ordered.eval.clone();
        let cached = self.cached(ordered).eval;
        Ok(Ordered {
            eval: if is_built_initially {
                eval(move |machine| {
                    if machine.is_before_initial_state {
                        uncached(machine)
                    } else {
                        cached(machine)
                    }
                })
            } else {
                cached
            },
            is_ordered: true,
        })
    }

    fn describe_set(&self, node: NodeId, context: &Context) -> String {
        match self.node(node).1 {
            NodeKind::Identifier(name) => {
                if name.is_local
                    && let Some(found) = lookup(&context.scope, name.text)
                {
                    if let Binding::Argument(argument) = &found.binding {
                        return self
                            .describe_set(argument.expression, &super::argument_context(argument));
                    }
                    return self.text(name.text).to_string();
                }
                if let Resolution::Definition(index) = name.resolution {
                    let definition = self.definition(self.ir.definitions[index as usize]);
                    if matches!(&definition.form, DefinitionForm::Operator(params) if params.is_empty())
                    {
                        return format!(
                            "{}: {}",
                            self.text(name.text),
                            self.describe_set(definition.body, &Context::ROOT)
                        );
                    }
                }
                self.text(name.text).to_string()
            }
            NodeKind::Apply { name, .. } => self.text(name.text).to_string(),
            kind => super::nodes::kind_name(kind).to_string(),
        }
    }

    pub(crate) fn compile_step(
        &mut self,
        node: NodeId,
        context: &Context,
        options: WalkOptions,
    ) -> Compiling<Step> {
        let outer = std::mem::replace(&mut self.specialisations, 0);
        let binders = std::mem::take(&mut self.binders);
        let step = self.compile_step_from(node, WalkContext { context, options }, &Known::start());
        self.specialisations = outer;
        self.binders = binders;
        step
    }

    fn compile_step_from(
        &mut self,
        node: NodeId,
        walk: WalkContext<'_>,
        known: &Known,
    ) -> Compiling<Step> {
        let rest = self.walk(node, walk, known, &mut |_, _| Ok(None))?;
        Ok(rest.unwrap_or_else(|| step(|machine, on_complete| on_complete(machine))))
    }

    fn walk(
        &mut self,
        node: NodeId,
        walk: WalkContext<'_>,
        known: &Known,
        then: &mut Then<'_, 'a>,
    ) -> Compiling<Rest> {
        let rest = self.walk_with_pieces(node, walk, known, then)?;
        let Some(site) = self.debug_site(node, walk.context) else {
            return Ok(rest);
        };
        Ok(Some(step(move |machine, on_complete| {
            machine.with_debug_frame(&site, |machine| run_rest(&rest, machine, on_complete))
        })))
    }

    fn walk_with_pieces(
        &mut self,
        node: NodeId,
        walk: WalkContext<'_>,
        known: &Known,
        then: &mut Then<'_, 'a>,
    ) -> Compiling<Rest> {
        self.depth += 1;
        let result = self
            .walk_depth()
            .and_then(|()| self.walk_kind(node, walk, known, then));
        self.depth -= 1;
        let mut bits = 0u64;
        let mut pinned: Vec<(u64, Pins)> = Vec::new();
        let mut pieces = std::mem::take(&mut self.pieces);
        for piece in pieces.iter_mut().filter(|piece| piece.node == node) {
            let found: Option<Vec<_>> = piece
                .reads
                .iter()
                .map(|read| self.get_read_slot(walk.context, read.name))
                .collect();
            let Some(found) = found else {
                continue;
            };
            let binder_slot = |pin: &Pin| {
                self.binders
                    .iter()
                    .rev()
                    .find(|&&(exists, bound, _)| exists == pin.exists && bound == pin.bound)
                    .map(|&(_, _, slot)| slot)
            };
            if piece.pins.iter().all(|pin| binder_slot(pin).is_some())
                && piece
                    .reads
                    .iter()
                    .zip(&found)
                    .all(|(read, (slot, arguments))| {
                        binder_slot(&read.pin) == Some(*slot) && *arguments == read.arguments
                    })
            {
                piece.is_walked = true;
            }
            if found.is_empty() {
                bits |= 1 << piece.bit;
            } else {
                let slots = piece
                    .reads
                    .iter()
                    .zip(&found)
                    .map(|(read, &(slot, _))| (slot, read.pin.value))
                    .collect();
                pinned.push((1 << piece.bit, slots));
            }
        }
        self.pieces = pieces;
        if bits == 0 && pinned.is_empty() {
            return result;
        }
        let rest = result?;
        let address = rest.as_ref().map(step_address);
        let wrapped = step(move |machine, on_complete| {
            let outer = machine.piece_bits;
            let mut set = bits;
            for (bit, slots) in &pinned {
                if slots
                    .iter()
                    .all(|&(slot, value)| machine.locals[slot as usize] == value)
                {
                    set |= bit;
                }
            }
            machine.piece_bits |= set;
            let result = run_rest(&rest, machine, on_complete);
            machine.piece_bits = outer;
            result
        });
        if let Some(address) = address {
            if let Some(leading) = self.leading_guards.get(&address).map(|found| found.1) {
                self.leading_guards
                    .insert(step_address(&wrapped), (wrapped.clone(), leading));
            }
            if let Some(first) = self.first_guards.get(&address).map(|found| found.1.clone()) {
                self.first_guards
                    .insert(step_address(&wrapped), (wrapped.clone(), first));
            }
        }
        Ok(Some(wrapped))
    }

    fn get_read_slot(&self, context: &Context, name: TextId) -> Option<(u32, Vec<NodeId>)> {
        let mut arguments = Vec::new();
        let mut scope = context.scope.clone();
        let mut name = name;
        loop {
            let found = lookup(&scope, name)?;
            match &found.binding {
                Binding::Slot(slot) => return Some((*slot, arguments)),
                Binding::Argument(argument) => {
                    let (node, kind) = self.node(argument.expression);
                    let NodeKind::Identifier(argument_name) = kind else {
                        return None;
                    };
                    if !argument_name.is_local {
                        return None;
                    }
                    arguments.push(node);
                    name = argument_name.text;
                    scope = super::argument_context(argument).scope;
                }
                _ => return None,
            }
        }
    }

    // Whether a walk reaches a constant definition whose value TLC keeps from startup, and every
    // use reads (`Compiler::adopted_definition`): `Tool.getNextStates` and `getInitStates` look
    // the name up and, finding a value rather than the definition, test it as a boolean, where
    // they walk the body of one TLC failed on as it started.
    fn is_adopted_reference(&mut self, node: NodeId, context: &Context) -> bool {
        let NodeKind::Identifier(name) = self.node(node).1 else {
            return false;
        };
        let Resolution::Definition(index) = name.resolution else {
            return false;
        };
        if name.is_local || self.adopter.is_none() {
            return false;
        }
        let definition = self.ir.definitions[index as usize];
        if self.definition(definition).flags & Definition::NORMALIZED == 0 {
            return false;
        }
        self.compile(node, context).is_ok() && self.adopted.contains(&definition)
    }

    fn guard_step(
        &mut self,
        node: NodeId,
        context: &Context,
        known: &Known,
        then: &mut Then<'_, 'a>,
    ) -> Compiling<Rest> {
        let evaluate = self
            .compile_controlled(node, context, context.is_init)?
            .eval;
        let rest = then(self, known)?;
        Ok(Some(step(move |machine, on_complete| {
            let value = evaluate(machine)?;
            if value == TRUE {
                run_rest(&rest, machine, on_complete)
            } else if value == FALSE {
                Ok(())
            } else {
                Err(Bail("a guard that isn't a boolean"))
            }
        })))
    }

    fn walk_kind(
        &mut self,
        node: NodeId,
        walk: WalkContext<'_>,
        known: &Known,
        then: &mut Then<'_, 'a>,
    ) -> Compiling<Rest> {
        let WalkContext { context, options } = walk;
        let is_init = options.is_init;
        match self.node(node).1 {
            NodeKind::And(operands) => self.walk_conjunction(operands, walk, known, then),
            NodeKind::Or(operands) => {
                // A disjunction of more than two the IR doesn't say how is written may be a
                // nest of binary ones or not, which TLC generating draws for differently.
                let is_nested = match self.ir.nodes.junctions.get(&node) {
                    Some(junction) => Some(!junction.is_bulleted),
                    None => (operands.len() <= 2).then_some(false),
                };
                self.walk_disjunction(operands, is_nested, walk, known, then)
            }
            NodeKind::Exists { bounds, body } => {
                let depth = self.binders.len();
                let walked = self.walk_exists(node, bounds, *body, walk, known, then);
                self.binders.truncate(depth);
                walked
            }
            NodeKind::Forall { bounds, body } => {
                if !self.is_walked_body(*body, context, is_init)? {
                    return self.guard_step(node, context, known, then);
                }
                let mut inner = context.clone();
                let mut levels = Vec::new();
                for bound in bounds {
                    if !matches!(bound.pattern, Pattern::Name(_)) {
                        return unsupported("a tuple pattern in an action's \\A");
                    }
                    let set = self.compile(bound.set, &inner)?;
                    let unsorted = set.unsorted_first.clone();
                    let set = self
                        .order(set.clone(), bound.set, &inner, false)?
                        .checked(set);
                    let binder = self.bind_bound(&bound.pattern, &inner);
                    if let Some(unsorted) = unsorted {
                        self.unsorted_slots.insert(binder.slots[0], unsorted);
                    }
                    inner = binder.context;
                    levels.push((set, binder.slots[0]));
                }
                let after = known.opaque();
                let walk = self.compile_step_from(*body, walk.with_context(&inner), &after)?;
                let guard = is_init.then(|| deferred(self.compile(*body, &inner)));
                let forall = WalkedForall {
                    levels,
                    body: walk,
                    guard,
                    is_init,
                    width: self.ir.variables.len() as u32,
                };
                let rest = then(self, &after)?;
                Ok(Some(step(move |machine, on_complete| {
                    forall.run(machine, &mut |machine: &mut Machine<'_>| {
                        run_rest(&rest, machine, on_complete)
                    })
                })))
            }
            NodeKind::If {
                condition,
                consequent,
                alternative,
            } => {
                let condition = self.compile(*condition, context)?.eval;
                let mut shared = Shared::new(then);
                let mut then =
                    |compiler: &mut Compiler<'a>, known: &Known| shared.call(compiler, known);
                let consequent = self.walk(*consequent, walk, known, &mut then)?;
                let alternative = self.walk(*alternative, walk, known, &mut then)?;
                Ok(Some(step(move |machine, on_complete| {
                    let value = condition(machine)?;
                    if value == TRUE {
                        run_rest(&consequent, machine, on_complete)
                    } else if value == FALSE {
                        run_rest(&alternative, machine, on_complete)
                    } else {
                        Err(Bail("an IF condition that isn't a boolean"))
                    }
                })))
            }
            NodeKind::Case { arms, other } => {
                let mut shared = Shared::new(then);
                let mut then =
                    |compiler: &mut Compiler<'a>, known: &Known| shared.call(compiler, known);
                let mut compiled = Vec::with_capacity(arms.len());
                for &(condition, body) in arms {
                    let condition = self.compile(condition, context)?.eval;
                    compiled.push((condition, self.walk(body, walk, known, &mut then)?));
                }
                let other = match other {
                    Some(other) => Some(self.walk(*other, walk, known, &mut then)?),
                    None => None,
                };
                Ok(Some(step(move |machine, on_complete| {
                    if machine.generate.is_some() {
                        return Err(Bail(crate::simulate::GENERATED_CASE));
                    }
                    for (condition, body) in &compiled {
                        let value = condition(machine)?;
                        if value == TRUE {
                            return run_rest(body, machine, on_complete);
                        }
                        if value != FALSE {
                            return Err(Bail("a CASE condition that isn't a boolean"));
                        }
                    }
                    match &other {
                        Some(other) => run_rest(other, machine, on_complete),
                        None => Err(Bail("no CASE arm holds")),
                    }
                })))
            }
            NodeKind::Let {
                definitions, body, ..
            } => {
                let (inner, _, slots) =
                    self.bind_let_definitions_kept(definitions, *body, context, false, true)?;
                let walked = self.walk(*body, walk.with_context(&inner), known, then)?;
                if slots.is_empty() {
                    return Ok(walked);
                }
                Ok(Some(step(move |machine, on_complete| {
                    machine.clearing(&slots, |machine| run_rest(&walked, machine, on_complete))
                })))
            }
            NodeKind::Unchanged(expression) => {
                // TLC evaluates UNCHANGED e of the initial predicate as an expression: e in the
                // state so far, then in no state (`OPCODE_unchanged`), where a variable e reads
                // is undefined, which the native checker's trace evaluator words.
                if is_init && !self.is_native {
                    return unsupported("UNCHANGED in the initial predicate");
                }
                if is_init {
                    let expression = self.wrap_compile(|compiler| {
                        compiler.compile(*expression, &context.without_print())
                    })?;
                    let is_reading = !expression.footprint.vars.is_empty();
                    let evaluate = expression.eval;
                    let rest = then(self, known)?;
                    return Ok(Some(step(move |machine, on_complete| {
                        evaluate(machine)?;
                        if is_reading {
                            return Err(Bail("UNCHANGED in the initial predicate of a variable"));
                        }
                        run_rest(&rest, machine, on_complete)
                    })));
                }
                self.walk_unchanged(*expression, walk, known, then)
            }
            NodeKind::AngleAction { action, subscript } => {
                // TLC evaluates the subscript as an expression, which the engine doesn't evaluate
                // as TLC does, so a Print in it is the interpreter's.
                let subscript = *subscript;
                let unchanged = self
                    .wrap_compile(|compiler| {
                        compiler.compile_unchanged(subscript, &context.without_print())
                    })?
                    .eval;
                let mut shared = Shared::new(then);
                let mut then = |compiler: &mut Compiler<'a>, known: &Known| {
                    let rest = shared.call(compiler, known)?;
                    let unchanged = unchanged.clone();
                    Ok(Some(step(move |machine, on_complete| {
                        if unchanged(machine)? == FALSE {
                            run_rest(&rest, machine, on_complete)
                        } else {
                            Ok(())
                        }
                    })))
                };
                let mut checked = Shared::new(&mut then);
                self.walk(*action, walk, known, &mut |compiler, known| {
                    checked.call(compiler, known)
                })
            }
            NodeKind::BoxAction { action, subscript } => {
                let mut shared = Shared::new(then);
                let mut then =
                    |compiler: &mut Compiler<'a>, known: &Known| shared.call(compiler, known);
                let action = self.walk(*action, walk, known, &mut then)?;
                let unchanged = self.walk_unchanged(*subscript, walk, known, &mut then)?;
                Ok(Some(step(move |machine, on_complete| {
                    run_rest(&action, machine, on_complete)?;
                    run_rest(&unchanged, machine, on_complete)
                })))
            }
            NodeKind::Label { body, .. } => self.walk(*body, walk, known, then),
            NodeKind::FunctionApplication { args, .. } => {
                let Some(lazy) = self.resolve_lazy_application(node, context)? else {
                    return self.guard_step(node, context, known, then);
                };
                // TLC computes the initial states building a function at once
                // (`EvalControl.Init`), but a recursive one, and applies its value.
                if is_init && !lazy.is_recursive {
                    return self.guard_step(node, context, known, then);
                }
                if !self.is_walked_body(lazy.body, &lazy.base, is_init)? {
                    return self.guard_step(node, context, known, then);
                }
                if lazy.is_recursive {
                    return self.walk_recursive_application(&lazy, args, walk, known, then);
                }
                // TLC binds each name to its argument once every argument is in its bound's
                // set (`getFcnContext`).
                if args.len() != lazy.bounds.len()
                    || lazy
                        .bounds
                        .iter()
                        .any(|bound| !matches!(bound.pattern, Pattern::Name(_)))
                {
                    return unsupported("walking a lazy function over a tuple");
                }
                let mut inner = lazy.base.clone();
                let mut parameters = Vec::with_capacity(args.len());
                for (bound, &argument) in lazy.bounds.iter().zip(args) {
                    let argument = self.compile(argument, context)?.eval;
                    let set = self.compile(bound.set, &lazy.base)?;
                    let member: Member = self.member_test(&set);
                    let binder = self.bind_bound(&bound.pattern, &inner);
                    inner = binder.context;
                    parameters.push((argument, member, binder.slots[0]));
                }
                let walk = self.walk(lazy.body, walk.with_context(&inner), known, then)?;
                Ok(Some(step(move |machine, on_complete| {
                    let at = machine.stack.len();
                    for (argument, ..) in &parameters {
                        match argument(machine) {
                            Ok(value) => machine.stack.push(value),
                            Err(bail) => {
                                machine.stack.truncate(at);
                                return Err(bail);
                            }
                        }
                    }
                    let values = machine.stack.split_off(at);
                    for ((_, member, _), &value) in parameters.iter().zip(&values) {
                        if !member(machine, value)? {
                            return Err(Bail("applied a function outside its domain"));
                        }
                    }
                    for ((.., slot), value) in parameters.iter().zip(values) {
                        machine.locals[*slot as usize] = value;
                    }
                    run_rest(&walk, machine, on_complete)
                })))
            }
            NodeKind::Identifier(_) if self.is_adopted_reference(node, context) => {
                self.guard_step(node, context, known, then)
            }
            NodeKind::Identifier(_) => match self.resolve_action(node, context)? {
                Some((body, inner)) => self.walk(body, walk.with_context(&inner), known, then),
                None => self.guard_step(node, context, known, then),
            },
            NodeKind::Apply { name, args } => {
                let operator = self.text(name.text);
                if !name.is_local && operator == "$Nop" && args.len() == 1 {
                    return self.walk(args[0], walk, known, then);
                }
                if !name.is_local && matches!(operator, "=" | "\\in" | "\\subseteq") {
                    if let Some(variable) = self.get_assignable_index(args[0], context, is_init)? {
                        return match operator {
                            "=" => self.walk_conjunction(&[node], walk, known, then),
                            _ => self.walk_membership(
                                variable,
                                (args[1], operator == "\\subseteq"),
                                node,
                                walk,
                                known,
                                then,
                            ),
                        };
                    }
                    if self.is_possibly_assignable(args[0]) {
                        let line = self.ir.nodes.arena[node as usize].line;
                        return unsupported(format!(
                            "an assignment the engine can't resolve statically at line {line}"
                        ));
                    }
                }
                if !name.is_local && operator == "=>" {
                    let condition = self.compile(args[0], context)?.eval;
                    let mut shared = Shared::new(then);
                    let mut then =
                        |compiler: &mut Compiler<'a>, known: &Known| shared.call(compiler, known);
                    let right = self.walk(args[1], walk, known, &mut then)?;
                    let left = then(self, known)?;
                    return Ok(Some(step(move |machine, on_complete| {
                        let value = condition(machine)?;
                        if value == FALSE {
                            run_rest(&left, machine, on_complete)
                        } else if value == TRUE {
                            run_rest(&right, machine, on_complete)
                        } else {
                            Err(Bail("the left side of => isn't a boolean"))
                        }
                    })));
                }
                if !name.is_local && operator == "/\\" {
                    return self.walk_conjunction(args, walk, known, then);
                }
                if !name.is_local && operator == "\\/" {
                    return self.walk_disjunction(args, Some(true), walk, known, then);
                }
                if let Some((body, inner)) = self.resolve_action(node, context)? {
                    return self.walk(body, walk.with_context(&inner), known, then);
                }
                if let Some(recursive) = self.resolve_recursive_operator(node, context)
                    && self.is_recursive_walk(node, context, is_init)?
                {
                    return self.walk_recursive_operator(&recursive, args, walk, known, then);
                }
                self.guard_step(node, context, known, then)
            }
            _ => self.guard_step(node, context, known, then),
        }
    }

    fn walk_exists(
        &mut self,
        node: NodeId,
        bounds: &[Bound],
        body: NodeId,
        walk: WalkContext<'_>,
        known: &Known,
        then: &mut Then<'_, 'a>,
    ) -> Compiling<Rest> {
        let context = walk.context;
        let exists = self.node(node).0;
        let depth = self.binders.len();
        let mut inner = context.clone();
        let mut levels = Vec::new();
        for (position, bound) in bounds.iter().enumerate() {
            let set = self.compile(bound.set, &inner)?;
            let unsorted = set.unsorted_first.clone();
            let ordered = self.order(set.clone(), bound.set, &inner, false)?;
            let binder = self.bind_bound(&bound.pattern, &inner);
            let binds = binder.binds.over(&set);
            let set = ordered.checked(set);
            if let (Some(unsorted), false) = (unsorted, binder.binds.is_tuple()) {
                self.unsorted_slots.insert(binder.slots[0], unsorted);
            }
            if !binder.binds.is_tuple() {
                self.binders.push((exists, position, binder.slots[0]));
            }
            inner = binder.context;
            levels.push((set, binder.slots, binds));
        }
        let mut then = |compiler: &mut Compiler<'a>, known: &Known| {
            let inside = compiler.binders.split_off(depth);
            let rest = then(compiler, known);
            compiler.binders.extend(inside);
            rest
        };
        let body = self.walk(body, walk.with_context(&inner), known, &mut then)?;

        let reject = match (&levels[..], &body) {
            ([(_, slots, Binds::Name)], Some(step)) => self
                .first_guards
                .get(&step_address(step))
                .and_then(|(_, predicate)| Reject::of(predicate, slots[0])),
            _ => None,
        };
        let partition = if self.collecting_partition
            && reject.is_none()
            && let [level] = &levels[..]
        {
            let inner = self.program.next_partition.as_ref().filter(|partition| {
                partition.bound.is_none()
                    && body
                        .as_ref()
                        .is_some_and(|step| Arc::ptr_eq(step, &partition.whole))
            });
            let branches = inner.map_or_else(
                || Arc::from([body.clone()]),
                |inner| Arc::clone(&inner.branches),
            );
            Some((level.clone(), branches))
        } else {
            None
        };
        let walk = exists_step(levels, body, reject, walk.options.is_init);
        if let Some((bound, branches)) = partition {
            self.program.next_partition = Some(WalkPartition {
                whole: Arc::clone(&walk),
                bound: Some(bound),
                branches,
            });
        }
        Ok(Some(walk))
    }

    // `is_nested` where SANY nests the disjunction as binary ones, as it does an infix chain
    // `A \/ B \/ C`, which it parses as `(A \/ B) \/ C`; a bulleted list is one of many.
    fn walk_disjunction(
        &mut self,
        operands: &[NodeId],
        is_nested: Option<bool>,
        walk: WalkContext<'_>,
        known: &Known,
        then: &mut Then<'_, 'a>,
    ) -> Compiling<Rest> {
        let mut shared = Shared::new(then);
        let mut then = |compiler: &mut Compiler<'a>, known: &Known| shared.call(compiler, known);
        let branches = operands
            .iter()
            .map(|&operand| self.walk(operand, walk, known, &mut then))
            .collect::<Compiling<Vec<Rest>>>()?;
        let switch = self.switch(&branches);
        let is_init = walk.options.is_init;
        let (switch_is_none, shared_branches) = (switch.is_none(), branches.clone());
        let partition = (self.collecting_partition && switch.is_none() && branches.len() > 1)
            .then(|| Arc::from(branches.clone()));
        let walk = step(move |machine, on_complete| {
            if machine.generate.is_some() {
                let Some(is_nested) = is_nested else {
                    return Err(Bail(
                        "unsupported: generating from a disjunction of unknown nesting",
                    ));
                };
                return generated_disjunction(&branches, is_nested, machine, on_complete);
            }
            if let Some(switch) = &switch {
                return switch(machine, on_complete);
            }
            for branch in &branches {
                run_rest(branch, machine, on_complete)?;
            }
            Ok(())
        });
        let walk = if is_init && switch_is_none {
            let (whole, branches) = (walk, shared_branches);
            step(move |machine, on_complete| {
                if machine.generate.is_some() || !machine.is_split() {
                    return whole(machine, on_complete);
                }
                crate::split::split_loop(machine, branches.len() as u32, &mut |machine, at| {
                    run_rest(&branches[at as usize], machine, on_complete)
                })
            })
        } else {
            walk
        };
        if let Some(branches) = partition {
            self.program.next_partition = Some(WalkPartition {
                whole: Arc::clone(&walk),
                bound: None,
                branches,
            });
        }
        Ok(Some(walk))
    }

    fn led(
        &mut self,
        rest: Rest,
        leading: Option<Leading>,
        first_guard: &Option<Predicate>,
    ) -> Rest {
        if let (Some(step), Some(leading)) = (&rest, leading) {
            self.leading_guards
                .insert(step_address(step), (step.clone(), leading));
        }
        if let (Some(step), Some(predicate)) = (&rest, first_guard) {
            self.first_guards
                .insert(step_address(step), (step.clone(), predicate.clone()));
        }
        rest
    }

    fn switch(&self, branches: &[Rest]) -> Option<Step> {
        let leads = branches
            .iter()
            .map(|branch| {
                let step = branch.as_ref()?;
                self.leading_guards
                    .get(&step_address(step))
                    .map(|(_, leading)| *leading)
            })
            .collect::<Option<Vec<Leading>>>()?;
        let (variable, slot) = (leads.first()?.variable, leads[0].slot);
        if leads.len() < 2
            || leads
                .iter()
                .any(|leading| (leading.variable, leading.slot) != (variable, slot))
        {
            return None;
        }
        let walks: Box<[(Id, Step)]> = leads
            .iter()
            .zip(branches)
            .map(|(leading, branch)| (leading.constant, branch.clone().expect("a walk")))
            .collect();
        Some(step(move |machine, on_complete| {
            let function = machine.read_current(variable)?;
            let value = machine
                .store
                .apply(function, machine.locals[slot as usize])?;
            for (constant, walk) in walks.iter() {
                if machine.store.equals(value, *constant)? {
                    walk(machine, on_complete)?;
                }
            }
            Ok(())
        }))
    }

    fn walk_unchanged(
        &mut self,
        expression: NodeId,
        walk: WalkContext<'_>,
        known: &Known,
        then: &mut Then<'_, 'a>,
    ) -> Compiling<Rest> {
        let context = walk.context;
        if let Some(indices) = self.get_unchanged_indices(expression, context, 0)? {
            let items = [Item {
                node: expression,
                shape: Shape::Unchanged(indices),
            }];
            return self.conjunction(ConjunctCursor::start(&items), walk, known.clone(), then);
        }
        // TLC goes through a tuple element by element (processUnchanged), assigning a variable
        // and comparing anything else's values in the two states, and through an operator's
        // argument, as the interpreter does.
        match self.node(expression).1 {
            NodeKind::Tuple(elements) => {
                return self.walk_unchanged_elements(elements, walk, known, then);
            }
            NodeKind::Identifier(_) => {
                if let Some((body, inner)) = self.resolve_action(expression, context)? {
                    self.depth += 1;
                    let result = self.walk_depth().and_then(|()| {
                        self.walk_unchanged(body, walk.with_context(&inner), known, then)
                    });
                    self.depth -= 1;
                    return result;
                }
            }
            _ => {}
        }
        let evaluate =
            deferred_eval(deferred(self.wrap_compile(|compiler| {
                compiler.compile_unchanged(expression, context)
            })));
        let rest = then(self, known)?;
        Ok(Some(step(move |machine, on_complete| {
            let value = evaluate(machine)?;
            if value == TRUE {
                run_rest(&rest, machine, on_complete)
            } else if value == FALSE {
                Ok(())
            } else {
                Err(Bail("a guard that isn't a boolean"))
            }
        })))
    }

    fn walk_unchanged_elements(
        &mut self,
        elements: &[NodeId],
        walk: WalkContext<'_>,
        known: &Known,
        then: &mut Then<'_, 'a>,
    ) -> Compiling<Rest> {
        let [first, rest @ ..] = elements else {
            return then(self, known);
        };
        self.walk_unchanged(*first, walk, known, &mut |compiler, known| {
            compiler.walk_unchanged_elements(rest, walk, known, then)
        })
    }

    fn shape_of(&mut self, operand: NodeId, walk: WalkContext<'_>) -> Compiling<Shape> {
        let WalkContext { context, options } = walk;
        if let Some(("=", args, false)) = self.operator_text(operand)
            && let Some(variable) = self.get_assignable_index(args[0], context, options.is_init)?
        {
            return Ok(Shape::Assign(variable, args[1]));
        }
        if !options.is_init
            && let NodeKind::Unchanged(expression) = self.node(operand).1
            && let Some(indices) = self.get_unchanged_indices(*expression, context, 0)?
        {
            return Ok(Shape::Unchanged(indices));
        }
        if self.is_guard(operand, context, options.is_init)? {
            return Ok(Shape::Guard);
        }
        Ok(Shape::Branch)
    }

    fn walk_conjunction(
        &mut self,
        operands: &[NodeId],
        walk: WalkContext<'_>,
        known: &Known,
        then: &mut Then<'_, 'a>,
    ) -> Compiling<Rest> {
        let items = operands
            .iter()
            .map(|&operand| {
                Ok(Item {
                    node: operand,
                    shape: self.shape_of(operand, walk)?,
                })
            })
            .collect::<Compiling<Vec<Item>>>()?;
        self.conjunction(ConjunctCursor::start(&items), walk, known.clone(), then)
    }

    fn conjunction(
        &mut self,
        mut cursor: ConjunctCursor<'_>,
        walk: WalkContext<'_>,
        mut known: Known,
        then: &mut Then<'_, 'a>,
    ) -> Compiling<Rest> {
        let WalkContext { context, options } = walk;
        let is_init = options.is_init;
        let width = self.ir.variables.len() as u32;
        let mut ops = Vec::new();
        let mut leading = None;
        let mut first_guard = None;
        while let Some(item) = cursor.remaining().first() {
            if cursor.index > 0 && cursor.first_variable == 0 && options.is_shortcut {
                match known.shortcut(width) {
                    Shortcut::Never => {}
                    Shortcut::Always => {
                        ops.extend(self.shortcut_guards(cursor.remaining(), walk, &known)?);
                        let rest = then(self, &known)?;
                        return Ok(self.led(segment(ops, rest, is_init), leading, &first_guard));
                    }
                    Shortcut::Maybe => {
                        let guards = self.shortcut_guards(cursor.remaining(), walk, &known)?;
                        let mut shared = Shared::new(then);
                        let guarded = shared.call(self, &known)?;
                        let guarded = segment(guards, guarded, is_init);
                        let walked =
                            self.conjunct(cursor, walk, known, &mut |compiler, known| {
                                shared.call(compiler, known)
                            })?;
                        let shortcut = step(move |machine, on_complete| {
                            if machine.assigned == width {
                                run_rest(&guarded, machine, on_complete)
                            } else {
                                run_rest(&walked, machine, on_complete)
                            }
                        });
                        return Ok(self.led(
                            segment(ops, Some(shortcut), is_init),
                            leading,
                            &first_guard,
                        ));
                    }
                }
            }
            if self.is_debugged() && cursor.items.len() > 1 {
                let rest = self.conjunct(cursor, walk, known, then)?;
                return Ok(self.led(segment(ops, rest, is_init), leading, &first_guard));
            }
            match &item.shape {
                Shape::Guard => {
                    let compiled = self.compile_printing(item.node, walk, &known)?;
                    if cursor.index == 0 && ops.is_empty() {
                        leading = Leading::of(&compiled);
                        first_guard = compiled.predicate.as_deref().cloned();
                    }
                    // A guard that sizes the set a variable holds caches it as its normalized set,
                    // whether or not it holds, which the walk streams from then on, in the
                    // branches after it too (`Machine::held`).
                    let op = match self.sized_variable(item.node, is_init) {
                        Some(variable) => {
                            let inner = compiled.eval.clone();
                            Op::Check(
                                eval(move |machine| {
                                    machine.held[variable as usize] = None;
                                    inner(machine)
                                }),
                                "a conjunct that isn't a boolean",
                            )
                        }
                        None => guard(compiled),
                    };
                    ops.push(op);
                }
                Shape::Assign(variable, value) => {
                    let variable = *variable;
                    let source = self
                        .is_printed_variable(variable)
                        .then_some(Assigned::Value(*value));
                    let compiled = self.compile(*value, context)?;
                    self.is_lazy_set_held |= !compiled.is_normalized;
                    let value = match self.held_streams.get(variable as usize) {
                        Some(is_streamed) if !compiled.is_normalized => {
                            Source::Held(compiled.eval, compiled.reference, Arc::clone(is_streamed))
                        }
                        _ => Source::Value(compiled.eval),
                    };
                    match known.get(variable) {
                        UNSET => {
                            ops.push(Op::Assign(variable, value));
                            known = known.with_source(variable, source);
                        }
                        SET => ops.push(Op::Test(variable, value)),
                        _ => {
                            let after = known.with(variable, SET);
                            let rest = self.conjunction(cursor.next(), walk, after, then)?;
                            let either = either_step(variable, value, rest, is_init, None);
                            return Ok(self.led(
                                segment(ops, Some(either), is_init),
                                leading,
                                &first_guard,
                            ));
                        }
                    }
                }
                Shape::Unchanged(variables) => {
                    for (position, &(variable, node)) in
                        variables.iter().enumerate().skip(cursor.first_variable)
                    {
                        match known.get(variable) {
                            UNSET => {
                                ops.push(Op::Assign(variable, Source::Current));
                                known = known.with(variable, SET);
                            }
                            SET if self.ir.model.is_warning_enabled => {
                                self.is_warning = true;
                                self.is_unchanged_warning = true;
                                ops.push(Op::Unchanged(variable, node));
                            }
                            SET => ops.push(Op::Test(variable, Source::Current)),
                            _ => {
                                let after = known.with(variable, SET);
                                let rest = self.conjunction(
                                    ConjunctCursor {
                                        first_variable: position + 1,
                                        ..cursor
                                    },
                                    walk,
                                    after,
                                    then,
                                )?;
                                let warning = self.ir.model.is_warning_enabled.then_some(node);
                                self.is_warning |= warning.is_some();
                                self.is_unchanged_warning |= warning.is_some();
                                let either =
                                    either_step(variable, Source::Current, rest, is_init, warning);
                                return Ok(self.led(
                                    segment(ops, Some(either), is_init),
                                    leading,
                                    &first_guard,
                                ));
                            }
                        }
                    }
                }
                Shape::Branch => {
                    let rest = self.conjunct(cursor, walk, known, then)?;
                    return Ok(self.led(segment(ops, rest, is_init), leading, &first_guard));
                }
            }
            cursor = cursor.next();
        }
        let rest = then(self, &known)?;
        Ok(self.led(segment(ops, rest, is_init), leading, &first_guard))
    }

    fn conjunct(
        &mut self,
        cursor: ConjunctCursor<'_>,
        walk: WalkContext<'_>,
        known: Known,
        then: &mut Then<'_, 'a>,
    ) -> Compiling<Rest> {
        let (item, following) = cursor.remaining().split_first().expect("a conjunct");
        if !self.is_debugged() && !matches!(item.shape, Shape::Branch) {
            return self.conjunction_from(cursor, walk, known, then);
        }
        let pruning = self.get_conjunct_pruning(item.node, following, walk, &known);
        self.pruning = pruning.map(|pruning| (item.node, pruning));
        let mut rest = |compiler: &mut Compiler<'a>, known: &Known| {
            compiler.conjunction(cursor.next(), walk, known.clone(), then)
        };
        let mut shared = Shared::new(&mut rest);
        let walked = self.walk(item.node, walk, &known, &mut |compiler, known| {
            shared.call(compiler, known)
        });
        self.pruning = None;
        walked
    }

    fn get_conjunct_pruning(
        &mut self,
        node: NodeId,
        following_items: &[Item],
        walk: WalkContext<'_>,
        known: &Known,
    ) -> Option<pruned::Pruning> {
        let WalkContext { context, options } = walk;
        if options.is_init {
            return None;
        }
        let NodeKind::Apply { name, args } = self.node(node).1 else {
            return None;
        };
        if name.is_local || self.text(name.text) != "\\in" {
            return None;
        }
        let [element, set] = args.as_slice() else {
            return None;
        };
        let variable = self
            .get_assignable_index(*element, context, false)
            .ok()
            .flatten()?;
        if known.get(variable) != UNSET {
            return None;
        }
        let following: Vec<NodeId> = following_items.iter().map(|item| item.node).collect();
        let (length, keys) = self.get_pruned_prefix(variable, *set, &following, context)?;
        let prefix = &following_items[..length];
        let after = known.with(variable, SET);
        let walk = self
            .conjunction(ConjunctCursor::start(prefix), walk, after, &mut |_, _| {
                Ok(None)
            })
            .ok()?;
        let walk = walk.unwrap_or_else(|| step(|machine, on_complete| on_complete(machine)));
        self.compile_pruning(
            walk,
            &following[..length],
            &keys,
            following[length],
            variable,
            context,
        )
        .ok()
        .flatten()
    }

    fn conjunction_from(
        &mut self,
        cursor: ConjunctCursor<'_>,
        walk: WalkContext<'_>,
        known: Known,
        then: &mut Then<'_, 'a>,
    ) -> Compiling<Rest> {
        let unchecked = WalkOptions {
            is_shortcut: false,
            ..walk.options
        };
        let mut rest = |compiler: &mut Compiler<'a>, known: &Known| {
            compiler.conjunction(cursor.next(), walk, known.clone(), then)
        };
        let head = ConjunctCursor {
            items: &cursor.remaining()[..1],
            index: 0,
            ..cursor
        };
        self.conjunction(
            head,
            WalkContext {
                options: unchecked,
                ..walk
            },
            known,
            &mut rest,
        )
    }

    fn shortcut_guards(
        &mut self,
        items: &[Item],
        walk: WalkContext<'_>,
        known: &Known,
    ) -> Compiling<Vec<Op>> {
        let WalkContext { context, options } = walk;
        let mut guards = Vec::with_capacity(items.len() + 1);
        if !options.is_init && items.iter().any(|item| matches!(item.shape, Shape::Branch)) {
            guards.push(Op::PastWalk);
        }
        for item in items {
            match &item.shape {
                Shape::Assign(_, value) => {
                    self.compile(*value, context)?;
                }
                Shape::Branch => {
                    self.compile_step(item.node, context, options)?;
                }
                Shape::Guard | Shape::Unchanged(_) => {}
            }
            let test = match &item.shape {
                Shape::Guard => self.compile_printing(item.node, walk, known)?,
                _ => {
                    let evaluate = deferred_eval(deferred(self.compile(item.node, context)));
                    super::leaf(evaluate, Default::default())
                }
            };
            if let Some(site) = self.debug_site(item.node, context) {
                guards.push(Op::Check(
                    eval(move |machine| {
                        let value = (test.eval)(machine)?;
                        if value == FALSE {
                            machine.debug_unsatisfied(&site);
                        }
                        Ok(value)
                    }),
                    "a conjunct that isn't a boolean",
                ));
            } else {
                guards.push(guard(test));
            }
        }
        Ok(guards)
    }

    fn is_membership_covered(&self, set: NodeId, seen: &mut HashSet<NodeId>) -> bool {
        if !seen.insert(set) {
            return false;
        }
        match self.node(set).1 {
            NodeKind::SetEnumeration(_) => true,
            NodeKind::Identifier(name) if !name.is_local => match name.resolution {
                Resolution::Definition(index) => {
                    let definition = self.definition(self.ir.definitions[index as usize]);
                    matches!(&definition.form, DefinitionForm::Operator(params) if params.is_empty())
                        && self.is_membership_covered(definition.body, seen)
                }
                _ => false,
            },
            NodeKind::Apply { name, .. } if !name.is_local => matches!(
                name.resolution,
                Resolution::Builtin(index) if self.text(self.ir.builtins[index as usize].name) == ".."
            ),
            _ => false,
        }
    }

    fn walk_membership(
        &mut self,
        variable: u32,
        (set, is_power_set): (NodeId, bool),
        guard: NodeId,
        walk: WalkContext<'_>,
        known: &Known,
        then: &mut Then<'_, 'a>,
    ) -> Compiling<Rest> {
        let WalkContext { context, options } = walk;
        let is_init = options.is_init;
        let index = variable as usize;
        let state = known.get(variable);
        if state == SET {
            let guard = deferred(self.compile(guard, context));
            let rest = then(self, known)?;
            return Ok(Some(step(
                move |machine, on_complete| match run_deferred(machine, &guard)? {
                    TRUE => run_rest(&rest, machine, on_complete),
                    FALSE => Ok(()),
                    _ => Err(Bail("a guard that isn't a boolean")),
                },
            )));
        }
        let is_covered = !is_power_set && self.is_membership_covered(set, &mut HashSet::new());
        let set_node = set;
        let (set, unsorted) = if is_power_set {
            let base = self.compile(set, context)?;
            let subsets = self.compile_subset(&base);
            (self.order(subsets, set, context, true)?, None)
        } else {
            self.compile_streamed(set, context)?
        };
        // The element of a set enumeration TLC leaves as built, which the variable holds as built
        // where it is assigned it and a walk streams it (`Machine::held`). ENABLED's rewritten
        // variables lie past the spec's, which no state holds.
        let unsorted = unsorted.and_then(|unsorted| {
            let is_streamed = self.held_streams.get(index)?;
            Some((unsorted, Arc::clone(is_streamed)))
        });
        let pruning = match self.pruning.take() {
            Some((node, pruning)) if node == guard && state == UNSET && !is_power_set => {
                Some(pruning)
            }
            other => {
                self.pruning = other;
                None
            }
        };
        let guard = (state == EITHER).then(|| deferred(self.compile(guard, context)));
        let source = self
            .is_printed_variable(variable)
            .then_some(if is_power_set {
                Assigned::Subset(set_node)
            } else {
                Assigned::Element(set_node)
            });
        let mut shared = Shared::new(then);
        let assigned = shared.call(self, &known.with_source(variable, source))?;
        let guarded = match guard {
            Some(_) => shared.call(self, known)?,
            None => None,
        };
        let shared = is_init.then(|| (set.clone(), unsorted.clone(), assigned.clone()));
        let has_guard = guard.is_some();
        let whole = step(move |machine, on_complete| {
            if let Some(guard) = &guard
                && target(machine, is_init)[index] != UNASSIGNED
            {
                return match run_deferred(machine, guard)? {
                    TRUE => run_rest(&guarded, machine, on_complete),
                    FALSE => Ok(()),
                    _ => Err(Bail("a guard that isn't a boolean")),
                };
            }
            let id = (set.eval)(machine)?;
            let size = set.size(machine, id)?;
            if !is_init && (size == 0 || !is_covered) {
                machine.note_unsafe_membership();
            }
            let held = match &unsorted {
                Some(((first, reference), is_streamed)) if is_streamed.load(Ordering::Relaxed) => {
                    let lazy = match reference {
                        Some(reference) => Some(reference(machine)?),
                        None => None,
                    };
                    lazy.as_ref()
                        .is_none_or(Lazy::may_stream_duplicates)
                        .then_some((first(machine)?, lazy))
                }
                _ => None,
            };
            // TLC generating takes the elements in an order it draws until one keeps a
            // successor, and failing that, all of them again as it does otherwise
            // (`Tool.getNextStates`, OPCODE_in and OPCODE_subseteq).
            if machine.generate.is_some() {
                if held.is_some() || (set.is_ordered && !is_power_set) {
                    return Err(Bail(GENERATED_LAZY));
                }
                let positions = draw_positions(machine, size);
                machine.assigned += 1;
                for position in positions {
                    let element = element_at(machine, id, position);
                    target(machine, is_init)[index] = element;
                    machine.note_assigned(index, element, true);
                    let result = run_rest(&assigned, machine, on_complete);
                    if result.is_err() || has_generated(machine) {
                        target(machine, is_init)[index] = UNASSIGNED;
                        machine.assigned -= 1;
                        return result;
                    }
                }
                target(machine, is_init)[index] = UNASSIGNED;
                machine.assigned -= 1;
            }
            let survivors = match &pruning {
                Some(pruning) if held.is_none() => pruning.survivors(machine, index, id, size),
                _ => None,
            };
            if let Some(survivors) = survivors {
                machine.assigned += 1;
                for position in survivors {
                    let element = machine.store.element_at(id, position);
                    target(machine, is_init)[index] = element;
                    machine.note_assigned(index, element, true);
                    run_rest(&assigned, machine, on_complete)?;
                }
                target(machine, is_init)[index] = UNASSIGNED;
                machine.assigned -= 1;
                return Ok(());
            }
            machine.assigned += 1;
            for position in 0..size {
                let element = machine.store.element_at(id, position);
                target(machine, is_init)[index] = element;
                machine.note_assigned(index, element, true);
                if let Some((first, lazy)) = &held {
                    let is_first = element == *first || machine.store.equals(element, *first)?;
                    machine.held[index] = is_first.then(|| (element, lazy.clone()));
                }
                let result = run_rest(&assigned, machine, on_complete);
                if held.is_some() && (result.is_err() || position + 1 == size) {
                    machine.held[index] = None;
                }
                result?;
            }
            target(machine, is_init)[index] = UNASSIGNED;
            machine.assigned -= 1;
            Ok(())
        });
        let Some((set, unsorted, assigned)) = shared else {
            return Ok(Some(whole));
        };
        // The initial predicate's walk shared among threads takes its share of the elements.
        Ok(Some(step(move |machine, on_complete| {
            if !machine.is_split()
                || machine.generate.is_some()
                || has_guard && machine.current()[index] != UNASSIGNED
            {
                return whole(machine, on_complete);
            }
            let id = (set.eval)(machine)?;
            let size = set.size(machine, id)?;
            let held = match &unsorted {
                Some(((first, reference), is_streamed)) if is_streamed.load(Ordering::Relaxed) => {
                    let lazy = match reference {
                        Some(reference) => Some(reference(machine)?),
                        None => None,
                    };
                    lazy.as_ref()
                        .is_none_or(Lazy::may_stream_duplicates)
                        .then_some((first(machine)?, lazy))
                }
                _ => None,
            };
            machine.assigned += 1;
            let result = crate::split::split_loop(machine, size, &mut |machine, position| {
                let element = machine.store.element_at(id, position);
                machine.cur[index] = element;
                machine.note_assigned(index, element, true);
                if let Some((first, lazy)) = &held {
                    let is_first = element == *first || machine.store.equals(element, *first)?;
                    machine.held[index] = is_first.then(|| (element, lazy.clone()));
                }
                run_rest(&assigned, machine, on_complete)
            });
            if held.is_some() {
                machine.held[index] = None;
            }
            machine.cur[index] = UNASSIGNED;
            machine.assigned -= 1;
            result
        })))
    }

    fn get_enabled_footprint(&mut self, action: NodeId, context: &Context) -> Compiling<Footprint> {
        match self.compile(action, &context.primed(false)) {
            Ok(compiled) => Ok(Footprint {
                vars: compiled.footprint.vars,
                primes: Vec::new(),
                slots: compiled.footprint.slots,
                through: None,
            }),
            Err(CompileError::Bail(_)) => {
                let mut slots = Vec::new();
                get_bound_slots(&context.scope, &mut slots, &mut HashSet::new());
                slots.sort_unstable();
                slots.dedup();
                Ok(Footprint {
                    vars: (0..self.ir.variables.len() as u32).collect(),
                    primes: Vec::new(),
                    slots,
                    through: None,
                })
            }
            Err(decline) => Err(decline),
        }
    }

    /// ENABLED A runs A from the current state until its first successor, on a next state of its
    /// own, as TLC's ENABLED does: without the shortcut once every variable is assigned.
    pub(crate) fn compile_enabled(
        &mut self,
        action: NodeId,
        context: &Context,
    ) -> Compiling<Compiled> {
        if context.is_primed {
            return unsupported("expression Enabled");
        }
        let silent = u32::from(!context.can_print);
        self.enabled_depth += 1;
        self.silent_enabled_depth += silent;
        let compiled = self
            .compile_step(
                action,
                context,
                WalkOptions {
                    is_init: false,
                    is_shortcut: false,
                },
            )
            .and_then(|walk| Ok((walk, self.get_enabled_footprint(action, context)?)));
        self.enabled_depth -= 1;
        self.silent_enabled_depth -= silent;
        let (walk, footprint) = compiled?;
        // Where ENABLED may print, the walk prints, and reads and sets the registers, each time
        // it is evaluated, as the result of one that does isn't kept.
        if footprint.slots.iter().any(|&slot| {
            SEARCH_SLOTS.contains(&slot)
                && (silent > 0 || slot != PRINT_SLOT && slot != REGISTER_SLOT)
        }) {
            return unsupported("ENABLED of an action that reads TLCGet");
        }
        let width = self.variable_extent;
        Ok(Compiled {
            is_costly: true,
            is_boolean: true,
            ..leaf(
                eval(move |machine| {
                    let mut next = machine.spare_states.pop().unwrap_or_default();
                    next.clear();
                    next.resize(width, UNASSIGNED);
                    let outer = std::mem::replace(&mut machine.next, next);
                    let assigned = std::mem::replace(&mut machine.assigned, 0);
                    // TLC's ENABLED walks every successor, even as it generates (`Tool.enabled`).
                    let generate = machine.generate.take();
                    let result = walk(machine, &mut |_: &mut Machine<'_>| Err(Bail(FOUND)));
                    machine.generate = generate;
                    let inner = std::mem::replace(&mut machine.next, outer);
                    machine.spare_states.push(inner);
                    machine.assigned = assigned;
                    match result {
                        Ok(()) => Ok(FALSE),
                        Err(bail) if is_found(&bail) => Ok(TRUE),
                        Err(bail) => Err(bail),
                    }
                }),
                footprint,
            )
        })
    }
}

type Level = (Ordered, Vec<u32>, Binds);

fn exists_step(levels: Vec<Level>, body: Rest, reject: Option<Reject>, is_init: bool) -> Step {
    let enumerated = enumerated_exists_step(levels.clone(), body.clone(), reject.clone());
    let enumerated = if is_init {
        split_exists_step(levels.clone(), body.clone(), reject, enumerated)
    } else {
        enumerated
    };
    step(move |machine, on_complete| {
        if machine.generate.is_some() {
            generated_exists(&levels, &body, machine, on_complete)
        } else {
            enumerated(machine, on_complete)
        }
    })
}

/// A disjunction as TLC generating walks it (`Tool.getNextStates`, OPCODE_dl and OPCODE_lor):
/// from a disjunct the worker's generator draws, striding by a prime it draws, until one keeps a
/// successor. A nested disjunction draws again for each binary one, from the outermost.
fn generated_disjunction(
    branches: &[Rest],
    is_nested: bool,
    machine: &mut Machine<'_>,
    on_complete: &mut Continue<'_>,
) -> Outcome<()> {
    if is_nested && branches.len() > 2 {
        let (last, first) = branches.split_last().expect("disjuncts");
        let mut index = draw_disjunct(machine, 2)?;
        let stride = draw_stride(machine)?;
        for _ in 0..2 {
            if index == 0 {
                generated_disjunction(first, true, machine, on_complete)?;
            } else {
                run_rest(last, machine, on_complete)?;
            }
            if has_generated(machine) {
                return Ok(());
            }
            index = (index + stride) % 2;
        }
        return Ok(());
    }
    let count = branches.len();
    let mut index = draw_disjunct(machine, count)?;
    let stride = draw_stride(machine)?;
    for _ in 0..count {
        run_rest(&branches[index], machine, on_complete)?;
        if has_generated(machine) {
            return Ok(());
        }
        index = (index + stride) % count;
    }
    Ok(())
}

fn draw_disjunct(machine: &mut Machine<'_>, count: usize) -> Outcome<usize> {
    let generate = machine.generate.as_mut().ok_or(Bail(NOT_GENERATING))?;
    Ok(generate.random.next_index(count))
}

fn draw_stride(machine: &mut Machine<'_>) -> Outcome<usize> {
    let generate = machine.generate.as_mut().ok_or(Bail(NOT_GENERATING))?;
    Ok(tla_values::random::next_prime(&mut generate.random) as usize)
}

const NOT_GENERATING: &str = "a generated walk without the worker's generator";

/// Whether the walk of an action TLC generates kept a successor, past which each disjunction,
/// `\E` and `x' \in S` stops (`SimulationWorker.hasStates`).
fn has_generated(machine: &Machine<'_>) -> bool {
    machine
        .generate
        .as_ref()
        .is_some_and(|generate| generate.has_states)
}

/// The positions in which TLC generating takes the elements of a set of `size` elements, of a set
/// it holds in its normalized order (`Enumerable.elements(Ordering.RANDOMIZED)`, an
/// `EnumerableValue.SubsetEnumerator` of all of them): drawn from the generator RandomElement
/// draws from, and nothing for an empty set.
fn draw_positions(machine: &mut Machine<'_>, size: u32) -> Vec<u32> {
    tla_values::random::get_subset_indices(
        u64::from(size),
        u64::from(size),
        &mut machine.random,
        false,
    )
    .into_iter()
    .map(|position| position as u32)
    .collect()
}

/// `\E` as TLC generating walks it (`Tool.getNextStates`, OPCODE_be): `Tool.contexts` evaluates
/// each bound's set and draws its order in turn, then the bindings go with the first bound
/// varying fastest, each enumerator starting its order over once it runs out, until one keeps a
/// successor.
fn generated_exists(
    levels: &[Level],
    body: &Rest,
    machine: &mut Machine<'_>,
    on_complete: &mut Continue<'_>,
) -> Outcome<()> {
    let mut orders = Vec::with_capacity(levels.len());
    for (set, ..) in levels {
        let id = (set.eval)(machine)?;
        let size = set.size(machine, id)?;
        if set.is_ordered {
            return Err(Bail(GENERATED_LAZY));
        }
        orders.push((id, draw_positions(machine, size)));
    }
    if orders.iter().any(|(_, positions)| positions.is_empty()) {
        return Ok(());
    }
    let mut at = vec![0usize; levels.len()];
    loop {
        for (level, (_, slots, binds)) in levels.iter().enumerate() {
            let (id, positions) = &orders[level];
            let element = element_at(machine, *id, positions[at[level]]);
            assign_bound(machine, slots, *binds, element)?;
        }
        run_rest(body, machine, on_complete)?;
        if has_generated(machine) {
            return Ok(());
        }
        let mut level = 0;
        while level < levels.len() {
            at[level] += 1;
            if at[level] < orders[level].1.len() {
                break;
            }
            at[level] = 0;
            level += 1;
        }
        if level == levels.len() {
            return Ok(());
        }
    }
}

const GENERATED_LAZY: &str = "unsupported: generating from a set TLC keeps lazy";

/// An existential quantifier of the initial predicate, which a shared walk takes its elements of
/// (`crate::split`), first bound fastest as `enumerated_exists_step` takes them.
fn split_exists_step(
    levels: Vec<Level>,
    body: Rest,
    reject: Option<Reject>,
    enumerated: Step,
) -> Step {
    step(move |machine, on_complete| {
        if !machine.is_split() {
            return enumerated(machine, on_complete);
        }
        let mut sets = Vec::with_capacity(levels.len());
        let mut sizes = Vec::with_capacity(levels.len());
        for (set, ..) in &levels {
            let id = (set.eval)(machine)?;
            sizes.push(set.size(machine, id)?);
            sets.push(id);
        }
        let Some(total) = sizes
            .iter()
            .try_fold(1u32, |total, &size| total.checked_mul(size))
        else {
            return enumerated(machine, on_complete);
        };
        crate::split::split_loop(machine, total, &mut |machine, mut at| {
            for (level, (_, slots, binds)) in levels.iter().enumerate() {
                let element = machine.store.element_at(sets[level], at % sizes[level]);
                at /= sizes[level];
                if let Some(reject) = &reject
                    && reject.rejects(machine, element)
                {
                    return Ok(());
                }
                assign_bound(machine, slots, *binds, element)?;
            }
            run_rest(&body, machine, on_complete)
        })
    })
}

fn enumerated_exists_step(levels: Vec<Level>, body: Rest, reject: Option<Reject>) -> Step {
    if let [(set, slots, binds)] = &levels[..] {
        let (set, slots, binds) = (set.clone(), slots.clone(), *binds);
        return step(move |machine, on_complete| {
            let id = (set.eval)(machine)?;
            let size = set.size(machine, id)?;
            if let Some(reject) = &reject
                && let Some(at) = reject.push_bucket(machine, id)
            {
                let end = machine.stack.len();
                for index in at..end {
                    let element = machine.stack[index];
                    let ran = assign_bound(machine, &slots, binds, element)
                        .and_then(|()| run_rest(&body, machine, on_complete));
                    if let Err(bail) = ran {
                        machine.stack.truncate(at);
                        return Err(bail);
                    }
                }
                machine.stack.truncate(at);
                return Ok(());
            }
            for position in 0..size {
                let element = machine.store.element_at(id, position);
                if let Some(reject) = &reject
                    && reject.rejects(machine, element)
                {
                    continue;
                }
                assign_bound(machine, &slots, binds, element)?;
                run_rest(&body, machine, on_complete)?;
            }
            Ok(())
        });
    }
    // TLC's ContextEnumerator varies the first bound fastest: the last bound is the outer loop.
    step(move |machine, on_complete| {
        let mut sets = Vec::with_capacity(levels.len());
        let mut is_empty = false;
        for (set, ..) in &levels {
            let id = (set.eval)(machine)?;
            if set.size(machine, id)? == 0 {
                is_empty = true;
            }
            sets.push(id);
        }
        if is_empty {
            return Ok(());
        }
        let mut positions = vec![0u32; levels.len()];
        loop {
            for (level, (_, slots, binds)) in levels.iter().enumerate() {
                let element = machine.store.element_at(sets[level], positions[level]);
                assign_bound(machine, slots, *binds, element)?;
            }
            run_rest(&body, machine, on_complete)?;
            let mut level = 0;
            while level < levels.len() {
                positions[level] += 1;
                if positions[level] < machine.store.size_of(sets[level]) {
                    break;
                }
                positions[level] = 0;
                level += 1;
            }
            if level == levels.len() {
                return Ok(());
            }
        }
    })
}

impl<'a> Compiler<'a> {
    fn context_from_scope(&mut self, scope: Option<Index>) -> Compiling<Option<Context>> {
        let Some(index) = scope else {
            return Ok(Some(Context::ROOT));
        };
        if let Some(known) = self.scope_contexts.get(&index) {
            return Ok(known.clone());
        }
        let translated = self.translate_scope(index)?;
        self.scope_contexts.insert(index, translated.clone());
        Ok(translated)
    }

    fn translate_scope(&mut self, index: Index) -> Compiling<Option<Context>> {
        let ir = self.ir;
        let scope = &ir.scopes[index as usize];
        let Some(parent) = self.context_from_scope(scope.parent)? else {
            return Ok(None);
        };
        let mut own_scope: Option<&RefCell<std::rc::Weak<Scope>>> = None;
        let binding = match &scope.binding {
            ScopeBinding::Value(Some(value)) => Binding::Value {
                compiled: Box::new(super::constant(self.intern_value(*value)?)),
                lazy: None,
            },
            ScopeBinding::Value(None) => {
                return decline("a value in an instance's scope the IR can't hold");
            }
            ScopeBinding::Thunk { expression, scope } => {
                let context = if *scope == Some(index) {
                    parent.clone()
                } else {
                    match self.context_from_scope(*scope)? {
                        Some(context) => context,
                        None => return Ok(None),
                    }
                };
                Binding::Argument(Rc::new(super::Argument {
                    expression: *expression,
                    is_each_use_alike: false,
                    is_read_once: false,
                    reaches_startup: std::cell::Cell::new(false),
                    is_kept: false,
                    context,
                    compiled: RefCell::new([None, None]),
                    own_scope: RefCell::new(std::rc::Weak::new()),
                    once_slot: None,
                    is_applied_function: false,
                    is_named_once: false,
                    is_built_alike: false,
                    is_read_again: false,
                    is_bound: std::cell::Cell::new(false),
                }))
            }
            ScopeBinding::Closure {
                params,
                body,
                scope,
                ..
            } => {
                let context = if *scope == Some(index) {
                    parent.clone()
                } else {
                    match self.context_from_scope(*scope)? {
                        Some(context) => context,
                        None => return Ok(None),
                    }
                };
                Binding::Operator(super::Operator::new(
                    params.clone(),
                    OperatorBody::Node(*body),
                    context,
                ))
            }
            ScopeBinding::Opaque => return Ok(None),
        };
        let is_self = matches!(
            &scope.binding,
            ScopeBinding::Thunk { scope: inner, .. } | ScopeBinding::Closure { scope: inner, .. }
                if *inner == Some(index)
        );
        let bound = super::bind(&parent.scope, scope.name, binding);
        if is_self && let Some(node) = &bound {
            match &node.binding {
                Binding::Argument(argument) => own_scope = Some(&argument.own_scope),
                Binding::Operator(operator) => own_scope = Some(&operator.own_scope),
                _ => {}
            }
            if let Some(own) = own_scope {
                *own.borrow_mut() = Rc::downgrade(node);
            }
        }
        Ok(Some(parent.with_scope(bound)))
    }

    /// Compiles the walk of the initial predicate (`is_init`) or of an action in the scope of an
    /// instance, as `buildStep` does in `context.ts`.
    pub fn compile_action(
        &mut self,
        node: NodeId,
        scope: Option<Index>,
        options: ActionOptions,
        what: &str,
    ) -> Result<Step, CompileError> {
        let Some(context) = self.context_from_scope(scope)? else {
            return unsupported(format!("{what} scope the engine can't translate"));
        };
        let (is_init, is_shortcut) = (options.is_init, options.is_shortcut);
        let context = Context {
            is_init,
            can_print: options.can_print,
            is_walked: true,
            ..context
        };
        let outer = if is_init {
            let mut predicates = HashSet::new();
            self.collect_init_predicates(node, &mut predicates);
            std::mem::replace(&mut self.init_predicates, predicates)
        } else {
            HashSet::new()
        };
        let collect = self.partition_next
            && !is_init
            && self.ir.model.next == Some(node)
            && self.ir.model.scope == scope;
        if collect {
            self.partition_next = false;
            self.collecting_partition = true;
        }
        let step = self.compile_step(
            node,
            &context,
            WalkOptions {
                is_init,
                is_shortcut,
            },
        );
        if collect {
            self.collecting_partition = false;
            // A wrapper around the partitioned walk can carry a guard or a liveness label.
            self.program.next_partition = self.program.next_partition.take().filter(|partition| {
                step.as_ref()
                    .is_ok_and(|walk| Arc::ptr_eq(walk, &partition.whole))
            });
        }
        if is_init {
            self.init_predicates = outer;
        }
        step
    }

    // The nodes TLC may compute the initial states from (`Tool.getInitStates`): the predicate,
    // the operands of a conjunction, a disjunction or an implication, the bodies of quantifiers,
    // LETs and labels, an IF's or a CASE's arms, the body of an operator it applies (and its
    // arguments, which it may reach as `LazyValue`s) and of a LET's definition, and the body of a
    // constructor it applies, together with the function of each application among them
    // (OPCODE_fa). It is a superset: the engine only keeps from applying these lazily.
    fn collect_init_predicates(&self, node: NodeId, predicates: &mut HashSet<NodeId>) {
        let (node, kind) = self.node(node);
        if !predicates.insert(node) {
            return;
        }
        let mut next: Vec<NodeId> = Vec::new();
        match kind {
            NodeKind::And(operands) | NodeKind::Or(operands) => next.extend(operands),
            NodeKind::If {
                consequent,
                alternative,
                ..
            } => next.extend([*consequent, *alternative]),
            NodeKind::Case { arms, other } => {
                next.extend(arms.iter().map(|&(_, arm)| arm));
                next.extend(other);
            }
            NodeKind::Let {
                definitions, body, ..
            } => {
                next.push(*body);
                next.extend(definitions.iter().map(|&each| self.definition(each).body));
            }
            NodeKind::Exists { body, .. }
            | NodeKind::Forall { body, .. }
            | NodeKind::Label { body, .. }
            | NodeKind::Lambda { body, .. } => next.push(*body),
            NodeKind::Identifier(name) | NodeKind::OperatorReference(name) => {
                if let Resolution::Definition(index) = name.resolution {
                    next.push(self.definition(self.ir.definitions[index as usize]).body);
                }
            }
            NodeKind::Apply { name, args } => match name.resolution {
                Resolution::Builtin(index) => {
                    if matches!(
                        self.builtin_name(index),
                        "=>" | "$Nop" | "\\/" | "/\\" | "\\lor" | "\\land"
                    ) {
                        next.extend(args);
                    }
                }
                Resolution::Definition(index) => {
                    next.push(self.definition(self.ir.definitions[index as usize]).body);
                    next.extend(args);
                }
                _ => next.extend(args),
            },
            NodeKind::FunctionApplication { function, .. } => {
                let (function, kind) = self.node(*function);
                predicates.insert(function);
                if let NodeKind::FunctionConstruction { body, .. } = kind {
                    next.push(*body);
                }
            }
            _ => {}
        }
        for each in next {
            self.collect_init_predicates(each, predicates);
        }
    }

    /// Compiles a root of the model in the scope of the instance it comes from, as a property
    /// an instance exports is read.
    pub fn compile_scoped(
        &mut self,
        root: Root,
        scope: Option<Index>,
        can_print: bool,
    ) -> Result<Compiled, CompileError> {
        let Some(context) = self.context_from_scope(scope)? else {
            return unsupported("a property scope the engine can't translate".to_string());
        };
        let context = Context {
            can_print,
            ..context
        };
        match root {
            Root::Definition(index) => {
                let definition = self.ir.definitions[index as usize];
                self.wrap_compile(|compiler| {
                    compiler.compile_definition_reference(definition, &context)
                })
            }
            Root::Expression(node) => self.compile(node, &context),
            Root::Unchanged(node) => {
                self.wrap_compile(|compiler| compiler.compile_unchanged(node, &context))
            }
        }
    }

    /// Compiles an expression of a liveness atom in the scope of an instance, where what it prints
    /// is printed, or `None` when the engine can't translate the scope.
    pub fn compile_in_scope(
        &mut self,
        node: NodeId,
        scope: Option<Index>,
    ) -> Result<Option<Compiled>, CompileError> {
        let Some(context) = self.context_from_scope(scope)? else {
            return Ok(None);
        };
        let context = Context {
            can_print: true,
            ..context
        };
        self.compile(node, &context).map(Some)
    }
}

impl<'a> Compiler<'a> {
    /// The state variables an expression read in a scope is a tuple of, or of such tuples, by
    /// slot and in order, as UNCHANGED of it reads them: its value on a state is then the
    /// nested tuple of those slots' values.
    pub fn tuple_slots_in_scope(&mut self, node: NodeId, scope: Option<Index>) -> Option<Vec<u32>> {
        let context = self.context_from_scope(scope).ok()??;
        let found = self.get_unchanged_indices(node, &context, 0).ok()??;
        let slots: Vec<u32> = found.into_iter().map(|(slot, _)| slot).collect();
        slots
            .iter()
            .all(|&slot| (slot as usize) < self.ir.variables.len())
            .then_some(slots)
    }

    /// Compiles ENABLED of an action in the scope of an instance, as the liveness checker's
    /// ENABLED atoms are compiled, or `None` when the engine can't translate the scope.
    pub fn compile_enabled_in_scope(
        &mut self,
        action: NodeId,
        scope: Option<Index>,
    ) -> Result<Option<Compiled>, CompileError> {
        let Some(context) = self.context_from_scope(scope)? else {
            return Ok(None);
        };
        let context = Context {
            can_print: true,
            ..context
        };
        self.compile_enabled(action, &context).map(Some)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tla_front::model::{ModelOptions, ModelSources, lower_front_ranking_of};
    use tla_values::Store;

    fn lower(source: &str) -> tla_ir::Ir {
        let model = lower_front_ranking_of(
            &ModelSources {
                source,
                load_module: &|_| None,
                load_class: &|_| None,
            },
            "INIT Init\nNEXT Next\n",
            &ModelOptions {
                libraries: &[],
                version: None,
                is_warning_enabled: true,
                is_spec_described: false,
                random_seed: 0,
                root_extendees: &[],
            },
            &|_, _, _| vec![],
        )
        .unwrap();
        tla_ir::decode(&model.ir).unwrap()
    }

    #[test]
    fn tuple_pattern_bindings_depend_on_the_runtime_function_class() {
        let ir = lower(
            r"---- MODULE Classes ----
VARIABLE phase, x
Init == phase = FALSE /\ x = 0
Next == \/ ~phase /\ phase' = TRUE /\ x' = [i \in {1} |-> x]
        \/ ~phase /\ phase' = TRUE /\ \E <<v>> \in {<<x>>} : x' = v
        \/ phase /\ UNCHANGED <<phase, x>>
====
",
        );
        let mut store = Store::new();
        let mut compiler = Compiler::new(&ir, &mut store, Default::default());
        crate::context::EngineContext::build(&mut compiler, &ir).unwrap();
        assert!(compiler.finish().reads_tuple_class);
    }

    #[test]
    fn next_partitions_reproduce_the_order_of_every_bound_and_branch() {
        let ir = lower(
            r"---- MODULE Partition ----
VARIABLE x
Init == x = 0
Next == \E i \in {2, 0, 1} :
    \/ x' = i
    \/ x' = <<i>>
====
",
        );
        let mut store = Store::new();
        let mut compiler = Compiler::new(&ir, &mut store, Default::default());
        compiler.partition_next = true;
        let context = crate::context::EngineContext::build(&mut compiler, &ir).unwrap();
        let program = compiler.finish();
        assert!(!program.reads_tuple_class);
        let next = context.next.unwrap();
        let mut machine = Machine::new(&program, store);
        let mut successors = |steps: &[Step]| {
            let mut found = Vec::new();
            for step in steps {
                step(&mut machine, &mut |machine| {
                    found.push(machine.next()[0]);
                    Ok(())
                })
                .unwrap();
            }
            found
        };
        let scalar = successors(std::slice::from_ref(&next));
        assert_eq!(scalar.len(), 6);
        for parts in [2, 4, 6, 11] {
            let steps = program.next_partitions(&next, parts).unwrap();
            assert_eq!(steps.len(), parts);
            assert_eq!(successors(&steps[..1]).len(), scalar.len().div_ceil(parts));
            assert_eq!(successors(&steps), scalar);
        }
        assert!(program.next_partitions(&context.init, 2).is_none());
    }

    #[test]
    fn shared_initial_walks_reproduce_the_order_of_one_walk() {
        let ir = lower(
            r"---- MODULE Shared ----
EXTENDS Naturals
VARIABLE x, y
Init == \/ x = 0 /\ y = 0
        \/ /\ x \in 1..7
           /\ \E i \in 1..3, j \in {4, 5} : y \in {i * j, x + i} \ {6}
        \/ \E k \in 1..4 : x = k /\ (y = k \/ y = 2 * k)
Next == UNCHANGED <<x, y>>
====
",
        );
        let mut store = Store::new();
        let mut compiler = Compiler::new(&ir, &mut store, Default::default());
        let context = crate::context::EngineContext::build(&mut compiler, &ir).unwrap();
        let program = compiler.finish();
        let mut machine = Machine::new(&program, store);
        let walk = |machine: &mut Machine<'_>| {
            let mut found: Vec<(Option<Vec<crate::split::Step>>, Vec<Id>)> = Vec::new();
            machine.set_current(&[UNASSIGNED, UNASSIGNED], 0);
            let walked = (context.init)(machine, &mut |machine| {
                let run = match machine.split.as_deref_mut() {
                    Some(split) => match split.complete() {
                        Some(run) => run,
                        None => return Ok(()),
                    },
                    None => None,
                };
                found.push((run, machine.current().to_vec()));
                Ok(())
            });
            (walked, found)
        };
        let (walked, scalar) = walk(&mut machine);
        walked.unwrap();
        let scalar: Vec<Vec<Id>> = scalar.into_iter().map(|(_, state)| state).collect();
        assert!(scalar.len() > 40);
        machine.split = Some(Box::new(crate::split::Split::probe(2)));
        assert_eq!(walk(&mut machine).0, Err(crate::split::DIVERTED));
        for (count, shares) in [(2, 1), (3, 2), (4, 1), (5, 16), (16, 1), (64, 4)] {
            let mut runs: Vec<(Vec<crate::split::Step>, Vec<Vec<Id>>)> = Vec::new();
            for part in 0..count {
                machine.split = Some(Box::new(crate::split::Split::share(part, count, shares)));
                let (walked, found) = walk(&mut machine);
                walked.unwrap();
                for (run, state) in found {
                    match run {
                        Some(path) => runs.push((path, vec![state])),
                        None => runs.last_mut().unwrap().1.push(state),
                    }
                }
            }
            runs.sort_by(|a, b| a.0.cmp(&b.0));
            let shared: Vec<Vec<Id>> = runs.into_iter().flat_map(|(_, states)| states).collect();
            assert_eq!(shared, scalar, "{count} threads, {shares} shares");
        }
    }
}
