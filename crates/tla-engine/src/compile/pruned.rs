use std::collections::HashSet;

use tla_ir::{Bound, NodeId, NodeKind, Pattern, Resolution};
use tla_values::Id;
use tla_values::store::{FALSE, Outcome, TRUE, is_function_kind};

use super::walker::{Ordered, element_at};
use super::{
    Binding, Compiler, Compiling, Context, SEARCH_SLOTS, WARNING_SLOT, argument_context, lookup,
};
use crate::footprint::Footprint;
use crate::machine::{Eval, Machine, Step, UNASSIGNED};

pub(super) struct Pruning {
    prefix: Step,
    keys: Vec<Eval>,
    bound: Ordered,
    slot: u32,
    body: Eval,
}

pub(super) fn is_steady_builtin(name: &str) -> bool {
    const PREFIXES: [&str; 9] = [
        "TLC",
        "IO",
        "Random",
        "CSV",
        "Json",
        "ndJson",
        "Serialize",
        "Deserialize",
        "_",
    ];
    const NAMES: [&str; 11] = [
        "\\cdot",
        "Print",
        "PrintT",
        "Assert",
        "AssertEq",
        "AssertError",
        "TestRandomSetOfSubsets",
        "CounterExample",
        "Trace",
        "PickSuccessor",
        "JavaTime",
    ];
    !NAMES.contains(&name) && !PREFIXES.iter().any(|prefix| name.starts_with(prefix))
}

fn is_steady(footprint: &Footprint) -> bool {
    footprint
        .slots
        .iter()
        .all(|slot| !SEARCH_SLOTS.contains(slot) && *slot != WARNING_SLOT)
}

fn root(size: u32, width: u32) -> Option<u32> {
    let estimate = f64::from(size).powf(1.0 / f64::from(width)).round() as u32;
    [estimate.saturating_sub(1), estimate, estimate + 1]
        .into_iter()
        .find(|&base| base.checked_pow(width) == Some(size))
}

impl<'a> Compiler<'a> {
    pub(super) fn get_pruned_prefix(
        &self,
        variable: u32,
        set: NodeId,
        following: &[NodeId],
        context: &Context,
    ) -> Option<(usize, Vec<NodeId>)> {
        if !matches!(self.node(set).1, NodeKind::FunctionSet { .. }) {
            return None;
        }
        let mut keys = Vec::new();
        for (position, &node) in following.iter().enumerate() {
            if self.may_have_effect_in(node, context, &mut HashSet::new()) {
                return None;
            }
            if self.constraint_of(node, variable, context).is_some() {
                return Some((position, keys));
            }
            if !self.reads_next_at_keys(node, context, variable, &mut Some(&mut keys)) {
                return None;
            }
        }
        None
    }

    pub(super) fn compile_pruning(
        &mut self,
        prefix: Step,
        prefix_nodes: &[NodeId],
        keys: &[NodeId],
        constraint: NodeId,
        variable: u32,
        context: &Context,
    ) -> Compiling<Option<Pruning>> {
        let Some((bound, body)) = self.constraint_of(constraint, variable, context) else {
            return Ok(None);
        };
        let mut evals = Vec::with_capacity(keys.len());
        for &key in keys {
            let compiled = self.compile(key, context)?;
            if !is_steady(&compiled.footprint) {
                return Ok(None);
            }
            evals.push(compiled.eval);
        }
        for &conjunct in prefix_nodes {
            if !is_steady(&self.compile(conjunct, context)?.footprint) {
                return Ok(None);
            }
        }
        let compiled = self.compile(bound.set, context)?;
        if !is_steady(&compiled.footprint) {
            return Ok(None);
        }
        let ordered = self
            .order(compiled.clone(), bound.set, context, false)?
            .checked(compiled);
        let binder = self.bind_bound(&bound.pattern, context);
        let body = self.compile(body, &binder.context)?;
        if !is_steady(&body.footprint) {
            return Ok(None);
        }
        let body = body.eval;
        Ok(Some(Pruning {
            prefix,
            keys: evals,
            bound: ordered,
            slot: binder.slots[0],
            body,
        }))
    }

    fn constraint_of(
        &self,
        node: NodeId,
        variable: u32,
        context: &Context,
    ) -> Option<(&'a Bound, NodeId)> {
        let NodeKind::Forall { bounds, body } = self.node(node).1 else {
            return None;
        };
        let [
            bound @ Bound {
                pattern: Pattern::Name(name),
                ..
            },
        ] = bounds.as_slice()
        else {
            return None;
        };
        let NodeKind::Apply { name: equal, args } = self.node(*body).1 else {
            return None;
        };
        if equal.is_local
            || !matches!(equal.resolution,
                Resolution::Builtin(index) if self.builtin_name(index) == "=")
        {
            return None;
        }
        let [left, right] = args.as_slice() else {
            return None;
        };
        let NodeKind::FunctionApplication { function, args } = self.node(*left).1 else {
            return None;
        };
        let is_name = matches!(args.as_slice(), [key]
            if matches!(self.node(*key).1, NodeKind::Identifier(key) if key.is_local && key.text == *name));
        (is_name
            && self.is_next_variable(*function, variable)
            && self.reads_next_at_keys(*right, context, variable, &mut None)
            && self.reads_next_at_keys(bound.set, context, variable, &mut None))
        .then_some((bound, *body))
    }

    fn is_next_variable(&self, node: NodeId, variable: u32) -> bool {
        matches!(self.node(node).1, NodeKind::Prime(inner)
            if matches!(self.node(*inner).1, NodeKind::Identifier(name)
                if !name.is_local && name.resolution == Resolution::Variable(variable)))
    }

    fn reads_next_at_keys(
        &self,
        node: NodeId,
        context: &Context,
        variable: u32,
        keys: &mut Option<&mut Vec<NodeId>>,
    ) -> bool {
        let kind = self.node(node).1;
        match kind {
            NodeKind::FunctionApplication { function, args }
                if keys.is_some() && self.is_next_variable(*function, variable) =>
            {
                let [key] = args.as_slice() else {
                    return false;
                };
                if !self.is_outer(*key, context) {
                    return false;
                }
                if let Some(keys) = keys {
                    keys.push(*key);
                }
                return true;
            }
            NodeKind::Prime(_)
            | NodeKind::Unchanged(_)
            | NodeKind::Enabled(_)
            | NodeKind::Always(_)
            | NodeKind::Eventually(_)
            | NodeKind::BoxAction { .. }
            | NodeKind::AngleAction { .. }
            | NodeKind::WeakFairness { .. }
            | NodeKind::StrongFairness { .. }
            | NodeKind::Subexpression(_) => return false,
            NodeKind::Identifier(name)
            | NodeKind::OperatorReference(name)
            | NodeKind::Apply { name, .. } => {
                let is_clear = if name.is_local {
                    let scope = lookup(&context.scope, name.text);
                    match scope.as_ref().map(|scope| &scope.binding) {
                        None | Some(Binding::Slot(_)) => true,
                        Some(Binding::Argument(argument)) => self.reads_next_at_keys(
                            argument.expression,
                            &argument_context(argument),
                            variable,
                            &mut None,
                        ),
                        Some(_) => false,
                    }
                } else {
                    match name.resolution {
                        Resolution::Definition(index) => {
                            let body = self.definition(self.ir.definitions[index as usize]).body;
                            self.is_next_free(body, &mut HashSet::new())
                        }
                        Resolution::Builtin(index) => is_steady_builtin(self.builtin_name(index)),
                        Resolution::Variable(_) | Resolution::Constant(_) | Resolution::None => {
                            true
                        }
                    }
                };
                if !is_clear {
                    return false;
                }
            }
            _ => {}
        }
        kind.children()
            .into_iter()
            .chain(match kind {
                NodeKind::SetFilter { bound, .. } => Some(bound.set),
                _ => None,
            })
            .all(|child| self.reads_next_at_keys(child, context, variable, keys))
    }

    fn is_next_free(&self, node: NodeId, seen: &mut HashSet<NodeId>) -> bool {
        if !seen.insert(node) {
            return true;
        }
        let kind = self.node(node).1;
        let is_clear = match kind {
            NodeKind::Prime(_)
            | NodeKind::Unchanged(_)
            | NodeKind::Enabled(_)
            | NodeKind::Always(_)
            | NodeKind::Eventually(_)
            | NodeKind::BoxAction { .. }
            | NodeKind::AngleAction { .. }
            | NodeKind::WeakFairness { .. }
            | NodeKind::StrongFairness { .. }
            | NodeKind::Subexpression(_) => false,
            NodeKind::Identifier(name)
            | NodeKind::OperatorReference(name)
            | NodeKind::Apply { name, .. }
                if !name.is_local =>
            {
                match name.resolution {
                    Resolution::Definition(index) => {
                        let body = self.definition(self.ir.definitions[index as usize]).body;
                        self.is_next_free(body, seen)
                    }
                    Resolution::Builtin(index) => is_steady_builtin(self.builtin_name(index)),
                    _ => true,
                }
            }
            _ => true,
        };
        is_clear
            && kind
                .children()
                .into_iter()
                .chain(match kind {
                    NodeKind::SetFilter { bound, .. } => Some(bound.set),
                    _ => None,
                })
                .all(|child| self.is_next_free(child, seen))
    }

    fn is_outer(&self, node: NodeId, context: &Context) -> bool {
        if !self.reads_next_at_keys(node, context, u32::MAX, &mut None) {
            return false;
        }
        let mut nodes = vec![node];
        while let Some(node) = nodes.pop() {
            let kind = self.node(node).1;
            match kind {
                NodeKind::Identifier(name) | NodeKind::Apply { name, .. }
                    if name.is_local && lookup(&context.scope, name.text).is_none() =>
                {
                    return false;
                }
                NodeKind::Let { .. }
                | NodeKind::Lambda { .. }
                | NodeKind::Forall { .. }
                | NodeKind::Exists { .. }
                | NodeKind::UnboundedQuantifier { .. }
                | NodeKind::Choose { .. }
                | NodeKind::SetFilter { .. }
                | NodeKind::SetMap { .. }
                | NodeKind::FunctionConstruction { .. } => return false,
                _ => {}
            }
            nodes.extend(kind.children());
        }
        true
    }
}

impl Pruning {
    pub(super) fn survivors(
        &self,
        machine: &mut Machine<'_>,
        index: usize,
        set: Id,
        size: u32,
    ) -> Option<Vec<u32>> {
        if size < 2 || machine.generate.is_some() || machine.assigned_shapes.is_some() {
            return None;
        }
        let printed = machine.output.len();
        let slot = self.slot as usize;
        let bound = machine.locals[slot];
        machine.assigned += 1;
        let survivors = self.find(machine, index, set, size);
        machine.assigned -= 1;
        machine.next[index] = UNASSIGNED;
        machine.locals[slot] = bound;
        if machine.output.len() != printed {
            machine.output.truncate(printed);
            return None;
        }
        survivors.ok().flatten()
    }

    fn find(
        &self,
        machine: &mut Machine<'_>,
        index: usize,
        set: Id,
        size: u32,
    ) -> Outcome<Option<Vec<u32>>> {
        let first = element_at(machine, set, 0);
        if !is_function_kind(machine.store.kind_of(first)) {
            return Ok(None);
        }
        let width = machine.store.size_of(first);
        let Some(range) = (width > 0).then(|| root(size, width)).flatten() else {
            return Ok(None);
        };
        let width = width as usize;
        let keys: Vec<Id> = (0..width as u32)
            .map(|key| machine.store.get_key(first, key))
            .collect();
        // TLC's enumeration of [D -> T] varies the last key fastest, over T in its order.
        let choices: Vec<Id> = (0..range)
            .map(|choice| {
                let function = element_at(machine, set, choice);
                machine.store.get_range_value(function, width as u32 - 1)
            })
            .collect();
        let mut distinct = choices.clone();
        distinct.sort_unstable();
        distinct.dedup();
        if distinct.len() != choices.len() {
            return Ok(None);
        }
        let function_at = |machine: &mut Machine<'_>, digits: &[u32]| -> Option<(u32, Id)> {
            let position = digits
                .iter()
                .fold(0, |position, &digit| position * range + digit);
            let function = element_at(machine, set, position);
            let store = &mut machine.store;
            let is_it = is_function_kind(store.kind_of(function))
                && store.size_of(function) as usize == width
                && digits.iter().enumerate().all(|(key, &digit)| {
                    store.get_key(function, key as u32) == keys[key]
                        && store.get_range_value(function, key as u32) == choices[digit as usize]
                });
            is_it.then_some((position, function))
        };
        let mut fixed: Vec<Option<u32>> = vec![None; width];
        let bound = (self.bound.eval)(machine)?;
        for position in 0..self.bound.size(machine, bound)? {
            let element = element_at(machine, bound, position);
            let Some(key) = keys.iter().position(|&key| key == element) else {
                return Ok(None);
            };
            if fixed[key].is_some() {
                return Ok(None);
            }
            machine.locals[self.slot as usize] = element;
            let mut holding = None;
            for choice in 0..range {
                let mut digits = vec![0; width];
                digits[key] = choice;
                let Some((_, function)) = function_at(machine, &digits) else {
                    return Ok(None);
                };
                machine.next[index] = function;
                match (self.body)(machine)? {
                    TRUE if holding.is_none() => holding = Some(choice),
                    FALSE => {}
                    _ => return Ok(None),
                }
            }
            let Some(choice) = holding else {
                return Ok(None);
            };
            fixed[key] = Some(choice);
        }
        for key in &self.keys {
            let key = key(machine)?;
            match keys.iter().position(|&found| found == key) {
                Some(position) if fixed[position].is_none() => {}
                _ => return Ok(None),
            }
        }
        let free: Vec<usize> = (0..width).filter(|&key| fixed[key].is_none()).collect();
        let mut digits: Vec<u32> = fixed.iter().map(|choice| choice.unwrap_or(0)).collect();
        let mut survivors = Vec::new();
        loop {
            let Some((position, function)) = function_at(machine, &digits) else {
                return Ok(None);
            };
            machine.next[index] = function;
            let mut is_reached = false;
            (self.prefix)(machine, &mut |_| {
                is_reached = true;
                Ok(())
            })?;
            if is_reached {
                survivors.push(position);
            }
            let Some(&last) = free.iter().rev().find(|&&key| digits[key] + 1 < range) else {
                break;
            };
            digits[last] += 1;
            for &key in free.iter().filter(|&&key| key > last) {
                digits[key] = 0;
            }
        }
        Ok(Some(survivors))
    }
}
