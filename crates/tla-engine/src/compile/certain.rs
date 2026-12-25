//! The names an expression reads wherever TLC and the engine evaluate it, unless it fails first. A
//! memo table may compute the value of such a name to key the expression by it: the expression
//! would compute it too. Of any other name TLC may never compute the value (`LazyValue`), so a
//! table computes one only where that takes no more than a few steps.

use std::collections::HashSet;
use std::rc::Rc;

use tla_ir::{Definition, DefinitionForm, NodeId, NodeKind, Resolution, TextId};

use super::{Binding, Compiler, Context, argument_context, lookup};

/// The operators whose every operand TLC's Java methods and the engine evaluate.
const STRICT_BUILTINS: [&str; 41] = [
    "=",
    "#",
    "/=",
    "<",
    ">",
    "<=",
    ">=",
    "=<",
    "\\leq",
    "\\geq",
    "+",
    "-",
    "-.",
    "*",
    "\\div",
    "%",
    "^",
    "..",
    "~",
    "\\lnot",
    "\\neg",
    "<=>",
    "\\equiv",
    "\\cup",
    "\\union",
    "\\cap",
    "\\intersect",
    "\\",
    "\\subseteq",
    "\\in",
    "\\notin",
    "UNION",
    "SUBSET",
    "DOMAIN",
    "Cardinality",
    "Len",
    "Head",
    "Tail",
    "Append",
    "\\o",
    "SubSeq",
];

/// The operators that evaluate their second operand only after the first.
const FIRST_BUILTINS: [&str; 3] = ["/\\", "\\/", "=>"];

/// The operators that take a step or two on the values of their operands.
const CHEAP_BUILTINS: [&str; 22] = [
    "=", "#", "/=", "<", ">", "<=", ">=", "=<", "\\leq", "\\geq", "+", "-", "-.", "*", "\\div",
    "%", "~", "/\\", "\\/", "=>", "Len", "Head",
];

/// The operators that go through sets and sequences the state holds, or build such ones.
const MODEST_BUILTINS: [&str; 19] = [
    "\\in",
    "\\notin",
    "\\subseteq",
    "\\cup",
    "\\union",
    "\\cap",
    "\\intersect",
    "\\",
    "UNION",
    "DOMAIN",
    "Cardinality",
    "IsFiniteSet",
    "Tail",
    "Append",
    "\\o",
    "SubSeq",
    "SelectSeq",
    "<=>",
    "\\equiv",
];

const CHEAP_NODES: u32 = 24;
const MODEST_NODES: u32 = 200;
const MODEST_LOOPS: u32 = 3;
const MODEST_INTERVAL: i32 = 64;
const DEEPEST: u32 = 64;

impl Compiler<'_> {
    /// The names bound once, by their numbers in `Program::bindings`, that a compiled expression
    /// reads wherever it is evaluated.
    pub(super) fn names_read_for_certain(
        &mut self,
        node: NodeId,
        context: &Context,
    ) -> HashSet<u32> {
        let mut found = HashSet::new();
        self.collect_certain(node, context, &mut found, 0);
        found
    }

    fn collect_certain(
        &mut self,
        node: NodeId,
        context: &Context,
        found: &mut HashSet<u32>,
        depth: u32,
    ) {
        if depth > DEEPEST {
            return;
        }
        for &name in self.certain_locals(node, depth).iter() {
            let Some(scope) = lookup(&context.scope, name) else {
                continue;
            };
            let Binding::Argument(argument) = &scope.binding else {
                continue;
            };
            let is_primed = context.is_primed || argument.context.is_primed;
            let bound = argument.compiled.borrow()[usize::from(is_primed)]
                .as_ref()
                .filter(|compiled| argument.is_bound.get() && compiled.footprint.is_binding())
                .and_then(|compiled| compiled.footprint.through.clone());
            if let Some(through) = bound
                && !found.insert(through.bindings[0].index)
            {
                continue;
            }
            let own = argument_context(argument).primed(is_primed);
            self.collect_certain(argument.expression, &own, found, depth + 1);
        }
    }

    /// Whether evaluating an expression takes a few steps at most, whatever it reads: it builds,
    /// searches and calls nothing.
    pub(super) fn is_cheap(&self, node: NodeId, context: &Context) -> bool {
        self.spend(node, context, &mut { CHEAP_NODES })
    }

    /// Whether evaluating an expression takes no more than going a few times through what the
    /// state and the constants hold, in loops no more than three deep: it calls no recursion, and
    /// builds and searches no set of subsets, of sequences or of functions, and no long interval.
    pub(super) fn is_modest(&self, node: NodeId, context: &Context) -> bool {
        self.spend_modestly(node, context, MODEST_LOOPS, &mut { MODEST_NODES })
    }

    fn spend_modestly(&self, node: NodeId, context: &Context, loops: u32, left: &mut u32) -> bool {
        if *left == 0 {
            return false;
        }
        *left -= 1;
        let kind = self.node(node).1;
        let bounds: Vec<NodeId> = match kind {
            NodeKind::Number(_) | NodeKind::String(_) => return true,
            NodeKind::Identifier(name) if name.is_local => {
                return match lookup(&context.scope, name.text).as_deref() {
                    // One bound within the expression, whose value is counted where it is bound.
                    None => true,
                    Some(scope) => match &scope.binding {
                        Binding::Slot(_) | Binding::Value { lazy: None, .. } => true,
                        Binding::Argument(argument) => self.spend_modestly(
                            argument.expression,
                            &argument_context(argument),
                            loops,
                            left,
                        ),
                        _ => false,
                    },
                };
            }
            NodeKind::Identifier(name) => {
                return match name.resolution {
                    Resolution::Variable(_) | Resolution::Constant(_) => true,
                    Resolution::Definition(index) => {
                        self.spend_on_definition(index, &[], context, loops, left)
                    }
                    Resolution::Builtin(index) => {
                        matches!(self.builtin_name(index), "TRUE" | "FALSE" | "BOOLEAN")
                    }
                    _ => false,
                };
            }
            NodeKind::Apply { name, args } if !name.is_local => {
                match name.resolution {
                    Resolution::Definition(index) => {
                        return self.spend_on_definition(index, args, context, loops, left);
                    }
                    Resolution::Builtin(index) => match self.builtin_name(index) {
                        ".." => {
                            return args.iter().all(|&arg| {
                                matches!(self.node(arg).1, NodeKind::Number(number)
                                    if number.abs() <= MODEST_INTERVAL)
                            });
                        }
                        builtin
                            if CHEAP_BUILTINS.contains(&builtin)
                                || MODEST_BUILTINS.contains(&builtin) => {}
                        _ => return false,
                    },
                    _ => return false,
                }
                Vec::new()
            }
            NodeKind::And(_)
            | NodeKind::Or(_)
            | NodeKind::If { .. }
            | NodeKind::Case { .. }
            | NodeKind::Tuple(_)
            | NodeKind::Record(_)
            | NodeKind::SetEnumeration(_)
            | NodeKind::Prime(_)
            | NodeKind::Label { .. }
            | NodeKind::Except { .. }
            | NodeKind::FieldAccess { .. }
            | NodeKind::FunctionApplication { .. } => Vec::new(),
            NodeKind::Forall { bounds, .. }
            | NodeKind::Exists { bounds, .. }
            | NodeKind::SetMap { bounds, .. }
            | NodeKind::FunctionConstruction {
                bounds,
                is_recursive: false,
                ..
            } => bounds.iter().map(|bound| bound.set).collect(),
            NodeKind::SetFilter { bound, .. } => vec![bound.set],
            NodeKind::Choose { set: Some(set), .. } => vec![*set],
            // SelectSeq's, which it applies to each element.
            NodeKind::Lambda { .. } => Vec::new(),
            _ => return false,
        };
        let deeper = bounds.len() as u32 + u32::from(matches!(kind, NodeKind::Lambda { .. }));
        let Some(inner) = loops.checked_sub(deeper) else {
            return false;
        };
        bounds
            .iter()
            .all(|&set| self.spend_modestly(set, context, loops, left))
            && kind
                .children()
                .into_iter()
                .filter(|child| !bounds.contains(child))
                .all(|child| self.spend_modestly(child, context, inner, left))
    }

    fn spend_on_definition(
        &self,
        index: tla_ir::Index,
        args: &[NodeId],
        context: &Context,
        loops: u32,
        left: &mut u32,
    ) -> bool {
        let definition = self.definition(self.ir.definitions[index as usize]);
        let DefinitionForm::Operator(params) = &definition.form else {
            return false;
        };
        definition.flags & Definition::RECURSIVE == 0
            && params.len() == args.len()
            && params.iter().all(|param| param.arity == 0)
            && args
                .iter()
                .all(|&arg| self.spend_modestly(arg, context, loops, left))
            && self.spend_modestly(definition.body, &context.global(false), loops, left)
    }

    fn spend(&self, node: NodeId, context: &Context, left: &mut u32) -> bool {
        if *left == 0 {
            return false;
        }
        *left -= 1;
        let nodes = match self.node(node).1 {
            NodeKind::Number(_) | NodeKind::String(_) => return true,
            NodeKind::Identifier(name) if name.is_local => {
                return match lookup(&context.scope, name.text).as_deref() {
                    Some(scope) => match &scope.binding {
                        Binding::Slot(_) | Binding::Value { lazy: None, .. } => true,
                        Binding::Argument(argument) => {
                            self.spend(argument.expression, &argument_context(argument), left)
                        }
                        _ => false,
                    },
                    None => false,
                };
            }
            NodeKind::Identifier(name) => {
                return matches!(
                    name.resolution,
                    Resolution::Variable(_) | Resolution::Constant(_)
                );
            }
            NodeKind::Apply { name, args } if !name.is_local => match name.resolution {
                Resolution::Builtin(index)
                    if CHEAP_BUILTINS.contains(&self.builtin_name(index)) =>
                {
                    args.clone()
                }
                _ => return false,
            },
            kind @ (NodeKind::And(_)
            | NodeKind::Or(_)
            | NodeKind::If { .. }
            | NodeKind::Tuple(_)
            | NodeKind::Record(_)
            | NodeKind::Prime(_)
            | NodeKind::FieldAccess { .. }
            | NodeKind::FunctionApplication { .. }) => kind.children(),
            _ => return false,
        };
        nodes
            .into_iter()
            .all(|node| self.spend(node, context, left))
    }

    // The local names, bound outside the expression, that it reads wherever it is evaluated.
    fn certain_locals(&mut self, node: NodeId, depth: u32) -> Rc<HashSet<TextId>> {
        let (id, kind) = self.node(node);
        if let Some(known) = self.certain_locals.get(&id) {
            return Rc::clone(known);
        }
        if depth > DEEPEST {
            return Rc::default();
        }
        // What the expression holds of itself, as a recursive definition does, adds nothing.
        self.certain_locals.insert(id, Rc::default());
        let mut names = HashSet::new();
        let mut read = Vec::new();
        match kind {
            NodeKind::Identifier(name) if name.is_local => {
                names.insert(name.text);
            }
            NodeKind::Apply { name, args } if !name.is_local => match name.resolution {
                Resolution::Builtin(index) => {
                    let builtin = self.builtin_name(index);
                    if STRICT_BUILTINS.contains(&builtin) {
                        read.extend(args);
                    } else if FIRST_BUILTINS.contains(&builtin) {
                        read.extend(args.first());
                    }
                }
                Resolution::Definition(index) => {
                    let definition = self.definition(self.ir.definitions[index as usize]);
                    if let DefinitionForm::Operator(params) = &definition.form
                        && definition.flags & Definition::RECURSIVE == 0
                    {
                        let inside = self.certain_locals(definition.body, depth + 1);
                        read.extend(
                            params
                                .iter()
                                .zip(args)
                                .filter(|(param, _)| {
                                    param.arity == 0 && inside.contains(&param.name)
                                })
                                .map(|(_, argument)| argument),
                        );
                    }
                }
                _ => {}
            },
            NodeKind::And(operands) | NodeKind::Or(operands) => read.extend(operands.first()),
            NodeKind::SetEnumeration(operands) | NodeKind::Tuple(operands) => read.extend(operands),
            NodeKind::Record(fields) => read.extend(fields.iter().map(|(_, value)| value)),
            NodeKind::If {
                condition,
                consequent,
                alternative,
            } => {
                read.push(*condition);
                let consequent = self.certain_locals(*consequent, depth + 1);
                let alternative = self.certain_locals(*alternative, depth + 1);
                names.extend(consequent.intersection(&alternative));
            }
            NodeKind::Case { arms, .. } => read.extend(arms.first().map(|(guard, _)| guard)),
            NodeKind::Forall { bounds, .. }
            | NodeKind::Exists { bounds, .. }
            | NodeKind::SetMap { bounds, .. } => {
                read.extend(bounds.iter().map(|bound| bound.set));
            }
            NodeKind::SetFilter { bound, .. } => read.push(bound.set),
            NodeKind::Choose { set, .. } => read.extend(set),
            NodeKind::Except { function, .. } => read.push(*function),
            NodeKind::FunctionApplication { function, args } => {
                read.extend(args);
                // TLC applies a constructor written there without building it.
                if !matches!(
                    self.node(*function).1,
                    NodeKind::FunctionConstruction { .. }
                ) {
                    read.push(*function);
                }
            }
            NodeKind::FieldAccess { record, .. }
                if !matches!(self.node(*record).1, NodeKind::Record(_)) =>
            {
                read.push(*record);
            }
            NodeKind::Label { body, .. } => read.push(*body),
            NodeKind::Let {
                definitions, body, ..
            } => {
                names.extend(self.certain_locals(*body, depth + 1).iter());
                for &definition in definitions.iter().rev() {
                    let definition = self.definition(definition);
                    if names.remove(&definition.name)
                        && definition.flags & Definition::RECURSIVE == 0
                        && matches!(&definition.form, DefinitionForm::Operator(params) if params.is_empty())
                    {
                        names.extend(self.certain_locals(definition.body, depth + 1).iter());
                    }
                }
            }
            _ => {}
        }
        for node in read {
            names.extend(self.certain_locals(node, depth + 1).iter());
        }
        let names = Rc::new(names);
        self.certain_locals.insert(id, Rc::clone(&names));
        names
    }
}
