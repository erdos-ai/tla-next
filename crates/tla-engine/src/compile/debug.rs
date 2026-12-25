use super::{
    Argument, Binding, Compiled, Compiler, Context, Scope, Shape, argument_context, eval, lookup,
    member, parts,
};
use crate::debug::{Binding as Read, Observer, Site};
use std::collections::HashSet;
use std::rc::Rc;
use std::sync::Arc;
use tla_ir::{NodeId, NodeKind, PathStep, Resolution};
use tla_values::store::{FALSE, TRUE};

/// What reading a computed argument takes.
#[derive(Default)]
struct Inspection {
    visited: HashSet<*const Scope>,
    makes_text: bool,
}

impl Compiler<'_> {
    pub fn set_debugger(&mut self, observer: Arc<dyn Observer>) {
        self.options.is_memo_off = true;
        self.program.debug_startup_names = self
            .ir
            .model
            .startup
            .definitions
            .iter()
            .map(|&index| {
                self.text(self.definition(self.ir.definitions[index as usize]).name)
                    .to_owned()
            })
            .collect();
        for constant in &self.ir.constants {
            if let Some(index) = constant.value
                && let Ok(value) = self.intern_value(index)
            {
                let name = self.text(constant.name).to_owned();
                self.program.debug_constants.push((name, value));
            }
        }
        self.program.debugger = Some(observer);
    }

    pub fn is_debugged(&self) -> bool {
        self.program.debugger.is_some()
    }

    pub(super) fn debug_site(&mut self, node: NodeId, context: &Context) -> Option<Arc<Site>> {
        if !self.is_debugged() || context.is_primed || self.enabled_depth > 0 {
            return None;
        }
        let (node, kind) = self.node(node);
        self.ir.nodes.arena[node as usize].range?;
        // DebugTool.isLeaf skips the literal semantic nodes.
        if matches!(
            kind,
            NodeKind::Number(_)
                | NodeKind::WideNumber(_)
                | NodeKind::Decimal(_)
                | NodeKind::String(_)
        ) {
            return None;
        }
        let mut scope = context.scope.as_ref();
        let mut bindings = Vec::new();
        let mut seen = HashSet::new();
        while let Some(here) = scope {
            if seen.insert(here.name)
                && let Some(read) = self.debug_binding(&here.binding)
            {
                bindings.push((self.text(here.name).to_owned(), read));
            }
            scope = here.parent.as_ref();
        }
        Some(Arc::new(Site {
            node,
            is_init: context.is_init,
            is_action: context.is_walked && !context.is_init,
            bindings,
        }))
    }

    fn debug_binding(&mut self, binding: &Binding) -> Option<Read> {
        match binding {
            Binding::Slot(slot) => Some(Read::Slot(*slot)),
            Binding::Argument(argument) => {
                let mut current = Rc::clone(argument);
                let mut node = current.expression;
                let mut context = argument_context(&current);
                let mut inspection = Inspection::default();
                loop {
                    match self.node(node).1 {
                        NodeKind::Number(n) => {
                            return Some(Read::Value(self.store.int(i64::from(*n)).ok()?));
                        }
                        NodeKind::String(text) => {
                            let units = self.units(*text);
                            return Some(Read::Value(self.store.str(&units)));
                        }
                        NodeKind::Identifier(name) if name.is_local => {
                            let scope = lookup(&context.scope, name.text)?;
                            if !inspection.visited.insert(Rc::as_ptr(&scope)) {
                                return None;
                            }
                            match &scope.binding {
                                Binding::Argument(arg) => {
                                    let primed = context.is_primed || arg.context.is_primed;
                                    current = Rc::clone(arg);
                                    node = current.expression;
                                    context = argument_context(&current).primed(primed);
                                }
                                binding => return self.debug_binding(binding),
                            }
                        }
                        NodeKind::Identifier(name) => match name.resolution {
                            Resolution::Variable(slot) => {
                                return Some(if context.is_primed {
                                    Read::Next(slot)
                                } else {
                                    Read::Current(slot)
                                });
                            }
                            Resolution::Constant(index) => {
                                let value = self.ir.constants[index as usize].value?;
                                return self.intern_value(value).ok().map(Read::Value);
                            }
                            Resolution::Builtin(index) => {
                                match self.text(self.ir.builtins[index as usize].name) {
                                    "TRUE" => return Some(Read::Value(TRUE)),
                                    "FALSE" => return Some(Read::Value(FALSE)),
                                    _ if self.inspectable_argument(
                                        node,
                                        &context,
                                        &mut inspection,
                                    ) =>
                                    {
                                        return self.compiled_argument(
                                            &current, node, &context, inspection,
                                        );
                                    }
                                    _ => return None,
                                }
                            }
                            _ => return None,
                        },
                        _ if self.inspectable_argument(node, &context, &mut inspection) => {
                            return self.compiled_argument(&current, node, &context, inspection);
                        }
                        _ => return None,
                    }
                }
            }
            Binding::Value { compiled, .. } => match compiled.shape {
                Shape::Constant(value) => Some(Read::Value(value)),
                Shape::Slot(slot) | Shape::IntSlot(slot) => Some(Read::Slot(slot)),
                Shape::Current(index) => Some(Read::Current(index)),
                _ => None,
            },
            Binding::Operator(_) | Binding::Recursive { .. } => None,
        }
    }

    fn compiled_argument(
        &mut self,
        argument: &Argument,
        node: NodeId,
        context: &Context,
        inspection: Inspection,
    ) -> Option<Read> {
        // It alone ranks a string the store holds already, which sorts otherwise from then on.
        let ranks_texts =
            (self.ir.builtins.iter()).any(|builtin| self.text(builtin.name) == "TLCModelValue");
        let computed = |eval| Read::Computed {
            eval,
            reads_texts: inspection.makes_text || ranks_texts,
        };
        if let Some(compiled) = argument.compiled.borrow()[usize::from(context.is_primed)].as_ref()
        {
            return Some(computed(compiled.eval.clone()));
        }
        let debugger = self.program.debugger.take();
        let compiled = self.compile(node, context).ok();
        self.program.debugger = debugger;
        compiled.map(|compiled| computed(compiled.eval))
    }

    fn inspectable_argument(
        &self,
        node: NodeId,
        context: &Context,
        inspection: &mut Inspection,
    ) -> bool {
        match self.node(node).1 {
            NodeKind::Number(_)
            | NodeKind::WideNumber(_)
            | NodeKind::Decimal(_)
            | NodeKind::String(_)
            | NodeKind::ExceptAt => true,
            NodeKind::Identifier(name) if name.is_local => lookup(&context.scope, name.text)
                .is_some_and(|scope| match &scope.binding {
                    Binding::Slot(_) => true,
                    Binding::Value { compiled, .. } => matches!(
                        compiled.shape,
                        Shape::Constant(_) | Shape::Slot(_) | Shape::IntSlot(_) | Shape::Current(_)
                    ),
                    Binding::Argument(argument) => {
                        let ptr = Rc::as_ptr(&scope);
                        if !inspection.visited.insert(ptr) {
                            return false;
                        }
                        let primed = context.is_primed || argument.context.is_primed;
                        let ok = self.inspectable_argument(
                            argument.expression,
                            &argument_context(argument).primed(primed),
                            inspection,
                        );
                        inspection.visited.remove(&ptr);
                        ok
                    }
                    Binding::Operator(_) | Binding::Recursive { .. } => false,
                }),
            NodeKind::Identifier(name) => match name.resolution {
                Resolution::Variable(_) | Resolution::Constant(_) => true,
                Resolution::Builtin(index) => matches!(
                    self.text(self.ir.builtins[index as usize].name),
                    "TRUE" | "FALSE" | "BOOLEAN" | "Int" | "Nat" | "STRING"
                ),
                _ => false,
            },
            NodeKind::Tuple(items)
            | NodeKind::SetEnumeration(items)
            | NodeKind::And(items)
            | NodeKind::Or(items)
            | NodeKind::Product(items)
            | NodeKind::Bracket(items) => items
                .iter()
                .all(|&item| self.inspectable_argument(item, context, inspection)),
            NodeKind::Record(fields) | NodeKind::RecordSet(fields) => fields
                .iter()
                .all(|&(_, value)| self.inspectable_argument(value, context, inspection)),
            NodeKind::FunctionSet { domain, range } => {
                self.inspectable_argument(*domain, context, inspection)
                    && self.inspectable_argument(*range, context, inspection)
            }
            NodeKind::FieldAccess { record, .. } => {
                self.inspectable_argument(*record, context, inspection)
            }
            NodeKind::FunctionApplication { function, args } => {
                self.inspectable_argument(*function, context, inspection)
                    && args
                        .iter()
                        .all(|&arg| self.inspectable_argument(arg, context, inspection))
            }
            NodeKind::Except { function, updates } => {
                self.inspectable_argument(*function, context, inspection)
                    && updates.iter().all(|update| {
                        self.inspectable_argument(update.value, context, inspection)
                            && update.path.iter().all(|step| match step {
                                PathStep::Field(_) => true,
                                PathStep::Index(indices) => indices.iter().all(|&index| {
                                    self.inspectable_argument(index, context, inspection)
                                }),
                            })
                    })
            }
            NodeKind::If {
                condition,
                consequent,
                alternative,
            } => {
                self.inspectable_argument(*condition, context, inspection)
                    && self.inspectable_argument(*consequent, context, inspection)
                    && self.inspectable_argument(*alternative, context, inspection)
            }
            NodeKind::Case { arms, other } => {
                arms.iter().all(|&(guard, value)| {
                    self.inspectable_argument(guard, context, inspection)
                        && self.inspectable_argument(value, context, inspection)
                }) && other
                    .is_none_or(|value| self.inspectable_argument(value, context, inspection))
            }
            NodeKind::Prime(inner) => {
                self.inspectable_argument(*inner, &context.primed(true), inspection)
            }
            NodeKind::Unchanged(inner) => self.inspectable_argument(*inner, context, inspection),
            NodeKind::Apply { name, args } if !name.is_local => {
                let Resolution::Builtin(index) = name.resolution else {
                    return false;
                };
                let builtin = self.text(self.ir.builtins[index as usize].name);
                inspection.makes_text |=
                    matches!(builtin, "ToString" | r"\o" | r"\circ" | "SubSeq" | "Tail");
                matches!(
                    builtin,
                    "+" | "-"
                        | "-."
                        | "*"
                        | r"\div"
                        | "%"
                        | "^"
                        | ".."
                        | "<"
                        | ">"
                        | "<="
                        | ">="
                        | "=<"
                        | r"\leq"
                        | r"\geq"
                        | "="
                        | "#"
                        | "/="
                        | "~"
                        | r"\lnot"
                        | r"\neg"
                        | "=>"
                        | "<=>"
                        | r"\in"
                        | r"\notin"
                        | r"\subseteq"
                        | r"\subset"
                        | r"\supseteq"
                        | r"\supset"
                        | r"\cup"
                        | r"\union"
                        | r"\cap"
                        | r"\intersect"
                        | "\\"
                        | "UNION"
                        | "SUBSET"
                        | "DOMAIN"
                        | "Cardinality"
                        | "IsFiniteSet"
                        | "Len"
                        | "Head"
                        | "Tail"
                        | "Append"
                        | "SubSeq"
                        | r"\o"
                        | r"\circ"
                        | ":>"
                        | "@@"
                        | "ToString"
                ) && args
                    .iter()
                    .all(|&arg| self.inspectable_argument(arg, context, inspection))
            }
            _ => false,
        }
    }

    pub(super) fn debug_expression(
        &mut self,
        node: NodeId,
        context: &Context,
        mut compiled: Compiled,
    ) -> Compiled {
        let Some(site) = self.debug_site(node, context) else {
            return compiled;
        };
        let evaluate = compiled.eval;
        let at = Arc::clone(&site);
        compiled.eval =
            eval(move |machine| machine.with_debug_frame(&at, |machine| evaluate(machine)));
        compiled.member = compiled.member.map(|test| {
            let at = Arc::clone(&site);
            member(move |machine, value| {
                machine.with_debug_frame(&at, |machine| test(machine, value))
            })
        });
        compiled.parts = compiled.parts.map(|run| {
            parts(move |machine| machine.with_debug_frame(&site, |machine| run(machine)))
        });
        if !matches!(compiled.shape, Shape::SimulationRun(_)) {
            compiled.shape = Shape::Other;
        }
        compiled.predicate = None;
        compiled
    }
}
