use tla_ir::{Bound, DefinitionForm, NodeId, NodeKind, Param, Pattern, Resolution, TextId, Value};
use tla_values::Id;

use super::Compiler;

pub(crate) struct Piece {
    pub(crate) node: NodeId,
    pub(crate) bit: u32,
    pub(crate) pins: Vec<Pin>,
    pub(crate) reads: Vec<Read>,
    pub(crate) is_walked: bool,
}

pub(crate) struct Read {
    pub(crate) name: TextId,
    pub(crate) arguments: Vec<NodeId>,
    pub(crate) pin: Pin,
}

#[derive(Clone, Copy, PartialEq)]
pub(crate) struct Pin {
    pub(crate) exists: NodeId,
    pub(crate) bound: usize,
    pub(crate) value: Id,
}

#[derive(Clone)]
enum Binder {
    Paired,
    Pinned {
        exists: NodeId,
        bound: usize,
        set: NodeId,
        value: Option<u32>,
    },
}

#[derive(Clone, Copy)]
enum Named {
    Binder(usize),
    Value(u32),
}

#[derive(PartialEq)]
enum Scalar {
    Int(i64),
    String(Vec<u16>),
    Model(Vec<u16>),
}

#[derive(Clone)]
struct NextName {
    name: TextId,
    binder: usize,
    arguments: Vec<NodeId>,
}

#[derive(Clone, PartialEq)]
struct Reading {
    name: TextId,
    binder: usize,
    arguments: Vec<NodeId>,
}

struct Matching {
    binders: Vec<Binder>,
    action: Vec<(TextId, Named)>,
    next: Vec<NextName>,
    pinned: Vec<usize>,
    reads: Vec<Reading>,
    pieces: Vec<(NodeId, Vec<usize>, Vec<Reading>)>,
}

impl Matching {
    fn add_piece(&mut self, node: NodeId) {
        let piece = (node, self.pinned.clone(), std::mem::take(&mut self.reads));
        if !self.pieces.contains(&piece) {
            self.pieces.push(piece);
        }
    }
}

impl Compiler<'_> {
    pub(crate) fn add_pieces(
        &mut self,
        action: NodeId,
        next: NodeId,
        values: &[(TextId, u32)],
        bit: u32,
    ) -> bool {
        let mut matching = Matching {
            binders: Vec::new(),
            action: values
                .iter()
                .rev()
                .map(|&(name, value)| (name, Named::Value(value)))
                .collect(),
            next: Vec::new(),
            pinned: Vec::new(),
            reads: Vec::new(),
            pieces: Vec::new(),
        };
        if !self.match_into(action, next, &mut matching) || matching.pieces.is_empty() {
            return false;
        }
        let mut pieces = Vec::with_capacity(matching.pieces.len());
        for (node, pinned, readings) in matching.pieces {
            let mut pins = Vec::with_capacity(pinned.len());
            for binder in pinned {
                let Some(pin) = self.get_pin(&matching.binders[binder]) else {
                    return false;
                };
                pins.push(pin);
            }
            let mut reads = Vec::with_capacity(readings.len());
            for reading in readings {
                let Some(pin) = self.get_pin(&matching.binders[reading.binder]) else {
                    return false;
                };
                reads.push(Read {
                    name: reading.name,
                    arguments: reading.arguments,
                    pin,
                });
            }
            pieces.push(Piece {
                node,
                bit,
                pins,
                reads,
                is_walked: false,
            });
        }
        self.pieces.extend(pieces);
        true
    }

    fn get_pin(&mut self, binder: &Binder) -> Option<Pin> {
        let Binder::Pinned {
            exists,
            bound,
            value: Some(value),
            ..
        } = *binder
        else {
            return None;
        };
        let value = self.intern_value(value).ok()?;
        Some(Pin {
            exists,
            bound,
            value,
        })
    }

    pub(crate) fn is_piece_walked(&self, bit: u32) -> bool {
        self.pieces
            .iter()
            .filter(|piece| piece.bit == bit)
            .all(|piece| piece.is_walked)
    }

    fn match_into(&self, action: NodeId, next: NodeId, matching: &mut Matching) -> bool {
        let (action_kind, next_kind) = (self.node(action).1, self.node(next).1);
        if self.try_same(action, next, matching) {
            matching.add_piece(next);
            return true;
        }
        match (action_kind, next_kind) {
            (_, NodeKind::And(items)) if items.len() == 1 => {
                self.match_into(action, items[0], matching)
            }
            (NodeKind::And(items), _) if items.len() == 1 => {
                self.match_into(items[0], next, matching)
            }
            (_, NodeKind::Or(next_disjuncts))
                if let Some(&next_disjunct) = next_disjuncts
                    .iter()
                    .find(|&&next_disjunct| self.try_same(action, next_disjunct, matching)) =>
            {
                matching.add_piece(next_disjunct);
                true
            }
            (_, NodeKind::Identifier(name)) if let Some(body) = self.definition_body(name) => {
                let outer = std::mem::take(&mut matching.next);
                let is_matched = self.match_into(action, body, matching);
                matching.next = outer;
                is_matched
            }
            (NodeKind::Identifier(name), _) if let Some(body) = self.definition_body(name) => {
                let outer = std::mem::take(&mut matching.action);
                let is_matched = self.match_into(body, next, matching);
                matching.action = outer;
                is_matched
            }
            (
                NodeKind::Exists {
                    bounds: action_bounds,
                    body: action_body,
                },
                NodeKind::Exists {
                    bounds: next_bounds,
                    body: next_body,
                },
            ) if let Some(names) = self.same_bounds(action_bounds, next_bounds) => {
                let (action_depth, next_depth) = (matching.action.len(), matching.next.len());
                for (action_name, next_name) in names {
                    let binder = matching.binders.len();
                    matching.binders.push(Binder::Paired);
                    matching.action.push((action_name, Named::Binder(binder)));
                    matching.next.push(NextName {
                        name: next_name,
                        binder,
                        arguments: Vec::new(),
                    });
                }
                let is_matched = self.match_into(*action_body, *next_body, matching);
                matching.action.truncate(action_depth);
                matching.next.truncate(next_depth);
                is_matched
            }
            (NodeKind::Or(disjuncts), _) => disjuncts
                .iter()
                .all(|&disjunct| self.match_into(disjunct, next, matching)),
            (_, NodeKind::Apply { name, args })
                if let Some((params, body)) = self.operator_body(name)
                    && params.len() == args.len() =>
            {
                let names = params
                    .iter()
                    .zip(args)
                    .filter_map(|(param, &argument)| {
                        let (argument, NodeKind::Identifier(name)) = self.node(argument) else {
                            return None;
                        };
                        let outer = matching
                            .next
                            .iter()
                            .rev()
                            .find(|outer| name.is_local && outer.name == name.text)?;
                        matches!(matching.binders[outer.binder], Binder::Pinned { .. }).then(|| {
                            NextName {
                                name: param.name,
                                binder: outer.binder,
                                arguments: std::iter::once(argument)
                                    .chain(outer.arguments.iter().copied())
                                    .collect(),
                            }
                        })
                    })
                    .collect();
                let outer = std::mem::replace(&mut matching.next, names);
                let is_matched = self.match_into(action, body, matching);
                matching.next = outer;
                is_matched
            }
            (_, NodeKind::Exists { bounds, body }) => {
                let exists = self.node(next).0;
                let (next_depth, pinned_depth) = (matching.next.len(), matching.pinned.len());
                let is_named = bounds.iter().enumerate().all(|(position, bound)| {
                    let Pattern::Name(name) = bound.pattern else {
                        return false;
                    };
                    let binder = matching.binders.len();
                    matching.binders.push(Binder::Pinned {
                        exists,
                        bound: position,
                        set: bound.set,
                        value: None,
                    });
                    matching.next.push(NextName {
                        name,
                        binder,
                        arguments: Vec::new(),
                    });
                    matching.pinned.push(binder);
                    true
                });
                let is_matched = is_named && self.match_into(action, *body, matching);
                matching.next.truncate(next_depth);
                matching.pinned.truncate(pinned_depth);
                is_matched
            }
            (_, NodeKind::Or(next_disjuncts)) => next_disjuncts
                .iter()
                .any(|&next_disjunct| self.try_match(action, next_disjunct, matching)),
            _ => false,
        }
    }

    fn try_match(&self, action: NodeId, next: NodeId, matching: &mut Matching) -> bool {
        let (binders, pieces) = (matching.binders.clone(), matching.pieces.len());
        let is_matched = self.match_into(action, next, matching);
        if !is_matched {
            matching.binders = binders;
            matching.pieces.truncate(pieces);
        }
        is_matched
    }

    fn definition_body(&self, name: &tla_ir::Name) -> Option<NodeId> {
        let Resolution::Definition(index) = name.resolution else {
            return None;
        };
        if name.is_local {
            return None;
        }
        let definition = self.definition(self.ir.definitions[index as usize]);
        matches!(&definition.form, DefinitionForm::Operator(params) if params.is_empty())
            .then_some(definition.body)
    }

    fn operator_body(&self, name: &tla_ir::Name) -> Option<(&[Param], NodeId)> {
        let Resolution::Definition(index) = name.resolution else {
            return None;
        };
        if name.is_local {
            return None;
        }
        let definition = self.definition(self.ir.definitions[index as usize]);
        match &definition.form {
            DefinitionForm::Operator(params)
                if !params.is_empty() && definition.flags & tla_ir::Definition::RECURSIVE == 0 =>
            {
                Some((params, definition.body))
            }
            _ => None,
        }
    }

    fn same_bounds(&self, action: &[Bound], next: &[Bound]) -> Option<Vec<(TextId, TextId)>> {
        if action.len() != next.len() {
            return None;
        }
        action
            .iter()
            .zip(next)
            .map(|(action, next)| match (&action.pattern, &next.pattern) {
                (Pattern::Name(action_name), Pattern::Name(next_name))
                    if self.is_same_constant(action.set, next.set) =>
                {
                    Some((*action_name, *next_name))
                }
                _ => None,
            })
            .collect()
    }

    fn is_same_constant(&self, action: NodeId, next: NodeId) -> bool {
        match (self.node(action).1, self.node(next).1) {
            (NodeKind::Identifier(action), NodeKind::Identifier(next)) => {
                !action.is_local
                    && !next.is_local
                    && action.resolution == next.resolution
                    && match action.resolution {
                        Resolution::Constant(_) => true,
                        Resolution::Definition(index) => {
                            self.definition(self.ir.definitions[index as usize]).flags
                                & tla_ir::Definition::NORMALIZED
                                != 0
                        }
                        _ => false,
                    }
            }
            _ => false,
        }
    }

    fn try_same(&self, action: NodeId, next: NodeId, matching: &mut Matching) -> bool {
        let (binders, reads) = (matching.binders.clone(), matching.reads.len());
        let is_same = self.is_same(action, next, matching);
        if !is_same {
            matching.binders = binders;
            matching.reads.truncate(reads);
        }
        is_same
    }

    fn is_same(&self, action: NodeId, next: NodeId, matching: &mut Matching) -> bool {
        let (action_id, action_kind) = self.node(action);
        let (next_id, next_kind) = self.node(next);
        if action_id == next_id && matching.action.is_empty() && matching.next.is_empty() {
            return true;
        }
        match (action_kind, next_kind) {
            (NodeKind::Number(action), NodeKind::Number(next)) => action == next,
            (NodeKind::String(action), NodeKind::String(next)) => action == next,
            (NodeKind::Identifier(action), NodeKind::Identifier(next)) => {
                self.is_same_name(action, next, matching)
            }
            (
                NodeKind::Apply {
                    name: action_name,
                    args: action_args,
                },
                NodeKind::Apply {
                    name: next_name,
                    args: next_args,
                },
            ) => {
                !action_name.is_local
                    && self.is_same_name(action_name, next_name, matching)
                    && action_args.len() == next_args.len()
                    && action_args
                        .iter()
                        .zip(next_args)
                        .all(|(&action, &next)| self.is_same(action, next, matching))
            }
            _ => false,
        }
    }

    fn is_same_name(
        &self,
        action: &tla_ir::Name,
        next: &tla_ir::Name,
        matching: &mut Matching,
    ) -> bool {
        if !action.is_local && !next.is_local {
            return action.resolution == next.resolution
                && matches!(
                    action.resolution,
                    Resolution::Definition(_)
                        | Resolution::Builtin(_)
                        | Resolution::Constant(_)
                        | Resolution::Variable(_)
                );
        }
        if !action.is_local || !next.is_local {
            return false;
        }
        let Some(reading) = matching
            .next
            .iter()
            .rev()
            .find(|outer| outer.name == next.text)
            .map(|outer| Reading {
                name: outer.name,
                binder: outer.binder,
                arguments: outer.arguments.clone(),
            })
        else {
            return false;
        };
        let binder = reading.binder;
        let Some(&(_, named)) = matching
            .action
            .iter()
            .rev()
            .find(|(name, _)| *name == action.text)
        else {
            return false;
        };
        let value = match (named, &matching.binders[binder]) {
            (Named::Binder(paired), Binder::Paired) => return paired == binder,
            (Named::Value(value), Binder::Pinned { .. }) => value,
            _ => return false,
        };
        let Some(scalar) = self.scalar(&self.ir.values.list[value as usize]) else {
            return false;
        };
        let Binder::Pinned {
            set, value: fixed, ..
        } = &mut matching.binders[binder]
        else {
            return false;
        };
        let is_same = match *fixed {
            Some(fixed) => self.scalar(&self.ir.values.list[fixed as usize]) == Some(scalar),
            None if self.holds_scalar(*set, &scalar) == Some(true) => {
                *fixed = Some(value);
                true
            }
            None => false,
        };
        if is_same && !matching.reads.contains(&reading) {
            matching.reads.push(reading);
        }
        is_same
    }

    fn scalar(&self, value: &Value) -> Option<Scalar> {
        Some(match value {
            Value::Int(value) => Scalar::Int(i64::from(*value)),
            Value::String(index) => Scalar::String(
                self.ir
                    .get_text_units(self.ir.values.strings[*index as usize]),
            ),
            Value::ModelValue(index) => Scalar::Model(
                self.ir
                    .get_text_units(self.ir.values.strings[*index as usize]),
            ),
            _ => return None,
        })
    }

    fn constant_scalar(&self, node: NodeId) -> Option<Scalar> {
        match self.node(node).1 {
            NodeKind::Number(value) => Some(Scalar::Int(i64::from(*value))),
            NodeKind::String(text) => Some(Scalar::String(self.ir.get_text_units(*text))),
            NodeKind::Identifier(name) if !name.is_local => match name.resolution {
                Resolution::Constant(index) => {
                    let value = self.ir.constants[index as usize].value?;
                    self.scalar(&self.ir.values.list[value as usize])
                }
                _ => self.constant_scalar(self.constant_body(name)?),
            },
            _ => None,
        }
    }

    fn holds_scalar(&self, set: NodeId, value: &Scalar) -> Option<bool> {
        match self.node(set).1 {
            NodeKind::Identifier(name) if !name.is_local => match name.resolution {
                Resolution::Constant(index) => {
                    let constant = self.ir.constants[index as usize].value?;
                    let Value::Set(elements) = &self.ir.values.list[constant as usize] else {
                        return None;
                    };
                    let mut is_member = false;
                    for element in elements {
                        is_member |= self.scalar(element)? == *value;
                    }
                    Some(is_member)
                }
                _ => self.holds_scalar(self.constant_body(name)?, value),
            },
            NodeKind::SetEnumeration(elements) => {
                let mut is_member = false;
                for &element in elements {
                    is_member |= self.constant_scalar(element)? == *value;
                }
                Some(is_member)
            }
            NodeKind::Apply { name, args } if !name.is_local && args.len() == 2 => {
                let Resolution::Builtin(index) = name.resolution else {
                    return None;
                };
                match self.text(self.ir.builtins[index as usize].name) {
                    ".." => {
                        let (Some(Scalar::Int(low)), Some(Scalar::Int(high))) =
                            (self.constant_scalar(args[0]), self.constant_scalar(args[1]))
                        else {
                            return None;
                        };
                        Some(matches!(value, Scalar::Int(value) if (low..=high).contains(value)))
                    }
                    "\\cup" | "\\union" => match (
                        self.holds_scalar(args[0], value),
                        self.holds_scalar(args[1], value),
                    ) {
                        (Some(true), _) | (_, Some(true)) => Some(true),
                        (Some(false), Some(false)) => Some(false),
                        _ => None,
                    },
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn constant_body(&self, name: &tla_ir::Name) -> Option<NodeId> {
        let Resolution::Definition(index) = name.resolution else {
            return None;
        };
        let definition = self.definition(self.ir.definitions[index as usize]);
        (!self.ir.model.startup.definitions.contains(&index)
            && definition.flags & tla_ir::Definition::RECURSIVE == 0)
            .then(|| self.definition_body(name))
            .flatten()
    }
}
