use std::collections::HashSet;

use super::{Checker, Fault, Sort, is_name, is_numeral};

#[derive(Clone, Copy, Default)]
pub(super) struct Assertions {
    pub(super) kept: usize,
    pub(super) quantified: bool,
    pub(super) arithmetic: bool,
}

enum Change<'a> {
    Sort(&'a str),
    Function(&'a str, bool),
}

struct Frame {
    count: u32,
    trail: usize,
    assertions: Assertions,
    has_definitions: bool,
}

#[derive(Default)]
pub(super) struct CommandScopes<'a> {
    frames: Vec<Frame>,
    trail: Vec<Change<'a>>,
    pub(super) has_definitions: bool,
    // Popping a definition in Z3 can leave an uninterpreted declaration with its name.
    pub(super) macro_names: HashSet<&'a str>,
}

impl<'a> CommandScopes<'a> {
    pub(super) fn sort(&mut self, name: &'a str) {
        if !self.frames.is_empty() {
            self.trail.push(Change::Sort(name));
        }
    }

    pub(super) fn function(&mut self, name: &'a str, was_dropped: bool) {
        if !self.frames.is_empty() {
            self.trail.push(Change::Function(name, was_dropped));
        }
    }
}

fn count(number: Option<&str>) -> Result<u32, String> {
    number
        .filter(|number| is_numeral(number))
        .and_then(|number| number.parse().ok())
        .ok_or_else(|| "a scope count outside the unsigned numeral range".into())
}

fn unread(fault: Fault) -> String {
    match fault {
        Fault::Dropped | Fault::OutsideLogic => "a term outside the selected logic".into(),
        Fault::Unread(message) => message,
    }
}

impl<'a> Checker<'a> {
    pub(super) fn push(
        &mut self,
        number: Option<&str>,
        assertions: Assertions,
    ) -> Result<(), String> {
        let count = count(number)?;
        if count > 0 {
            self.commands.frames.push(Frame {
                count,
                trail: self.commands.trail.len(),
                assertions,
                has_definitions: self.commands.has_definitions,
            });
        }
        Ok(())
    }

    pub(super) fn pop(
        &mut self,
        number: Option<&str>,
        assertions: &mut Assertions,
    ) -> Result<(), String> {
        let mut count = count(number)?;
        while count > 0 {
            let frame = self
                .commands
                .frames
                .last_mut()
                .ok_or("scope stack underflow")?;
            for change in self.commands.trail.drain(frame.trail..).rev() {
                match change {
                    Change::Sort(name) => {
                        self.sorts.remove(name);
                    }
                    Change::Function(name, was_dropped) => {
                        self.funcs.remove(name);
                        if was_dropped && !self.commands.macro_names.contains(name) {
                            self.dropped.insert(name);
                        } else {
                            self.dropped.remove(name);
                        }
                    }
                }
            }
            *assertions = frame.assertions;
            self.commands.has_definitions = frame.has_definitions;
            let removed = frame.count.min(count);
            frame.count -= removed;
            count -= removed;
            if frame.count == 0 {
                self.commands.frames.pop();
            }
        }
        Ok(())
    }

    pub(super) fn reset_assertions(&mut self, assertions: &mut Assertions) {
        *assertions = Assertions::default();
        for frame in &mut self.commands.frames {
            frame.assertions = Assertions::default();
        }
    }

    pub(super) fn define_function(
        &mut self,
        args: &[usize],
        allow_quantifiers: bool,
    ) -> Result<(), String> {
        let [name, parameters, result, body] = *args else {
            return Err("a malformed function definition".into());
        };
        let name = self
            .symbol(name)
            .filter(|name| is_name(name))
            .ok_or("an invalid function name")?;
        if self.funcs.contains_key(name)
            || self.named.contains_key(name)
            || !self.commands.macro_names.insert(name)
        {
            return Err(format!("{name} already declared"));
        }
        let range = self.sort(result).ok_or("an unknown function result sort")?;
        let scope = if self.list(parameters) == Some(&[]) {
            0
        } else {
            self.bind(parameters, 0).map_err(unread)?
        };
        let domain: Vec<_> = self.scopes[scope]
            .names
            .iter()
            .map(|(_, sort)| *sort)
            .collect();
        if domain.iter().chain([&range]).any(|sort| {
            !self.logic.allows(*sort) || sort.is_arithmetic() && !self.logic.arith_names
        }) {
            return Err("a function definition outside the selected logic".into());
        }
        self.quantified = false;
        self.arithmetic = false;
        let sort = self.get_sort(body, scope, None).map_err(unread)?;
        if sort != range {
            return Err("a function definition with the wrong result sort".into());
        }
        // A macro can hide quantifiers from the outer tactic selection.
        if self.quantified && !allow_quantifiers {
            return Err("a quantified function definition".into());
        }
        self.commands.function(name, self.dropped.remove(name));
        self.commands.has_definitions = true;
        self.funcs.insert(name, (domain, range));
        Ok(())
    }

    pub(super) fn check_assumptions(
        &mut self,
        assumptions: usize,
        assertions: &mut Assertions,
    ) -> Result<(), String> {
        let literals = self
            .list(assumptions)
            .ok_or("a malformed assumption list")?
            .to_vec();
        for literal in literals {
            let atom = match self.list(literal) {
                Some([not, arg]) if self.symbol(*not) == Some("not") => *arg,
                None => literal,
                _ => return Err("an assumption other than a propositional literal".into()),
            };
            self.quantified = false;
            self.arithmetic = false;
            if self.list(atom).is_some()
                || self.get_sort(atom, 0, None).map_err(unread)? != Sort::Bool
            {
                return Err("an assumption other than a Boolean constant".into());
            }
            assertions.kept += 1;
            assertions.quantified |= self.quantified;
            assertions.arithmetic |= self.arithmetic;
        }
        Ok(())
    }
}
