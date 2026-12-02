//! Evaluation events emitted by programs compiled for an attached debugger.

use std::sync::Arc;

use tla_ir::NodeId;
use tla_values::store::{KIND_INT, Outcome};
use tla_values::{Bail, Id, Store};

use crate::compile::LEVEL_SLOT;
use crate::machine::{Eval, Machine, UNASSIGNED};

/// The values visible in the selected expression. State indexes follow the IR variable order.
pub struct Frame<'a> {
    pub store: &'a Store,
    pub current: &'a [Id],
    pub next: &'a [Id],
    pub locals: &'a [(String, Id)],
    pub constants: &'a [(String, Id)],
    pub is_init: bool,
    pub is_action: bool,
    pub level: Option<usize>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GenerationStep {
    Continue,
    Select(usize),
    Out,
    /// Trace levels are one-based.
    Rewind(usize),
}

pub(crate) const RESET: &str = "the debugger reversed the evaluation";

pub trait Observer: Send + Sync {
    fn begin_generation(&self, frame: &Frame<'_>);
    fn end_generation(&self);
    fn enter(&self, node: NodeId, frame: &Frame<'_>);
    fn exit(&self);
    fn exception(&self, node: NodeId, frame: &Frame<'_>, message: &str);
    fn violation(&self, node: NodeId, frame: &Frame<'_>, message: &str);
    fn is_terminated(&self) -> bool;
    fn assumption(&self, node: NodeId, frame: &Frame<'_>);
    fn unsatisfied(&self, node: NodeId, frame: &Frame<'_>);
    fn generated(
        &self,
        store: &Store,
        predecessor: Option<&[Id]>,
        states: &[Vec<Id>],
    ) -> GenerationStep;
    fn trace(&self, store: &Store, states: &[Vec<Id>]);
    fn state(&self, store: &Store, state: &[Id], predecessors: &[Vec<Id>]);
    fn anchor(&self, entering: bool);
    fn is_resetting(&self) -> bool;
    fn reset_reached(&self) -> bool;
    fn clear_reset(&self);
}

pub(crate) enum Binding {
    Slot(u32),
    Current(u32),
    Next(u32),
    Value(Id),
    Computed(Eval),
}

pub(crate) struct Site {
    pub node: NodeId,
    pub is_init: bool,
    pub is_action: bool,
    pub bindings: Vec<(String, Binding)>,
}

pub(crate) struct Generation(Arc<dyn Observer>);

struct Saved {
    next: Vec<Id>,
    locals: Vec<Id>,
    stack: usize,
    depth: u32,
    assigned: u32,
    held: Vec<Option<(Id, Option<crate::compile::lazy::Lazy>)>>,
}

impl Saved {
    fn of(machine: &Machine<'_>) -> Self {
        Saved {
            next: machine.next.clone(),
            locals: machine.locals.clone(),
            stack: machine.stack.len(),
            depth: machine.depth,
            assigned: machine.assigned,
            held: machine.held.clone(),
        }
    }

    fn restore(&self, machine: &mut Machine<'_>) {
        machine.next.clone_from(&self.next);
        machine.locals.clone_from(&self.locals);
        machine.stack.truncate(self.stack);
        machine.depth = self.depth;
        machine.assigned = self.assigned;
        machine.held.clone_from(&self.held);
    }
}

impl Drop for Generation {
    fn drop(&mut self) {
        self.0.end_generation();
    }
}

impl Machine<'_> {
    pub(crate) fn debugger(&self) -> Option<&dyn Observer> {
        self.active_observer().map(Arc::as_ref)
    }

    fn active_observer(&self) -> Option<&Arc<dyn Observer>> {
        if self.debug_disabled || self.is_processing_constants {
            None
        } else {
            self.program.debugger.as_ref()
        }
    }

    pub(crate) fn begin_generation(&self, is_init: bool) -> Option<Generation> {
        let observer = self.active_observer()?;
        observer.begin_generation(&self.debug_frame(is_init, !is_init, &[]));
        Some(Generation(Arc::clone(observer)))
    }

    /// A replay or auxiliary worker executes the same closures without pausing the debug thread.
    pub fn disable_debugger(&mut self) {
        self.debug_disabled = true;
    }

    fn debug_frame<'a>(
        &'a self,
        is_init: bool,
        is_action: bool,
        locals: &'a [(String, Id)],
    ) -> Frame<'a> {
        let level = self.locals[LEVEL_SLOT as usize];
        Frame {
            store: &self.store,
            current: &self.cur,
            next: &self.next,
            locals,
            constants: &self.debug_constants,
            is_init,
            is_action,
            level: if is_init {
                Some(1)
            } else {
                (self.store.kind_of(level) == KIND_INT)
                    .then(|| usize::try_from(self.store.int_of(level)).ok())
                    .flatten()
                    .map(|level| level + usize::from(is_action))
            },
        }
    }

    fn inspect(&self, site: &Site, show: impl FnOnce(&Frame<'_>)) {
        let mut scratch = None;
        let mut locals = Vec::with_capacity(site.bindings.len());
        for (name, binding) in &site.bindings {
            let value = match binding {
                Binding::Slot(slot) => self.locals.get(*slot as usize).copied(),
                Binding::Current(slot) => self.cur.get(*slot as usize).copied(),
                Binding::Next(slot) => self.next.get(*slot as usize).copied(),
                Binding::Value(id) => Some(*id),
                Binding::Computed(eval) => {
                    let scratch = scratch.get_or_insert_with(|| {
                        let mut machine = Machine::new(self.program, self.store.snapshot());
                        machine.disable_debugger();
                        machine.debug_constants.clone_from(&self.debug_constants);
                        machine.cur.clone_from(&self.cur);
                        machine.next.clone_from(&self.next);
                        machine.locals.clone_from(&self.locals);
                        machine
                    });
                    eval(scratch).ok()
                }
            };
            if let Some(value) = value.filter(|&id| id != UNASSIGNED) {
                locals.push((name.clone(), value));
            }
        }
        let machine = scratch.as_ref().unwrap_or(self);
        show(&machine.debug_frame(site.is_init, site.is_action, &locals));
    }

    pub(crate) fn debug_unsatisfied(&self, site: &Site) {
        if let Some(observer) = self.debugger() {
            self.inspect(site, |frame| observer.unsatisfied(site.node, frame));
        }
    }

    // TLC restarts evaluation at the `DebugTool.isValid` and `getNextStates` boundaries.
    pub(crate) fn reversible<T>(
        &mut self,
        mut run: impl FnMut(&mut Self) -> Outcome<T>,
    ) -> Outcome<T> {
        let Some(observer) = self.active_observer().cloned() else {
            return run(self);
        };
        observer.anchor(true);
        let saved = Saved::of(self);
        let result = loop {
            match run(self) {
                Err(Bail(RESET)) => {
                    observer.clear_reset();
                    saved.restore(self);
                }
                result => break result,
            }
        };
        observer.anchor(false);
        result
    }

    pub(crate) fn with_debug_frame<T>(
        &mut self,
        site: &Site,
        mut run: impl FnMut(&mut Self) -> Outcome<T>,
    ) -> Outcome<T> {
        let Some(observer) = self
            .program
            .debugger
            .as_deref()
            .filter(|_| !self.debug_disabled && !self.is_processing_constants)
        else {
            return run(self);
        };
        if self.debug_node == Some(site.node) {
            return run(self);
        }
        let saved = Saved::of(self);
        loop {
            self.inspect(site, |frame| observer.enter(site.node, frame));
            let outer = self.debug_node.replace(site.node);
            self.debug_exception = false;
            let result = if observer.is_resetting() {
                Err(Bail(RESET))
            } else {
                run(self)
            };
            if let Err(error) = &result
                && !self.debug_exception
                && crate::search::is_noted_failure(error.0)
            {
                self.inspect(site, |frame| observer.exception(site.node, frame, error.0));
                self.debug_exception = true;
            }
            observer.exit();
            self.debug_node = outer;
            if !observer.is_resetting() {
                return result;
            }
            if !observer.reset_reached() {
                return Err(Bail(RESET));
            }
            saved.restore(self);
        }
    }

    pub(crate) fn debug_violation(&mut self, node: NodeId, is_init: bool, message: &str) {
        if self.simulation.is_running && !is_init {
            self.debug_action_violation(node, message);
        } else {
            self.report_violation(node, is_init, false, message);
        }
    }

    pub(crate) fn debug_assumption(&self, node: NodeId) {
        if let Some(observer) = self.debugger() {
            observer.assumption(node, &self.debug_frame(false, false, &[]));
        }
    }

    pub(crate) fn debug_action_violation(&mut self, node: NodeId, message: &str) {
        let site = self.debug_node.unwrap_or(node);
        self.report_violation(site, false, true, message);
    }

    fn report_violation(&mut self, node: NodeId, is_init: bool, is_action: bool, message: &str) {
        if let Some(observer) = self.debugger() {
            observer.violation(node, &self.debug_frame(is_init, is_action, &[]), message);
            self.debug_exception = true;
        }
    }
}
