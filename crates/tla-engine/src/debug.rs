//! Evaluation events emitted by programs compiled for an attached debugger.

use std::cell::Cell;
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

/// What an evaluation sees as it enters an expression, by the ids of its values, to show as a
/// [`Frame`] while it is still in the expression: a store only adds values, so the ids stay.
pub struct Captured {
    site: Option<Arc<Site>>,
    pub is_init: bool,
    is_action: bool,
    pub level: Option<usize>,
    current: Vec<Id>,
    next: Vec<Id>,
    slots: Vec<Id>,
    marks: usize,
    is_settled: bool,
}

impl Captured {
    /// Whether [`Live::show`] shows the same whenever it is asked while the evaluation is still
    /// in the expression. Otherwise it is to be shown at once.
    pub fn is_settled(&self) -> bool {
        self.is_settled
    }

    fn frame<'a>(
        &'a self,
        store: &'a Store,
        locals: &'a [(String, Id)],
        constants: &'a [(String, Id)],
    ) -> Frame<'a> {
        Frame {
            store,
            current: &self.current,
            next: &self.next,
            locals,
            constants,
            is_init: self.is_init,
            is_action: self.is_action,
            level: self.level,
        }
    }
}

/// The machine at a debugger event, on its own thread.
pub struct Live<'a, 'p> {
    machine: &'a Machine<'p>,
    snapshot: Cell<Option<(usize, Store)>>,
}

impl Live<'_, '_> {
    pub fn store(&self) -> &Store {
        &self.machine.store
    }

    /// Whether the store tells what it marked of its values, for [`Live::with_marks`].
    pub fn counts_marks(&self) -> bool {
        !self.machine.store.is_overlay()
    }

    pub fn constants(&self) -> &[(String, Id)] {
        &self.machine.debug_constants
    }

    /// A copy of the store marked as it was at `marks`, the one kept of this event if there is.
    fn take_snapshot(&self, marks: usize) -> Store {
        let store = &self.machine.store;
        match self.snapshot.take() {
            Some((kept, mut snapshot)) => {
                store.move_marks(&mut snapshot, kept, marks);
                snapshot
            }
            None => store.snapshot_at(marks),
        }
    }

    /// Runs `show` with the store's values marked as they were at `marks` ([`Store::mark_count`]).
    pub fn with_marks<T>(&self, marks: usize, show: impl FnOnce(&Store) -> T) -> T {
        let store = &self.machine.store;
        if store.mark_count() == marks {
            return show(store);
        }
        let snapshot = self.take_snapshot(marks);
        let shown = show(&snapshot);
        self.snapshot.set(Some((marks, snapshot)));
        shown
    }

    pub fn show<T>(&self, captured: &Captured, show: impl FnOnce(&Frame<'_>) -> T) -> T {
        let machine = self.machine;
        let bindings = captured
            .site
            .as_ref()
            .map_or(&[][..], |site| &site.bindings);
        let mut scratch = None;
        let mut locals = Vec::with_capacity(bindings.len());
        for (name, binding) in bindings {
            let value = match binding {
                Binding::Slot(slot) => captured.slots.get(*slot as usize).copied(),
                Binding::Current(slot) => captured.current.get(*slot as usize).copied(),
                Binding::Next(slot) => captured.next.get(*slot as usize).copied(),
                Binding::Value(id) => Some(*id),
                Binding::Computed { eval, .. } => {
                    let scratch = scratch.get_or_insert_with(|| {
                        let store = self.take_snapshot(captured.marks);
                        let mut scratch = Machine::new(machine.program, store);
                        scratch.disable_debugger();
                        scratch.debug_constants.clone_from(&machine.debug_constants);
                        scratch.cur.clone_from(&captured.current);
                        scratch.next.clone_from(&captured.next);
                        scratch.locals.clone_from(&captured.slots);
                        scratch
                    });
                    eval(scratch).ok()
                }
            };
            if let Some(value) = value.filter(|&id| id != UNASSIGNED) {
                locals.push((name.clone(), value));
            }
        }
        match scratch {
            Some(mut scratch) => {
                let store = &scratch.store;
                let shown = show(&captured.frame(store, &locals, &machine.debug_constants));
                // The values the evaluations added are no other frame's, and a deep stack's would
                // pile up, so a copy they doubled is let go of for a fresh one.
                let [kept, live] = [store, &machine.store].map(|store| {
                    let extent = store.extent();
                    extent.values() + extent.words()
                });
                if !store.is_overlay() && kept <= 2 * live {
                    // The marks they added may be other frames'.
                    let mut snapshot = std::mem::replace(&mut scratch.store, Store::placeholder());
                    snapshot.rollback_marks(0);
                    self.snapshot.set(Some((captured.marks, snapshot)));
                }
                shown
            }
            None => self.with_marks(captured.marks, |store| {
                show(&captured.frame(store, &locals, &machine.debug_constants))
            }),
        }
    }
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
    fn begin_generation(&self, live: &Live<'_, '_>, captured: Captured);
    fn end_generation(&self);
    fn enter(&self, node: NodeId, live: &Live<'_, '_>, captured: Captured);
    fn exit(&self, live: &Live<'_, '_>);
    fn exception(&self, node: NodeId, live: &Live<'_, '_>, captured: Captured, message: &str);
    fn violation(&self, node: NodeId, live: &Live<'_, '_>, captured: Captured, message: &str);
    fn is_terminated(&self) -> bool;
    fn assumption(&self, node: NodeId, live: &Live<'_, '_>, captured: Captured);
    fn unsatisfied(&self, node: NodeId, live: &Live<'_, '_>, captured: Captured);
    fn generated(
        &self,
        live: &Live<'_, '_>,
        predecessor: Option<&[Id]>,
        states: &[Vec<Id>],
    ) -> GenerationStep;
    fn trace(&self, live: &Live<'_, '_>, states: Arc<[Vec<Id>]>);
    fn state(&self, live: &Live<'_, '_>, state: &[Id], predecessors: &[Vec<Id>]);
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
    Computed {
        eval: Eval,
        /// Whether its value may turn on the strings the store holds or ranks by then.
        reads_texts: bool,
    },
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
        observer.begin_generation(&self.live(), self.capture(is_init, !is_init, None));
        Some(Generation(Arc::clone(observer)))
    }

    /// A replay or auxiliary worker executes the same closures without pausing the debug thread.
    pub fn disable_debugger(&mut self) {
        self.debug_disabled = true;
    }

    pub(crate) fn live(&self) -> Live<'_, '_> {
        Live {
            machine: self,
            snapshot: Cell::new(None),
        }
    }

    fn capture(&self, is_init: bool, is_action: bool, site: Option<&Arc<Site>>) -> Captured {
        let level = self.locals[LEVEL_SLOT as usize];
        Captured {
            site: site.cloned(),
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
            current: self.cur.clone(),
            next: self.next.clone(),
            slots: self.locals.clone(),
            marks: self.store.mark_count(),
            is_settled: !self.store.is_overlay()
                && !site.is_some_and(|site| {
                    site.bindings.iter().any(|(_, binding)| {
                        matches!(
                            binding,
                            Binding::Computed {
                                reads_texts: true,
                                ..
                            }
                        )
                    })
                }),
        }
    }

    fn capture_site(&self, site: &Arc<Site>) -> Captured {
        self.capture(site.is_init, site.is_action, Some(site))
    }

    pub(crate) fn debug_unsatisfied(&self, site: &Arc<Site>) {
        if let Some(observer) = self.debugger() {
            observer.unsatisfied(site.node, &self.live(), self.capture_site(site));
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
        site: &Arc<Site>,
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
            observer.enter(site.node, &self.live(), self.capture_site(site));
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
                observer.exception(site.node, &self.live(), self.capture_site(site), error.0);
                self.debug_exception = true;
            }
            observer.exit(&self.live());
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
            observer.assumption(node, &self.live(), self.capture(false, false, None));
        }
    }

    pub(crate) fn debug_action_violation(&mut self, node: NodeId, message: &str) {
        let site = self.debug_node.unwrap_or(node);
        self.report_violation(site, false, true, message);
    }

    fn report_violation(&mut self, node: NodeId, is_init: bool, is_action: bool, message: &str) {
        if let Some(observer) = self.debugger() {
            let captured = self.capture(is_init, is_action, None);
            observer.violation(node, &self.live(), captured, message);
            self.debug_exception = true;
        }
    }
}
