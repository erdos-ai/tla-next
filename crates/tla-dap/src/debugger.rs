//! The debugger TLC's `-debugger` starts (`tlc2.debug.TLCDebugger`, `AttachingDebugger`): it
//! answers the front end's requests, and halts the checking thread where a breakpoint or a
//! step says to, until the front end resumes it.

use std::any::Any;
use std::collections::HashMap;
use std::io::Write;
use std::sync::{Arc, Condvar, Mutex, MutexGuard};

use crate::json::Json;
use crate::wire;

/// The checking thread's one thread, as TLC names it (`TLCDebugger.threads`).
const THREAD_ID: i64 = 0;

/// How the checking thread moves on after a halt (`tlc2.debug.Step`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    In,
    Over,
    Out,
    Continue,
}

/// State generation events selected in the client's exception breakpoint settings.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Filter {
    Spec,
    Unsatisfied,
}

/// `tlaplus/gotoState` selects by position in the halted frame's first scope or trace.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Choice {
    Step(Step),
    State(usize),
    Trace(usize),
}

/// How the run was started: `-debugger`'s `nosuspend` and `nohalt`, the workers and the mode.
#[derive(Clone, Debug)]
pub struct Options {
    pub suspend: bool,
    pub halt: bool,
    pub workers: usize,
    pub simulation: bool,
}

impl Default for Options {
    fn default() -> Self {
        Options {
            suspend: true,
            halt: true,
            workers: 1,
            simulation: false,
        }
    }
}

/// A place in a module: lines and columns from 1, the end column inclusive as SANY's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Location {
    pub module: String,
    pub begin_line: u32,
    pub begin_column: u32,
    pub end_line: u32,
    pub end_column: u32,
}

/// A value as the variables view shows it, with the values it is made of.
#[derive(Clone, Debug, PartialEq)]
pub struct Variable {
    pub name: String,
    pub value: String,
    pub type_name: String,
    pub children: Vec<Variable>,
}

/// A group of variables of a frame: `Context`, `Constants`, `Stack`, `Trace`, ...
#[derive(Clone, Debug, PartialEq)]
pub struct Scope {
    pub name: String,
    pub presentation_hint: Option<String>,
    pub variables: Vec<Variable>,
}

/// One frame of the evaluation stack.
#[derive(Clone, Debug, PartialEq)]
pub struct Frame {
    pub name: String,
    pub location: Location,
    /// The module's file, as the front end opens it.
    pub path: String,
    pub scopes: Vec<Scope>,
    /// What went wrong at this frame: an exception or a violated invariant.
    pub exception: Option<String>,
}

/// What a module offers breakpoints: the lines of its expressions that begin and end on one
/// line, where `setBreakpoints` marks a breakpoint verified.
#[derive(Clone, Debug, Default)]
pub struct Module {
    pub one_line_expressions: Vec<u32>,
}

#[derive(Clone, Debug, PartialEq)]
struct Breakpoint {
    line: u32,
    column: Option<u32>,
    hit_condition: usize,
    condition: Option<String>,
}

struct StackEntry {
    generation: bool,
    is_state: bool,
    location: Arc<Location>,
    level: Option<usize>,
    content: Content,
}

/// A frame, or what the checking thread keeps of it to render it from.
pub enum Content {
    Drafted(Draft, Option<Evaluator>),
    Rendered(Frame, Option<Evaluator>),
}

pub type Draft = Box<dyn Any + Send>;

/// Renders on the checking thread what it drafted, before the front end can see it: every frame
/// is rendered when the thread halts, and few frames are on the stack of a halt.
pub trait Renderer {
    fn frame(&self, draft: &Draft) -> (Frame, Evaluator);
    /// The frame's evaluator alone, for a breakpoint's condition.
    fn evaluator(&self, draft: &Draft) -> Evaluator;
    /// The completed states below the live evaluation ([`Debugger::draft_history`]).
    fn history(&self, draft: &Draft) -> Vec<(Frame, Evaluator)>;
}

struct Undrafted;

impl Renderer for Undrafted {
    fn frame(&self, _draft: &Draft) -> (Frame, Evaluator) {
        unreachable!("a drafted frame without its renderer")
    }

    fn evaluator(&self, _draft: &Draft) -> Evaluator {
        unreachable!("a drafted frame without its renderer")
    }

    fn history(&self, _draft: &Draft) -> Vec<(Frame, Evaluator)> {
        unreachable!("a drafted history without its renderer")
    }
}

impl StackEntry {
    fn rendered(frame: Frame, level: Option<usize>, evaluator: Option<Evaluator>) -> Self {
        StackEntry {
            generation: false,
            is_state: false,
            location: Arc::new(frame.location.clone()),
            level,
            content: Content::Rendered(frame, evaluator),
        }
    }

    fn new(location: Arc<Location>, level: Option<usize>, content: Content) -> Self {
        StackEntry {
            generation: false,
            is_state: false,
            location,
            level,
            content,
        }
    }

    fn render(&mut self, renderer: &dyn Renderer) {
        if let Content::Drafted(draft, _) = &self.content {
            let (frame, evaluator) = renderer.frame(draft);
            self.content = Content::Rendered(frame, Some(evaluator));
        }
    }

    fn frame(&self) -> &Frame {
        match &self.content {
            Content::Rendered(frame, _) => frame,
            Content::Drafted(..) => unreachable!("a frame read before a halt rendered it"),
        }
    }

    fn evaluator(&self) -> Option<&Evaluator> {
        match &self.content {
            Content::Rendered(_, evaluator) | Content::Drafted(_, evaluator) => evaluator.as_ref(),
        }
    }
}

/// Evaluates in the lexically scoped state of a frame without entering the debugger.
pub type Evaluator = Arc<dyn Fn(&str) -> Option<Variable> + Send + Sync>;
type ConditionValidator = Box<dyn Fn(&Location, &str) -> Result<(), String> + Send + Sync>;

type ConstantsProvider = Box<dyn FnOnce(&[Variable]) -> Vec<Variable> + Send>;

struct State {
    constant_provider: Option<ConstantsProvider>,
    inspected_constants: Option<Vec<Variable>>,
    constant_reference: Option<i64>,
    out: Option<Box<dyn Write + Send>>,
    seq: i64,
    buffer: String,
    modules: HashMap<String, Module>,
    breakpoints: HashMap<String, Vec<Breakpoint>>,
    next_location: Option<Location>,
    validate_condition: Option<ConditionValidator>,
    step: Step,
    source_depth: Option<usize>,
    halt_exceptions: bool,
    halt_violations: bool,
    spec_condition: Option<String>,
    unsatisfied_condition: Option<String>,
    halted: bool,
    pausing: bool,
    generation: u64,
    stack: Vec<StackEntry>,
    history: Vec<StackEntry>,
    drafted_history: Option<Draft>,
    generation_step: Step,
    generation_choice: Option<Choice>,
    reverse: Option<bool>,
    reset: Option<usize>,
    anchors: usize,
    inspecting_unsatisfied: bool,
    exiting: bool,
    inspecting_generation: bool,
    frame_ids: Vec<i64>,
    references: HashMap<i64, Vec<Json>>,
    scope_ids: Vec<Vec<i64>>,
    history_states: Vec<i64>,
    history_traces: HashMap<i64, usize>,
    next_reference: i64,
    terminated: bool,
}

impl State {
    fn render(&mut self, renderer: &dyn Renderer) {
        for entry in &mut self.stack {
            entry.render(renderer);
        }
        if let Some(draft) = self.drafted_history.take() {
            self.history = history(renderer.history(&draft));
        }
    }

    fn frames(&self) -> impl Iterator<Item = &StackEntry> {
        self.stack.iter().rev().chain(self.history.iter().rev())
    }

    fn condition(&self, filter: Filter) -> Option<&str> {
        match filter {
            Filter::Spec => self.spec_condition.as_deref(),
            Filter::Unsatisfied => self.unsatisfied_condition.as_deref(),
        }
    }
}

fn history(frames: Vec<(Frame, Evaluator)>) -> Vec<StackEntry> {
    frames
        .into_iter()
        .map(|(frame, evaluator)| StackEntry::rendered(frame, None, Some(evaluator)))
        .collect()
}

/// The debugger, shared by the thread that checks and the thread that serves the front end.
#[derive(Clone)]
pub struct Debugger {
    options: Arc<Options>,
    shared: Arc<(Mutex<State>, Condvar)>,
}

impl Debugger {
    pub fn new(options: Options, modules: HashMap<String, Module>) -> Self {
        let state = State {
            out: None,
            seq: 0,
            buffer: String::new(),
            modules,
            breakpoints: HashMap::new(),
            next_location: None,
            validate_condition: None,
            constant_provider: None,
            inspected_constants: None,
            constant_reference: None,
            step: if options.suspend {
                Step::In
            } else {
                Step::Continue
            },
            source_depth: None,
            halt_exceptions: options.halt,
            halt_violations: options.halt,
            spec_condition: None,
            unsatisfied_condition: None,
            halted: false,
            pausing: false,
            generation: 0,
            stack: Vec::new(),
            history: Vec::new(),
            drafted_history: None,
            generation_step: Step::Continue,
            generation_choice: None,
            reverse: None,
            reset: None,
            anchors: 0,
            inspecting_unsatisfied: false,
            exiting: false,
            inspecting_generation: false,
            frame_ids: Vec::new(),
            references: HashMap::new(),
            scope_ids: Vec::new(),
            history_states: Vec::new(),
            history_traces: HashMap::new(),
            next_reference: 1,
            terminated: false,
        };
        Debugger {
            options: Arc::new(options),
            shared: Arc::new((Mutex::new(state), Condvar::new())),
        }
    }

    fn lock(&self) -> MutexGuard<'_, State> {
        self.shared.0.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// TLC does not support a hit condition on the Next definition.
    pub fn set_next_location(&self, location: Location) {
        self.lock().next_location = Some(location);
    }

    /// Fetches additional constant definitions when the front end first inspects the scopes.
    pub fn set_constant_provider(
        &self,
        provider: impl FnOnce(&[Variable]) -> Vec<Variable> + Send + 'static,
    ) {
        self.lock().constant_provider = Some(Box::new(provider));
    }

    pub fn set_condition_validator(
        &self,
        validate: impl Fn(&Location, &str) -> Result<(), String> + Send + Sync + 'static,
    ) {
        self.lock().validate_condition = Some(Box::new(validate));
    }

    /// Where the front end's messages go, once one connects.
    pub fn connect(&self, out: Box<dyn Write + Send>) {
        self.lock().out = Some(out);
    }

    pub fn is_terminated(&self) -> bool {
        self.lock().terminated
    }

    /// What the run prints: an output event once a front end is there, kept until then.
    pub fn print(&self, text: &str) {
        let mut state = self.lock();
        if state.out.is_some() {
            send_event(
                &mut state,
                "output",
                Json::object([("output", Json::str(text))]),
            );
        } else {
            state.buffer.push_str(text);
        }
    }

    /// The checking thread enters `frame`, and halts there where a step or a breakpoint says to
    /// (`TLCDebugger.pushFrame`, `haltExecution`).
    pub fn push_frame(&self, frame: Frame) {
        self.enter(StackEntry::rendered(frame, None, None), &Undrafted);
    }

    pub fn anchor(&self, entering: bool) {
        let mut state = self.lock();
        if entering {
            state.anchors += 1;
        } else {
            state.anchors -= 1;
        }
    }

    pub fn is_resetting(&self) -> bool {
        self.lock().reset.is_some()
    }

    pub fn reset_reached(&self) -> bool {
        let mut state = self.lock();
        let reached = state.reset == Some(state.stack.len());
        if reached {
            state.reset = None;
        }
        reached
    }

    pub fn clear_reset(&self) {
        self.lock().reset = None;
    }

    /// A state-level breakpoint's hit condition denotes the state's one-based trace level.
    pub fn push_frame_with(&self, frame: Frame, level: Option<usize>, evaluator: Evaluator) {
        let entry = StackEntry::rendered(frame, level, Some(evaluator));
        self.enter(entry, &Undrafted);
    }

    /// [`Debugger::push_frame_with`] of a frame that may be rendered only where the thread halts
    /// before it leaves the frame.
    pub fn enter_frame(
        &self,
        location: Arc<Location>,
        level: Option<usize>,
        content: Content,
        renderer: &dyn Renderer,
    ) {
        self.enter(StackEntry::new(location, level, content), renderer);
    }

    /// TLC skips generated-state frames when reversing.
    pub fn enter_state(
        &self,
        location: Arc<Location>,
        level: usize,
        content: Content,
        renderer: &dyn Renderer,
    ) {
        let entry = StackEntry {
            is_state: true,
            ..StackEntry::new(location, Some(level), content)
        };
        self.enter(entry, renderer);
    }

    fn enter(&self, entry: StackEntry, renderer: &dyn Renderer) {
        let mut state = self.lock();
        let stepped = state.step == Step::In
            || state
                .source_depth
                .is_some_and(|depth| state.stack[depth - 1].location == entry.location);
        state.stack.push(entry);
        if stepped || hits_breakpoint(&mut state, renderer) {
            drop(self.halt(state, renderer));
        }
    }

    /// Completed states are displayed below the live evaluation and never participate in stepping.
    pub fn set_history(&self, frames: Vec<(Frame, Evaluator)>) {
        let mut state = self.lock();
        state.history = history(frames);
        state.drafted_history = None;
    }

    /// [`Debugger::set_history`] of frames rendered only where the thread halts.
    pub fn draft_history(&self, draft: Draft) {
        let mut state = self.lock();
        state.history.clear();
        state.drafted_history = Some(draft);
    }

    pub fn push_generation(&self, location: Arc<Location>, content: Content) {
        self.lock().stack.push(StackEntry {
            generation: true,
            ..StackEntry::new(location, None, content)
        });
    }

    pub fn pop_generation(&self) {
        let mut state = self.lock();
        if state.source_depth == Some(state.stack.len()) {
            state.source_depth = None;
            state.step = Step::In;
        }
        state.stack.pop();
    }

    /// An unsatisfied ASSUME is inspected as an ordinary constant-level frame.
    pub fn inspect_assumption(&self, frame: Frame, evaluator: Evaluator, renderer: &dyn Renderer) {
        let mut state = self.lock();
        if state.halt_violations {
            state
                .stack
                .push(StackEntry::rendered(frame, None, Some(evaluator)));
            state = self.halt(state, renderer);
            state.stack.pop();
            state.source_depth = None;
        }
    }

    pub fn filter_enabled(&self, filter: Filter) -> bool {
        self.lock().condition(filter).is_some()
    }

    /// Stops in a rejected candidate or a completed generation if the selected condition holds.
    pub fn inspect_filtered(
        &self,
        frame: impl FnOnce() -> Frame,
        filter: Filter,
        evaluator: Evaluator,
        renderer: &dyn Renderer,
        matches: impl FnOnce(&str) -> bool,
    ) -> Choice {
        let mut state = self.lock();
        if !state
            .condition(filter)
            .is_some_and(|condition| condition.is_empty() || matches(condition))
        {
            return Choice::Step(Step::Continue);
        }
        let generation = filter == Filter::Spec;
        let parent = if generation && state.stack.last().is_some_and(|entry| entry.generation) {
            state.stack.pop()
        } else {
            None
        };
        state.stack.push(StackEntry {
            generation,
            ..StackEntry::rendered(frame(), None, Some(evaluator))
        });
        if generation {
            state.inspecting_generation = true;
            state.generation_step = Step::Continue;
            state.generation_choice = None;
            step_back_capability(&mut state, false);
        }
        state.inspecting_unsatisfied = !generation;
        state = self.halt(state, renderer);
        state.inspecting_unsatisfied = false;
        if generation {
            state.inspecting_generation = false;
            step_back_capability(&mut state, true);
            state.stack.pop();
            if let Some(parent) = parent {
                state.stack.push(parent);
            }
            state
                .generation_choice
                .take()
                .unwrap_or(Choice::Step(state.generation_step))
        } else {
            self.pop(state, renderer);
            Choice::Step(Step::Continue)
        }
    }

    /// The checking thread leaves the frame it entered last.
    pub fn pop_frame(&self) {
        self.pop_drafted(&Undrafted);
    }

    /// [`Debugger::pop_frame`] where frames or the history may still be drafts.
    pub fn pop_drafted(&self, renderer: &dyn Renderer) {
        self.pop(self.lock(), renderer);
    }

    fn pop(&self, mut state: MutexGuard<'_, State>, renderer: &dyn Renderer) {
        if state.source_depth == Some(state.stack.len()) {
            state.source_depth = None;
            state.step = Step::In;
            state.exiting = true;
            state = self.halt(state, renderer);
            state.exiting = false;
        }
        state.stack.pop();
    }

    /// The checking thread found `frame` to be a violation of an invariant or an exception, and
    /// halts there where the front end asked it to (`pushExceptionFrame`,
    /// `markInvariantViolatedFrame`).
    pub fn push_violation(&self, frame: Frame, is_invariant: bool) {
        self.violation(frame, is_invariant, None, &Undrafted);
    }

    pub fn push_violation_with(
        &self,
        frame: Frame,
        is_invariant: bool,
        evaluator: Evaluator,
        renderer: &dyn Renderer,
    ) {
        self.violation(frame, is_invariant, Some(evaluator), renderer);
    }

    fn violation(
        &self,
        frame: Frame,
        is_invariant: bool,
        evaluator: Option<Evaluator>,
        renderer: &dyn Renderer,
    ) {
        let mut state = self.lock();
        let message = frame.exception.clone().unwrap_or_default();
        let location = frame.location.clone();
        let path = frame.path.clone();
        let level = state.stack.last().and_then(|entry| entry.level);
        state
            .stack
            .push(StackEntry::rendered(frame, level, evaluator));
        if state.out.is_some() {
            send_event(
                &mut state,
                "output",
                Json::object([
                    ("category", Json::str("stderr")),
                    ("output", Json::str(&message)),
                    ("source", source(&location.module, &path)),
                    ("line", Json::int(location.begin_line.into())),
                    ("column", Json::int(location.begin_column.into())),
                ]),
            );
        }
        let halt = if is_invariant {
            state.halt_violations
        } else {
            state.halt_exceptions
        };
        if halt {
            drop(self.halt(state, renderer));
        }
    }

    fn halt<'a>(
        &self,
        mut state: MutexGuard<'a, State>,
        renderer: &dyn Renderer,
    ) -> MutexGuard<'a, State> {
        state.render(renderer);
        let top = state.stack.last();
        let mut body = Json::object([]);
        match top.and_then(|entry| entry.frame().exception.as_deref()) {
            Some(text) => {
                body.push("reason", Json::str("exception"));
                body.push("threadId", Json::int(THREAD_ID));
                body.push("text", Json::str(&strip_tool_markers(text)));
            }
            None => {
                let reason = if state.pausing { "pause" } else { "" };
                body.push("reason", Json::str(reason));
                body.push("threadId", Json::int(THREAD_ID));
            }
        }
        state.pausing = false;
        number_halt(&mut state);
        state.halted = true;
        send_event(&mut state, "stopped", body);
        let generation = state.generation;
        let condvar = &self.shared.1;
        while state.generation == generation && !state.terminated {
            state = condvar.wait(state).unwrap_or_else(|e| e.into_inner());
        }
        state.halted = false;
        if let Some(to_start) = state.reverse.take() {
            // TLC reverses to the parent frame, or to the bottom frame on restart.
            state.step = Step::In;
            state.reset = if to_start {
                Some(0)
            } else {
                state.stack.len().checked_sub(2)
            };
        }
        state
    }

    fn resume(&self, state: &mut State, step: Step) {
        let depth = state.stack.len();
        state.source_depth = match step {
            Step::Over if depth > 0 && !state.exiting => Some(depth),
            Step::Out if depth > 1 => Some(depth - 1),
            _ => None,
        };
        state.step = if state.exiting && step == Step::Over {
            Step::In
        } else {
            step
        };
        self.wake(state);
    }

    fn wake(&self, state: &mut State) {
        state.halted = false;
        state.frame_ids.clear();
        state.scope_ids.clear();
        state.references.clear();
        state.constant_reference = None;
        state.history_states.clear();
        state.history_traces.clear();
        state.generation += 1;
        self.shared.1.notify_all();
    }

    pub fn handle(&self, message: &Json) {
        let Some(command) = message.get("command").and_then(Json::as_str) else {
            return;
        };
        let request_seq = message.get("seq").and_then(Json::as_i64).unwrap_or(0);
        let arguments = message.get("arguments").cloned().unwrap_or(Json::Null);
        let mut state = self.lock();
        let body = match command {
            "initialize" => Some(self.capabilities()),
            "launch" | "attach" => {
                respond(&mut state, request_seq, command, None);
                self.launched(&mut state);
                return;
            }
            "setBreakpoints" => Some(set_breakpoints(&mut state, &arguments)),
            "setExceptionBreakpoints" => {
                let condition = |id: &str| {
                    if let Some(option) = arguments
                        .get("filterOptions")
                        .map(Json::as_array)
                        .unwrap_or_default()
                        .iter()
                        .find(|option| option.get("filterId").and_then(Json::as_str) == Some(id))
                    {
                        return Some(
                            option
                                .get("condition")
                                .and_then(Json::as_str)
                                .unwrap_or("")
                                .trim()
                                .to_owned(),
                        );
                    }
                    arguments
                        .get("filters")
                        .map(Json::as_array)
                        .unwrap_or_default()
                        .iter()
                        .any(|filter| filter.as_str() == Some(id))
                        .then(String::new)
                };
                state.halt_exceptions = condition("ExceptionBreakpointsFilter").is_some();
                state.halt_violations = condition("InvariantBreakpointsFilter").is_some();
                state.spec_condition = condition("SpecBreakpointsFilter");
                state.unsatisfied_condition = condition("UnsatisfiedBreakpointsFilter");
                Some(Json::object([]))
            }
            "configurationDone" | "setVariable" => None,
            "threads" => Some(Json::object([(
                "threads",
                Json::Array(vec![Json::object([
                    ("id", Json::int(THREAD_ID)),
                    ("name", Json::str("worker")),
                ])]),
            )])),
            "stackTrace" => Some(stack_trace(&state, &arguments)),
            "scopes" => Some(scopes(&mut state, &arguments)),
            "variables" => Some(variables(&state, &arguments)),
            "evaluate" => Some(evaluate(&mut state, &arguments)),
            // On a generated-states frame, TLC's state controls finish inspection and
            // restore expression stepping at the previous granularity.
            "continue" | "next" | "stepIn" | "stepOut" | "stepBack" | "reverseContinue"
                if state.halted && state.inspecting_generation =>
            {
                state.generation_step = match command {
                    "next" => Step::Over,
                    "stepIn" => Step::In,
                    "stepOut" => Step::Out,
                    _ => Step::Continue,
                };
                self.wake(&mut state);
                (command == "continue").then(|| Json::object([]))
            }
            "stepBack" | "reverseContinue" => {
                if state.halted {
                    if let Some(reason) = irreversible(&state) {
                        decline(&mut state, request_seq, command, reason);
                        return;
                    }
                    state.reverse = Some(command == "reverseContinue");
                    self.wake(&mut state);
                }
                None
            }
            "tlaplus/gotoState" => {
                if state.halted {
                    let choice = if state.inspecting_generation {
                        arguments
                            .get("variablesReference")
                            .and_then(Json::as_i64)
                            .and_then(|reference| generated_state(&state, reference))
                    } else {
                        None
                    };
                    if choice.is_some() && !self.options.simulation {
                        decline(
                            &mut state,
                            request_seq,
                            command,
                            "selecting a state outside a simulation",
                        );
                        return;
                    }
                    state.generation_choice = choice;
                    self.wake(&mut state);
                }
                None
            }
            "continue" => {
                self.resume(&mut state, Step::Continue);
                Some(Json::object([]))
            }
            "next" => {
                self.resume(&mut state, Step::Over);
                None
            }
            "stepIn" => {
                self.resume(&mut state, Step::In);
                None
            }
            "stepOut" => {
                self.resume(&mut state, Step::Out);
                None
            }
            "pause" => {
                if !state.halted {
                    state.step = Step::In;
                    state.source_depth = None;
                    state.pausing = true;
                }
                None
            }
            "terminate" => {
                state.terminated = true;
                send_event(&mut state, "terminated", Json::object([]));
                self.disconnect(&mut state);
                None
            }
            "disconnect" => {
                self.disconnect(&mut state);
                None
            }
            _ => {
                let message = format!("Unsupported request '{command}'");
                fail(&mut state, request_seq, command, &message);
                return;
            }
        };
        respond(&mut state, request_seq, command, body);
    }

    fn disconnect(&self, state: &mut State) {
        state.breakpoints.clear();
        state.halt_exceptions = false;
        state.halt_violations = false;
        state.spec_condition = None;
        state.unsatisfied_condition = None;
        self.resume(state, Step::Continue);
    }

    /// The front end went away without a `disconnect`.
    pub fn disconnected(&self) {
        let mut state = self.lock();
        state.out = None;
        self.disconnect(&mut state);
    }

    fn capabilities(&self) -> Json {
        let mut filters = Vec::new();
        if self.options.workers > 1 {
            filters.push(filter(
                "MultiWorkerWarningFilter",
                "⚠️  MULTIPLE WORKER WARNING: Breakpoints only fire for one worker (use -workers 1)",
                "The debugger only attaches to one worker thread. With multiple workers, the breakpoints in this list will only fire if they occur in the attached worker. Breakpoint triggers in other workers will be missed. To consistently catch all breakpoint triggers, restart TLC with -workers 1.",
                false,
                Some((false, None)),
            ));
        }
        filters.push(filter(
            "ExceptionBreakpointsFilter",
            "Halt (break) on exceptions",
            "TLC will halt when it encounters a silly expression",
            self.options.halt,
            None,
        ));
        filters.push(filter(
            "UnsatisfiedBreakpointsFilter",
            "Halt (break) on unsatisfied",
            "TLC will halt when a successor state does not satisfy the next-state relation.",
            false,
            Some((true, Some("A constant, state, or action level formula"))),
        ));
        filters.push(filter(
            "SpecBreakpointsFilter",
            "Halt (break) after Init and Next",
            "TLC will halt after initial- and next-states have been generated.",
            false,
            Some((
                true,
                Some("Init: constant or state formula. Next: constant, state, or action-level formula."),
            )),
        ));
        if self.options.simulation {
            filters.push(filter(
                "InvariantBreakpointsFilter",
                "Halt (break) on violations",
                "TLC will halt when an invariant is violated.",
                self.options.halt,
                None,
            ));
        }
        Json::object([
            ("supportsFunctionBreakpoints", Json::Bool(false)),
            ("supportsConditionalBreakpoints", Json::Bool(true)),
            ("supportsHitConditionalBreakpoints", Json::Bool(true)),
            ("supportsEvaluateForHovers", Json::Bool(true)),
            ("exceptionBreakpointFilters", Json::Array(filters)),
            ("supportsStepBack", Json::Bool(true)),
            ("supportsGotoTargetsRequest", Json::Bool(false)),
            ("supportsExceptionInfoRequest", Json::Bool(false)),
            ("supportsTerminateRequest", Json::Bool(true)),
            ("supportsDataBreakpoints", Json::Bool(false)),
            ("supportsDisassembleRequest", Json::Bool(false)),
            ("supportsValueFormattingOptions", Json::Bool(false)),
            ("supportsExceptionFilterOptions", Json::Bool(true)),
            ("supportsInstructionBreakpoints", Json::Bool(false)),
            ("supportsSteppingGranularity", Json::Bool(false)),
            ("supportsLogPoints", Json::Bool(false)),
            ("supportsClipboardContext", Json::Bool(true)),
            ("supportsGotoState", Json::Bool(self.options.simulation)),
        ])
    }

    /// `AttachingDebugger.launch`: the front end may now configure, gets what was printed
    /// before it came, a warning about workers, and a halt to start from.
    fn launched(&self, state: &mut State) {
        send_event(state, "initialized", Json::Null);
        if !state.buffer.is_empty() {
            let buffer = std::mem::take(&mut state.buffer);
            send_event(
                state,
                "output",
                Json::object([("output", Json::str(&buffer))]),
            );
        }
        if self.options.workers > 1 {
            let warning = format!(
                "Warning: TLC is running with {} workers, but the debugger only attaches to one worker. Breakpoints will only fire if they occur in the attached worker. Breakpoint triggers in other workers will be missed. Consider using -workers 1 for debugging.\n",
                self.options.workers
            );
            send_event(
                state,
                "output",
                Json::object([
                    ("category", Json::str("console")),
                    ("output", Json::str(&warning)),
                ]),
            );
        }
        send_event(
            state,
            "stopped",
            Json::object([
                ("reason", Json::str("")),
                ("threadId", Json::int(THREAD_ID)),
            ]),
        );
    }
}

fn filter(
    id: &str,
    label: &str,
    description: &str,
    default: bool,
    condition: Option<(bool, Option<&str>)>,
) -> Json {
    let mut json = Json::object([
        ("filter", Json::str(id)),
        ("label", Json::str(label)),
        ("description", Json::str(description)),
        ("default", Json::Bool(default)),
    ]);
    if let Some((supports, text)) = condition {
        json.push("supportsCondition", Json::Bool(supports));
        if let Some(text) = text {
            json.push("conditionDescription", Json::str(text));
        }
    }
    json
}

/// `TLCDebugger.setBreakpoints`: the module is the source's name without `.tla`.
fn set_breakpoints(state: &mut State, arguments: &Json) -> Json {
    let source_json = arguments.get("source").cloned().unwrap_or(Json::Null);
    let name = source_json.get("name").and_then(Json::as_str).unwrap_or("");
    let module = name.strip_suffix(".tla").unwrap_or(name).to_owned();
    let requested = arguments
        .get("breakpoints")
        .map(Json::as_array)
        .unwrap_or_default();
    if requested.is_empty() {
        state.breakpoints.remove(&module);
        return Json::object([]);
    }
    let known = state.modules.get(&module);
    let mut set = Vec::new();
    let mut answers = Vec::new();
    for (index, json) in requested.iter().enumerate() {
        let line = json.get("line").and_then(Json::as_i64).unwrap_or(0).max(0) as u32;
        let column = json
            .get("column")
            .and_then(Json::as_i64)
            .map(|c| c.max(0) as u32);
        let hit_condition = json
            .get("hitCondition")
            .and_then(Json::as_str)
            .and_then(|text| text.parse::<i32>().ok())
            .and_then(|hits| usize::try_from(hits).ok())
            .unwrap_or(0);
        let condition = json
            .get("condition")
            .and_then(Json::as_str)
            .filter(|expr| !expr.trim().is_empty())
            .map(str::to_owned);
        // TLCSourceBreakpoint constructs a range with its begin line one past the requested
        // line, so a line breakpoint can fall inside an expression starting past column one.
        let point = Location {
            module: module.clone(),
            begin_line: line.saturating_add(1),
            begin_column: column.unwrap_or(1),
            end_line: line,
            end_column: column.unwrap_or(1).saturating_add(1),
        };
        let next_hit = hit_condition > 0
            && state.next_location.as_ref().is_some_and(|next| {
                next.module == module
                    && (next.begin_line, next.begin_column)
                        <= (point.begin_line, point.begin_column)
                    && (point.end_line, point.end_column) <= (next.end_line, next.end_column)
            });
        let message = match (known, &condition, &state.validate_condition) {
            (Some(_), Some(expression), Some(validate)) => validate(&point, expression).err(),
            _ => None,
        }
        .or_else(|| {
            next_hit.then(|| "A Next breakpoint does not support a hit condition.".to_owned())
        });
        let verified =
            message.is_none() && known.is_none_or(|m| m.one_line_expressions.contains(&line));
        let mut answer = Json::object([
            ("id", Json::int(index as i64)),
            ("verified", Json::Bool(verified)),
            ("source", source_json.clone()),
            ("line", Json::int(line.into())),
        ]);
        if let Some(message) = message {
            answer.push("message", Json::str(&message));
        }
        if let Some(column) = column {
            answer.push("column", Json::int(column.into()));
        }
        answers.push(answer);
        set.push(Breakpoint {
            line,
            column,
            hit_condition,
            condition,
        });
    }
    state.breakpoints.insert(module, set);
    Json::object([("breakpoints", Json::Array(answers))])
}

/// Whether the newest frame is at a breakpoint the front end set, where no frame below it is
/// at that breakpoint already, so that a breakpoint halts once per expression it marks.
fn hits_breakpoint(state: &mut State, renderer: &dyn Renderer) -> bool {
    let Some((entry, ancestors)) = state.stack.split_last_mut() else {
        return false;
    };
    let module = entry.location.module.clone();
    let Some(set) = state.breakpoints.get(&module) else {
        return false;
    };
    set.iter().any(|bp| {
        let matches = |entry: &mut StackEntry| {
            let loc = &entry.location;
            loc.module == module
                && loc.begin_line == bp.line
                && bp.column.is_none_or(|column| column <= loc.begin_column)
                && entry.level.is_none_or(|level| level >= bp.hit_condition)
                && bp.condition.as_deref().is_none_or(|condition| {
                    if let Content::Drafted(draft, evaluator @ None) = &mut entry.content {
                        *evaluator = Some(renderer.evaluator(draft));
                    }
                    // TLC only suppresses the breakpoint for a successfully evaluated FALSE.
                    !entry
                        .evaluator()
                        .and_then(|eval| eval(condition))
                        .is_some_and(|v| v.type_name.starts_with("BoolValue") && v.value == "FALSE")
                })
        };
        matches(entry)
            && !ancestors
                .iter_mut()
                .any(|ancestor| !ancestor.generation && matches(ancestor))
    })
}

fn number_halt(state: &mut State) {
    let mut next = state.next_reference;
    for (index, entry) in state
        .stack
        .iter()
        .rev()
        .chain(state.history.iter().rev())
        .enumerate()
    {
        state.frame_ids.push(next);
        next += 1;
        let mut scopes = Vec::new();
        let historical = index >= state.stack.len();
        let mut history_state = 0;
        for scope in &entry.frame().scopes {
            let reference = number_variables(&scope.variables, &mut next, &mut state.references);
            scopes.push(reference);
            if historical {
                match scope.name.as_str() {
                    "State" => history_state = reference,
                    "Trace" if scope.variables.is_empty() => {
                        state
                            .history_traces
                            .insert(reference, index - state.stack.len());
                    }
                    _ => {}
                }
            }
        }
        state.scope_ids.push(scopes);
        if historical {
            state.history_states.push(history_state);
        }
    }
    state.next_reference = next;
}

fn number_variables(
    variables: &[Variable],
    next: &mut i64,
    references: &mut HashMap<i64, Vec<Json>>,
) -> i64 {
    let reference = *next;
    *next += 1;
    let variables = variables
        .iter()
        .map(|v| {
            let child = if v.children.is_empty() {
                0
            } else {
                number_variables(&v.children, next, references)
            };
            Json::object([
                ("name", Json::str(&v.name)),
                ("value", Json::str(&v.value)),
                ("type", Json::str(&v.type_name)),
                ("variablesReference", Json::int(child)),
            ])
        })
        .collect();
    references.insert(reference, variables);
    reference
}

fn stack_trace(state: &State, arguments: &Json) -> Json {
    if !state.halted {
        return Json::object([
            ("stackFrames", Json::Array(Vec::new())),
            ("totalFrames", Json::int(0)),
        ]);
    }
    let total = state.frame_ids.len();
    let from = arguments
        .get("startFrame")
        .and_then(Json::as_i64)
        .unwrap_or(0);
    if from < 0 || from as usize >= total {
        return Json::object([("stackFrames", Json::Array(Vec::new()))]);
    }
    let from = from as usize;
    let to = match arguments.get("levels").and_then(Json::as_i64) {
        Some(levels) if levels > 0 && from + (levels as usize) < total => from + levels as usize,
        _ => total,
    };
    let frames = state
        .frames()
        .zip(&state.frame_ids)
        .skip(from)
        .take(to - from)
        .map(|(entry, id)| {
            let frame = entry.frame();
            let exiting = state.exiting && state.frame_ids.first() == Some(id);
            let name = if exiting {
                format!("Exit: {}", frame.name)
            } else {
                frame.name.clone()
            };
            let mut json = Json::object([
                ("id", Json::int(*id)),
                ("name", Json::str(&name)),
                ("source", source(&frame.location.module, &frame.path)),
                ("line", Json::int(frame.location.begin_line.into())),
                ("column", Json::int(frame.location.begin_column.into())),
                ("endLine", Json::int(frame.location.end_line.into())),
                (
                    "endColumn",
                    Json::int(i64::from(frame.location.end_column) + 1),
                ),
            ]);
            if frame.exception.is_some() || exiting {
                json.push("presentationHint", Json::str("subtle"));
            }
            json
        })
        .collect();
    Json::object([
        ("stackFrames", Json::Array(frames)),
        ("totalFrames", Json::int(total as i64)),
    ])
}

fn constant_reference(state: &mut State) -> Option<i64> {
    if let Some(reference) = state.constant_reference {
        return Some(reference);
    }
    if state.constant_provider.is_none() && state.inspected_constants.is_none() {
        return None;
    }
    let mut all = state
        .frames()
        .flat_map(|entry| &entry.frame().scopes)
        .filter(|scope| scope.name == "Constants")
        .max_by_key(|scope| scope.variables.len())
        .map_or_else(Vec::new, |scope| scope.variables.clone());
    if let Some(provider) = state.constant_provider.take() {
        state.inspected_constants = Some(provider(&all));
    }
    all.extend_from_slice(state.inspected_constants.as_deref()?);
    if all.is_empty() {
        return None;
    }
    all.sort_by(|a, b| a.name.cmp(&b.name));
    all.dedup_by(|a, b| a.name == b.name);
    let reference = number_variables(&all, &mut state.next_reference, &mut state.references);
    state.constant_reference = Some(reference);
    Some(reference)
}

fn scopes(state: &mut State, arguments: &Json) -> Json {
    if !state.halted {
        return Json::object([]);
    }
    let id = arguments.get("frameId").and_then(Json::as_i64);
    let Some(index) = state.frame_ids.iter().position(|f| Some(*f) == id) else {
        return Json::object([]);
    };
    let constants = constant_reference(state);
    let frame = state.frames().nth(index).unwrap().frame();
    let mut scopes: Vec<_> = frame
        .scopes
        .iter()
        .zip(&state.scope_ids[index])
        .map(|(scope, &reference)| {
            let reference = if scope.name == "Constants" {
                constants.unwrap_or(reference)
            } else {
                reference
            };
            let mut json = Json::object([
                ("name", Json::str(&scope.name)),
                ("variablesReference", Json::int(reference)),
                ("expensive", Json::Bool(false)),
            ]);
            if let Some(hint) = &scope.presentation_hint {
                json.push("presentationHint", Json::str(hint));
            }
            json
        })
        .collect();
    if let Some(reference) = constants
        && !frame.scopes.iter().any(|scope| scope.name == "Constants")
    {
        let position = frame
            .scopes
            .iter()
            .take_while(|scope| scope.name == "Context")
            .count();
        scopes.insert(
            position,
            Json::object([
                ("name", Json::str("Constants")),
                ("presentationHint", Json::str("registers")),
                ("variablesReference", Json::int(reference)),
                ("expensive", Json::Bool(false)),
            ]),
        );
    }
    Json::object([("scopes", Json::Array(scopes))])
}

fn variables(state: &State, arguments: &Json) -> Json {
    let reference = arguments
        .get("variablesReference")
        .and_then(Json::as_i64)
        .unwrap_or(0);
    let variables = if let Some(&i) = state.history_traces.get(&reference) {
        // A historical trace contains its predecessors, or the initial state itself.
        let from = (i + 1).min(state.history_states.len() - 1);
        state.history_states[from..]
            .iter()
            .filter_map(|id| state.references.get(id))
            .flatten()
            .cloned()
            .collect()
    } else {
        state
            .references
            .get(&reference)
            .cloned()
            .unwrap_or_default()
    };
    Json::object([("variables", Json::Array(variables))])
}

fn evaluate(state: &mut State, arguments: &Json) -> Json {
    let context = arguments.get("context").and_then(Json::as_str);
    let expression = arguments.get("expression").and_then(Json::as_str);
    let mut body = Json::object([("result", Json::Null), ("variablesReference", Json::int(0))]);
    let Some(expression) = expression else {
        return body;
    };
    if context == Some("variables") {
        return Json::object([
            ("result", Json::str(expression)),
            ("variablesReference", Json::int(0)),
        ]);
    }
    let hover = context == Some("hover") && expression.starts_with("tlaplus://");
    if !hover && !matches!(context, Some("watch" | "repl" | "clipboard")) {
        return body;
    }
    if !state.halted {
        return body;
    }
    let id = arguments.get("frameId").and_then(Json::as_i64);
    let Some(index) = state.frame_ids.iter().position(|f| Some(*f) == id) else {
        return body;
    };
    let result = state
        .frames()
        .nth(index)
        .and_then(StackEntry::evaluator)
        .and_then(|eval| eval(expression));
    if let Some(variable) = result {
        let reference = if variable.children.is_empty() {
            0
        } else {
            number_variables(
                &variable.children,
                &mut state.next_reference,
                &mut state.references,
            )
        };
        body = Json::object([
            ("result", Json::str(&variable.value)),
            ("variablesReference", Json::int(reference)),
        ]);
        if hover {
            body.push("type", Json::str(&variable.type_name));
        }
    } else if !hover {
        return Json::object([
            ("result", Json::str(expression)),
            ("variablesReference", Json::int(0)),
        ]);
    }
    body
}

fn source(module: &str, path: &str) -> Json {
    Json::object([("name", Json::str(module)), ("path", Json::str(path))])
}

/// The text of a stopped event drops TLC's `-tool` markers (`getStoppedEventArgument`).
fn strip_tool_markers(text: &str) -> String {
    text.split_inclusive('\n')
        .map(|line| {
            if line.starts_with("@!@!@") {
                &line[line.trim_end_matches(['\n', '\r']).len()..]
            } else {
                line
            }
        })
        .collect()
}

fn response(state: &mut State, request_seq: i64, command: &str, body: Option<Json>) -> Json {
    state.seq += 1;
    let mut json = Json::object([
        ("seq", Json::int(state.seq)),
        ("type", Json::str("response")),
        ("request_seq", Json::int(request_seq)),
        ("success", Json::Bool(true)),
        ("command", Json::str(command)),
    ]);
    if let Some(body) = body {
        json.push("body", body);
    }
    json
}

fn irreversible(state: &State) -> Option<&'static str> {
    if state.anchors == 0 {
        Some("reversing outside a next-state action or a checked predicate")
    } else if state.exiting {
        Some("reversing from a frame being exited")
    } else if state.inspecting_unsatisfied {
        Some("reversing from an unsatisfied action")
    } else if state.stack.last().is_some_and(|entry| entry.is_state) {
        Some("reversing from a generated state")
    } else if state
        .stack
        .last()
        .is_some_and(|entry| entry.frame().exception.is_some())
    {
        Some("reversing from a violation or an evaluation error")
    } else {
        None
    }
}

fn generated_state(state: &State, reference: i64) -> Option<Choice> {
    let frame = state.stack.last()?.frame();
    frame
        .scopes
        .iter()
        .zip(state.scope_ids.first()?)
        .find_map(|(scope, id)| {
            let position = state.references.get(id)?.iter().position(|variable| {
                variable.get("variablesReference").and_then(Json::as_i64) == Some(reference)
            })?;
            match scope.name.as_str() {
                "Successors" | "Initials" => Some(Choice::State(position)),
                "Trace" => Some(Choice::Trace(position)),
                _ => None,
            }
        })
}

fn decline(state: &mut State, request_seq: i64, command: &str, reason: &str) {
    let message = format!("tla-next: not native yet: {reason}");
    fail(state, request_seq, command, &message);
}

fn fail(state: &mut State, request_seq: i64, command: &str, message: &str) {
    let mut json = response(state, request_seq, command, None);
    if let Json::Object(members) = &mut json {
        for (key, value) in members.iter_mut() {
            if key == "success" {
                *value = Json::Bool(false);
            }
        }
    }
    json.push("message", Json::str(message));
    send(state, json);
}

fn respond(state: &mut State, request_seq: i64, command: &str, body: Option<Json>) {
    let json = response(state, request_seq, command, body);
    send(state, json);
}

fn step_back_capability(state: &mut State, enabled: bool) {
    send_event(
        state,
        "capabilities",
        Json::object([(
            "capabilities",
            Json::object([("supportsStepBack", Json::Bool(enabled))]),
        )]),
    );
}

fn send_event(state: &mut State, event: &str, body: Json) {
    state.seq += 1;
    let mut json = Json::object([
        ("seq", Json::int(state.seq)),
        ("type", Json::str("event")),
        ("event", Json::str(event)),
    ]);
    if body != Json::Null {
        json.push("body", body);
    }
    send(state, json);
}

fn send(state: &mut State, message: Json) {
    if let Some(out) = state.out.as_mut()
        && wire::write_message(out, &message).is_err()
    {
        state.out = None;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn drops_tool_markers_but_keeps_their_lines() {
        assert_eq!(
            strip_tool_markers(
                "@!@!@STARTMSG 2110:1 @!@!@\nInvariant Inv is violated.\n@!@!@ENDMSG 2110 @!@!@\n"
            ),
            "\nInvariant Inv is violated.\n\n"
        );
    }

    #[test]
    fn answers_an_unknown_request_with_failure() {
        let debugger = Debugger::new(Options::default(), HashMap::new());
        let out = Arc::new(Mutex::new(Vec::new()));
        struct Shared(Arc<Mutex<Vec<u8>>>);
        impl Write for Shared {
            fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
                self.0.lock().unwrap().extend_from_slice(bytes);
                Ok(bytes.len())
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }
        debugger.connect(Box::new(Shared(out.clone())));
        debugger.handle(&Json::object([
            ("seq", Json::int(7)),
            ("type", Json::str("request")),
            ("command", Json::str("readMemory")),
        ]));
        let text = String::from_utf8(out.lock().unwrap().clone()).unwrap();
        assert!(text.ends_with(
            r#"{"seq":1,"type":"response","request_seq":7,"success":false,"command":"readMemory","message":"Unsupported request 'readMemory'"}"#
        ));
    }
}
