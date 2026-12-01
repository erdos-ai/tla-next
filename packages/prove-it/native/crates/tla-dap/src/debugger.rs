//! The debugger TLC's `-debugger` starts (`tlc2.debug.TLCDebugger`, `AttachingDebugger`): it
//! answers the front end's requests, and halts the checking thread where a breakpoint or a
//! step says to, until the front end resumes it.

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

/// A source breakpoint the front end set (`TLCSourceBreakpoint`).
#[derive(Clone, Debug, PartialEq)]
struct Breakpoint {
    line: u32,
    column: Option<u32>,
    hit_condition: u32,
}

struct State {
    out: Option<Box<dyn Write + Send>>,
    seq: i64,
    /// What was printed before a front end connected (`AttachingDebugger.buffer`).
    buffer: String,
    modules: HashMap<String, Module>,
    breakpoints: HashMap<String, Vec<Breakpoint>>,
    step: Step,
    /// The stack depth a step over or out started at.
    source_depth: Option<usize>,
    halt_exceptions: bool,
    halt_violations: bool,
    halted: bool,
    /// The front end asked to pause, which the next halt reports.
    pausing: bool,
    /// Bumped on each resume, so a halted thread knows its halt has ended.
    generation: u64,
    stack: Vec<Frame>,
    /// The ids of the frames of the halt, and of their variables' groups.
    frame_ids: Vec<i64>,
    references: HashMap<i64, Vec<Variable>>,
    next_reference: i64,
    terminated: bool,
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
            step: if options.suspend {
                Step::In
            } else {
                Step::Continue
            },
            source_depth: None,
            halt_exceptions: options.halt,
            halt_violations: options.halt,
            halted: false,
            pausing: false,
            generation: 0,
            stack: Vec::new(),
            frame_ids: Vec::new(),
            references: HashMap::new(),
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

    /// Where the front end's messages go, once one connects.
    pub fn connect(&self, out: Box<dyn Write + Send>) {
        self.lock().out = Some(out);
    }

    /// Whether the front end asked to stop the run.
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
        let mut state = self.lock();
        state.stack.push(frame);
        let depth = state.stack.len();
        let stepped = match state.step {
            Step::In => true,
            Step::Over => state.source_depth.is_some_and(|d| depth <= d),
            Step::Out => state.source_depth.is_some_and(|d| depth < d),
            Step::Continue => false,
        };
        if stepped || hits_breakpoint(&mut state) {
            self.halt(state);
        }
    }

    /// The checking thread leaves the frame it entered last.
    pub fn pop_frame(&self) {
        self.lock().stack.pop();
    }

    /// The checking thread found `frame` to be a violation of an invariant or an exception, and
    /// halts there where the front end asked it to (`pushExceptionFrame`,
    /// `markInvariantViolatedFrame`).
    pub fn push_violation(&self, frame: Frame, is_invariant: bool) {
        let mut state = self.lock();
        let message = frame.exception.clone().unwrap_or_default();
        let location = frame.location.clone();
        let path = frame.path.clone();
        state.stack.push(frame);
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
            self.halt(state);
        }
    }

    fn halt(&self, mut state: MutexGuard<'_, State>) {
        let top = state.stack.last().cloned();
        let mut body = Json::object([]);
        match top.and_then(|frame| frame.exception) {
            Some(text) => {
                body.push("reason", Json::str("exception"));
                body.push("threadId", Json::int(THREAD_ID));
                body.push("text", Json::str(&strip_tool_markers(&text)));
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
    }

    fn resume(&self, state: &mut State, step: Step) {
        // The halt's frames and their variables end with it, under the lock a request reads
        // them under.
        state.halted = false;
        state.frame_ids.clear();
        state.references.clear();
        state.source_depth = match step {
            Step::Over | Step::Out => Some(state.stack.len()),
            _ => None,
        };
        state.step = step;
        state.generation += 1;
        self.shared.1.notify_all();
    }

    /// Answers one message of the front end.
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
                let filters: Vec<&str> = arguments
                    .get("filterOptions")
                    .map(Json::as_array)
                    .unwrap_or_default()
                    .iter()
                    .filter_map(|option| option.get("filterId").and_then(Json::as_str))
                    .chain(
                        arguments
                            .get("filters")
                            .map(Json::as_array)
                            .unwrap_or_default()
                            .iter()
                            .filter_map(Json::as_str),
                    )
                    .collect();
                state.halt_exceptions = filters.contains(&"ExceptionBreakpointsFilter");
                state.halt_violations = filters.contains(&"InvariantBreakpointsFilter");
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
            "scopes" => Some(scopes(&state, &arguments)),
            "variables" => Some(variables(&state, &arguments)),
            "evaluate" => Some(evaluate(&arguments)),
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
            // The checking thread halts as it enters its next frame, which reports it stopped
            // then; a thread halted already stays so.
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
                let mut response = response(&mut state, request_seq, command, None);
                if let Json::Object(members) = &mut response {
                    for (key, value) in members.iter_mut() {
                        if key == "success" {
                            *value = Json::Bool(false);
                        }
                    }
                }
                response.push(
                    "message",
                    Json::str(&format!("Unsupported request '{command}'")),
                );
                send(&mut state, response);
                return;
            }
        };
        respond(&mut state, request_seq, command, body);
    }

    /// The front end disconnected: the run goes on without halting (`TLCDebugger.disconnect`).
    fn disconnect(&self, state: &mut State) {
        state.breakpoints.clear();
        state.halt_exceptions = false;
        state.halt_violations = false;
        self.resume(state, Step::Continue);
    }

    /// The front end went away without a `disconnect`.
    pub fn disconnected(&self) {
        let mut state = self.lock();
        state.out = None;
        self.disconnect(&mut state);
    }

    /// What `TLCDebugger.initialize` reports.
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
            .and_then(|text| text.trim().parse().ok())
            .unwrap_or(0);
        let verified = known.is_none_or(|m| m.one_line_expressions.contains(&line));
        let mut answer = Json::object([
            ("id", Json::int(index as i64)),
            ("verified", Json::Bool(verified)),
            ("source", source_json.clone()),
            ("line", Json::int(line.into())),
        ]);
        if let Some(column) = column {
            answer.push("column", Json::int(column.into()));
        }
        answers.push(answer);
        set.push(Breakpoint {
            line,
            column,
            hit_condition,
        });
    }
    state.breakpoints.insert(module, set);
    Json::object([("breakpoints", Json::Array(answers))])
}

/// Whether the newest frame is at a breakpoint the front end set, where no frame below it is
/// at that breakpoint already, so that a breakpoint halts once per expression it marks.
fn hits_breakpoint(state: &mut State) -> bool {
    let Some(frame) = state.stack.last() else {
        return false;
    };
    let Some(set) = state.breakpoints.get(&frame.location.module) else {
        return false;
    };
    let below = &state.stack[..state.stack.len() - 1];
    set.iter().any(|breakpoint| {
        let here = frame.location.begin_line == breakpoint.line
            && breakpoint
                .column
                .is_none_or(|c| frame.location.begin_column <= c && c <= frame.location.end_column);
        here && !below.iter().any(|f| {
            f.location.module == frame.location.module && f.location.begin_line == breakpoint.line
        })
    })
}

/// Gives each frame of the halt an id and each group of variables a reference, from the top
/// of the stack down.
fn number_halt(state: &mut State) {
    state.references.clear();
    state.frame_ids.clear();
    let mut next = state.next_reference;
    let mut references = HashMap::new();
    let mut ids = Vec::new();
    for frame in state.stack.iter().rev() {
        ids.push(next);
        next += 1;
        for scope in &frame.scopes {
            next = number_variables(&scope.variables, next, &mut references);
        }
    }
    state.frame_ids = ids;
    state.references = references;
    state.next_reference = next;
}

fn number_variables(
    variables: &[Variable],
    reference: i64,
    references: &mut HashMap<i64, Vec<Variable>>,
) -> i64 {
    references.insert(reference, variables.to_vec());
    let mut next = reference + 1;
    for variable in variables {
        if !variable.children.is_empty() {
            next = number_variables(&variable.children, next, references);
        }
    }
    next
}

/// The reference of each variable's children, in the order `number_variables` gave them.
fn child_references(variables: &[Variable], reference: i64) -> (Vec<i64>, i64) {
    let mut next = reference + 1;
    let mut each = Vec::new();
    for variable in variables {
        if variable.children.is_empty() {
            each.push(0);
        } else {
            each.push(next);
            next = child_references(&variable.children, next).1;
        }
    }
    (each, next)
}

fn stack_trace(state: &State, arguments: &Json) -> Json {
    if !state.halted {
        return Json::object([
            ("stackFrames", Json::Array(Vec::new())),
            ("totalFrames", Json::int(0)),
        ]);
    }
    let total = state.stack.len();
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
        .stack
        .iter()
        .rev()
        .zip(&state.frame_ids)
        .collect::<Vec<_>>()[from..to]
        .iter()
        .map(|(frame, id)| {
            let mut json = Json::object([
                ("id", Json::int(**id)),
                ("name", Json::str(&frame.name)),
                ("source", source(&frame.location.module, &frame.path)),
                ("line", Json::int(frame.location.begin_line.into())),
                ("column", Json::int(frame.location.begin_column.into())),
                ("endLine", Json::int(frame.location.end_line.into())),
                (
                    "endColumn",
                    Json::int(i64::from(frame.location.end_column) + 1),
                ),
            ]);
            if frame.exception.is_some() {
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

fn scopes(state: &State, arguments: &Json) -> Json {
    if !state.halted {
        return Json::object([]);
    }
    let id = arguments.get("frameId").and_then(Json::as_i64);
    let Some(index) = state.frame_ids.iter().position(|f| Some(*f) == id) else {
        return Json::object([]);
    };
    let frame = &state.stack[state.stack.len() - 1 - index];
    let mut reference = state.frame_ids[index] + 1;
    let scopes = frame
        .scopes
        .iter()
        .map(|scope| {
            let mut json = Json::object([
                ("name", Json::str(&scope.name)),
                ("variablesReference", Json::int(reference)),
                ("expensive", Json::Bool(false)),
            ]);
            if let Some(hint) = &scope.presentation_hint {
                json.push("presentationHint", Json::str(hint));
            }
            reference = child_references(&scope.variables, reference).1;
            json
        })
        .collect();
    Json::object([("scopes", Json::Array(scopes))])
}

fn variables(state: &State, arguments: &Json) -> Json {
    let reference = arguments
        .get("variablesReference")
        .and_then(Json::as_i64)
        .unwrap_or(0);
    let Some(variables) = state.references.get(&reference) else {
        return Json::object([("variables", Json::Array(Vec::new()))]);
    };
    let (children, _) = child_references(variables, reference);
    let json = variables
        .iter()
        .zip(children)
        .map(|(variable, child)| {
            Json::object([
                ("name", Json::str(&variable.name)),
                ("value", Json::str(&variable.value)),
                ("type", Json::str(&variable.type_name)),
                ("variablesReference", Json::int(child)),
            ])
        })
        .collect();
    Json::object([("variables", Json::Array(json))])
}

/// `TLCDebugger.evaluate` in the `variables` context gives the expression back. Evaluating an
/// expression in a frame is not yet native, and answers nothing, as TLC answers a context it
/// doesn't know.
fn evaluate(arguments: &Json) -> Json {
    let context = arguments.get("context").and_then(Json::as_str);
    let expression = arguments.get("expression").and_then(Json::as_str);
    match (context, expression) {
        (Some("variables"), Some(expression)) => Json::object([
            ("result", Json::str(expression)),
            ("variablesReference", Json::int(0)),
        ]),
        _ => Json::object([("result", Json::Null), ("variablesReference", Json::int(0))]),
    }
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

fn respond(state: &mut State, request_seq: i64, command: &str, body: Option<Json>) {
    let json = response(state, request_seq, command, body);
    send(state, json);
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
