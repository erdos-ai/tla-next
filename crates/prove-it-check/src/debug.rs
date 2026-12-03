mod condition;
mod evaluate;
mod lexical;
mod selection;
mod value;

use std::collections::HashMap;
use std::net::TcpListener;
use std::path::PathBuf;
use std::sync::{Arc, Mutex, OnceLock};

use tla_dap::{Choice, Debugger, Filter, Frame, Location, Options, Scope, Variable};
use tla_engine::debug::{Frame as Evaluation, GenerationStep, Observer};
use tla_engine::machine::UNASSIGNED;
use tla_ir::{Ir, NodeId, NodeKind, SourceRange};
use tla_values::fingerprint::{Fingerprints, Polynomial};
use tla_values::{Id, Store};

pub use evaluate::Sources;
use value::variable;

type Place = (String, String, [i32; 4]);

fn location(ir: &Ir, range: SourceRange) -> Location {
    Location {
        module: ir.texts[range.module as usize].to_string(),
        begin_line: range.start_line as u32,
        begin_column: range.start_column as u32,
        end_line: range.end_line as u32,
        end_column: range.end_column as u32,
    }
}

fn describe(at: &Location) -> String {
    format!(
        "line {}, col {} to line {}, col {} of module {}",
        at.begin_line, at.begin_column, at.end_line, at.end_column, at.module
    )
}

struct Action {
    name: String,
    at: Location,
}

impl Action {
    fn new(ir: &Ir, place: Option<&Place>, node: NodeId) -> Option<Self> {
        if let Some((name, module, [l, c, el, ec])) = place {
            return Some(Self {
                name: name.clone(),
                at: Location {
                    module: module.clone(),
                    begin_line: *l as u32,
                    begin_column: *c as u32,
                    end_line: *el as u32,
                    end_column: *ec as u32,
                },
            });
        }
        let resolve = |mut id: NodeId| {
            while let NodeKind::Reference(target) = ir.nodes.arena[id as usize].kind {
                id = target;
            }
            &ir.nodes.arena[id as usize]
        };
        let node = resolve(node);
        let definition = match &node.kind {
            NodeKind::Identifier(tla_ir::Name {
                resolution: tla_ir::Resolution::Definition(index),
                ..
            }) => resolve(ir.definitions[*index as usize]),
            _ => node,
        };
        let (name, body) = match &definition.kind {
            NodeKind::Definition(d) => (ir.texts[d.name as usize].to_string(), resolve(d.body)),
            _ => ("UnnamedAction".to_owned(), node),
        };
        Some(Action {
            name,
            at: location(ir, body.range?),
        })
    }

    fn label(&self, level: usize) -> String {
        format!("{level}: <{} {}>", self.name, describe(&self.at))
    }
}

pub struct Session {
    pub debugger: Debugger,
    ir: Arc<Ir>,
    sources: Arc<Sources>,
    init: Action,
    next: Option<Action>,
    order: Vec<usize>,
    paths: HashMap<String, PathBuf>,
    simulation: bool,
    trace: Mutex<Vec<Variable>>,
    constants: OnceLock<Scope>,
}

fn scope(name: &str, variables: Vec<Variable>) -> Scope {
    Scope {
        name: name.to_owned(),
        presentation_hint: (name == "Constants").then(|| "registers".to_owned()),
        variables,
    }
}

impl Session {
    fn state_variable(
        &self,
        store: &Store,
        state: &[Id],
        previous: Option<&[Id]>,
        level: usize,
    ) -> Variable {
        let mut children = Vec::new();
        for &i in &self.order {
            let name = &self.ir.texts[self.ir.variables[i] as usize];
            if let Some(previous) = previous {
                children.push(value::member(
                    store,
                    previous.get(i).copied().unwrap_or(UNASSIGNED),
                    format!("{name} "),
                ));
                children.push(value::member(
                    store,
                    state.get(i).copied().unwrap_or(UNASSIGNED),
                    format!("{name}'"),
                ));
            } else {
                children.push(value::member(
                    store,
                    state.get(i).copied().unwrap_or(UNASSIGNED),
                    name.to_string(),
                ));
            }
        }
        let fields = children
            .iter()
            .map(|v| format!("{} |-> {}", v.name, v.value))
            .collect::<Vec<_>>();
        let fingerprint = (state.len() == self.order.len() && !state.contains(&UNASSIGNED))
            .then(|| {
                Fingerprints::new(Polynomial::get(self.ir.model.fingerprint_index))
                    .get_state(store, state, &self.order)
                    .ok()
            })
            .flatten();
        children.sort_by(|a, b| a.name.cmp(&b.name));
        Variable {
            name: self.action(level).label(level),
            value: format!("[{}]", fields.join(", ")),
            type_name: fingerprint
                .map_or_else(|| "State".to_owned(), |fp| format!("FP64: {}", fp as i64)),
            children,
        }
    }

    fn action(&self, level: usize) -> &Action {
        if level > 1 {
            self.next.as_ref().unwrap_or(&self.init)
        } else {
            &self.init
        }
    }

    fn frame(&self, at: Location, evaluation: &Evaluation<'_>, history: Vec<Variable>) -> Frame {
        let mut scopes = Vec::new();
        let bindings = |label, values: &[(String, Id)]| {
            let mut variables = values
                .iter()
                .map(|(name, id)| variable(evaluation.store, *id, name.clone()))
                .collect::<Vec<_>>();
            variables.sort_by(|a, b| a.name.cmp(&b.name));
            variables.dedup_by(|a, b| a.name == b.name);
            scope(label, variables)
        };
        if !evaluation.locals.is_empty() {
            scopes.push(bindings("Context", evaluation.locals));
        }
        if !evaluation.constants.is_empty() {
            self.constants
                .get_or_init(|| bindings("Constants", evaluation.constants));
        }
        scopes.extend(self.constants.get().cloned());
        let level = evaluation.level.unwrap_or(1);
        let (name, state, previous) = if evaluation.is_action {
            ("Action", evaluation.next, Some(evaluation.current))
        } else {
            ("State", evaluation.current, None)
        };
        let state = self.state_variable(evaluation.store, state, previous, level);
        let history = if history.is_empty() && !evaluation.is_action {
            vec![state.clone()]
        } else {
            history
        };
        scopes.push(scope(name, vec![state]));
        scopes.push(scope("Trace", history));
        Frame {
            path: self
                .paths
                .get(&at.module)
                .unwrap_or(&self.sources.path)
                .display()
                .to_string(),
            name: describe(&at),
            location: at,
            scopes,
            exception: None,
        }
    }

    fn event(&self, node: NodeId, eval: &Evaluation<'_>, exception: Option<(&str, bool)>) {
        let at = self.ir.nodes.arena[node as usize]
            .range
            .map(|range| location(&self.ir, range))
            .unwrap_or_else(|| self.action(eval.level.unwrap_or(1)).at.clone());
        let history = self.trace.lock().unwrap().clone();
        let mut frame = self.frame(at, eval, history);
        let evaluate = self.sources.evaluator(&self.ir, eval, &frame.location);
        if let Some((message, invariant)) = exception {
            let kind = if invariant { "Invariant" } else { "Exception" };
            frame.name = format!("({kind}) {}", frame.name);
            frame.exception = Some(message.to_owned());
            self.debugger
                .push_violation_with(frame, invariant, evaluate);
            self.debugger.pop_frame();
        } else {
            self.debugger.push_frame_with(frame, eval.level, evaluate);
        }
    }
}

fn matches_condition(evaluate: &tla_dap::Evaluator, condition: &str) -> bool {
    evaluate(condition).is_none_or(|v| !v.type_name.starts_with("BoolValue") || v.value == "TRUE")
}

impl Observer for Session {
    fn begin_generation(&self, eval: &Evaluation<'_>) {
        let action = if eval.is_init {
            &self.init
        } else {
            self.next.as_ref().unwrap_or(&self.init)
        };
        let mut frame = self.frame(action.at.clone(), eval, self.trace.lock().unwrap().clone());
        frame.scopes.retain(|s| {
            s.name != "State" && s.name != "Action" && (!eval.is_init || s.name != "Trace")
        });
        if eval.is_init {
            frame.scopes.push(scope("Initials", Vec::new()));
        }
        let evaluate = self.sources.evaluator(&self.ir, eval, &frame.location);
        self.debugger.push_generation(frame, evaluate);
    }
    fn end_generation(&self) {
        self.debugger.pop_generation();
    }

    fn is_terminated(&self) -> bool {
        self.debugger.is_terminated()
    }

    fn unsatisfied(&self, node: NodeId, eval: &Evaluation<'_>) {
        if !self.debugger.filter_enabled(Filter::Unsatisfied) {
            return;
        }
        let Some(range) = self.ir.nodes.arena[node as usize].range else {
            return;
        };
        let frame = self.frame(
            location(&self.ir, range),
            eval,
            self.trace.lock().unwrap().clone(),
        );
        let evaluate = self.sources.evaluator(&self.ir, eval, &frame.location);
        self.debugger.inspect_filtered(
            frame,
            Filter::Unsatisfied,
            Arc::clone(&evaluate),
            |condition| matches_condition(&evaluate, condition),
        );
    }

    fn generated(
        &self,
        store: &Store,
        predecessor: Option<&[Id]>,
        states: &[Vec<Id>],
    ) -> GenerationStep {
        if !self.debugger.filter_enabled(Filter::Spec)
            || (states.is_empty() && predecessor.is_none())
        {
            return GenerationStep::Continue;
        }
        let history = self.trace.lock().unwrap().clone();
        let level = if predecessor.is_none() {
            1
        } else {
            history.len() + 1
        };
        let action = self.action(level);
        let evaluation = |state| Evaluation {
            store,
            current: predecessor.unwrap_or(state),
            next: state,
            is_action: predecessor.is_some(),
            is_init: predecessor.is_none(),
            level: Some(level),
            constants: &[],
            locals: &[],
        };
        let empty = vec![UNASSIGNED; self.order.len()];
        let first = evaluation(states.first().unwrap_or(&empty));
        let mut frame = self.frame(action.at.clone(), &first, history);
        let mut variables = states
            .iter()
            .map(|state| self.state_variable(store, state, None, level))
            .enumerate()
            .collect::<Vec<_>>();
        variables.sort_by(|(_, a), (_, b)| a.value.cmp(&b.value));
        variables.dedup_by(|(_, a), (_, b)| a.value == b.value);
        let (positions, mut variables): (Vec<_>, Vec<_>) = variables.into_iter().unzip();
        let width = variables.len().to_string().len();
        for (i, var) in variables.iter_mut().enumerate() {
            var.name = format!(
                "{level}.{:0width$}: <{} {}>",
                i + 1,
                action.name,
                describe(&action.at)
            );
            var.type_name = "State".to_owned();
        }
        if predecessor.is_none() {
            frame
                .scopes
                .retain(|scope| matches!(scope.name.as_str(), "Constants" | "Context"))
        } else {
            frame.scopes.retain(|s| s.name != "Action");
        }
        frame.scopes.insert(
            0,
            scope(
                if predecessor.is_some() {
                    "Successors"
                } else {
                    "Initials"
                },
                variables,
            ),
        );
        let evaluate = self.sources.evaluator(&self.ir, &first, &action.at);
        let choice = self.debugger.inspect_filtered(
            frame,
            Filter::Spec,
            Arc::clone(&evaluate),
            |condition| {
                if states.is_empty() {
                    return matches_condition(&evaluate, condition);
                }
                states.iter().any(|state| {
                    matches_condition(
                        &self
                            .sources
                            .evaluator(&self.ir, &evaluation(state), &action.at),
                        condition,
                    )
                })
            },
        );
        match (choice, predecessor) {
            (Choice::State(position), _) => positions
                .get(position)
                .map_or(GenerationStep::Continue, |&i| GenerationStep::Select(i)),
            (Choice::Trace(position), Some(_)) => {
                GenerationStep::Rewind(level.saturating_sub(position + 1))
            }
            (Choice::Step(step), Some(current)) if self.simulation => {
                selection::select(&self.ir, store, current, states, step)
            }
            _ => GenerationStep::Continue,
        }
    }

    fn enter(&self, node: NodeId, frame: &Evaluation<'_>) {
        self.event(node, frame, None);
    }
    fn exit(&self) {
        self.debugger.pop_frame();
    }
    fn exception(&self, node: NodeId, frame: &Evaluation<'_>, message: &str) {
        let text = tla_trace::debug_exception(
            &self.ir,
            node,
            frame.store,
            frame.current,
            frame.next,
            frame.locals,
            message,
        );
        self.event(
            node,
            frame,
            Some((text.as_deref().unwrap_or(message), false)),
        );
    }
    fn assumption(&self, node: NodeId, eval: &Evaluation<'_>) {
        let Some(range) = self.ir.nodes.arena[node as usize].range else {
            return;
        };
        let mut frame = self.frame(location(&self.ir, range), eval, Vec::new());
        frame
            .scopes
            .retain(|s| matches!(s.name.as_str(), "Context" | "Constants"));
        let evaluate = self.sources.evaluator(&self.ir, eval, &frame.location);
        self.debugger.inspect_assumption(frame, evaluate);
    }
    fn violation(&self, node: NodeId, frame: &Evaluation<'_>, message: &str) {
        self.event(node, frame, Some((message, true)));
    }
    fn trace(&self, store: &Store, states: &[Vec<Id>]) {
        let mut trace = Vec::with_capacity(states.len());
        let mut frames = Vec::with_capacity(states.len());
        for (i, current) in states.iter().enumerate() {
            let level = i + 1;
            let eval = Evaluation {
                store,
                current,
                next: states.get(i + 1).unwrap_or(current),
                is_action: true,
                is_init: level == 1,
                level: Some(level),
                locals: &[],
                constants: &[],
            };
            let action = self.action(level);
            let state = self.state_variable(store, current, None, level);
            let width = states.len().to_string().len();
            let name = format!(
                "{level:0width$}: <{} {}>",
                action.name,
                describe(&action.at)
            );
            let frame = Frame {
                name,
                path: self
                    .paths
                    .get(&action.at.module)
                    .unwrap_or(&self.sources.path)
                    .display()
                    .to_string(),
                location: action.at.clone(),
                scopes: self
                    .constants
                    .get()
                    .cloned()
                    .into_iter()
                    .chain([
                        scope("State", vec![state.clone()]),
                        scope("Trace", Vec::new()),
                    ])
                    .collect(),
                exception: None,
            };
            let levels = Some((level, (level + 1).min(states.len())));
            frames.push((
                frame,
                self.sources
                    .evaluator_at_levels(&self.ir, &eval, &action.at, levels),
            ));
            trace.push(state);
        }
        trace.reverse();
        *self.trace.lock().unwrap() = trace;
        self.debugger.set_history(frames);
    }
    fn state(&self, store: &Store, state: &[Id], predecessors: &[Vec<Id>]) {
        let level = predecessors.len() + 1;
        let previous = predecessors.last();
        if previous.is_none() {
            self.trace(store, &[state.to_vec()]);
        }
        let eval = Evaluation {
            store,
            current: previous.map_or(state, Vec::as_slice),
            next: state,
            is_init: previous.is_none(),
            is_action: previous.is_some(),
            level: Some(level),
            locals: &[],
            constants: &[],
        };
        let action = self.action(level);
        let mut frame = self.frame(action.at.clone(), &eval, self.trace.lock().unwrap().clone());
        frame.name = action.name.clone();
        let evaluate = self.sources.evaluator(&self.ir, &eval, &frame.location);
        self.debugger.push_state(frame, level, evaluate);
        self.debugger.pop_frame();
    }
    fn anchor(&self, entering: bool) {
        self.debugger.anchor(entering);
    }
    fn is_resetting(&self) -> bool {
        self.debugger.is_resetting()
    }
    fn reset_reached(&self) -> bool {
        self.debugger.reset_reached()
    }
    fn clear_reset(&self) {
        self.debugger.clear_reset();
    }
}

pub struct Debugging {
    pub session: Session,
    pub listener: TcpListener,
}

pub fn prepare(
    values: &[String],
    mut sources: Sources,
    ir: Arc<Ir>,
    places: (Option<&Place>, Option<&Place>),
    simulation: bool,
    workers: usize,
) -> Result<Debugging, String> {
    let (port, suspend, halt) = values
        .first()
        .and_then(|argument| tla_dap::parse_argument(argument))
        .unwrap_or((tla_dap::server::DEFAULT_PORT.into(), true, true));
    let port = u16::try_from(port).map_err(|_| format!("-debugger port={port}"))?;
    let init = Action::new(&ir, places.0, ir.model.init)
        .ok_or("-debugger where Init has no source location")?;
    let next = ir
        .model
        .next
        .and_then(|node| Action::new(&ir, places.1, node));
    let mut modules = std::mem::take(&mut sources.expressions);
    let mut paths = HashMap::new();
    for node in &ir.nodes.arena {
        if let Some(range) = node.range {
            let name = &ir.texts[range.module as usize];
            paths
                .entry(name.to_string())
                .or_insert_with(|| sources.module_path(name));
            let module = modules.entry(name.to_string()).or_default();
            if range.start_line == range.end_line && !matches!(node.kind, NodeKind::Definition(_)) {
                module.one_line_expressions.push(range.start_line as u32);
            }
        }
    }
    for module in modules.values_mut() {
        module.one_line_expressions.sort_unstable();
        module.one_line_expressions.dedup();
    }
    let listener = tla_dap::server::bind(port)
        .map_err(|error| format!("-debugger where port {port} is unavailable: {error}"))?;
    let debugger = Debugger::new(
        Options {
            suspend,
            halt,
            workers,
            simulation,
        },
        modules,
    );
    if let Some(next) = &next {
        debugger.set_next_location(next.at.clone());
    }
    let sources = Arc::new(sources);
    let constant_sources = Arc::clone(&sources);
    debugger.set_constant_provider(move |known| {
        crate::stack::on_search_stack(|| constant_sources.constant_values(known))
    });
    let condition_sources = Arc::clone(&sources);
    let condition_ir = Arc::clone(&ir);
    debugger.set_condition_validator(move |at, expr| {
        condition::validate(&condition_sources, &condition_ir, at, expr)
    });
    let order = ir.tlc_order.iter().map(|&i| i as usize).collect();
    Ok(Debugging {
        session: Session {
            debugger,
            ir,
            sources,
            init,
            next,
            paths,
            simulation,
            order,
            trace: Mutex::default(),
            constants: OnceLock::new(),
        },
        listener,
    })
}
