mod condition;
mod evaluate;
mod lexical;
mod selection;
mod value;

use std::collections::HashMap;
use std::net::TcpListener;
use std::path::PathBuf;
use std::sync::{Arc, Mutex, OnceLock};

use tla_dap::{
    Choice, Content, Debugger, Draft, Evaluator, Filter, Frame, Location, Options, Renderer, Scope,
    Variable,
};
use tla_engine::debug::{Captured, Frame as Evaluation, GenerationStep, Live, Observer};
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
    at: Arc<Location>,
}

impl Action {
    fn new(ir: &Ir, place: Option<&Place>, node: NodeId) -> Option<Self> {
        if let Some((name, module, [l, c, el, ec])) = place {
            return Some(Self {
                name: name.clone(),
                at: Arc::new(Location {
                    module: module.clone(),
                    begin_line: *l as u32,
                    begin_column: *c as u32,
                    end_line: *el as u32,
                    end_column: *ec as u32,
                }),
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
            at: Arc::new(location(ir, body.range?)),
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
    trace: Mutex<Arc<History>>,
    constants: OnceLock<Scope>,
    locations: Vec<OnceLock<Option<Arc<Location>>>>,
}

/// The completed states below an evaluation, by the ids of their values.
#[derive(Default)]
struct History {
    states: Arc<[Vec<Id>]>,
    marks: usize,
    has_constants: bool,
    /// Newest first.
    rendered: OnceLock<Vec<Variable>>,
}

/// A frame as [`Session::render`] shows it, once the debugger halts in it.
struct Drafted {
    kind: Kind,
    at: Arc<Location>,
    history: Arc<History>,
    /// Whether the session knew the constants as the evaluation entered the frame.
    has_constants: bool,
}

enum Kind {
    Expression(Captured),
    Generation(Captured),
    State {
        state: Vec<Id>,
        previous: Option<Vec<Id>>,
        level: usize,
        marks: usize,
    },
}

struct Rendering<'a, 'm, 'p> {
    session: &'a Session,
    live: &'a Live<'m, 'p>,
}

impl Renderer for Rendering<'_, '_, '_> {
    fn frame(&self, draft: &Draft) -> (Frame, Evaluator) {
        self.session.render(self.live, drafted(draft))
    }

    fn evaluator(&self, draft: &Draft) -> Evaluator {
        self.session.render_evaluator(self.live, drafted(draft))
    }

    fn history(&self, draft: &Draft) -> Vec<(Frame, Evaluator)> {
        let history: &Arc<History> = draft.downcast_ref().expect("a history the session drafted");
        self.session.render_history(self.live, history)
    }
}

fn drafted(draft: &Draft) -> &Drafted {
    draft.downcast_ref().expect("a frame the session drafted")
}

fn scope(name: &str, variables: Vec<Variable>) -> Scope {
    Scope {
        name: name.to_owned(),
        presentation_hint: (name == "Constants").then(|| "registers".to_owned()),
        variables,
    }
}

fn bindings(label: &str, store: &Store, values: &[(String, Id)]) -> Scope {
    let mut variables = values
        .iter()
        .map(|(name, id)| variable(store, *id, name.clone()))
        .collect::<Vec<_>>();
    variables.sort_by(|a, b| a.name.cmp(&b.name));
    variables.dedup_by(|a, b| a.name == b.name);
    scope(label, variables)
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

    /// Keeps the constants of the first evaluation that has some, and says whether any are kept.
    fn keep_constants(&self, live: &Live<'_, '_>) -> bool {
        if self.constants.get().is_none() && !live.constants().is_empty() {
            self.constants
                .get_or_init(|| bindings("Constants", live.store(), live.constants()));
        }
        self.constants.get().is_some()
    }

    fn known_constants(&self, has_constants: bool) -> Option<Scope> {
        self.constants.get().filter(|_| has_constants).cloned()
    }

    fn path(&self, at: &Location) -> String {
        self.paths
            .get(&at.module)
            .unwrap_or(&self.sources.path)
            .display()
            .to_string()
    }

    fn at(&self, node: NodeId) -> Option<&Arc<Location>> {
        self.locations[node as usize]
            .get_or_init(|| {
                let range = self.ir.nodes.arena[node as usize].range?;
                Some(Arc::new(location(&self.ir, range)))
            })
            .as_ref()
    }

    fn history(&self) -> Arc<History> {
        Arc::clone(&self.trace.lock().unwrap())
    }

    fn render_states<'h>(&self, live: &Live<'_, '_>, history: &'h History) -> &'h [Variable] {
        history.rendered.get_or_init(|| {
            live.with_marks(history.marks, |store| {
                let states = history.states.iter().enumerate().rev();
                states
                    .map(|(i, state)| self.state_variable(store, state, None, i + 1))
                    .collect()
            })
        })
    }

    fn frame(
        &self,
        at: &Location,
        evaluation: &Evaluation<'_>,
        history: Vec<Variable>,
        has_constants: bool,
    ) -> Frame {
        let mut scopes = Vec::new();
        if !evaluation.locals.is_empty() {
            scopes.push(bindings("Context", evaluation.store, evaluation.locals));
        }
        scopes.extend(self.known_constants(has_constants));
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
            path: self.path(at),
            name: describe(at),
            location: at.clone(),
            scopes,
            exception: None,
        }
    }

    fn draft(&self, live: &Live<'_, '_>, at: &Arc<Location>, kind: Kind) -> Drafted {
        Drafted {
            kind,
            at: Arc::clone(at),
            history: self.history(),
            has_constants: self.keep_constants(live),
        }
    }

    fn content(&self, live: &Live<'_, '_>, drafted: Drafted) -> Content {
        let is_settled = match &drafted.kind {
            Kind::Expression(captured) | Kind::Generation(captured) => captured.is_settled(),
            Kind::State { .. } => live.counts_marks(),
        };
        if is_settled {
            return Content::Drafted(Box::new(drafted), None);
        }
        let (frame, evaluate) = self.render(live, &drafted);
        Content::Rendered(frame, Some(evaluate))
    }

    fn show<T>(
        &self,
        live: &Live<'_, '_>,
        drafted: &Drafted,
        show: impl FnOnce(&Evaluation<'_>) -> T,
    ) -> T {
        match &drafted.kind {
            Kind::Expression(captured) | Kind::Generation(captured) => live.show(captured, show),
            Kind::State {
                state,
                previous,
                level,
                marks,
            } => live.with_marks(*marks, |store| {
                show(&Evaluation {
                    store,
                    current: previous.as_ref().unwrap_or(state),
                    next: state,
                    is_init: previous.is_none(),
                    is_action: previous.is_some(),
                    level: Some(*level),
                    locals: &[],
                    constants: &[],
                })
            }),
        }
    }

    fn render_evaluator(&self, live: &Live<'_, '_>, drafted: &Drafted) -> Evaluator {
        self.show(live, drafted, |evaluation| {
            self.sources.evaluator(&self.ir, evaluation, &drafted.at)
        })
    }

    fn render(&self, live: &Live<'_, '_>, drafted: &Drafted) -> (Frame, Evaluator) {
        let at = &*drafted.at;
        let history = self.render_states(live, &drafted.history).to_vec();
        self.show(live, drafted, |evaluation| {
            let mut frame = self.frame(at, evaluation, history, drafted.has_constants);
            match &drafted.kind {
                Kind::Expression(_) => {}
                Kind::Generation(_) => {
                    frame.scopes.retain(|s| {
                        s.name != "State"
                            && s.name != "Action"
                            && (!evaluation.is_init || s.name != "Trace")
                    });
                    if evaluation.is_init {
                        frame.scopes.push(scope("Initials", Vec::new()));
                    }
                }
                Kind::State { level, .. } => frame.name.clone_from(&self.action(*level).name),
            }
            (frame, self.sources.evaluator(&self.ir, evaluation, at))
        })
    }

    fn render_history(&self, live: &Live<'_, '_>, history: &History) -> Vec<(Frame, Evaluator)> {
        let states = &history.states;
        let rendered = self.render_states(live, history);
        let width = states.len().to_string().len();
        live.with_marks(history.marks, |store| {
            states
                .iter()
                .zip(rendered.iter().rev())
                .enumerate()
                .map(|(i, (current, state))| {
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
                    let frame = Frame {
                        name: format!(
                            "{level:0width$}: <{} {}>",
                            action.name,
                            describe(&action.at)
                        ),
                        path: self.path(&action.at),
                        location: (*action.at).clone(),
                        scopes: self
                            .known_constants(history.has_constants)
                            .into_iter()
                            .chain([
                                scope("State", vec![state.clone()]),
                                scope("Trace", Vec::new()),
                            ])
                            .collect(),
                        exception: None,
                    };
                    let levels = Some((level, (level + 1).min(states.len())));
                    let evaluate = self
                        .sources
                        .evaluator_at_levels(&self.ir, &eval, &action.at, levels);
                    (frame, evaluate)
                })
                .collect()
        })
    }

    fn failure(
        &self,
        node: NodeId,
        live: &Live<'_, '_>,
        captured: Captured,
        message: &str,
        is_invariant: bool,
    ) {
        let at = self.at_level(node, captured.level);
        let draft = self.draft(live, at, Kind::Expression(captured));
        let rendering = Rendering {
            session: self,
            live,
        };
        let (mut frame, evaluate) = self.render(live, &draft);
        let kind = if is_invariant {
            "Invariant"
        } else {
            "Exception"
        };
        frame.name = format!("({kind}) {}", frame.name);
        frame.exception = Some(message.to_owned());
        self.debugger
            .push_violation_with(frame, is_invariant, evaluate, &rendering);
        self.debugger.pop_drafted(&rendering);
    }

    fn at_level(&self, node: NodeId, level: Option<usize>) -> &Arc<Location> {
        self.at(node)
            .unwrap_or_else(|| &self.action(level.unwrap_or(1)).at)
    }
}

fn matches_condition(evaluate: &tla_dap::Evaluator, condition: &str) -> bool {
    evaluate(condition).is_none_or(|v| !v.type_name.starts_with("BoolValue") || v.value == "TRUE")
}

impl Observer for Session {
    fn begin_generation(&self, live: &Live<'_, '_>, captured: Captured) {
        let action = if captured.is_init {
            &self.init
        } else {
            self.next.as_ref().unwrap_or(&self.init)
        };
        let draft = self.draft(live, &action.at, Kind::Generation(captured));
        self.debugger
            .push_generation(Arc::clone(&action.at), self.content(live, draft));
    }
    fn end_generation(&self) {
        self.debugger.pop_generation();
    }

    fn is_terminated(&self) -> bool {
        self.debugger.is_terminated()
    }

    fn unsatisfied(&self, node: NodeId, live: &Live<'_, '_>, captured: Captured) {
        if !self.debugger.filter_enabled(Filter::Unsatisfied) {
            return;
        }
        let Some(at) = self.at(node) else {
            return;
        };
        let rendering = Rendering {
            session: self,
            live,
        };
        let draft = self.draft(live, at, Kind::Expression(captured));
        let evaluate = self.render_evaluator(live, &draft);
        self.debugger.inspect_filtered(
            || self.render(live, &draft).0,
            Filter::Unsatisfied,
            Arc::clone(&evaluate),
            &rendering,
            |condition| matches_condition(&evaluate, condition),
        );
    }

    fn generated(
        &self,
        live: &Live<'_, '_>,
        predecessor: Option<&[Id]>,
        states: &[Vec<Id>],
    ) -> GenerationStep {
        if !self.debugger.filter_enabled(Filter::Spec)
            || (states.is_empty() && predecessor.is_none())
        {
            return GenerationStep::Continue;
        }
        let store = live.store();
        let history = self.history();
        let level = if predecessor.is_none() {
            1
        } else {
            history.states.len() + 1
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
        let mut positions = Vec::new();
        let render = || {
            let states_before = self.render_states(live, &history).to_vec();
            let has_constants = self.constants.get().is_some();
            let mut frame = self.frame(&action.at, &first, states_before, has_constants);
            let mut variables = states
                .iter()
                .map(|state| self.state_variable(store, state, None, level))
                .enumerate()
                .collect::<Vec<_>>();
            variables.sort_by(|(_, a), (_, b)| a.value.cmp(&b.value));
            variables.dedup_by(|(_, a), (_, b)| a.value == b.value);
            let mut variables: Vec<_> = variables
                .into_iter()
                .map(|(position, variable)| {
                    positions.push(position);
                    variable
                })
                .collect();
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
            frame
        };
        let evaluate = self.sources.evaluator(&self.ir, &first, &action.at);
        let choice = self.debugger.inspect_filtered(
            render,
            Filter::Spec,
            Arc::clone(&evaluate),
            &Rendering {
                session: self,
                live,
            },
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

    fn enter(&self, node: NodeId, live: &Live<'_, '_>, captured: Captured) {
        let level = captured.level;
        let at = self.at_level(node, level);
        let draft = self.draft(live, at, Kind::Expression(captured));
        let rendering = Rendering {
            session: self,
            live,
        };
        self.debugger
            .enter_frame(Arc::clone(at), level, self.content(live, draft), &rendering);
    }
    fn exit(&self, live: &Live<'_, '_>) {
        self.debugger.pop_drafted(&Rendering {
            session: self,
            live,
        });
    }
    fn exception(&self, node: NodeId, live: &Live<'_, '_>, captured: Captured, message: &str) {
        let text = live.show(&captured, |frame| {
            tla_trace::debug_exception(
                &self.ir,
                node,
                frame.store,
                frame.current,
                frame.next,
                frame.locals,
                message,
            )
        });
        self.failure(
            node,
            live,
            captured,
            text.as_deref().unwrap_or(message),
            false,
        );
    }
    fn assumption(&self, node: NodeId, live: &Live<'_, '_>, captured: Captured) {
        let Some(at) = self.at(node) else {
            return;
        };
        let has_constants = self.keep_constants(live);
        let (mut frame, evaluate) = live.show(&captured, |eval| {
            (
                self.frame(at, eval, Vec::new(), has_constants),
                self.sources.evaluator(&self.ir, eval, at),
            )
        });
        frame
            .scopes
            .retain(|s| matches!(s.name.as_str(), "Context" | "Constants"));
        self.debugger.inspect_assumption(
            frame,
            evaluate,
            &Rendering {
                session: self,
                live,
            },
        );
    }
    fn violation(&self, node: NodeId, live: &Live<'_, '_>, captured: Captured, message: &str) {
        self.failure(node, live, captured, message, true);
    }
    fn trace(&self, live: &Live<'_, '_>, states: Arc<[Vec<Id>]>) {
        let history = Arc::new(History {
            states,
            marks: live.store().mark_count(),
            has_constants: self.constants.get().is_some(),
            rendered: OnceLock::new(),
        });
        *self.trace.lock().unwrap() = Arc::clone(&history);
        if live.counts_marks() {
            self.debugger.draft_history(Box::new(history));
        } else {
            self.debugger
                .set_history(self.render_history(live, &history));
        }
    }
    fn state(&self, live: &Live<'_, '_>, state: &[Id], predecessors: &[Vec<Id>]) {
        let level = predecessors.len() + 1;
        let previous = predecessors.last();
        if previous.is_none() {
            self.trace(live, [state.to_vec()].into());
        }
        let at = &self.action(level).at;
        let draft = Drafted {
            kind: Kind::State {
                state: state.to_vec(),
                previous: previous.cloned(),
                level,
                marks: live.store().mark_count(),
            },
            at: Arc::clone(at),
            history: self.history(),
            has_constants: self.constants.get().is_some(),
        };
        let rendering = Rendering {
            session: self,
            live,
        };
        self.debugger
            .enter_state(Arc::clone(at), level, self.content(live, draft), &rendering);
        self.debugger.pop_drafted(&rendering);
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
        debugger.set_next_location((*next.at).clone());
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
    let locations = ir.nodes.arena.iter().map(|_| OnceLock::new()).collect();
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
            locations,
            constants: OnceLock::new(),
        },
        listener,
    })
}
