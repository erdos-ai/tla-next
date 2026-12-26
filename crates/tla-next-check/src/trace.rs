use std::collections::HashMap;

use tla_engine::machine::Registers as EngineRegisters;
use tla_engine::search::{AcceptedTrace, ContinuedTrace, FinalRegisters, Violation, ViolationKind};
use tla_engine::symmetry::NamedGroup;
use tla_ir::Ir;
use tla_trace::{
    Alias, CounterExample, Ending, PostconditionInputs, Rebuilder, Registers, Stats, Unsupported,
    Value, Verdict, format_units,
};
use tla_values::{Id, Store};

use crate::dump_trace::{DumpedFile, TraceDumps};
use crate::messages::Printer;
use crate::plain::{Variable, to_plain};
use crate::stack::on_search_stack;
pub(crate) use tla_trace::format_print;
use tla_trace::pretty_print;

pub(crate) type PrintedOutput = tla_trace::OutputEvent<String>;

pub(crate) fn format_output(output: &tla_trace::OutputEvent) -> PrintedOutput {
    match output {
        tla_trace::OutputEvent::Print(values) => PrintedOutput::Print(format_print(values)),
        tla_trace::OutputEvent::Warning(warning) => PrintedOutput::Warning(warning.clone()),
    }
}

pub struct PrintedTrace {
    pub states: Vec<PrintedState>,
    pub trace_output: Vec<PrintedOutput>,
    pub postconditions: Option<Postconditions>,
    /// The files -dumpTrace's postconditions write, which TLC checks before the configuration's.
    pub dumped: Vec<DumpedFile>,
    /// Under SYMMETRY or a VIEW, the action of a lasso's step back into its cycle, as TLC finds it
    /// from the last state it rebuilt, and the positions of the properties TLC finds the rebuilt
    /// lasso violates.
    pub loop_action: Option<u32>,
    pub violated: Option<Vec<usize>>,
    /// Whether TLC could not recover the final state for its trace.
    pub is_successor_lost: bool,
    pub initial_count: Option<u64>,
}

pub struct PostconditionRun {
    pub possible: Vec<(String, i64)>,
    pub stats: Stats,
}

#[derive(Clone, Copy)]
pub struct TraceChecks<'a> {
    pub workers: Option<usize>,
    pub dumps: &'a TraceDumps,
    pub run: Option<&'a PostconditionRun>,
    pub rejected: Option<&'a (String, u32)>,
}

pub struct Postconditions {
    pub printed: Vec<PrintedOutput>,
    pub failure: Option<(usize, Verdict)>,
}

pub struct PrintedState {
    /// Full state text when TLCStateMut.toString uses the VIEW.
    pub view: Option<String>,
    /// Each variable's text in TLC's order of the variables, as TLC records the state for its
    /// trace exploration spec, whatever the ALIAS prints. None where the run writes no such spec.
    pub values: Vec<Option<String>>,
    pub variables: Vec<Variable>,
    /// The position in the model's actions of the action that took the step to the state, as
    /// TLC finds it.
    pub action: Option<u32>,
    pub output: Vec<PrintedOutput>,
    pub alias_output: Vec<PrintedOutput>,
    /// Whether each variable's text tells if it changed, under -difftrace alone.
    pub comparable: Vec<bool>,
    pub is_alias_record: bool,
}

struct Recorded<'v> {
    store: &'v Store,
    startup: &'v [Id],
    chosen: &'v [(u32, Id)],
    startup_random: u64,
    random: Option<u64>,
    symmetry: Option<&'v NamedGroup>,
    registers: &'v EngineRegisters,
    /// Whether a simulation took the trace: TLC's simulation prints each of its states through
    /// the ALIAS, a deadlocked initial state included (`SimulationWorker`'s `evalAlias`).
    simulation: Option<SimulatedStates>,
    is_continued: bool,
}

#[derive(Clone, Copy)]
pub(crate) enum SimulatedStates {
    Rebuild,
    Held,
}

impl<'v> From<&'v Violation> for Recorded<'v> {
    fn from(violation: &'v Violation) -> Self {
        Recorded {
            store: &violation.store,
            startup: &violation.startup,
            chosen: &violation.chosen,
            startup_random: violation.startup_random,
            random: violation.random,
            symmetry: violation.symmetry.as_ref(),
            registers: &violation.registers,
            simulation: None,
            is_continued: false,
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Writing {
    pub(crate) is_tool: bool,
    pub(crate) is_plain: bool,
    /// Whether a trace exploration spec will hold the states.
    pub(crate) is_recorded: bool,
    pub(crate) is_diffed: bool,
}

impl Writing {
    pub(crate) fn new(printer: &Printer) -> Writing {
        Writing {
            is_tool: printer.is_tool,
            is_plain: printer.host.is_plain(),
            is_recorded: printer.trace_spec.is_some(),
            is_diffed: printer.is_diff_trace,
        }
    }

    /// The texts of a state whose variables or ALIAS were just formatted.
    pub(crate) fn state_values(
        &self,
        ir: &Ir,
        alias: Option<&Alias>,
        values: &[Value],
    ) -> Vec<Option<String>> {
        // Formatting a value sorts what it compares, which later states may share and print. An
        // ALIAS's record leaves the state's own values to format, whoever reads their texts.
        if !self.is_recorded && !matches!(alias, Some(Alias::Record(_))) {
            return Vec::new();
        }
        let texts = state_values(ir, &values.iter().map(Some).collect::<Vec<_>>());
        if self.is_recorded { texts } else { Vec::new() }
    }

    pub(crate) fn comparable(&self, ir: &Ir, alias: Option<&Alias>, values: &[Value]) -> Vec<bool> {
        if !self.is_diffed {
            return Vec::new();
        }
        get_comparable(ir, alias, values)
    }
}

pub fn rebuild_trace(
    ir: &Ir,
    violation: &Violation,
    checks: TraceChecks,
    writing: Writing,
) -> Result<PrintedTrace, String> {
    rebuild(
        ir,
        &violation.into(),
        &violation.kind,
        &violation.states,
        violation.labels.clone(),
        Some(checks),
        writing,
    )
}

pub fn rebuild_simulated(
    ir: &Ir,
    violation: &Violation,
    dumps: &TraceDumps,
    writing: Writing,
    states: SimulatedStates,
) -> Result<PrintedTrace, String> {
    if matches!(states, SimulatedStates::Held)
        && (violation.holds_collapsed
            || violation
                .states
                .iter()
                .flatten()
                .any(|&id| !tla_values::print::is_printable(&violation.store, id)))
    {
        return Err("a trace file with values TLC may hold differently".into());
    }
    let recorded = Recorded {
        simulation: Some(states),
        ..violation.into()
    };
    rebuild(
        ir,
        &recorded,
        &violation.kind,
        &violation.states,
        violation.labels.clone(),
        Some(TraceChecks {
            workers: None,
            dumps,
            run: None,
            rejected: None,
        }),
        Writing {
            is_plain: false,
            ..writing
        },
    )
}

pub fn rebuild_accepted(
    ir: &Ir,
    violation: &Violation,
    accepted: &AcceptedTrace,
    writing: Writing,
) -> Result<PrintedTrace, String> {
    rebuild(
        ir,
        &violation.into(),
        &ViolationKind::Accepted {
            violated: accepted.violated.clone(),
        },
        &accepted.states,
        vec![None; accepted.states.len().saturating_sub(1)],
        None,
        writing,
    )
}

pub fn rebuild_continued(
    ir: &Ir,
    trace: &ContinuedTrace<'_>,
    kind: &ViolationKind,
    writing: Writing,
) -> Result<PrintedTrace, String> {
    let recorded = Recorded {
        store: trace.store,
        startup: trace.startup,
        chosen: trace.chosen,
        startup_random: trace.startup_random,
        random: trace.random,
        symmetry: None,
        registers: trace.registers,
        simulation: None,
        is_continued: true,
    };
    let labels = vec![None; trace.states.len().saturating_sub(1)];
    rebuild(ir, &recorded, kind, &trace.states, labels, None, writing)
}

fn rebuild(
    ir: &Ir,
    recorded: &Recorded<'_>,
    kind: &ViolationKind,
    states: &[Vec<Id>],
    mut labels: Vec<Option<u32>>,
    checks: Option<TraceChecks>,
    writing: Writing,
) -> Result<PrintedTrace, String> {
    let dumps = checks.map(|checks| checks.dumps);
    let postconditions = checks.and_then(|checks| checks.run);
    let workers = checks.and_then(|checks| checks.workers);
    on_search_stack(|| {
        let mut states: Vec<&[Id]> = states.iter().map(Vec::as_slice).collect();
        // Under SYMMETRY or a VIEW the lasso's states are the stored ones: TLC rebuilds
        // the states it prints, the step back into the cycle with them, to a state whose
        // key is the stored first state of the cycle's.
        let is_reduced = recorded.symmetry.is_some() || ir.model.view.is_some();
        // TLC names the properties a lasso violates from the states it rebuilt, which are those
        // it prints under SYMMETRY or a VIEW, and whose levels are their positions.
        let reduced_cycle = match *kind {
            ViolationKind::Lasso {
                loop_start,
                is_level_read,
                ..
            } if is_reduced || is_level_read => Some(loop_start),
            _ => None,
        };
        // A step back into the cycle the search didn't label, as under SYMMETRY or a VIEW, is
        // found as TLC finds it, from the last state, unless the cycle ends in its first state,
        // where TLC stutters.
        let closing = match *kind {
            ViolationKind::Lasso {
                loop_start,
                loop_label: None,
                ..
            } if loop_start + 1 < states.len() && states.last() != states.get(loop_start) => {
                Some(loop_start)
            }
            _ => None,
        };
        if let Some(loop_start) = closing {
            states.push(states[loop_start]);
            labels.push(None);
        }
        // TLC holds a violating state as it found it, and recovers a deadlocked one.
        let ending = match *kind {
            ViolationKind::Deadlock { .. } => Ending::Kept,
            ViolationKind::Invariant(_)
            | ViolationKind::ActionProperty(_)
            | ViolationKind::InitialInvariant(_)
            | ViolationKind::InitialPredicate(_) => Ending::Violation,
            ViolationKind::Lasso { .. } => Ending::Lasso,
            ViolationKind::Accepted { .. } => Ending::Accepted,
            ViolationKind::NoNextState
            | ViolationKind::Error { .. }
            | ViolationKind::SimulatedLasso { .. } => {
                return Err("a stop with no trace".into());
            }
        };
        let cycle_start = match *kind {
            ViolationKind::Lasso { loop_start, .. } => Some(loop_start),
            _ => None,
        };
        let rebuilt = Rebuilder::new(ir).and_then(|mut rebuilder| {
            rebuilder.set_startup(recorded.store, recorded.startup, recorded.startup_random)?;
            rebuilder.set_chosen(recorded.store, recorded.chosen);
            if let Some(random) = recorded.random {
                rebuilder.set_violation_random(random);
            }
            if let Some(group) = recorded.symmetry {
                rebuilder.set_symmetry(group);
            }
            if matches!(
                kind,
                ViolationKind::Invariant(_) | ViolationKind::ActionProperty(_)
            ) && recorded.simulation.is_none()
                && !recorded.is_continued
                && postconditions.is_none()
                && dumps.is_none_or(TraceDumps::is_empty)
            {
                rebuilder.keep_lost_successor();
            }
            rebuilder.set_registers(Registers::from_store(
                recorded.store,
                &recorded.registers.numbered,
                &recorded.registers.named,
                &recorded.registers.properties,
                &recorded.registers.built,
                &recorded.registers.kept,
            )?);
            if let Some(workers) = workers {
                rebuilder.set_workers(workers);
            }
            if checks.is_some_and(|checks| checks.rejected.is_some()) {
                rebuilder.count_initial_states();
            }
            let mut trace = if matches!(recorded.simulation, Some(SimulatedStates::Held)) {
                rebuilder.set_simulation();
                let actions = std::iter::once(None).chain(labels.iter().copied());
                let held = states
                    .iter()
                    .zip(actions)
                    .map(|(state, action)| {
                        let values = state
                            .iter()
                            .map(|&id| tla_trace::from_store(recorded.store, id))
                            .collect::<Result<Vec<_>, _>>()?;
                        Ok(tla_trace::TraceState {
                            values,
                            action,
                            printed: Vec::new(),
                        })
                    })
                    .collect::<Result<Vec<_>, Unsupported>>()?;
                tla_trace::Trace::new(held, Vec::new(), false)
            } else {
                rebuilder.rebuild(recorded.store, &states, &labels, ending)?
            };
            let loop_action = match closing {
                Some(_) => trace.states.pop().and_then(|state| state.action),
                None => None,
            };
            if closing.is_some() && loop_action.is_none() {
                return Err(Unsupported(
                    "a step back into the cycle the rebuilt lasso lacks".into(),
                ));
            }
            let violated = match reduced_cycle {
                Some(loop_start) => Some(name_violated(&mut rebuilder, ir, &trace, loop_start)?),
                None => None,
            };
            // TLC's model checker prints a deadlocked initial state as it is
            // (`TLCTrace.printTrace`); its simulation prints it through the ALIAS.
            let is_alone = recorded.simulation.is_none()
                && matches!(kind, ViolationKind::Deadlock { .. })
                && trace.states.len() == 1;
            // TLC binds the builtin Trace in the ALIAS to the states up to each it prints, that
            // one included (`TLCTrace.printTrace`), but to none for an initial state and the
            // successor that violates, and in a lasso to those before each state of the path to
            // its cycle (`LiveWorker.printTrace`). For a violating initial state, the Java method
            // gives the state alone (`TLCExt.getTrace`).
            let length = trace.states.len();
            let prefixes: Option<Vec<usize>> = match *kind {
                ViolationKind::Invariant(_) | ViolationKind::ActionProperty(_)
                    if length == 2 && recorded.simulation.is_none() =>
                {
                    Some(vec![0; 2])
                }
                ViolationKind::Deadlock { .. }
                | ViolationKind::Invariant(_)
                | ViolationKind::ActionProperty(_)
                | ViolationKind::InitialInvariant(_)
                | ViolationKind::InitialPredicate(_) => Some((1..=length).collect()),
                ViolationKind::Lasso { loop_start, .. } => Some(
                    (0..length)
                        .map(|position| position + usize::from(position >= loop_start))
                        .collect(),
                ),
                _ => None,
            };
            let mut aliases = if is_alone {
                None
            } else {
                rebuilder.alias(&trace, cycle_start, prefixes.as_deref(), writing.is_tool)?
            };
            if ending == Ending::Accepted {
                let mut output = std::mem::take(&mut trace.states[0].printed);
                output.append(&mut trace.trace_output);
                // LiveCheck recovers each successor before evaluating ALIAS on its predecessor.
                for position in 0..trace.states.len() {
                    if let Some(next) = trace.states.get_mut(position + 1) {
                        output.append(&mut next.printed);
                    }
                    if let Some(aliases) = &mut aliases {
                        output.append(&mut aliases.output[position]);
                    }
                }
                trace.states[0].printed = output;
            }
            if trace.is_successor_lost
                && aliases
                    .as_ref()
                    .is_some_and(|aliases| aliases.output.iter().any(|lines| !lines.is_empty()))
            {
                return Err(Unsupported(
                    "an ALIAS that prints while TLC recovers a lost successor".into(),
                ));
            }
            let views = if ir.model.print_view.is_some() {
                trace
                    .states
                    .iter()
                    .enumerate()
                    .map(|(position, state)| {
                        let alias = aliases.as_ref().map(|aliases| &aliases[position]);
                        printed_view(&mut rebuilder, ir, &state.values, position, alias)
                    })
                    .collect::<Result<Vec<_>, _>>()?
            } else {
                Vec::new()
            };
            // CounterExample closes a lasso with its step back into the cycle. TLC's record of a
            // stuttering lasso, one whose cycle ends in its first state, closes it by the action
            // of its last step, as `getStepAction` gives it.
            let cycle = match *kind {
                ViolationKind::Lasso {
                    loop_start,
                    loop_label,
                    ..
                } => {
                    let is_stuttering = closing.is_none()
                        && (loop_start + 1 == trace.states.len()
                            || states.last() == states.get(loop_start));
                    if is_stuttering {
                        trace.states.last().and_then(|state| state.action)
                    } else {
                        loop_label.or(loop_action)
                    }
                    .map(|label| (loop_start, Some(label)))
                    // TLC holds no action for a lasso that stutters at its initial
                    // state, whose TLCStateInfo it rebuilt from the initial predicate.
                    .or_else(|| (loop_start == 0 && trace.states.len() == 1).then_some((0, None)))
                }
                _ => None,
            };
            let is_initial = matches!(
                kind,
                ViolationKind::InitialInvariant(_) | ViolationKind::InitialPredicate(_)
            );
            let has_worker_alias = !trace.is_successor_lost
                && !is_initial
                && recorded.simulation.is_none()
                && !recorded.is_continued
                && matches!(
                    kind,
                    ViolationKind::Invariant(_)
                        | ViolationKind::ActionProperty(_)
                        | ViolationKind::Deadlock { .. }
                )
                && cycle.is_none()
                && ir.model.alias.is_some();
            let held = if recorded.simulation.is_none()
                && (has_worker_alias || dumps.is_some_and(|dumps| !dumps.is_empty()))
                && matches!(
                    kind,
                    ViolationKind::Invariant(_)
                        | ViolationKind::ActionProperty(_)
                        | ViolationKind::InitialInvariant(_)
                        | ViolationKind::InitialPredicate(_)
                ) {
                Some(rebuilder.rebuild_counter_example(recorded.store, &states, &labels)?)
            } else {
                None
            };
            let worker_trace = held.as_ref().unwrap_or(&trace);
            let worker_aliases = if has_worker_alias {
                rebuilder.worker_alias(worker_trace, workers, writing.is_tool)?
            } else {
                None
            };
            let worker_output: Vec<_> = worker_aliases
                .as_ref()
                .into_iter()
                .flat_map(|aliases| aliases.output.iter().flatten())
                .cloned()
                .collect();
            let counterexample_aliases = if ending == Ending::Accepted {
                aliases.as_deref()
            } else {
                worker_aliases.as_deref()
            };
            // TLC holds an invariant's violation for the postconditions as it found it, the
            // trace before it rebuilt again (`Worker.doPostCondition`).
            let dumped = match dumps.filter(|dumps| !dumps.is_empty()) {
                Some(dumps) => {
                    let counter_example = CounterExample {
                        trace: held.as_ref().unwrap_or(&trace),
                        cycle,
                    };
                    let is_initial = matches!(
                        kind,
                        ViolationKind::InitialInvariant(_) | ViolationKind::InitialPredicate(_)
                    );
                    dumps.dump(
                        ir,
                        &mut rebuilder,
                        &counter_example,
                        is_initial,
                        counterexample_aliases,
                    )?
                }
                None => Vec::new(),
            };
            let checked = postconditions
                .map(|run| {
                    check_prepared(
                        &mut rebuilder,
                        ir,
                        run,
                        Some(CounterExample {
                            trace: &trace,
                            cycle,
                        }),
                        counterexample_aliases,
                    )
                })
                .transpose()?;
            trace.trace_output.extend(worker_output);
            Ok((
                trace,
                aliases,
                checked,
                dumped,
                loop_action,
                violated,
                views,
            ))
        });
        rebuilt
            .map(
                |(trace, aliases, postconditions, dumped, loop_action, violated, views)| {
                    PrintedTrace {
                        postconditions,
                        dumped,
                        loop_action,
                        violated,
                        is_successor_lost: trace.is_successor_lost,
                        initial_count: trace.initial_count,
                        states: trace
                            .states
                            .iter()
                            .enumerate()
                            .zip(views.into_iter().chain(std::iter::repeat(None)))
                            .map(|((position, state), view)| PrintedState {
                                view,
                                comparable: writing.comparable(
                                    ir,
                                    aliases.as_ref().map(|aliases| &aliases[position]),
                                    &state.values,
                                ),
                                is_alias_record: matches!(
                                    aliases.as_ref().map(|aliases| &aliases[position]),
                                    Some(Alias::Record(_))
                                ),
                                variables: match aliases.as_ref().map(|aliases| &aliases[position])
                                {
                                    Some(Alias::Record(fields)) => get_field_variables(
                                        fields
                                            .iter()
                                            .map(|(name, value)| (name.as_str(), Some(value))),
                                        writing.is_plain,
                                    ),
                                    _ => get_state_variables(ir, &state.values, writing.is_plain),
                                },
                                values: writing.state_values(
                                    ir,
                                    aliases.as_ref().map(|aliases| &aliases[position]),
                                    &state.values,
                                ),
                                action: state.action,
                                output: state.printed.iter().map(format_output).collect(),
                                alias_output: aliases
                                    .as_ref()
                                    .into_iter()
                                    .flat_map(|aliases| &aliases.output[position])
                                    .map(format_output)
                                    .collect(),
                            })
                            .collect(),
                        trace_output: trace.trace_output.iter().map(format_output).collect(),
                    }
                },
            )
            .map_err(|Unsupported(reason)| reason)
    })
}

pub(crate) fn printed_view(
    rebuilder: &mut Rebuilder,
    ir: &Ir,
    state: &[Value],
    position: usize,
    alias: Option<&Alias>,
) -> Result<Option<String>, Unsupported> {
    if ir.model.print_view.is_none() || matches!(alias, Some(Alias::Record(_))) {
        return Ok(None);
    }
    rebuilder.printed_view(
        &state.iter().cloned().map(Some).collect::<Vec<_>>(),
        position as i32 + 1,
    )
}

fn name_violated(
    rebuilder: &mut Rebuilder<'_>,
    ir: &Ir,
    trace: &tla_trace::Trace,
    loop_start: usize,
) -> Result<Vec<usize>, Unsupported> {
    let properties: Vec<Vec<tla_live::Term>> = ir
        .model
        .live_properties
        .iter()
        .map(|property| property.formula.iter().map(|&term| to_term(term)).collect())
        .collect();
    let property_terms: Vec<&[tla_live::Term]> = properties.iter().map(Vec::as_slice).collect();
    let mut failure = None;
    // A nested temporal formula asks an atom again at each position it holds from.
    let mut answered: HashMap<(u32, usize), bool> = HashMap::new();
    let violated = tla_live::violated_on_lasso(
        &property_terms,
        trace.states.len(),
        loop_start,
        &mut |term, position, next| {
            let atom = match term {
                tla_live::Term::State(atom)
                | tla_live::Term::Enabled(atom)
                | tla_live::Term::Action { atom, .. } => atom,
                _ => return Err(tla_live::Declined::from("a term that isn't an atom")),
            };
            if let Some(&answer) = answered.get(&(atom, position))
                && !rebuilder.has_atom_effect(atom)
            {
                return Ok(answer);
            }
            let states = &trace.states;
            // TLC rebuilt each state as a successor of the one before, so at its position's
            // level, and the cycle's step back reaches the state at the cycle's start.
            let (answer, is_quiet) = rebuilder
                .answer_atom(
                    atom,
                    (&states[position].values, position as i32 + 1),
                    (&states[next].values, next as i32 + 1),
                )
                .map_err(|Unsupported(reason)| {
                    failure = Some(reason);
                    tla_live::Declined::from("an atom the rebuilder can't answer")
                })?;
            if is_quiet {
                answered.insert((atom, position), answer);
            }
            Ok(answer)
        },
    );
    violated.map_err(|declined| Unsupported(failure.unwrap_or(declined.0)))
}

fn to_term(term: tla_ir::LiveTerm) -> tla_live::Term {
    use tla_ir::LiveTerm;
    use tla_live::Term;
    match term {
        LiveTerm::Boolean(value) => Term::Boolean(value),
        LiveTerm::State(atom) => Term::State(atom),
        LiveTerm::Enabled(atom) => Term::Enabled(atom),
        LiveTerm::Action { atom, enabled } => Term::Action { atom, enabled },
        LiveTerm::Not => Term::Not,
        LiveTerm::Always => Term::Always,
        LiveTerm::Eventually => Term::Eventually,
        LiveTerm::Next => Term::Next,
        LiveTerm::And(count) => Term::And(count),
        LiveTerm::Or(count) => Term::Or(count),
    }
}

pub fn check_postconditions(
    ir: &Ir,
    run: &PostconditionRun,
    registers: Option<&FinalRegisters>,
) -> Result<Postconditions, String> {
    on_search_stack(|| {
        Rebuilder::new(ir)
            .and_then(|mut rebuilder| {
                if let Some(stored) = registers {
                    rebuilder.set_registers(Registers::from_store(
                        &stored.store,
                        &stored.registers.numbered,
                        &stored.registers.named,
                        &stored.registers.properties,
                        &stored.registers.built,
                        &stored.registers.kept,
                    )?);
                }
                check(&mut rebuilder, ir, run, None)
            })
            .map_err(|Unsupported(reason)| reason)
    })
}

/// What TLC prints as it finds a `_POSSIBLE` predicate the search didn't witness, once the
/// postconditions hold: the record of the counts it took (`_CheckName`).
pub fn print_possible_counts(ir: &Ir, run: &PostconditionRun) -> Result<PrintedOutput, String> {
    on_search_stack(|| {
        Rebuilder::new(ir)
            .and_then(|mut rebuilder| rebuilder.possible_counts_printed(&run.possible))
            .map(|printed| format_output(&printed))
            .map_err(|Unsupported(reason)| reason)
    })
}

pub(crate) fn check(
    rebuilder: &mut Rebuilder<'_>,
    _ir: &Ir,
    run: &PostconditionRun,
    counter_example: Option<CounterExample<'_>>,
) -> Result<Postconditions, Unsupported> {
    let mut printed = Vec::new();
    let inputs = PostconditionInputs {
        possible: &run.possible,
        stats: run.stats,
        counter_example,
    };
    for (index, checked) in rebuilder.postconditions(&inputs)?.into_iter().enumerate() {
        printed.extend(checked.printed.iter().map(format_output));
        if checked.verdict != Verdict::Holds {
            return Ok(Postconditions {
                printed,
                failure: Some((index, checked.verdict)),
            });
        }
    }
    Ok(Postconditions {
        printed,
        failure: None,
    })
}

fn check_prepared(
    rebuilder: &mut Rebuilder<'_>,
    _ir: &Ir,
    run: &PostconditionRun,
    counter_example: Option<CounterExample<'_>>,
    aliases: Option<&[Alias]>,
) -> Result<Postconditions, Unsupported> {
    let inputs = PostconditionInputs {
        possible: &run.possible,
        stats: run.stats,
        counter_example,
    };
    let mut printed = Vec::new();
    for (index, checked) in rebuilder
        .postconditions_using_aliases(&inputs, aliases)?
        .into_iter()
        .enumerate()
    {
        printed.extend(checked.printed.iter().map(format_output));
        if checked.verdict != Verdict::Holds {
            return Ok(Postconditions {
                printed,
                failure: Some((index, checked.verdict)),
            });
        }
    }
    Ok(Postconditions {
        printed,
        failure: None,
    })
}

fn pretty(text: &str) -> String {
    pretty_print(&text.encode_utf16().collect::<Vec<_>>())
}

/// Whether two values TLC compares (`TLCState.isUnchanged`) are equal exactly where their texts
/// are: values of atoms, and sets and functions of them, which TLC prints in one normal form.
/// TLC finds an interval equal to the enumerated set it prints differently, and may fail to
/// compare a lazy value, which it then takes for changed.
pub(crate) fn is_compared_by_text(value: &Value) -> bool {
    let mut pending = vec![value];
    while let Some(value) = pending.pop() {
        match value {
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => {}
            Value::Set(set) if set.java_class != Some(tla_trace::SetClass::Interval) => {
                pending.extend(set.iter());
            }
            Value::Function(function) => {
                pending.extend(function.domain.iter().chain(&function.range));
            }
            _ => return false,
        }
    }
    true
}

pub(crate) fn get_comparable(ir: &Ir, alias: Option<&Alias>, values: &[Value]) -> Vec<bool> {
    match alias {
        Some(Alias::Record(fields)) => fields
            .iter()
            .map(|(_, value)| is_compared_by_text(value))
            .collect(),
        _ => ir
            .tlc_order
            .iter()
            .map(|&position| is_compared_by_text(&values[position as usize]))
            .collect(),
    }
}

pub(crate) type Diffed<'s> = (&'s [Variable], &'s [bool], bool);

/// The state as -difftrace prints it after `previous`: the variables whose values TLC doesn't
/// find equal to the predecessor's of the same name (`TLCStateMut.toString(TLCState)`, and
/// `PrintTLCState.toString(TLCState)` for an ALIAS's record), or none where the binary can't
/// tell. TLC diffs an ALIAS's record against the predecessor as printed, and a state the ALIAS
/// gives no record for against the predecessor's own state (`StatePrinter.getPreviousState`),
/// which the binary doesn't keep beside an ALIAS's record.
pub(crate) fn get_diff_text(state: Diffed, previous: Diffed) -> Option<String> {
    let (variables, comparable, is_alias_record) = state;
    let (before_variables, before_comparable, was_alias_record) = previous;
    if !is_alias_record && was_alias_record {
        return None;
    }
    let conjunct = if variables.len() > 1 { "/\\ " } else { "" };
    let mut text = String::new();
    for (variable, &is_comparable) in variables.iter().zip(comparable) {
        // TLC lists an ALIAS's evaluation error whether or not it changed.
        let is_listed = variable.name == "_ALIASEvalError"
            || match before_variables
                .iter()
                .zip(before_comparable)
                .find(|(before, _)| before.name == variable.name)
            {
                None => true,
                Some((before, &was_comparable)) => {
                    if !is_comparable || !was_comparable {
                        return None;
                    }
                    before.text != variable.text
                }
            };
        if is_listed {
            text.push_str(&format!(
                "{conjunct}{} = {}\n",
                variable.name, variable.text
            ));
        }
    }
    Some(text)
}

pub(crate) fn get_state_variables(ir: &Ir, values: &[Value], is_plain: bool) -> Vec<Variable> {
    get_partial_variables(ir, &values.iter().map(Some).collect::<Vec<_>>(), is_plain)
}

pub(crate) fn state_values(ir: &Ir, values: &[Option<&Value>]) -> Vec<Option<String>> {
    ir.tlc_order
        .iter()
        .map(|&position| {
            values[position as usize].map(|value| String::from_utf16_lossy(&format_units(value)))
        })
        .collect()
}

pub(crate) fn get_partial_variables(
    ir: &Ir,
    values: &[Option<&Value>],
    is_plain: bool,
) -> Vec<Variable> {
    get_field_variables(
        ir.tlc_order.iter().map(|&position| {
            (
                ir.texts[ir.variables[position as usize] as usize].as_ref(),
                values[position as usize],
            )
        }),
        is_plain,
    )
}

/// Simulation and DFID hold the partially assigned initial state when doInit rejects it.
pub(crate) fn incomplete_initial_text(
    ir: &Ir,
    store: &Store,
    state: &[Id],
) -> Result<String, Unsupported> {
    let values = state
        .iter()
        .map(|&id| {
            if id == tla_engine::UNASSIGNED {
                Ok(None)
            } else {
                tla_trace::from_store(store, id).map(Some)
            }
        })
        .collect::<Result<Vec<_>, _>>()?;
    if ir.model.print_view.is_some()
        && let Some(view) = Rebuilder::new(ir)?.printed_view(&values, 1)?
    {
        return Ok(view);
    }
    let refs = values.iter().map(Option::as_ref).collect::<Vec<_>>();
    Ok(format_variables(&get_partial_variables(ir, &refs, false)))
}

pub(crate) fn format_texts(ir: &Ir, texts: &[String]) -> String {
    let is_conjunction = ir.tlc_order.len() > 1;
    let mut text = String::new();
    for &position in &ir.tlc_order {
        let conjunct = if is_conjunction { "/\\ " } else { "" };
        let name = &ir.texts[ir.variables[position as usize] as usize];
        text.push_str(&format!(
            "{conjunct}{name} = {}\n",
            pretty(&texts[position as usize])
        ));
    }
    text
}

pub(crate) fn get_field_variables<'v>(
    fields: impl Iterator<Item = (&'v str, Option<&'v Value>)>,
    is_plain: bool,
) -> Vec<Variable> {
    fields
        .map(|(name, value)| Variable {
            name: name.to_string(),
            text: value.map_or_else(
                || "null".to_string(),
                |value| pretty_print(&format_units(value)),
            ),
            data: value
                .filter(|_| is_plain)
                .map_or_else(|| "null".to_string(), to_plain),
        })
        .collect()
}

pub(crate) fn format_variables(variables: &[Variable]) -> String {
    let conjunct = if variables.len() > 1 { "/\\ " } else { "" };
    variables
        .iter()
        .map(|variable| format!("{conjunct}{} = {}\n", variable.name, variable.text))
        .collect()
}
