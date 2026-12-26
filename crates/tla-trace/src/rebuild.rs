//! TLC's recovery of a trace (`TLCTrace.getTrace`, `Tool.getState`): the first state is the first
//! initial state, in TLC's order, that is the search's first state; each next state is the first
//! successor of the previous one, by the step's action, that is the search's next state. TLC
//! fingerprints each state it recovers, which sorts its records, and so does the search with each
//! state it keeps, so every state but the last prints sorted. The last state of a violation is
//! one the search didn't keep, and TLC fingerprinted it only if it satisfies the constraints.

use tla_ir::{AtomKind, Definition, DefinitionForm, Index, Ir, NodeId, NodeKind, ScopeBinding};
use tla_values::fingerprint::{Fingerprints, Polynomial};
use tla_values::random::JavaRandom;
use tla_values::{Id, Store};

use crate::eval::{CallStack, Context, Evaluator, Registers};
use std::collections::HashMap;
use std::rc::Rc;

use crate::value::{
    Evaluated, Text, Value, WalkedIntervalGuard, compare, equals, from_store, matches, permute,
    settle, settle_built, settle_deep, settle_normalized,
};
use crate::{Ending, Trace, TraceState, Unsupported};

pub(crate) type FingerprintLookup<'ir> = dyn Fn(u64) -> tla_values::store::Outcome<bool> + 'ir;

/// Whether TLC's set of fingerprints holds a state, its fingerprint the state's own, where the
/// lookup is known and the evaluator can tell the fingerprint.
pub(crate) fn is_state_seen(
    ir: &Ir,
    known: Option<&FingerprintLookup<'_>>,
    state: &[Value],
) -> Option<bool> {
    let known = known?;
    let ordered: Vec<&Value> = ir
        .tlc_order
        .iter()
        .map(|&position| state.get(position as usize))
        .collect::<Option<_>>()?;
    let mut fingerprints = Fingerprints::new(Polynomial::get(ir.model.fingerprint_index));
    let fingerprint = crate::fingerprint::state_fingerprint(&mut fingerprints, &ordered)?;
    known(fingerprint).ok()
}

/// Rebuilds traces of one model.
pub struct Rebuilder<'ir> {
    evaluator: Evaluator<'ir>,
    key: Key,
    walked_intervals: Option<WalkedIntervalGuard>,
    startup_random: u64,
    violation_random: Option<u64>,
    pub(crate) fingerprints: Option<Rc<FingerprintLookup<'ir>>>,
    pub is_continued: bool,
    is_lost_successor_kept: bool,
    /// Whether to count the initial states up to a trace's (`Trace::initial_count`).
    is_initial_counted: bool,
    /// Whether evaluating an atom of the liveness checker may show or read more than its states,
    /// by its expression, its UNCHANGED and the scope they are in, none where that binds values
    /// alone, which don't decide it.
    atom_effects: HashMap<(NodeId, Option<NodeId>, Option<Index>), bool>,
    /// TLC's registers as its search left them where it stopped at a failure, with how many
    /// times it set one.
    pub(crate) search_registers: Option<(Registers, u64)>,
    /// Whether the evaluation of a failure is TLC's first, with its plain `Tool`, which gives no
    /// value a source.
    pub(crate) is_unsourced: bool,
    /// How many times the evaluator had set a register as it started evaluating a failure, past
    /// rebuilding the path to it, and whether every register was unset then.
    pub(crate) failure_writes: Option<(usize, bool)>,
}

enum Key {
    State,
    View(NodeId),
    Symmetry(Vec<Vec<(Rc<Text>, Rc<Text>)>>),
    ViewOfSymmetry(NodeId, Vec<Vec<(Rc<Text>, Rc<Text>)>>),
}

fn unsupported<T>(reason: impl Into<String>) -> Result<T, Unsupported> {
    Err(Unsupported(reason.into()))
}

fn is_effectful(ir: &Ir) -> bool {
    ir.builtins.iter().any(|builtin| {
        matches!(
            &*ir.texts[builtin.name as usize],
            "Print" | "PrintT" | "AssertEq" | "TLCSet" | "TLCGetAndSet" | "_Track"
        )
    }) || (ir.model.is_warning_enabled
        && ir
            .nodes
            .arena
            .iter()
            .any(|node| matches!(node.kind, NodeKind::Unchanged(_) | NodeKind::Except { .. })))
}

impl<'ir> Rebuilder<'ir> {
    /// Whether TLC computes the definition at this index of the IR's definitions as it starts,
    /// as `Evaluator::is_precomputed` says.
    pub fn is_precomputed(&mut self, definition: u32) -> bool {
        let node = self.evaluator.ir.definitions[definition as usize];
        self.evaluator.is_precomputed(node)
    }

    /// Whether TLC holds the definition at this index of the IR's definitions as the value it
    /// computed as it started (`processConstantDefns`), which it rejects where the configuration
    /// names it as the ALIAS or a POSTCONDITION (`Spec.getAliasSpec`, `getPostConditionSpecs`):
    /// a 0-ary definition of constant level, as the front end marks it, whose evaluation then
    /// succeeds, but for one TLC holds as the value it gave its literal body
    /// (`Definition::LITERAL`). `Unsupported` where the evaluator can't tell.
    pub fn is_computed_at_startup(&mut self, definition: u32) -> Result<bool, Unsupported> {
        let ir = self.evaluator.ir;
        let node = ir.definitions[definition as usize];
        let is_listed = ir.model.startup.definitions.contains(&definition);
        // A read through a configuration's substitute finds the substitute's OpDefNode, never
        // the value TLC computed for it.
        let is_substitute =
            self.evaluator.definition(node).flags & Definition::CONFIGURED_SUBSTITUTE != 0;
        if !is_listed && (is_substitute || !self.is_precomputed(definition)) {
            return Ok(false);
        }
        let evaluator = &mut self.evaluator;
        let defined = evaluator.definition(node);
        if let NodeKind::WideNumber(_) = ir.nodes.arena[defined.body as usize].kind {
            return Err(Unsupported(
                "a definition of a numeral TLC can't hold".into(),
            ));
        }
        if defined.flags & Definition::LITERAL != 0 {
            return Ok(false);
        }
        if is_listed {
            run(evaluator.compute_startup())?;
            // TLC deep-normalizes the result before replacing the definition in defns.
            return match evaluator.cache.get(&(node, false)) {
                Some(Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_)) => Ok(true),
                _ => unsupported("a definition TLC may compute as it starts"),
            };
        }
        let is_marked = defined.flags & Definition::NORMALIZED != 0
            && matches!(&defined.form, DefinitionForm::Operator(params) if params.is_empty());
        let unsure = || {
            Err(Unsupported(
                "a definition TLC may compute as it starts".into(),
            ))
        };
        if !is_marked {
            return unsure();
        }
        evaluator.level = 0;
        run(evaluator.compute_startup())?;
        evaluator.printed.clear();
        let writes = evaluator.register_writes;
        let call_stack = evaluator.call_stack.replace(CallStack::default());
        let counts = evaluator.startup_failure_counts();
        let computed = evaluator.evaluate(defined.body, &Context::default());
        let is_unsure = match computed.as_ref().err() {
            None => true,
            Some(error) => {
                error.message.is_none() || evaluator.is_unsure_startup_failure(error, counts)
            }
        };
        evaluator.call_stack = call_stack;
        if !evaluator.printed.is_empty() || evaluator.register_writes != writes {
            return unsure();
        }
        match computed {
            Ok(_) => Ok(true),
            // TLC swallows what fails as it computes the definition, and holds the definition
            // to evaluate where it is used (`processConstantDefns`): a failure the evaluator
            // words as TLC does, of nothing TLC may hold otherwise, is one TLC meets too.
            Err(_) if !is_unsure => Ok(false),
            Err(_) => unsure(),
        }
    }

    pub(crate) fn evaluator(&mut self) -> &mut Evaluator<'ir> {
        &mut self.evaluator
    }

    pub fn new(ir: &'ir Ir) -> Result<Rebuilder<'ir>, Unsupported> {
        let model = &ir.model;
        let evaluator = Evaluator::new(ir);
        let view = match &model.view {
            Some(view) => match view.definition {
                Some(index) => Some(evaluator.definition(ir.definitions[index as usize]).body),
                None => return unsupported("a VIEW without a definition"),
            },
            None => None,
        };
        let key = match view {
            Some(view) => Key::View(view),
            None => Key::State,
        };
        Ok(Rebuilder {
            evaluator,
            key,
            walked_intervals: None,
            startup_random: JavaRandom::seeded(ir.model.random_seed).state(),
            violation_random: None,
            fingerprints: None,
            is_continued: false,
            is_lost_successor_kept: false,
            is_initial_counted: false,
            atom_effects: HashMap::new(),
            search_registers: None,
            is_unsourced: false,
            failure_writes: None,
        })
    }

    /// TLCStateMut.toString evaluates the VIEW again on the concrete state, including
    /// when symmetry made its fingerprint come from another representative.
    pub fn printed_view(
        &mut self,
        state: &[Option<Value>],
        level: i32,
    ) -> Result<Option<String>, Unsupported> {
        self.evaluator.printed_view(state, level)
    }

    /// A simulated state whose value shapes survived storage; its actual path need not be
    /// reproducible by walking the next-state relation.
    pub fn printed_store_view(
        &mut self,
        store: &Store,
        state: &[Id],
        level: i32,
    ) -> Result<Option<String>, Unsupported> {
        let state = state
            .iter()
            .map(|&id| from_store(store, id).map(Some))
            .collect::<Result<Vec<_>, _>>()?;
        self.printed_view(&state, level)
    }

    /// Takes TLC's set of fingerprints when the search stopped at an invariant that fails to
    /// evaluate, which TLC's replay of the expansion tests each successor against.
    pub fn set_fingerprints(
        &mut self,
        contains: impl Fn(u64) -> tla_values::store::Outcome<bool> + 'ir,
    ) {
        self.fingerprints = Some(Rc::new(contains));
    }

    pub(crate) fn is_keyed_by_state(&self) -> bool {
        matches!(self.key, Key::State)
    }

    /// Takes the values the search computed at startup, ids of `store`, which TLC's trace reads
    /// as it computed them, and the state of the generator the startup left.
    pub fn set_startup(
        &mut self,
        store: &Store,
        values: &[Id],
        random: u64,
    ) -> Result<(), Unsupported> {
        self.evaluator.set_startup(store, values)?;
        self.startup_random = random;
        Ok(())
    }

    /// Supplies the search's observations for confirmation in the model's startup order.
    pub fn set_searched_startup(&mut self, definitions: &[tla_ir::StartupEvaluation]) {
        self.evaluator.set_searched_startup(definitions);
    }

    /// Takes whether the search found each startup definition failing as TLC started, which the
    /// evaluator's startup must find failing too.
    pub fn set_searched_failing(&mut self, failed: &[bool]) {
        self.evaluator.set_searched_failing(failed);
    }

    /// Takes, of the values the search computed at startup, ids of a store, which startup
    /// definitions failed there, which TLC evaluates again at each use.
    pub fn set_failed_startup(&mut self, values: &[Id]) {
        self.evaluator.set_failed_startup(values);
    }

    /// Takes TLC's registers as the search left them where it stopped at a failure, and how many
    /// times it set one.
    pub fn set_search_registers(&mut self, registers: Registers, writes: u64) {
        self.search_registers = Some((registers, writes));
    }

    /// Makes the evaluation of a failure decline where TLC's enumerator of a set fails in a
    /// method the evaluator doesn't place, as it must where the search stopped at a set it can't
    /// enumerate: TLC may report that failure as a FingerprintException.
    pub fn place_enumerators(&mut self) {
        self.evaluator.is_enumerator_placed = true;
    }

    /// Makes the evaluation of a failure decline where it enumerates an interval too large to
    /// build, as it must where the search stopped at a value TLC can't enumerate or count, which
    /// TLC may walk without counting it (`IntervalValue.elements`) and answer.
    pub fn decline_walked_intervals(&mut self) {
        self.walked_intervals
            .get_or_insert_with(WalkedIntervalGuard::decline);
    }

    /// Takes the values the search computed of the constant definitions whose body is a CHOOSE
    /// over a set (`Violation::chosen`), ids of `store`, which TLC computed as it started.
    pub fn set_chosen(&mut self, store: &Store, values: &[(u32, Id)]) {
        self.evaluator.set_chosen(store, values);
    }

    /// Takes the state of the generator where an invariant of the trace's last state stopped the
    /// search (`Violation::random`), which TLC goes on drawing from as it finds that state again.
    pub fn set_violation_random(&mut self, random: u64) {
        self.violation_random = Some(random);
    }

    /// Keep the held successor and replay output when TLC cannot recover the last step.
    pub fn keep_lost_successor(&mut self) {
        self.is_lost_successor_kept = true;
    }

    /// Counts the initial states up to that of a trace of one state, which walks each of them.
    pub fn count_initial_states(&mut self) {
        self.is_initial_counted = true;
    }

    /// Takes TLC's registers as the search left them, which TLC's trace reads and sets again as
    /// TLC rebuilds it.
    pub fn set_registers(&mut self, registers: Registers) {
        self.evaluator.registers = registers;
    }

    /// What a state of a rebuilt lasso, or its step to the next, answers of the liveness checker's
    /// atom at `atom` (`evaluateLive`), as TLC's `Liveness.findViolatedProperties` asks it: a
    /// state predicate or ENABLED of the state, an action of the step, false where the step leaves
    /// the action's subscript unchanged. With the answer, whether evaluating it printed nothing
    /// and read and set no register.
    pub fn answer_atom(
        &mut self,
        atom: u32,
        (state, level): (&[Value], i32),
        (next, next_level): (&[Value], i32),
    ) -> Result<(bool, bool), Unsupported> {
        let registers =
            |evaluator: &Evaluator<'_>| (evaluator.register_reads, evaluator.register_writes);
        let before = registers(&self.evaluator);
        self.evaluator.level = level;
        self.evaluator.next_level = Some(next_level);
        let answer = self.evaluate_atom(atom, state, next);
        self.evaluator.next_level = None;
        let answer = answer?;
        let is_quiet = self.evaluator.printed.is_empty() && registers(&self.evaluator) == before;
        Ok((answer, is_quiet))
    }

    /// Whether evaluating an atom `answer_atom` answered may show or read more than its states, so
    /// that asking it again may answer otherwise.
    pub fn has_atom_effect(&mut self, atom: u32) -> bool {
        let evaluator = &mut self.evaluator;
        let ir = evaluator.ir;
        let atom = &ir.model.atoms[atom as usize];
        let unchanged = match &atom.kind {
            AtomKind::Action { unchanged, .. } => *unchanged,
            _ => None,
        };
        let binds_values =
            std::iter::successors(atom.scope, |&scope| ir.scopes[scope as usize].parent)
                .all(|scope| matches!(ir.scopes[scope as usize].binding, ScopeBinding::Value(_)));
        let scope = atom.scope.filter(|_| !binds_values);
        *self
            .atom_effects
            .entry((atom.expression, unchanged, scope))
            .or_insert_with(|| {
                evaluator.scope_context(scope).map_or(true, |context| {
                    [Some(atom.expression), unchanged]
                        .into_iter()
                        .flatten()
                        .any(|node| evaluator.has_effect(node, &context))
                })
            })
    }

    fn evaluate_atom(
        &mut self,
        atom: u32,
        state: &[Value],
        next: &[Value],
    ) -> Result<bool, Unsupported> {
        let evaluator = &mut self.evaluator;
        let Some(atom) = evaluator.ir.model.atoms.get(atom as usize) else {
            return unsupported("an atom the checker asks nothing of");
        };
        let context = run(evaluator.scope_context(atom.scope))?;
        let values = |values: &[Value]| values.iter().cloned().map(Some).collect();
        evaluator.printed.clear();
        evaluator.current = values(state);
        evaluator.next = vec![None; state.len()];
        match &atom.kind {
            AtomKind::State => run(evaluator.boolean(atom.expression, &context)),
            AtomKind::Enabled { .. } => Ok(matches!(
                run(evaluator.enabled(atom.expression, &context))?,
                Value::Bool(true)
            )),
            AtomKind::Action { unchanged, .. } => {
                evaluator.next = values(next);
                if let Some(unchanged) = unchanged
                    && run(evaluator.boolean(*unchanged, &context))?
                {
                    return Ok(false);
                }
                run(evaluator.boolean(atom.expression, &context))
            }
        }
    }

    /// Takes that the files the Json module's operators read are the file system's, and the
    /// paths TLC makes on it before it evaluates anything, where the caller knows them.
    pub fn set_reads_files(&mut self, made_paths: Option<Vec<std::path::PathBuf>>) {
        self.evaluator.reads_files = true;
        self.evaluator.made_paths = made_paths;
    }

    /// Takes how many workers TLC runs, which TLCGet("config") reads.
    pub fn set_workers(&mut self, workers: usize) {
        self.evaluator.workers = Some(workers);
    }

    /// Takes the symmetry group the search reduced by, each permutation as the names of the model
    /// values it moves, each with its image's.
    pub fn set_symmetry(&mut self, group: &[Vec<(Vec<u16>, Vec<u16>)>]) {
        let text = |units: &[u16]| self.evaluator.text_of(units.into());
        let group = group
            .iter()
            .map(|permutation| {
                permutation
                    .iter()
                    .map(|(name, image)| (text(name), text(image)))
                    .collect()
            })
            .collect();
        self.key = match &self.key {
            Key::View(view) | Key::ViewOfSymmetry(view, _) => Key::ViewOfSymmetry(*view, group),
            Key::State | Key::Symmetry(_) => Key::Symmetry(group),
        };
    }

    /// The states of a path the search found, as TLC prints them. `states` holds each state's
    /// values as ids of `store`, in the IR's order of the variables; `actions[i]` is the position
    /// in the model's actions of the step from `states[i]` to `states[i + 1]` (`label_path`), or
    /// `None` to try each action in turn, as `Tool.getState` does. A step to the same state is a
    /// stuttering step. `ending` says what the last state is to TLC.
    pub fn rebuild(
        &mut self,
        store: &Store,
        states: &[&[Id]],
        actions: &[Option<u32>],
        ending: Ending,
    ) -> Result<Trace, Unsupported> {
        self.rebuild_checked(store, states, actions, ending, true)
    }

    pub(crate) fn rebuild_checked(
        &mut self,
        store: &Store,
        states: &[&[Id]],
        actions: &[Option<u32>],
        ending: Ending,
        is_checked: bool,
    ) -> Result<Trace, Unsupported> {
        let Some(first) =
            self.rebuild_pass(store, states, actions, ending, is_checked, Replay::Print)?
        else {
            return Ok(Trace {
                states: Vec::new(),
                trace_output: Vec::new(),
                is_successor_lost: false,
                initial_count: None,
                quiet_prefixes: None,
            });
        };
        // TLC rebuilds a violation's trace once more after it has printed it, for the
        // counterexample its postconditions read: the spec prints again, as the registers then
        // are, and sets them again.
        let ir = self.evaluator.ir;
        let again = if !matches!(ending, Ending::Lasso | Ending::Accepted)
            && first.rebuilt.len() > 1
            && is_effectful(ir)
            && !(first.is_successor_lost && states.len() > 2)
        {
            let is_drawing = ir.builtins.iter().any(|builtin| {
                matches!(
                    &*ir.texts[builtin.name as usize],
                    "RandomElement"
                        | "RandomSubset"
                        | "RandomSubsetSet"
                        | "RandomSetOfSubsets"
                        | "TestRandomSetOfSubsets"
                )
            });
            let registers = format!("{:?}", self.evaluator.registers);
            let replay = if first.is_successor_lost {
                let random = self.evaluator.random.as_ref().expect("the failed draw");
                Replay::AfterLost(random.state())
            } else {
                Replay::CounterExample
            };
            let output: Option<Vec<crate::OutputEvent>> = self
                .rebuild_pass(store, states, actions, ending, false, replay)?
                .map(|pass| {
                    pass.initial_output
                        .into_iter()
                        .chain(pass.outputs.into_iter().flatten())
                        .collect()
                });
            let is_effective = output.as_ref().is_some_and(|output| !output.is_empty())
                || format!("{:?}", self.evaluator.registers) != registers;
            if is_drawing && is_effective && !first.is_successor_lost {
                return Err(Unsupported(
                    "the second rebuild of a trace of a spec that draws at random".into(),
                ));
            }
            output
        } else {
            None
        };
        Ok(compose(first, again, ending))
    }

    /// The trace of an invariant violation as TLC's counterexample holds it once the trace is
    /// printed (`Worker.doPostCondition`), for the values a dump of it shares: the states before
    /// the last rebuilt again (`getTraceInfo`), and the last found again among the successors of
    /// the state the search held (`Tool.getState(succState, curState)`), which shares no value
    /// with the rebuilt states but the ones TLC computed once, as a string literal's. The search's
    /// own states are rebuilt again for that, and the equality TLC finds the last state by sorts
    /// it. What the spec prints meanwhile is dropped, and the registers are kept as they were.
    pub fn rebuild_counter_example(
        &mut self,
        store: &Store,
        states: &[&[Id]],
        actions: &[Option<u32>],
    ) -> Result<Trace, Unsupported> {
        let registers = self.evaluator.registers.clone();
        let rebuilt = self.rebuild_pass(
            store,
            states,
            actions,
            Ending::Violation,
            false,
            Replay::CounterExample,
        );
        let held = self.rebuild_pass(
            store,
            states,
            actions,
            Ending::Violation,
            false,
            Replay::CounterExample,
        );
        self.evaluator.registers = registers;
        self.evaluator.printed.clear();
        let (Some(mut rebuilt), Some(mut held)) = (rebuilt?, held?) else {
            return Ok(Trace {
                states: Vec::new(),
                trace_output: Vec::new(),
                is_successor_lost: false,
                initial_count: None,
                quiet_prefixes: None,
            });
        };
        if let (Some(last), Some(found)) = (rebuilt.rebuilt.last_mut(), held.rebuilt.pop()) {
            found.iter().for_each(settle_deep);
            *last = found;
        }
        Ok(compose(rebuilt, None, Ending::Violation))
    }

    fn rebuild_pass(
        &mut self,
        store: &Store,
        states: &[&[Id]],
        actions: &[Option<u32>],
        ending: Ending,
        is_checked: bool,
        replay: Replay,
    ) -> Result<Option<Pass>, Unsupported> {
        let is_first = matches!(replay, Replay::Print);
        let evaluator = &mut self.evaluator;
        let ir = evaluator.ir;
        let width = ir.variables.len();
        if states.iter().any(|state| state.len() != width) {
            return unsupported("a state of another width than the model's");
        }
        let Some(&first) = states.first() else {
            return Ok(None);
        };
        // What the spec prints depends on every state TLC enumerates, so where it prints, each
        // walk runs to its end, and each step tries TLC's actions in order, as `findStepAction`
        // does; elsewhere a walk stops at the state it looks for.
        let is_drawing = ir.builtins.iter().any(|builtin| {
            matches!(
                &*ir.texts[builtin.name as usize],
                "RandomElement"
                    | "RandomSubset"
                    | "RandomSubsetSet"
                    | "RandomSetOfSubsets"
                    | "TestRandomSetOfSubsets"
            )
        });
        let is_printing = is_drawing || is_effectful(ir);
        // TLC's worker seeds the draws of each expansion with the fingerprint of the state it
        // expands, which is of the state itself where TLC fingerprints no other key.
        let order: Vec<usize> = ir.tlc_order.iter().map(|&index| index as usize).collect();
        let mut fingerprints = Fingerprints::new(Polynomial::get(ir.model.fingerprint_index));
        let mut seeded = |state: &[Id]| -> Result<Option<JavaRandom>, Unsupported> {
            if !is_drawing || !matches!(self.key, Key::State) {
                return Ok(None);
            }
            match fingerprints.get_state(store, state, &order) {
                Ok(fingerprint) => Ok(Some(JavaRandom::seeded(fingerprint ^ ir.model.random_seed))),
                Err(bail) => unsupported(bail.0),
            }
        };
        evaluator.printed.clear();
        let mut rebuilt: Vec<Vec<Value>> = Vec::with_capacity(states.len());
        let context = run(evaluator.scope_context(ir.model.scope))?;
        evaluator.level = 0;
        evaluator.current = vec![None; width];
        // TLC prints a violating state as it found it, not as it recovers a state, so it is the
        // candidate equal to the search's, whatever the VIEW or SYMMETRY.
        let is_held = matches!(ending, Ending::Violation | Ending::Failed);
        // TLC's first rebuild of a violation's trace of two states prints the initial state as it
        // holds it (`printTrace`), so the walk of the initial predicate sets no register of TLC's.
        let is_initial_held = is_first && is_held && states.len() == 2;
        let key_of = |position: usize| {
            if is_held && position + 1 == states.len() {
                &Key::State
            } else {
                &self.key
            }
        };
        // The search's initial states draw from the generator startup left. TLC rebuilds the
        // initial state of a trace from the seed instead (`TLCTrace.getTrace` resets the
        // generator, and a lasso's prefix is rebuilt on a thread of its own): where startup drew,
        // a drawing initial predicate finds no initial state, and TLC fails. It holds the initial
        // state of a violation of two states and of a trace of one state, which it doesn't rebuild.
        let is_initial_rebuilt = is_first
            && match ending {
                Ending::Violation | Ending::Failed => states.len() > 2,
                Ending::Kept => states.len() > 1,
                Ending::Lasso | Ending::Accepted => true,
            };
        evaluator.random = if matches!(replay, Replay::AfterLost(_)) {
            seeded(first)?
        } else {
            is_drawing.then(|| {
                if is_initial_rebuilt {
                    JavaRandom::seeded(ir.model.random_seed)
                } else {
                    JavaRandom::from_state(self.startup_random)
                }
            })
        };
        let violation_random = self
            .violation_random
            .filter(|_| matches!(self.key, Key::State));
        let registers = evaluator.registers.clone();
        let mut initial_count = (self.is_initial_counted && states.len() == 1).then_some(0);
        let is_silent = !evaluator.may_show(ir.model.init, &context);
        // An initial state past the constraints prints as the walk held it, which the states
        // before it may have sorted in part; any other prints sorted.
        let is_direct = is_silent
            && initial_count.is_none()
            && matches!(key_of(0), Key::State)
            && (states.len() > 1 || ir.model.constraints.is_empty());
        let mut initial = None;
        if is_direct {
            evaluator.target = Some(first.iter().map(|&id| from_store(store, id).ok()).collect());
            let found = find(
                evaluator,
                &Key::State,
                (ir.model.init, &context, true),
                false,
                store,
                &mut Target::new(first),
                None,
            );
            evaluator.target = None;
            initial = found?;
        }
        if initial.is_none() {
            initial = find(
                evaluator,
                key_of(0),
                (ir.model.init, &context, true),
                is_printing && !is_silent,
                store,
                &mut Target::new(first),
                initial_count.is_some().then_some(&mut initial_count),
            )?;
        }
        if is_initial_held {
            evaluator.registers = registers;
        }
        let Some(initial) = initial else {
            if is_initial_rebuilt && is_drawing {
                return unsupported(
                    "a trace whose initial state TLC fails to rebuild from the generator it resets",
                );
            }
            return unsupported("no initial state is the trace's first");
        };
        let initial_output = std::mem::take(&mut evaluator.printed);
        let mut outputs: Vec<Vec<crate::OutputEvent>> = vec![Vec::new()];
        rebuilt.push(initial);
        let Some(next) = ir.model.next else {
            return unsupported("a trace of a model without a next-state relation");
        };
        let all_actions: Vec<(NodeId, Option<u32>, Option<u32>)> = if ir.model.actions.is_empty() {
            vec![(next, ir.model.scope, None)]
        } else {
            ir.model
                .actions
                .iter()
                .enumerate()
                .map(|(index, action)| (action.expression, action.scope, Some(index as u32)))
                .collect()
        };
        let mut steps: Vec<Option<u32>> = vec![None];
        let mut is_drawn = false;
        for (position, pair) in states.windows(2).enumerate() {
            // TLC recovers a state, and so fingerprints it, before it takes its step.
            settle_recovered(evaluator, &self.key, &rebuilt[position])?;
            let previous = rebuilt[position].clone();
            // A step that stutters, but the step to a held successor, which TLC finds among the
            // state's successors (`Tool.getState`): one that failed a check of the step, as an
            // action constraint, may be the state again.
            if pair[0] == pair[1] && !(is_held && position + 2 == states.len()) {
                rebuilt.push(previous);
                outputs.push(Vec::new());
                steps.push(None);
                continue;
            }
            evaluator.current = previous.into_iter().map(Some).collect();
            evaluator.level = position as i32 + 1;
            // TLC finds the successor of an initial state it holds by its worker's generator as
            // the search left it, still seeded for that state (`TLCTrace.printTrace`,
            // `Tool.getState`, `TLCStateRandom.initialize`): where the search drew, the walk may
            // find no such successor, and TLC fails. So it finds a violating state after others,
            // unless the walk that recovered the state before it drew, which seeds the generator
            // for the state it walks from.
            let is_last_held = is_first && is_held && position + 2 == states.len() && !is_drawn;
            evaluator.random = match (replay, violation_random) {
                (Replay::AfterLost(random), _) => Some(JavaRandom::from_state(random)),
                (_, Some(random)) if is_initial_held || is_last_held => {
                    Some(JavaRandom::from_state(random))
                }
                _ => seeded(pair[0])?,
            };
            let random = evaluator.random.as_ref().map(JavaRandom::state);
            let candidates = match actions.get(position).copied().flatten() {
                Some(index) if !is_printing => match ir.model.actions.get(index as usize) {
                    Some(action) => vec![(action.expression, action.scope, Some(index))],
                    None => return unsupported("an action the model doesn't have"),
                },
                _ => all_actions.clone(),
            };
            let mut found = None;
            let mut step = None;
            let mut target = Target::new(pair[1]);
            for (expression, scope, index) in candidates {
                let context = run(evaluator.scope_context(scope))?;
                evaluator.next = vec![None; width];
                found = find(
                    evaluator,
                    key_of(position + 1),
                    (expression, &context, false),
                    is_printing,
                    store,
                    &mut target,
                    None,
                )?;
                if found.is_some() {
                    step = index;
                    break;
                }
            }
            is_drawn = evaluator.random.as_ref().map(JavaRandom::state) != random;
            let Some(state) = found else {
                if is_last_held && is_drawing && violation_random.is_some()
                    || matches!(replay, Replay::AfterLost(_))
                {
                    if !self.is_lost_successor_kept {
                        return unsupported(
                            "a violating successor TLC fails to find again from its generator",
                        );
                    }
                    // printTrace holds the successor for the preceding ALIAS, and, after a
                    // non-initial predecessor, prints that held state as a standalone error.
                    let held = pair[1]
                        .iter()
                        .map(|&id| from_store(store, id))
                        .collect::<Result<Vec<_>, _>>()?;
                    if (ir.model.alias.is_some() || !is_initial_held && is_first)
                        && held.iter().any(|value| {
                            matches!(value, Value::Set(_) | Value::Function(_) | Value::Lazy(_))
                        })
                    {
                        return unsupported(
                            "a lost successor whose values the store cannot print as TLC held them",
                        );
                    }
                    rebuilt.push(held);
                    steps.push(None);
                    outputs.push(std::mem::take(&mut evaluator.printed));
                    return Ok(Some(Pass {
                        initial_count: None,
                        rebuilt,
                        steps,
                        initial_output,
                        outputs,
                        is_successor_lost: true,
                    }));
                }
                return unsupported(format!(
                    "no step from state {} is the trace's next",
                    position + 1
                ));
            };
            rebuilt.push(state);
            outputs.push(std::mem::take(&mut evaluator.printed));
            steps.push(step);
        }
        // The draws of the checks after the expansion follow those of the steps TLC tried, which
        // the rebuild doesn't take.
        evaluator.random = None;
        let last = &rebuilt[rebuilt.len() - 1];
        let is_reducing = !matches!(self.key, Key::State);
        if is_held && is_reducing {
            // TLC finds the violating state among the successors by equality, which sorts it.
            last.iter().for_each(settle_deep);
        } else {
            // TLC's rebuild evaluates neither the constraints nor the invariants
            // (`Tool.getState`): what these checks set of its registers is undone.
            let registers = evaluator.registers.clone();
            // TLC checked the step to a state of the trace as it first found that state, but a
            // successor whose checks failed, which it never added to its fingerprints.
            let is_successor_seen = match ending {
                Ending::Failed if matches!(self.key, Key::State) => {
                    is_state_seen(ir, self.fingerprints.as_deref(), last)
                }
                Ending::Kept | Ending::Violation => Some(false),
                Ending::Failed | Ending::Lasso | Ending::Accepted => None,
            };
            if matches!(ending, Ending::Failed) {
                // TLC's checks of the successor stop at the one that fails to evaluate, having
                // sorted what those before it reached, and it fingerprints nothing of it.
                if run_in_model(evaluator, &rebuilt, is_successor_seen)?.is_ok() {
                    return unsupported("a successor whose checks no longer fail");
                }
            } else if run(run_in_model(evaluator, &rebuilt, is_successor_seen)?)? {
                // TLCTrace finds the final successor by equality. Only the receiver
                // caches a SetPredValue's enumeration, not the candidate it prints.
                let _candidate = (is_held && rebuilt.len() > 1 && tla_values::written::is_terse())
                    .then(crate::eval::rollback_filter_conversions);
                settle_recovered(evaluator, &self.key, &rebuilt[rebuilt.len() - 1])?;
            } else if is_held && is_checked {
                // A violating state outside the model isn't fingerprinted, but TLC's checks of it
                // sort what their comparisons reach.
                check_violation(evaluator, &rebuilt)?;
            }
            evaluator.registers = registers;
        }
        evaluator.printed.clear();
        Ok(Some(Pass {
            initial_count,
            rebuilt,
            steps,
            initial_output,
            outputs,
            is_successor_lost: false,
        }))
    }
}

#[derive(Clone, Copy)]
enum Replay {
    Print,
    CounterExample,
    AfterLost(u64),
}

struct Pass {
    initial_count: Option<u64>,
    rebuilt: Vec<Vec<Value>>,
    steps: Vec<Option<u32>>,
    initial_output: Vec<crate::OutputEvent>,
    outputs: Vec<Vec<crate::OutputEvent>>,
    is_successor_lost: bool,
}

// What TLC's fingerprint of a recovered state sorts, as `settleRecoveredState` gives it: under
// SYMMETRY each value deeply, but a lambda; under a VIEW the state as `deepNormalize` does and the
// view deeply; otherwise each value, a lambda becoming the function it enumerates.
fn settle_recovered(
    evaluator: &mut Evaluator<'_>,
    key: &Key,
    state: &[Value],
) -> Result<(), Unsupported> {
    match key {
        Key::State => state.iter().for_each(settle),
        // TLC permutes the state to find the least in its orbit, which sorts each value it
        // permutes and builds each lambda in it, then fingerprints the state itself where it is
        // the least, or else deep-normalizes it.
        Key::Symmetry(group) => {
            if run(permute_settled(evaluator.ir, group, state))? {
                state.iter().for_each(settle_built);
            } else {
                state.iter().for_each(settle_deep);
            }
        }
        // Under a VIEW too, TLC deep-normalizes the state and fingerprints the view of the
        // least state.
        Key::ViewOfSymmetry(view, group) => {
            run(permute_settled(evaluator.ir, group, state))?;
            state.iter().for_each(settle_normalized);
            let least = run(least_in_orbit(evaluator.ir, group, state))?;
            settle_deep(&run(view_of(evaluator, *view, &least))?);
        }
        Key::View(view) => {
            state.iter().for_each(settle_normalized);
            settle_deep(&run(view_of(evaluator, *view, state))?);
        }
    }
    Ok(())
}

// What TLC prints with each state, as `toTrace` gives it. TLC rebuilds the states it doesn't keep
// before it prints the trace, all but the last of a violation's and all of a lasso's, and then
// prints each later state with what finding its step printed. A trace of one state prints only
// what the initial predicate printed, after it. A violation's trace is rebuilt once more after it
// is printed, which `again` holds what the spec printed in where it may differ.
fn compose(pass: Pass, again: Option<Vec<crate::OutputEvent>>, ending: Ending) -> Trace {
    let Pass {
        initial_count,
        rebuilt,
        steps,
        initial_output,
        outputs,
        is_successor_lost,
    } = pass;
    let count = rebuilt.len();
    let mut quiet = initial_output.is_empty();
    let quiet_prefixes: Vec<_> = (0..count)
        .map(|position| {
            let prefix_is_quiet = position == 0 || quiet;
            if position > 0 {
                quiet &= outputs[position].is_empty();
            }
            prefix_is_quiet
        })
        .collect();
    if count == 1 {
        return Trace {
            states: rebuilt
                .into_iter()
                .map(|values| TraceState {
                    values,
                    action: None,
                    printed: Vec::new(),
                })
                .collect(),
            trace_output: initial_output,
            is_successor_lost,
            initial_count,
            quiet_prefixes: Some(quiet_prefixes),
        };
    }
    // The states TLC holds rather than rebuilds at the trace's end (`known` in `toTrace`).
    let known = match ending {
        Ending::Kept => 1,
        Ending::Violation | Ending::Failed => 2,
        Ending::Lasso | Ending::Accepted => 0,
    };
    let prefix_len = if ending == Ending::Accepted {
        1
    } else {
        count - known
    };
    let trace_output = match again {
        Some(again) => again,
        None if is_successor_lost => Vec::new(),
        None if known > 0 => initial_output
            .iter()
            .chain(outputs.iter().flatten())
            .cloned()
            .collect(),
        None => Vec::new(),
    };
    let mut prefix = Some(if prefix_len > 0 {
        initial_output
            .into_iter()
            .chain(outputs[1..prefix_len].iter().flatten().cloned())
            .collect::<Vec<_>>()
    } else {
        Vec::new()
    });
    let states = rebuilt
        .into_iter()
        .zip(outputs)
        .zip(steps)
        .enumerate()
        .map(|(position, ((values, output), action))| TraceState {
            values,
            action,
            printed: match position {
                0 => prefix.take().unwrap_or_default(),
                _ if position < prefix_len => Vec::new(),
                _ => output,
            },
        })
        .collect();
    Trace {
        states,
        trace_output,
        is_successor_lost,
        initial_count,
        quiet_prefixes: Some(quiet_prefixes),
    }
}

pub(crate) fn run<T>(evaluated: Evaluated<T>) -> Result<T, Unsupported> {
    evaluated.map_err(|error| Unsupported(format!("rebuilding a trace: {}", error.reason)))
}

// A state of the search's that walks look for, one action after another.
struct Target<'s> {
    state: &'s [Id],
    // The state whose view the walks compare, which finding costs a permutation of the state for
    // each in the symmetry group.
    keyed: Option<Vec<Value>>,
}

impl<'s> Target<'s> {
    fn new(state: &'s [Id]) -> Target<'s> {
        Target { state, keyed: None }
    }

    fn keyed(
        &mut self,
        store: &Store,
        reduce: impl FnOnce(Vec<Value>) -> Result<Vec<Value>, Unsupported>,
    ) -> Result<&[Value], Unsupported> {
        if self.keyed.is_none() {
            let state = self
                .state
                .iter()
                .map(|&id| from_store(store, id))
                .collect::<Result<_, _>>()?;
            self.keyed = Some(reduce(state)?);
        }
        Ok(self.keyed.as_deref().expect("the state the walks compare"))
    }
}

// The first state the walk of an action completes that TLC takes for the search's state.
// With `is_exhaustive`, the walk runs to its end, for what it prints.
fn find(
    evaluator: &mut Evaluator<'_>,
    key: &Key,
    (expression, context, is_init): (NodeId, &Context, bool),
    is_exhaustive: bool,
    store: &Store,
    target: &mut Target<'_>,
    mut initial_count: Option<&mut Option<u64>>,
) -> Result<Option<Vec<Value>>, Unsupported> {
    let target_view = match key {
        Key::View(view) => Some(run(view_of(evaluator, *view, target.keyed(store, Ok)?))?),
        Key::ViewOfSymmetry(view, group) => {
            let ir = evaluator.ir;
            let least = target.keyed(store, |state| run(least_in_orbit(ir, group, &state)))?;
            Some(run(view_of(evaluator, *view, least))?)
        }
        _ => None,
    };
    let target = target.state;
    let is_reducing = !matches!(key, Key::State);
    let mut found = None;
    let mut is_ambiguous = false;
    run(
        evaluator.walk_action(expression, context, is_init, &mut |evaluator| {
            if found.is_none()
                && let Some(count) = initial_count.as_deref_mut()
            {
                *count = count
                    .filter(|_| evaluator.choices.iter().all(|(_, ordered)| *ordered))
                    .map(|count| count + 1);
            }
            let state: Vec<Value> = if is_init {
                evaluator.current.iter().flatten().cloned().collect()
            } else {
                evaluator.next.iter().flatten().cloned().collect()
            };
            let is_match = match key {
                Key::State => is_same(store, target, &state),
                Key::View(view) => equals(
                    &view_of(evaluator, *view, &state)?,
                    target_view.as_ref().expect("the target's view"),
                )?,
                Key::ViewOfSymmetry(view, group) => {
                    let least = least_in_orbit(evaluator.ir, group, &state)?;
                    equals(
                        &view_of(evaluator, *view, &least)?,
                        target_view.as_ref().expect("the target's view"),
                    )?
                }
                Key::Symmetry(group) => {
                    is_same(store, target, &state) || {
                        let mut is_found = false;
                        for permutation in group {
                            let permuted = state
                                .iter()
                                .map(|value| permute(value, permutation))
                                .collect::<Evaluated<Vec<_>>>()?;
                            if is_same(store, target, &permuted) {
                                is_found = true;
                                break;
                            }
                        }
                        is_found
                    }
                }
            };
            if is_match {
                match &found {
                    None => found = Some((state, evaluator.choices.clone())),
                    Some((first, choices)) => {
                        // TLC takes the first too where the walk first chose between them in
                        // TLC's order.
                        let is_same_state = first
                            .iter()
                            .zip(&state)
                            .all(|(left, right)| crate::value::is_same(left, right));
                        let is_in_order = choices
                            .iter()
                            .zip(&evaluator.choices)
                            .find(|(left, right)| left != right)
                            .is_some_and(|(left, _)| left.1);
                        is_ambiguous |= !is_same_state && !is_in_order;
                    }
                }
            }
            // A state matched by its value is the search's; one matched by its view or orbit is
            // walked past, for the ambiguity check.
            Ok(is_exhaustive || is_reducing || !is_match)
        }),
    )?;
    // Under VIEW or SYMMETRY, TLC takes the first of the states its view or orbit matches, in the
    // order it streams them, which the evaluator doesn't follow for every set yet; it takes the
    // first state only where the walk reached the others through a choice in TLC's order.
    if is_ambiguous {
        return unsupported("several states TLC may take for the search's under VIEW or SYMMETRY");
    }
    Ok(found.map(|(state, _)| state))
}

fn view_of(evaluator: &mut Evaluator<'_>, view: NodeId, state: &[Value]) -> Evaluated<Value> {
    let saved = std::mem::replace(
        &mut evaluator.current,
        state.iter().cloned().map(Some).collect(),
    );
    let value = evaluator.evaluate(view, &Context::default());
    evaluator.current = saved;
    value
}

// The least state of a state's orbit, as `TLCStateMut.fingerPrint` finds it: each permutation's
// values compared with the least so far in TLC's order of the variables.
// TLC's search of a state's orbit in `TLCStateMut.fingerPrint`: each permutation, in the group's
// order, permutes the values in TLC's order of the variables until one compares greater than the
// least so far, or all of them where one compares less. Permuting a value sorts it and builds the
// lambdas in it, which this does to the state's own values; it returns whether the state is the
// least of its orbit.
fn permute_settled(
    ir: &Ir,
    group: &[Vec<(Rc<Text>, Rc<Text>)>],
    state: &[Value],
) -> Evaluated<bool> {
    let mut is_permuted = vec![false; state.len()];
    let mut least: Option<Vec<Value>> = None;
    for permutation in group {
        let mut order = std::cmp::Ordering::Equal;
        let mut permuted = state.to_vec();
        for &position in &ir.tlc_order {
            let position = position as usize;
            permuted[position] = permute(&state[position], permutation)?;
            is_permuted[position] = true;
            if order == std::cmp::Ordering::Equal {
                let smallest = least
                    .as_ref()
                    .map_or(&state[position], |least| &least[position]);
                order = compare(&permuted[position], smallest)?;
                if order == std::cmp::Ordering::Greater {
                    break;
                }
            }
        }
        if order == std::cmp::Ordering::Less {
            least = Some(permuted);
        }
    }
    for (value, is_permuted) in state.iter().zip(is_permuted) {
        if is_permuted {
            settle_built(value);
        }
    }
    Ok(least.is_none())
}

fn least_in_orbit(
    ir: &Ir,
    group: &[Vec<(Rc<Text>, Rc<Text>)>],
    state: &[Value],
) -> Evaluated<Vec<Value>> {
    let mut least = state.to_vec();
    for permutation in group {
        let permuted = state
            .iter()
            .map(|value| permute(value, permutation))
            .collect::<Evaluated<Vec<_>>>()?;
        for &position in &ir.tlc_order {
            let position = position as usize;
            match compare(&permuted[position], &least[position])? {
                std::cmp::Ordering::Less => {
                    least = permuted;
                    break;
                }
                std::cmp::Ordering::Greater => break,
                std::cmp::Ordering::Equal => {}
            }
        }
    }
    Ok(least)
}

pub(crate) fn is_same(store: &Store, target: &[Id], state: &[Value]) -> bool {
    state
        .iter()
        .zip(target)
        .all(|(value, &id)| matches(store, id, value))
}

pub(crate) fn is_in_model(
    evaluator: &mut Evaluator<'_>,
    rebuilt: &[Vec<Value>],
) -> Result<bool, Unsupported> {
    run(run_in_model(evaluator, rebuilt, None)?)
}

// TLC's checks of whether the last state of a rebuilt path is in the model, as `Worker.addElement`
// makes them: the constraints of the state, then the action constraints of the step to it, each
// until one fails, where PickSuccessor reads whether TLC had seen the state.
fn run_in_model(
    evaluator: &mut Evaluator<'_>,
    rebuilt: &[Vec<Value>],
    is_successor_seen: Option<bool>,
) -> Result<Evaluated<bool>, Unsupported> {
    let ir = evaluator.ir;
    let state = |values: &[Value]| values.iter().cloned().map(Some).collect();
    let last = rebuilt.len() - 1;
    let constraints = ir.model.constraints.iter().map(|name| (name, false));
    let action_constraints = ir.model.action_constraints.iter().map(|name| (name, true));
    for (name, is_action) in constraints.chain(action_constraints) {
        if is_action && last == 0 {
            continue;
        }
        let Some(index) = name.definition else {
            return unsupported("a constraint without a definition");
        };
        // TLCGet("level") reads the level of the state that is current: the predecessor's for an
        // action constraint, and the last state's own, one past it, for a constraint.
        if is_action {
            evaluator.current = state(&rebuilt[last - 1]);
            evaluator.next = state(&rebuilt[last]);
            evaluator.level = last as i32;
        } else {
            evaluator.current = state(&rebuilt[last]);
            evaluator.level = last as i32 + 1;
        }
        let body = evaluator.definition(ir.definitions[index as usize]).body;
        evaluator.is_successor_seen = is_successor_seen.filter(|_| is_action);
        let held = evaluator.check_holds(body, &Context::default());
        evaluator.is_successor_seen = None;
        match held {
            Ok(true) => {}
            held => return Ok(held),
        }
    }
    Ok(Ok(true))
}

// TLC's checks of a violating state, as `doNextCheckInvariants` and `doNextCheckImplied` make
// them: the invariants in order until one fails, then, past an initial state, the action
// properties in order until one fails.
fn check_violation(
    evaluator: &mut Evaluator<'_>,
    rebuilt: &[Vec<Value>],
) -> Result<(), Unsupported> {
    let ir = evaluator.ir;
    let state = |values: &[Value]| values.iter().cloned().map(Some).collect();
    let last = rebuilt.len() - 1;
    evaluator.current = state(&rebuilt[last]);
    evaluator.level = last as i32 + 1;
    let mut invariants = Vec::new();
    for invariant in &ir.model.invariants {
        let Some(index) = invariant.root.definition else {
            return unsupported("an invariant without a definition");
        };
        invariants.push((
            evaluator.definition(ir.definitions[index as usize]).body,
            None,
        ));
    }
    invariants.extend(
        ir.model
            .property_invariants
            .iter()
            .zip(&ir.model.property_invariant_scopes)
            .map(|(invariant, &scope)| (invariant.root, scope)),
    );
    for (invariant, scope) in invariants {
        let context = run(evaluator.scope_context(scope))?;
        if !run(evaluator.check_holds(invariant, &context))? {
            return Ok(());
        }
    }
    if last == 0 {
        return Ok(());
    }
    evaluator.current = state(&rebuilt[last - 1]);
    evaluator.next = state(&rebuilt[last]);
    evaluator.level = last as i32;
    for property in &ir.model.action_properties {
        let context = run(evaluator.scope_context(property.scope))?;
        if run(evaluator.boolean(property.action, &context))? {
            continue;
        }
        let now = run(evaluator.evaluate(property.subscript, &context))?;
        let after = run(evaluator.evaluate(property.subscript, &context.primed(true)))?;
        if !run(equals(&now, &after))? {
            return Ok(());
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn print(text: &str) -> crate::OutputEvent {
        crate::OutputEvent::Print(vec![text.to_string()])
    }

    fn composed(count: usize, ending: Ending) -> Trace {
        let outputs = (0..count)
            .map(|position| match position {
                0 => Vec::new(),
                _ => vec![print(&position.to_string())],
            })
            .collect();
        compose(
            Pass {
                initial_count: None,
                rebuilt: vec![Vec::new(); count],
                steps: vec![None; count],
                initial_output: vec![print("i")],
                outputs,
                is_successor_lost: false,
            },
            None,
            ending,
        )
    }

    fn printed(trace: &Trace) -> Vec<Vec<crate::OutputEvent>> {
        trace
            .states
            .iter()
            .map(|state| state.printed.clone())
            .collect()
    }

    #[test]
    fn composes_what_tlc_prints_as_it_rebuilds_a_trace() {
        let kept = composed(3, Ending::Kept);
        assert_eq!(
            printed(&kept),
            [vec![print("i"), print("1")], vec![], vec![print("2")]]
        );
        assert_eq!(kept.trace_output, [print("i"), print("1"), print("2")]);
        let violation = composed(2, Ending::Violation);
        assert_eq!(printed(&violation), [vec![], vec![print("1")]]);
        assert_eq!(violation.trace_output, [print("i"), print("1")]);
        let lasso = composed(3, Ending::Lasso);
        assert_eq!(
            printed(&lasso),
            [vec![print("i"), print("1"), print("2")], vec![], vec![]]
        );
        assert!(lasso.trace_output.is_empty());
    }
}
