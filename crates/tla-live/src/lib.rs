mod checker;
mod spill;
mod tableau;

use std::sync::{Arc, OnceLock};

pub use spill::{SPILL_BYTES, SpillTo};
use tableau::{Solution, TermId, Terms};

/// A term of the formula, in prefix order: each junction is followed by its operands and each
/// unary term by its body.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Term {
    Boolean(bool),
    /// A state predicate, by the position of its atom, whose table has an answer per state.
    State(u32),
    /// ENABLED, by the position of its atom, whose table has an answer per state.
    Enabled(u32),
    /// An action predicate, whose table has an answer per step and then per state for its
    /// stuttering step, with the atom of its fairness's ENABLED.
    Action {
        atom: u32,
        enabled: Option<u32>,
    },
    Not,
    Always,
    Eventually,
    Next,
    And(u32),
    Or(u32),
}

/// The fairness and the negated properties as `createLivenessChecker` joins them, in prefix order,
/// whose tableaux, exponential in the formula, are built once for all the checks of a search.
pub struct Formula {
    terms: Vec<Term>,
    solved: OnceLock<Result<Solved, Declined>>,
}

struct Solved {
    terms: Arc<Terms>,
    solutions: Arc<[Solution]>,
}

impl Formula {
    pub fn new(terms: Vec<Term>) -> Self {
        Self {
            terms,
            solved: OnceLock::new(),
        }
    }

    fn solved(&self) -> Result<&Solved, Declined> {
        self.solved
            .get_or_init(|| {
                let mut terms = Terms::default();
                let root = read_formula(&mut terms, &self.terms)?;
                let solutions = terms.solutions(root)?.into();
                Ok(Solved {
                    terms: Arc::new(terms),
                    solutions,
                })
            })
            .as_ref()
            .map_err(Clone::clone)
    }
}

/// A complete search: each state's parent, -1 for an initial state, its steps, those from state
/// i in `edges[edge_offsets[i]..edge_offsets[i + 1]]` in the order generated, and TLC's
/// fingerprint of each state. Under SYMMETRY or a VIEW, `edge_offsets` goes on past the states
/// stored with the steps from the states past them that `reals` names, as many as the engine
/// expanded.
pub struct Graph<'g> {
    pub parents: &'g [i32],
    pub edge_offsets: &'g [u32],
    pub edges: &'g [u32],
    pub fingerprints: &'g [u64],
    /// Under SYMMETRY or a VIEW, the state each step reached, which TLC checks: the state stored for
    /// it, by its index, or a state past them that the search told apart from it by its key. The
    /// tables of state predicates have an answer for each.
    pub reals: Option<&'g [u32]>,
    /// Where an atom reads TLCGet("diameter"), what TLC's diameter is as it adds each state.
    pub diameters: Option<Diameters<'g>>,
    /// Where an atom reads TLCGet("level"), which atoms do. TLC evaluates such a state predicate
    /// at the level of the state it holds: the state it adds, or a successor one level past it,
    /// whatever the level the successor was first found at. Their tables answer each state, then
    /// each state a step reached, by the step's edge.
    pub levels: Option<&'g [bool]>,
}

/// TLC's diameter, the deepest level its search has found so far, as it adds each state to the
/// behavior graphs, after the search expanded it, and once the search is done; and the atoms that
/// read it, whose tables hold the answers for each diameter from 1 to the last, one after another.
pub struct Diameters<'g> {
    pub states: &'g [u32],
    pub last: u32,
    pub atoms: &'g [bool],
}

impl Graph<'_> {
    fn count(&self) -> usize {
        self.parents.len()
    }

    fn expanded(&self) -> usize {
        self.edge_offsets.len().saturating_sub(1).min(self.count())
    }

    fn position(&self, slot: Slot) -> usize {
        match slot {
            Slot::State(state) | Slot::Reached { state, .. } => state as usize,
            Slot::Step { edge, .. } => edge as usize,
            Slot::Stutter(state) => self.edges.len() + state as usize,
        }
    }
}

/// Where the checker asks an atom: of a state, of a state the step at a position of the graph's
/// edges reached, of that step, from its state, or of a state's stuttering step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Slot {
    State(u32),
    Reached { state: u32, edge: u32 },
    Step { state: u32, edge: u32 },
    Stutter(u32),
}

/// The engine's answers to the atoms, each asked as TLC evaluates it, with TLC's diameter then.
pub trait Answers {
    /// The atom's answer, or why the engine doesn't answer it.
    fn answer(&self, atom: u32, slot: Slot, diameter: u32) -> Result<bool, Declined>;

    /// Where the answer is among the atom's, as the evaluations logged and an unanswered atom
    /// name it.
    fn position(&self, atom: u32, slot: Slot, diameter: u32) -> usize;

    /// Whether the ENABLED atom of an action's fairness is known false of the state, where the
    /// checker asks about no step from it.
    fn is_disabled(&self, _enabled: u32, _state: u32) -> bool {
        false
    }

    /// The answers as tables, one per atom, each by the position of a state or step as
    /// `Tables` places them without TLC's diameter, where the checker may read them directly.
    fn tables(&self) -> Option<&[Option<&[u8]>]> {
        None
    }
}

/// What the checker reads as it adds a state: the search's graph so far, and the atoms' answers.
#[derive(Clone, Copy)]
pub struct Source<'s> {
    pub graph: &'s Graph<'s>,
    pub answers: &'s dyn Answers,
}

struct Tables<'t> {
    tables: &'t [Option<&'t [u8]>],
    graph: &'t Graph<'t>,
}

impl Answers for Tables<'_> {
    fn answer(&self, atom: u32, slot: Slot, diameter: u32) -> Result<bool, Declined> {
        let position = self.position(atom, slot, diameter);
        let answer = self
            .tables
            .get(atom as usize)
            .copied()
            .map(|table| table.map(|answers| answers.get(position).copied()));
        match answer {
            Some(Some(Some(0))) => Ok(false),
            Some(Some(Some(1))) => Ok(true),
            Some(Some(_)) => Err(Declined::from(
                "a predicate the engine leaves to the interpreter",
            )),
            _ => Err(Declined::from("an atom the engine doesn't answer")),
        }
    }

    fn position(&self, atom: u32, slot: Slot, diameter: u32) -> usize {
        if let Slot::Reached { edge, .. } = slot
            && self
                .graph
                .levels
                .is_some_and(|levels| levels.get(atom as usize) == Some(&true))
        {
            return self.graph.count() + edge as usize;
        }
        let position = self.graph.position(slot);
        match &self.graph.diameters {
            Some(diameters) if diameters.atoms.get(atom as usize) == Some(&true) => {
                let length = self.tables[atom as usize].map_or(0, <[u8]>::len);
                length / diameters.last as usize * (diameter as usize - 1) + position
            }
            _ => position,
        }
    }

    fn is_disabled(&self, enabled: u32, state: u32) -> bool {
        matches!(
            self.tables.get(enabled as usize),
            Some(Some(table)) if table.get(state as usize) == Some(&0)
        )
    }

    fn tables(&self) -> Option<&[Option<&[u8]>]> {
        (self.graph.diameters.is_none() && self.graph.levels.is_none()).then_some(self.tables)
    }
}

/// What the check found, and how many solutions of the formula TLC checks, which it calls branches,
/// unless it declined before it knew, with the evaluations of the atoms where they have effects.
#[derive(Debug, PartialEq, Eq)]
pub struct Liveness {
    pub branches: Option<usize>,
    pub verdict: Verdict,
    pub events: Vec<Event>,
    /// Where the checker declined at an atom the engine didn't answer as it added a state the
    /// search expanded, that atom: TLC evaluates it there, and may fail.
    pub unanswered: Option<Unanswered>,
}

/// An atom the engine didn't answer, at the position `slot` in its table, which TLC evaluates as
/// it adds `state` to the behavior graphs: as an initial state, `is_initial`, or once the search
/// expanded it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Unanswered {
    pub state: u32,
    pub atom: u32,
    pub slot: u32,
    pub is_initial: bool,
}

/// Where the atoms' evaluations have effects, such as what Print prints, TLC has them each time it
/// evaluates an atom while it builds the behavior graphs: the evaluations in its order, after the
/// state each starts to add.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    /// TLC adds an initial state.
    Initial(u32),
    /// TLC adds a state it expanded, with its successors.
    Expanded(u32),
    /// TLC runs Next from the state for a node of it it finds late.
    Late(u32),
    /// TLC evaluates an atom: on the state at the position in its table, or on the step.
    Atom { atom: u32, slot: usize },
    /// TLC has a lasso, and evaluates each property on it to find those it violates
    /// (`Liveness.findViolatedProperties`): the evaluations follow.
    Lasso,
}

/// Adds the states the search expanded to the behavior graphs, as TLC does as it searches even
/// under `-lncheck final`: the first whose tableau node accepts every behavior, which stops TLC's
/// search there, as a `Verdict::Accepted`.
pub fn find_accepted(
    formula: &Formula,
    properties: &[&[Term]],
    graph: &Graph<'_>,
    tables: &[Option<&[u8]>],
) -> Result<Option<Verdict>, Declined> {
    find_accepted_with_spill(formula, properties, graph, tables, None)
}

pub fn find_accepted_with_spill(
    formula: &Formula,
    properties: &[&[Term]],
    graph: &Graph<'_>,
    tables: &[Option<&[u8]>],
    spill: Option<&SpillTo>,
) -> Result<Option<Verdict>, Declined> {
    let (mut checker, properties) = build_checker(formula, properties, spill)?;
    let answers = Tables { tables, graph };
    let source = Source {
        graph,
        answers: &answers,
    };
    checker::find_accepted(&mut checker, &source)?
        .map(|(state, path)| checker::accepted(&checker, &source, &properties, state, path))
        .transpose()
}

/// Adds the states the search expanded to the behavior graphs as TLC does as it searches, each atom
/// evaluated each time TLC evaluates it: those evaluations, in TLC's order, or why the checker
/// doesn't follow TLC, as at an atom the engine didn't answer or at a node that accepts every
/// behavior, where TLC's search stops.
pub fn added_events(
    formula: &Formula,
    graph: &Graph<'_>,
    tables: &[Option<&[u8]>],
) -> Result<Vec<Event>, Declined> {
    added_events_with_spill(formula, graph, tables, None)
}

pub fn added_events_with_spill(
    formula: &Formula,
    graph: &Graph<'_>,
    tables: &[Option<&[u8]>],
    spill: Option<&SpillTo>,
) -> Result<Vec<Event>, Declined> {
    let (mut checker, _) = build_checker(formula, &[], spill)?;
    checker.log_effects();
    let answers = Tables { tables, graph };
    let source = Source {
        graph,
        answers: &answers,
    };
    checker::add_logged(&mut checker, &source)
}

/// TLC's behavior graphs as a search builds them: each state added once the search has expanded
/// it, where TLC evaluates its atoms, whose effects the rest of the search sees, such as the
/// registers they set. The atoms are asked each time TLC evaluates them.
pub struct Online {
    checker: checker::Checker,
    properties: Vec<TermId>,
}

fn build_checker(
    formula: &Formula,
    properties: &[&[Term]],
    spill: Option<&SpillTo>,
) -> Result<(checker::Checker, Vec<TermId>), Declined> {
    let solved = formula.solved()?;
    let mut terms = Arc::clone(&solved.terms);
    let properties = properties
        .iter()
        .map(|property| read_formula(Arc::make_mut(&mut terms), property))
        .collect::<Result<Vec<_>, _>>()?;
    let mut checker = checker::Checker::of(terms, Arc::clone(&solved.solutions));
    if let Some(spill) = spill {
        checker.configure_spill(spill);
    }
    Ok((checker, properties))
}

impl Online {
    pub fn new(formula: &Formula, properties: &[&[Term]]) -> Result<Online, Declined> {
        Self::new_with_spill(formula, properties, None)
    }

    pub fn new_with_spill(
        formula: &Formula,
        properties: &[&[Term]],
        spill: Option<&SpillTo>,
    ) -> Result<Online, Declined> {
        let (mut checker, properties) = build_checker(formula, properties, spill)?;
        checker.log_effects();
        Ok(Online {
            checker,
            properties,
        })
    }

    pub fn branches(&self) -> usize {
        self.checker.branches()
    }

    /// Whether TLC evaluates an atom as it adds an initial state.
    pub fn asks_initial_states(&self) -> bool {
        self.checker.asks_initial_states()
    }

    /// Adds an initial state as TLC does as it finds it.
    pub fn add_initial_state(&mut self, source: &Source<'_>, state: u32) -> Result<(), Declined> {
        self.checker.add_one(source, state, true).map(|_| ())
    }

    /// Adds a state the search has expanded, with its steps: the path to a tableau node that
    /// accepts every behavior, where TLC stops at one.
    pub fn add_state(
        &mut self,
        source: &Source<'_>,
        state: u32,
    ) -> Result<Option<Vec<u32>>, Declined> {
        self.checker.add_one(source, state, false)
    }

    /// What TLC did since the last call: the states it added, and the atoms it evaluated.
    pub fn take_events(&mut self) -> Vec<Event> {
        self.checker.drain_events()
    }

    pub fn unanswered(&self) -> Option<Unanswered> {
        self.checker.unanswered.get()
    }

    /// TLC's check of the graphs once the search is over.
    pub fn finish(&mut self, source: &Source<'_>) -> Result<Verdict, Declined> {
        checker::finish(
            &mut self.checker,
            source,
            &self.properties,
            &mut Vec::new(),
            true,
        )
    }
}

/// The atoms TLC may evaluate as it adds an initial state to the behavior graphs, by position:
/// those of the state predicates of each tableau's initial nodes (`LiveChecker.addInitState`).
/// None where the formula isn't one the checker reads.
pub fn initially_read(formula: &Formula) -> Option<Vec<u32>> {
    let Solved { terms, solutions } = formula.solved().ok()?;
    let mut atoms = Vec::new();
    let mut pending: Vec<TermId> = solutions
        .iter()
        .filter_map(|solution| solution.tableau.as_ref())
        .flat_map(|tableau| &tableau.nodes[..tableau.initial_count])
        .flat_map(|node| node.state_predicates.iter().copied())
        .collect();
    while let Some(term) = pending.pop() {
        match terms.kind(term) {
            tableau::Kind::State(atom) | tableau::Kind::Enabled(atom) => atoms.push(atom),
            tableau::Kind::Action { atom, enabled } => {
                atoms.extend([Some(atom), enabled].into_iter().flatten());
            }
            _ => pending.extend_from_slice(terms.children(term)),
        }
    }
    atoms.sort_unstable();
    atoms.dedup();
    Some(atoms)
}

/// Whether some tableau node accepts every behavior, at which `find_accepted` may stop. False where
/// the formula isn't one the checker reads.
pub fn may_accept(formula: &[Term]) -> bool {
    build_checker(formula, &[], None).is_ok_and(|(checker, _)| checker.may_accept())
}

/// Whether some tableau node accepts every behavior, at which `find_accepted` may stop. False where
/// the formula isn't one the checker reads.
pub fn may_accept(formula: &[Term]) -> bool {
    build_checker(formula, &[], None).is_ok_and(|(checker, _)| checker.may_accept())
}

/// The first atom the engine didn't answer that TLC evaluates as it adds the states the search
/// expanded to the behavior graphs, where it may fail, unless TLC stops first at a node that
/// accepts every behavior.
pub fn find_unanswered(
    formula: &Formula,
    graph: &Graph<'_>,
    tables: &[Option<&[u8]>],
) -> Option<Unanswered> {
    find_unanswered_with_spill(formula, graph, tables, None)
}

pub fn find_unanswered_with_spill(
    formula: &Formula,
    graph: &Graph<'_>,
    tables: &[Option<&[u8]>],
    spill: Option<&SpillTo>,
) -> Option<Unanswered> {
    if is_answered(formula, graph, tables) {
        return None;
    }
    replay_unanswered(formula, graph, tables, spill)
}

fn replay_unanswered(
    formula: &[Term],
    graph: &Graph<'_>,
    tables: &[Option<&[u8]>],
    spill: Option<&SpillTo>,
) -> Option<Unanswered> {
    let (mut checker, _) = build_checker(formula, &[], spill).ok()?;
    let answers = Tables { tables, graph };
    checker::find_unanswered(
        &mut checker,
        &Source {
            graph,
            answers: &answers,
        },
    )
}

/// Whether the tables answer every atom of the formula wherever the checker may ask it as it adds
/// the states the search expanded: a state predicate on any state, an action on the steps of an
/// expanded state unless its fairness's ENABLED is false there.
fn is_answered(formula: &[Term], graph: &Graph<'_>, tables: &[Option<&[u8]>]) -> bool {
    if graph.reals.is_some() || graph.diameters.is_some() || graph.edge_offsets.is_empty() {
        return false;
    }
    let table = |atom: u32| tables.get(atom as usize).copied().flatten();
    let is_known = |answers: Option<&[u8]>| {
        answers.is_some_and(|answers| answers.iter().fold(true, |known, &a| known & (a <= 1)))
    };
    let expanded = graph.expanded();
    let mut asked: Vec<Term> = Vec::new();
    formula.iter().all(|&term| {
        if asked.contains(&term) {
            return true;
        }
        let is_term_answered = match term {
            Term::State(atom) | Term::Enabled(atom) => {
                let reached = match graph.levels {
                    Some(levels) if levels.get(atom as usize) == Some(&true) => {
                        graph.edge_offsets[expanded] as usize
                    }
                    _ => 0,
                };
                table(atom).is_some_and(|table| is_known(table.get(..graph.count() + reached)))
            }
            Term::Action { atom, enabled } => {
                let enabled = enabled.and_then(table);
                table(atom).is_some_and(|table| {
                    (0..expanded).all(|state| {
                        let steps = graph.edge_offsets[state] as usize
                            ..graph.edge_offsets[state + 1] as usize;
                        enabled.is_some_and(|enabled| enabled.get(state) == Some(&0))
                            || is_known(table.get(steps))
                                && table
                                    .get(graph.edges.len() + state)
                                    .is_some_and(|&answer| answer <= 1)
                    })
                })
            }
            _ => return true,
        };
        asked.push(term);
        is_term_answered
    })
}

#[derive(Debug, PartialEq, Eq)]
pub enum Verdict {
    Holds,
    /// A counterexample: the states of the lasso, the cycle from `loop_start` on, whether the
    /// solution it violates constrains the cycle, so TLC warns of a stuttering one, and the
    /// positions of the properties it violates, which TLC names.
    Lasso {
        path: Vec<u32>,
        loop_start: usize,
        is_cycle_constrained: bool,
        violated: Vec<usize>,
    },
    /// A tableau node that accepts every behavior, which TLC reports as it adds `state` to the
    /// graph, with the path of states to it and the positions of the properties it violates.
    Accepted {
        state: u32,
        path: Vec<u32>,
        violated: Vec<usize>,
    },
    /// The checker needs the steps from the states past the stored ones that `reals` names and the
    /// graph doesn't expand yet: the engine expands them and checks again.
    Unexpanded,
    /// The interpreter checks the properties: why.
    Declined(Declined),
}

/// Why the checker declines where it needs steps the engine doesn't take.
pub const UNEXPANDED: &str = "a late node of a state the engine didn't expand";

/// Why the native checker leaves the properties to the interpreter.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Declined(pub String);

impl From<&str> for Declined {
    fn from(reason: &str) -> Self {
        Self(reason.to_owned())
    }
}

fn read_term(terms: &mut Terms, formula: &[Term], at: &mut usize) -> Result<TermId, Declined> {
    let term = *formula
        .get(*at)
        .ok_or_else(|| Declined::from("a formula cut short"))?;
    *at += 1;
    let (kind, count) = match term {
        Term::Boolean(value) => (tableau::Kind::Boolean(value), 0),
        Term::State(atom) => (tableau::Kind::State(atom), 0),
        Term::Enabled(atom) => (tableau::Kind::Enabled(atom), 0),
        Term::Action { atom, enabled } => (tableau::Kind::Action { atom, enabled }, 0),
        Term::Not => (tableau::Kind::Not, 1),
        Term::Always => (tableau::Kind::Always, 1),
        Term::Eventually => (tableau::Kind::Eventually, 1),
        Term::Next => (tableau::Kind::Next, 1),
        Term::And(count) => (tableau::Kind::And, count),
        Term::Or(count) => (tableau::Kind::Or, count),
    };
    let children = (0..count)
        .map(|_| read_term(terms, formula, at))
        .collect::<Result<_, _>>()?;
    Ok(terms.create(kind, children))
}

fn read_formula(terms: &mut Terms, formula: &[Term]) -> Result<TermId, Declined> {
    let mut at = 0;
    let root = read_term(terms, formula, &mut at)?;
    if at != formula.len() {
        return Err(Declined::from("a formula with terms past its end"));
    }
    Ok(root)
}

/// The positions of the properties a lasso of `length` states, whose cycle starts at
/// `loop_start`, violates (`Liveness.findViolatedProperties`, `evaluateOnLasso`): each property
/// evaluated from its first state, an atom by `answer` of its atom term, the position of the state
/// and that of the next, which for the last state is the cycle's first.
pub fn violated_on_lasso(
    properties: &[&[Term]],
    length: usize,
    loop_start: usize,
    answer: &mut dyn FnMut(Term, usize, usize) -> Result<bool, Declined>,
) -> Result<Vec<usize>, Declined> {
    let mut lasso = Lasso {
        length,
        loop_start,
        answer,
    };
    let mut violated = Vec::new();
    for (position, terms) in properties.iter().enumerate() {
        if !lasso.evaluate(terms, 0, 0)? {
            violated.push(position);
        }
    }
    Ok(violated)
}

struct Lasso<'a> {
    length: usize,
    loop_start: usize,
    answer: &'a mut dyn FnMut(Term, usize, usize) -> Result<bool, Declined>,
}

impl Lasso<'_> {
    fn next(&self, position: usize) -> usize {
        if position + 1 < self.length {
            position + 1
        } else {
            self.loop_start
        }
    }

    fn skip(terms: &[Term], at: usize) -> usize {
        let mut at = at;
        let mut pending = 1usize;
        while pending > 0 {
            pending -= 1;
            pending += match terms[at] {
                Term::Not | Term::Always | Term::Eventually | Term::Next => 1,
                Term::And(count) | Term::Or(count) => count as usize,
                _ => 0,
            };
            at += 1;
        }
        at
    }

    fn evaluate(&mut self, terms: &[Term], at: usize, position: usize) -> Result<bool, Declined> {
        let Some(&term) = terms.get(at) else {
            return Err(Declined::from("a formula that ends early"));
        };
        let future = position.min(self.loop_start)..self.length;
        match term {
            Term::Boolean(value) => Ok(value),
            Term::State(_) | Term::Enabled(_) | Term::Action { .. } => {
                let next = self.next(position);
                (self.answer)(term, position, next)
            }
            Term::Not => Ok(!self.evaluate(terms, at + 1, position)?),
            Term::Next => {
                let next = self.next(position);
                self.evaluate(terms, at + 1, next)
            }
            Term::Always | Term::Eventually => {
                let is_always = term == Term::Always;
                for future in future {
                    if self.evaluate(terms, at + 1, future)? != is_always {
                        return Ok(!is_always);
                    }
                }
                Ok(is_always)
            }
            Term::And(count) | Term::Or(count) => {
                let is_and = matches!(term, Term::And(_));
                let mut operand = at + 1;
                for _ in 0..count {
                    if self.evaluate(terms, operand, position)? != is_and {
                        return Ok(!is_and);
                    }
                    operand = Self::skip(terms, operand);
                }
                Ok(is_and)
            }
        }
    }
}

pub use checker::trace::TraceCounterexample;

/// TLC's check of a behavior its simulator generated (`LiveCheck1.checkTrace`): `trace` holds
/// the state of `source`'s graph at each position of the behavior, whose steps the graph holds as
/// its edges. The first counterexample TLC finds, with the positions of the properties it names
/// as violated (`Liveness.findViolatedProperties` of the states it prints), or none.
pub fn check_trace(
    formula: &Formula,
    properties: &[&[Term]],
    source: &Source<'_>,
    trace: &[u32],
) -> Result<Option<(TraceCounterexample, Vec<usize>)>, Declined> {
    let (mut checker, _) = build_checker(formula, &[], None)?;
    let Some(found) = checker::trace::check_trace(&mut checker, source, trace)? else {
        return Ok(None);
    };
    let graph = source.graph;
    let step = |from: u32, to: u32| -> Result<Slot, Declined> {
        if from == to {
            return Ok(Slot::Stutter(from));
        }
        let start = graph.edge_offsets[from as usize] as usize;
        let end = graph.edge_offsets[from as usize + 1] as usize;
        (start..end)
            .find(|&edge| graph.edges[edge] == to)
            .map(|edge| Slot::Step {
                state: from,
                edge: edge as u32,
            })
            .ok_or_else(|| Declined::from("a step of a counterexample its trace doesn't take"))
    };
    let violated = violated_on_lasso(
        properties,
        found.length,
        found.loop_start,
        &mut |term, position, next| {
            let (state, next) = (trace[position], trace[next]);
            match term {
                Term::State(atom) | Term::Enabled(atom) => {
                    source.answers.answer(atom, Slot::State(state), 1)
                }
                Term::Action { atom, .. } => source.answers.answer(atom, step(state, next)?, 1),
                _ => Err(Declined::from("a term that isn't an atom")),
            }
        },
    )?;
    Ok(Some((found, violated)))
}

/// The atoms of a formula, in the order TLC's liveness checker asks about them (`atoms` of
/// `createLivenessChecker`): the state and ENABLED atoms of each solution's checks and then of its
/// tableau's nodes, as `collectAtoms` meets them, then the rest the checks ask of, as
/// `collectQuestions` does. An atom is its position in `formula`'s terms, each term standing for
/// itself; a tautology, which has no solutions, declines. With them, how many solutions TLC checks,
/// which it calls branches and reports as it builds its liveness checker ("Implied-temporal
/// checking--satisfiability problem has N branches.").
pub fn atom_order(formula: &[Term]) -> Result<(Vec<u32>, usize), Declined> {
    let mut terms = Terms::default();
    let root = read_formula(&mut terms, formula)?;
    let solutions = terms.solutions(root)?;
    let mut order = Vec::new();
    let mut add = |atom: u32| {
        if !order.contains(&atom) {
            order.push(atom);
        }
    };
    let collect = |term: TermId, is_question: bool, add: &mut dyn FnMut(u32)| {
        let mut pending = vec![term];
        while let Some(term) = pending.pop() {
            match terms.kind(term) {
                tableau::Kind::State(atom) | tableau::Kind::Enabled(atom) => add(atom),
                tableau::Kind::Action { atom, .. } if is_question => add(atom),
                tableau::Kind::Action {
                    enabled: Some(enabled),
                    ..
                } => add(enabled),
                tableau::Kind::Next if !is_question => {}
                tableau::Kind::Action { .. } | tableau::Kind::Boolean(_) => {}
                _ => pending.extend(terms.children(term).iter().rev()),
            }
        }
    };
    for solution in &solutions {
        for &predicate in solution.state_checks.iter().chain(&solution.action_checks) {
            collect(predicate, false, &mut add);
        }
        for node in solution.tableau.iter().flat_map(|tableau| &tableau.nodes) {
            for &predicate in &node.state_predicates {
                collect(predicate, false, &mut add);
            }
        }
    }
    for solution in &solutions {
        for &predicate in solution.state_checks.iter().chain(&solution.action_checks) {
            collect(predicate, true, &mut add);
        }
    }
    Ok((order, solutions.len()))
}

/// Checks the formula, the fairness and the negated properties as `createLivenessChecker` joins
/// them, on a search's graph, from the engine's answers to each atom (`None` for an atom
/// it doesn't answer), and finds which of the properties a counterexample violates. Where the
/// atoms' evaluations have effects, it logs each evaluation of an atom TLC makes. Otherwise it
/// builds the behavior graphs on up to `threads` threads. With what it found, it returns the states
/// of the behavior graphs, summed over the branches, as TLC counts them once every state is added:
/// where the check holds or finds a lasso.
pub fn check(
    formula: &Formula,
    properties: &[&[Term]],
    graph: &Graph<'_>,
    tables: &[Option<&[u8]>],
    is_effectful: bool,
    threads: usize,
) -> (Liveness, u64) {
    check_with_spill(
        formula,
        properties,
        graph,
        tables,
        is_effectful,
        threads,
        None,
    )
}

pub fn check_with_spill(
    formula: &Formula,
    properties: &[&[Term]],
    graph: &Graph<'_>,
    tables: &[Option<&[u8]>],
    is_effectful: bool,
    threads: usize,
    spill: Option<&SpillTo>,
) -> (Liveness, u64) {
    let mut branches = None;
    let mut size = 0;
    let mut events = Vec::new();
    let mut unanswered = None;
    let build = || build_checker(formula, properties, spill);
    let mut run = || {
        if graph.edge_offsets.is_empty() {
            return Err(Declined::from("a graph without its steps"));
        }
        let (mut checker, properties) = build()?;
        branches = Some(checker.branches());
        if is_effectful {
            checker.log_effects();
        }
        let answers = Tables { tables, graph };
        let source = Source {
            graph,
            answers: &answers,
        };
        let whole = (!is_effectful)
            .then(|| checker::check_whole(&mut checker, &source, &properties, threads))
            .flatten();
        let verdict = if let Some(verdict) = whole {
            verdict
        } else if !is_effectful && graph.diameters.is_none() && threads > 1 {
            checker::check_shared(
                &mut checker,
                &|| build().map(|built| built.0),
                graph,
                &answers,
                &properties,
                threads,
            )
        } else {
            checker::check(&mut checker, &source, &properties, &mut events)
        };
        unanswered = verdict.is_err().then(|| checker.unanswered.get()).flatten();
        size = checker.size();
        verdict
    };
    let verdict = run().unwrap_or_else(|declined| {
        if declined.0 == UNEXPANDED {
            Verdict::Unexpanded
        } else {
            Verdict::Declined(declined)
        }
    });
    (
        Liveness {
            branches,
            verdict,
            events,
            unanswered,
        },
        size,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn skips_the_replay_only_where_it_leaves_no_atom_unanswered() {
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut random = |bound: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed % bound as u64) as usize
        };
        let action = Term::Action {
            atom: 2,
            enabled: Some(1),
        };
        let fairness = [
            Term::And(2),
            Term::Always,
            Term::Eventually,
            Term::Or(2),
            Term::Not,
            Term::Enabled(1),
            action,
        ];
        let properties: [&[Term]; 4] = [
            // The negations of []<>P, P ~> Q, []P and [](P => <>ENABLED A).
            &[Term::Not, Term::Always, Term::Eventually, Term::State(0)],
            &[
                Term::Eventually,
                Term::And(2),
                Term::State(0),
                Term::Always,
                Term::Not,
                Term::State(3),
            ],
            &[Term::Not, Term::Always, Term::State(0)],
            &[
                Term::Eventually,
                Term::And(2),
                Term::State(0),
                Term::Always,
                Term::Not,
                Term::Enabled(1),
            ],
        ];
        let (mut skipped, mut skipped_with_unknown, mut unanswered) = (0, 0, 0);
        for _ in 0..20_000 {
            let count = 1 + random(4);
            let expanded = random(count + 1);
            let mut offsets = vec![0u32];
            let mut edges = Vec::new();
            for _ in 0..expanded {
                edges.extend((0..random(3)).map(|_| random(count) as u32));
                offsets.push(edges.len() as u32);
            }
            let parents: Vec<i32> = (0..count).map(|state| -i32::from(state == 0)).collect();
            let fingerprints: Vec<u64> = (0..count).map(|_| random(1 << 20) as u64).collect();
            let levels = [random(2) == 1, false, false, false];
            let unknown_one_in = [2, 12, 1000][random(3)];
            let mut table = |length: usize| -> Vec<u8> {
                (0..length)
                    .map(|_| match random(unknown_one_in) {
                        0 => 2,
                        _ => random(2) as u8,
                    })
                    .collect()
            };
            let p = table(count + if levels[0] { edges.len() } else { 0 });
            let enabled = table(count);
            let mut steps = table(edges.len() + count);
            let q = table(count);
            for state in (0..count).filter(|&state| enabled[state] == 0) {
                steps[edges.len() + state] = 2;
                if state < expanded {
                    steps[offsets[state] as usize..offsets[state + 1] as usize].fill(2);
                }
            }
            let tables = [
                Some(&p[..]),
                Some(&enabled[..]),
                (random(20) != 0).then_some(&steps[..]),
                Some(&q[..]),
            ];
            let graph = Graph {
                parents: &parents,
                edge_offsets: &offsets,
                edges: &edges,
                fingerprints: &fingerprints,
                reals: None,
                diameters: None,
                levels: levels[0].then_some(&levels[..]),
            };
            let formula = [&fairness[..], properties[random(properties.len())]].concat();
            let replayed = replay_unanswered(&formula, &graph, &tables, None);
            unanswered += usize::from(replayed.is_some());
            if is_answered(&formula, &graph, &tables) {
                assert_eq!(replayed, None, "{formula:?} {tables:?}");
                skipped += 1;
                skipped_with_unknown += usize::from(steps.contains(&2));
            }
        }
        assert!(skipped > 1000 && skipped_with_unknown > 1000 && unanswered > 1000);
    }
}
