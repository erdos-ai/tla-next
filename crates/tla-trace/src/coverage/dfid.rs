use super::tool::{Halt, St, Tool, no};
use super::{
    CoverageReport, FastMap, Plan, Roots, fingerprint_state, is_in, make_roots, report, tlc_order,
};
use crate::value::Value;
use std::collections::HashSet;
use std::rc::Rc;
use tla_values::fingerprint::{Fingerprints, Polynomial};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum DfidEnd {
    Complete,
    Deadlock,
    Invariant,
    ActionProperty,
    Incomplete,
    InitialViolation,
    InitialFailure,
    Failure { replay: bool },
}

pub struct DfidExpansion {
    pub iteration: u32,
    pub depth: u32,
    pub fingerprint: u64,
}

struct Search<'a> {
    roots: &'a Roots,
    order: Vec<usize>,
    fingerprints: Fingerprints,
    seen: HashSet<u64>,
    is_continued: bool,
    generated: u64,
    empty: St,
}

type Candidates = FastMap<u64, Option<St>>;

// A DFID worker chooses among equal successors at random. A value built by another
// expression can charge subsequent evaluations to a different node of the cost model.
fn same_candidate(left: &St, right: &St) -> bool {
    left.values.iter().zip(&right.values).all(|(left, right)| {
        match (left.as_ref(), right.as_ref()) {
            (Some(Value::Set(a)), Some(Value::Set(b))) => Rc::ptr_eq(a, b),
            (Some(Value::Function(a)), Some(Value::Function(b))) => Rc::ptr_eq(a, b),
            (Some(Value::Interval(a, b, c)), Some(Value::Interval(x, y, z))) => {
                (a, b, c) == (x, y, z)
            }
            (Some(Value::Bool(a)), Some(Value::Bool(b))) => a == b,
            (Some(Value::Int(a)), Some(Value::Int(b))) => a == b,
            (Some(Value::Str(a)), Some(Value::Str(b)))
            | (Some(Value::Model(a)), Some(Value::Model(b))) => a == b,
            _ => false,
        }
    })
}

impl Search<'_> {
    fn init(&mut self, tool: &mut Tool) -> Result<Candidates, Halt> {
        let mut batch = Vec::new();
        tool.init_states(&self.roots.inits, &mut |_, state| {
            batch.push(state.clone());
            Ok(())
        })?;
        self.generated = batch.len() as u64;
        let mut initial = Candidates::default();
        for state in batch {
            let mut new = true;
            if is_in(tool, &self.roots.constraints, &state, None)? {
                let fp = fingerprint_state(&mut self.fingerprints, &self.order, &state)?;
                new = self.seen.insert(fp);
                if new {
                    initial.insert(fp, Some(state.clone()));
                }
            }
            if new {
                if !self.valid(tool, &state, self.is_continued)? {
                    return Err(Halt::Stop);
                }
                for predicate in &self.roots.initial_predicates {
                    if !tool.is_valid(predicate, &state, Some(&self.empty))? {
                        return Err(Halt::Stop);
                    }
                }
            }
        }
        Ok(initial)
    }

    fn valid(&self, tool: &mut Tool, state: &St, check_all: bool) -> Result<bool, Halt> {
        for invariant in &self.roots.invariants {
            if !tool.is_valid(invariant, state, Some(&self.empty))? && !check_all {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn expand(
        &mut self,
        tool: &mut Tool,
        current: &St,
    ) -> Result<(Candidates, Option<DfidEnd>), Halt> {
        let before = self.generated;
        let mut candidates = Candidates::default();
        for action in &self.roots.actions {
            let mut batch = Vec::new();
            tool.next_states(action, current, &mut |_, next| {
                batch.push(next.clone());
                Ok(())
            })?;
            self.generated += batch.len() as u64;
            tool.count_roots(action.cm, batch.len() as u64);
            for next in batch {
                if next.values.iter().any(Option::is_none) {
                    return Ok((candidates, Some(DfidEnd::Incomplete)));
                }
                let mut new = true;
                if is_in(tool, &self.roots.constraints, &next, None)?
                    && is_in(tool, &self.roots.action_constraints, current, Some(&next))?
                {
                    let fp = fingerprint_state(&mut self.fingerprints, &self.order, &next)?;
                    new = self.seen.insert(fp);
                    candidates
                        .entry(fp)
                        .and_modify(|candidate| {
                            if candidate
                                .as_ref()
                                .is_some_and(|state| !same_candidate(state, &next))
                            {
                                *candidate = None;
                            }
                        })
                        .or_insert_with(|| Some(next.clone()));
                }
                if new && !self.valid(tool, &next, false)? {
                    if self.is_continued {
                        continue;
                    }
                    return Ok((candidates, Some(DfidEnd::Invariant)));
                }
                for property in &self.roots.action_properties {
                    if !tool.is_valid(property, current, Some(&next))? {
                        if self.is_continued {
                            break;
                        }
                        return Ok((candidates, Some(DfidEnd::ActionProperty)));
                    }
                }
            }
        }
        let deadlock = tool.sem.ir.model.check_deadlock && before == self.generated;
        Ok((candidates, deadlock.then_some(DfidEnd::Deadlock)))
    }
}

pub(super) fn replay(
    tool: &mut Tool,
    plan: &Plan,
    polynomial: usize,
    expansions: &[DfidExpansion],
    end: DfidEnd,
    is_continued: bool,
) -> Result<CoverageReport, Halt> {
    tool.dfid_worker_started = Some(false);
    let roots = make_roots(tool, plan)?;
    plan.install_constraint_objects(tool);
    let mut search = Search {
        roots: &roots,
        order: tlc_order(tool.sem.ir),
        fingerprints: Fingerprints::new(Polynomial::get(polynomial)),
        seen: HashSet::new(),
        is_continued,
        generated: 0,
        empty: St::empty(tool.width),
    };
    let mut stopped = DfidEnd::Complete;
    let initial = match search.init(tool) {
        Err(Halt::Stop) if end == DfidEnd::InitialViolation => {
            return Ok(CoverageReport {
                generated: search.generated,
                distinct: search.seen.len() as u64,
                messages: Vec::new(),
            });
        }
        Err(Halt::Fail(_)) if end == DfidEnd::InitialFailure => {
            stopped = end;
            // The call-stack replay retains the fingerprint set and resets the generated count.
            search.generated = 0;
            match search.init(tool) {
                Ok(states) => states,
                Err(Halt::Fail(_)) => Candidates::default(),
                Err(halt) => return Err(halt),
            }
        }
        other => other?,
    };
    let mut levels = vec![initial];
    let mut iteration = 0;
    for &DfidExpansion {
        iteration: current_iteration,
        depth,
        fingerprint: fp,
    } in expansions
    {
        if iteration != current_iteration {
            iteration = current_iteration;
            tool.dfid_worker_started = Some(true);
            tool.old.registers.named.clear();
        }
        levels.truncate(depth as usize);
        let Some(current) = levels
            .last()
            .filter(|_| levels.len() == depth as usize)
            .and_then(|states| states.get(&fp))
        else {
            return no("a DFID path the pass cannot reproduce");
        };
        let Some(current) = current else {
            return no(
                "a DFID worker chooses between equal successors carrying different cost models",
            );
        };
        if stopped != DfidEnd::Complete {
            return no("a DFID expansion after the pass stopped");
        }
        match search.expand(tool, current) {
            Ok((candidates, ending)) => {
                stopped = ending.unwrap_or(DfidEnd::Complete);
                levels.push(candidates);
            }
            Err(Halt::Fail(_)) if matches!(end, DfidEnd::Failure { .. }) => {
                stopped = end;
                if end == (DfidEnd::Failure { replay: true }) {
                    match search.expand(tool, current) {
                        Ok(_) | Err(Halt::Fail(_)) => {}
                        Err(halt) => return Err(halt),
                    }
                }
            }
            Err(halt) => return Err(halt),
        }
    }
    if end != stopped {
        return no("a DFID run the coverage pass ended differently");
    }
    tool.mismatch_check()?;
    let counts = vec![0; tool.width];
    let messages = if roots.actions.is_empty() {
        Vec::new()
    } else {
        report(tool, plan, &roots, &search.order, &counts)?
    };
    Ok(CoverageReport {
        generated: search.generated,
        distinct: search.seen.len() as u64,
        messages,
    })
}
