use std::collections::{HashMap, HashSet};
use std::path::Path;
use std::time::Duration;

use tla_engine::search::{SearchOutcome, ViolationKind};
use tla_engine::simulate::Simulated;
use tla_ir::Ir;
use tla_trace::{CoverageMessage, DfidEnd, DfidExpansion, Rebuilder, Walk, WalkStep};

use crate::args::Parsed;
use crate::host::Host;
use crate::messages::{Level, Printer};
use crate::stack::on_search_stack;

pub(crate) const CUT: Duration = Duration::from_secs(60);

/// Why a run whose report comes past the cut declines.
pub(crate) const PAST_CUT: &str =
    "coverage of a run TLC may report on part way or take more than 5 minutes over";

pub(crate) fn repeats_constraint(ir: &Ir) -> bool {
    let mut seen = HashSet::new();
    ir.model
        .action_constraints
        .iter()
        .chain(&ir.model.constraints)
        .filter_map(|constraint| constraint.definition)
        .any(|index| {
            let node = ir.definitions[index as usize];
            matches!(&ir.nodes.arena[node as usize].kind, tla_ir::NodeKind::Definition(def)
                if def.flags & tla_ir::Definition::NORMALIZED == 0 && !seen.insert(def.body))
        })
}

/// With -coverage, how many progress reports TLC prints before the one it follows with a
/// coverage report: `coverageInterval / progressInterval`, -coverage's minutes as milliseconds in
/// a Java int over the 60 s between progress reports.
pub(crate) fn get_countdown(args: &Parsed) -> Option<i32> {
    let minutes: i32 = args.first("-coverage")?.parse().ok()?;
    Some(minutes.wrapping_mul(60 * 1000) / (60 * 1000))
}

/// How long into its search TLC prints its first coverage report part way through, at the
/// progress report `get_countdown` names: the first comes 3 s after the workers start, the
/// others every 60 s (`AbstractChecker.runTLC`). A countdown below zero never reaches it.
pub(crate) fn get_first_report(args: &Parsed) -> Duration {
    match get_countdown(args) {
        Some(countdown) if countdown >= 0 => Duration::from_secs(3 + 60 * countdown as u64),
        _ => Duration::MAX,
    }
}

pub(crate) fn compute(
    ir: &Ir,
    outcome: &SearchOutcome,
    host: &dyn Host,
    directories: &[&Path],
    polynomial: Option<usize>,
    internal_invariants: usize,
    is_late: &(dyn Fn() -> bool + Sync),
) -> Result<Vec<CoverageMessage>, String> {
    let counts = match outcome {
        SearchOutcome::Complete { counts, .. } => (counts.generated, counts.distinct),
        SearchOutcome::Stopped {
            violation: Some(violation),
            ..
        } if matches!(
            violation.kind,
            ViolationKind::Invariant(_)
                | ViolationKind::InitialInvariant(_)
                | ViolationKind::Deadlock { atom: None }
        ) && violation.accepted.is_none() =>
        {
            (violation.counts.generated, violation.counts.distinct)
        }
        _ => return Err("coverage of a run that ends other than at a violation or its end".into()),
    };
    let sources = load_sources(ir, host, directories);
    let report = on_search_stack(|| {
        Rebuilder::new(ir).and_then(|mut rebuilder| {
            rebuilder.coverage_with_invariants(
                &|name| sources.get(name).cloned(),
                polynomial,
                internal_invariants,
                is_late,
            )
        })
    })
    .map_err(|unsupported| format!("coverage: {}", unsupported.0))?
    .ok_or(PAST_CUT)?;
    if !report.messages.is_empty() && (report.generated, report.distinct) != counts {
        return Err(format!(
            "coverage: TLC's search counted {} states generated and {} distinct where the engine counted {} and {}",
            report.generated, report.distinct, counts.0, counts.1
        ));
    }
    Ok(report.messages)
}

pub(crate) fn compute_dfid(
    ir: &Ir,
    outcome: &SearchOutcome,
    printer: &Printer,
    directories: &[&Path],
    polynomial: usize,
    internal_invariants: usize,
    expansions: Option<&[DfidExpansion]>,
) -> Result<Vec<CoverageMessage>, String> {
    let (end, generated, distinct) = match outcome {
        SearchOutcome::Complete { counts, .. } => {
            (DfidEnd::Complete, counts.generated, counts.distinct)
        }
        SearchOutcome::DfidLimited {
            generated,
            distinct,
        } => (DfidEnd::Complete, *generated, *distinct),
        SearchOutcome::DfidViolation(v) => {
            let end = match v.kind {
                ViolationKind::Invariant(_) => DfidEnd::Invariant,
                ViolationKind::Deadlock { .. } => DfidEnd::Deadlock,
                ViolationKind::ActionProperty(_) => DfidEnd::ActionProperty,
                _ => return Err("coverage of an unrecognized DFID violation".into()),
            };
            (end, v.counts.generated, v.counts.distinct)
        }
        SearchOutcome::Stopped {
            violation: Some(v), ..
        } if matches!(
            v.kind,
            ViolationKind::InitialInvariant(_) | ViolationKind::InitialPredicate(_)
        ) && (!ir.model.constraints.is_empty() || !ir.model.action_constraints.is_empty()) =>
        {
            (
                DfidEnd::InitialViolation,
                v.counts.generated,
                v.counts.distinct,
            )
        }
        SearchOutcome::DfidIncomplete {
            generated,
            distinct,
            ..
        } => (DfidEnd::Incomplete, *generated, *distinct),
        SearchOutcome::DfidInitialRegisterFailure {
            generated,
            distinct,
            ..
        } => (DfidEnd::InitialFailure, *generated, *distinct),
        SearchOutcome::DfidInitialFailure(v) | SearchOutcome::DfidInitialInvariantFailure(v) => (
            DfidEnd::InitialFailure,
            v.counts.generated,
            v.counts.distinct,
        ),
        SearchOutcome::DfidNextFailure(v)
            if crate::failure::dfid_next_failure(ir, v)?.is_none() =>
        {
            return Err("coverage counters at TLC's stack overflow depend on the JVM stack".into());
        }
        SearchOutcome::DfidNextFailure(v)
        | SearchOutcome::DfidInvariantFailure(v)
        | SearchOutcome::DfidActionFailure(v) => (
            DfidEnd::Failure {
                replay: v.counts.is_dfid_replayed,
            },
            v.counts.generated,
            v.counts.distinct,
        ),
        _ => return Ok(Vec::new()),
    };
    if ir.model.next.is_none() {
        return Ok(Vec::new());
    }
    let expansions = expansions.ok_or("coverage of a DFID search longer than the pass follows")?;
    let expanded = tla_front::lower::expand_dfid_track(ir, &|name| {
        printer.host.class_origin(directories, name)
    })
    .map_err(|why| format!("coverage: lowering the bundled _Track definition: {why:?}"))?;
    let ir = expanded.as_ref().unwrap_or(ir);
    let mut sources = load_sources(ir, printer.host, directories);
    if expanded.is_some() {
        let bundled = tla_front::get_standard_module("_Possible", tla_front::TlcVersion::Master)
            .expect("expanded bundled module");
        if sources
            .get("_Possible")
            .is_some_and(|source| source != bundled)
        {
            return Err("coverage of a user replacement for _Possible".into());
        }
        sources.insert("_Possible".to_owned(), bundled.to_owned());
    }
    let is_continued = printer.is_continued;
    let report = on_search_stack(|| {
        Rebuilder::new(ir)?.dfid_coverage(
            &|name| sources.get(name).cloned(),
            polynomial,
            internal_invariants,
            expansions,
            end,
            is_continued,
        )
    })
    .map_err(|unsupported| format!("coverage: {}", unsupported.0))?;
    if end != DfidEnd::InitialViolation
        && (report.generated, report.distinct) != (generated, distinct)
    {
        return Err(format!(
            "coverage: TLC's DFID search counted {} states generated and {} distinct where the engine counted {generated} and {distinct}",
            report.generated, report.distinct
        ));
    }
    Ok(report.messages)
}

pub(crate) fn compute_simulation(
    ir: &Ir,
    simulated: &Simulated,
    host: &dyn Host,
    directories: &[&Path],
    internal_invariants: usize,
) -> Result<Vec<CoverageMessage>, String> {
    let Some(walked) = &simulated.walks else {
        return Err("coverage of a simulation longer than the pass follows".into());
    };
    let walks: Vec<Walk> = walked
        .iter()
        .map(|walk| Walk {
            initial: walk.initial,
            steps: walk
                .steps
                .iter()
                .map(|step| WalkStep {
                    generators: step.generators,
                    tried: step.tried.clone(),
                    kept: step.kept,
                    chosen: step.chosen,
                })
                .collect(),
        })
        .collect();
    let sources = load_sources(ir, host, directories);
    let report = on_search_stack(|| {
        Rebuilder::new(ir).and_then(|mut rebuilder| {
            rebuilder.simulation_coverage(
                &|name| sources.get(name).cloned(),
                internal_invariants,
                &walks,
            )
        })
    })
    .map_err(|unsupported| format!("coverage: {}", unsupported.0))?;
    if !report.messages.is_empty() && report.generated != simulated.generated {
        return Err(format!(
            "coverage: TLC's simulator counted {} states generated where the engine counted {}",
            report.generated, simulated.generated
        ));
    }
    Ok(report.messages)
}

fn load_sources(ir: &Ir, host: &dyn Host, directories: &[&Path]) -> HashMap<String, String> {
    let mut sources = HashMap::new();
    for node in &ir.nodes.arena {
        if let Some(range) = node.range {
            let name = &ir.texts[range.module as usize];
            if !sources.contains_key(&**name)
                && let Ok(Some(text)) = host.load_module(directories, name)
            {
                sources.insert(name.to_string(), text);
            }
        }
    }
    sources
}

pub(crate) fn print(printer: &mut Printer, messages: &[CoverageMessage]) {
    if messages.is_empty() {
        return;
    }
    let date = printer.date();
    printer.print(
        2201,
        Level::None,
        &format!(
            "The coverage statistics at {date} (see https://explain.tlapl.us/module-coverage-statistics for how to interpret the following statistics)."
        ),
    );
    for message in messages {
        printer.print(message.code, Level::None, &message.text);
    }
    printer.print(2202, Level::None, "End of statistics.");
}

#[cfg(test)]
mod tests {
    use super::*;

    fn get_countdown_of(minutes: &str) -> Option<i32> {
        let args = [minutes, "Spec"].map(String::from);
        get_countdown(
            &Parsed::parse(&[&["-coverage".to_string()][..], &args].concat(), true)
                .expect("options"),
        )
    }

    #[test]
    fn counts_down_the_progress_reports_before_tlc_reports_coverage() {
        assert_eq!(get_countdown_of("0"), Some(0));
        assert_eq!(get_countdown_of("1"), Some(1));
        assert_eq!(get_countdown_of("+3"), Some(3));
        // 71583 minutes are 4294980000 ms, which a Java int holds as 12704.
        assert_eq!(get_countdown_of("71583"), Some(0));
        let args = Parsed::parse(&["Spec".to_string()], true).expect("options");
        assert_eq!(get_countdown(&args), None);
    }

    #[test]
    fn times_tlcs_first_report_part_way_through() {
        let first = |minutes: &str| {
            let args = ["-coverage", minutes, "Spec"].map(String::from);
            get_first_report(&Parsed::parse(&args, true).expect("options"))
        };
        assert_eq!(first("0"), Duration::from_secs(3));
        assert_eq!(first("1"), Duration::from_secs(63));
        assert_eq!(first("71583"), Duration::from_secs(3));
    }
}
