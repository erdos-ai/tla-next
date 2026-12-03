use prove_it_check::{Counts, Outcome, Progress};
use tla_front::model::StartupProgress;

use crate::value::HostValue;

pub(super) fn progress(outcome: &Outcome) -> HostValue {
    let number = |count: u64| HostValue::Number(count as f64);
    let statistics = |counts: Counts| {
        HostValue::Object(vec![
            (
                "generatedStates",
                HostValue::Number(counts.generated as f64),
            ),
            ("distinctStates", number(counts.distinct)),
            ("queuedStates", number(counts.queued)),
            ("depth", number(counts.depth)),
        ])
    };
    let mut events = Vec::new();
    for (prints_before, progress) in &outcome.progress {
        let mut add = |kind: &str, fields: Vec<(&'static str, HostValue)>| {
            let mut object = vec![("kind", HostValue::text(kind))];
            object.extend(fields);
            events.push(HostValue::Array(vec![
                HostValue::Number(*prints_before as f64),
                HostValue::Object(object),
            ]));
        };
        match progress {
            Progress::Parsed => add("parsed", vec![]),
            Progress::Startup(StartupProgress::ConstantInvariant(name)) => add(
                "constant-level-invariant",
                vec![("name", HostValue::text(name))],
            ),
            Progress::Startup(StartupProgress::StateProperty(name)) => add(
                "state-level-property",
                vec![("name", HostValue::text(name))],
            ),
            Progress::Startup(StartupProgress::JavaOverride(method)) => add(
                "java-override",
                vec![
                    ("module", HostValue::text(&method.module)),
                    ("operator", HostValue::text(&method.operator)),
                    ("signature", HostValue::text(&method.signature)),
                    ("isMatched", HostValue::Bool(method.is_matched)),
                ],
            ),
            Progress::Startup(StartupProgress::Liveness {
                branches,
                is_symmetric,
                is_constrained,
            }) => {
                add(
                    "liveness-initializing",
                    vec![
                        ("isSymmetric", HostValue::Bool(*is_symmetric)),
                        ("isConstrained", HostValue::Bool(*is_constrained)),
                    ],
                );
                add(
                    "liveness-prepared",
                    vec![("branches", HostValue::Number(*branches as f64))],
                );
            }
            Progress::InitialStatesStarted => add("initial-states-started", vec![]),
            Progress::InitialStatesCount(count) => {
                add("initial-states-progress", vec![("count", number(*count))])
            }
            Progress::InitialStatesComputed {
                generated,
                distinct,
            } => add(
                "initial-states-computed",
                vec![(
                    "initialStates",
                    HostValue::Object(vec![
                        ("generated", number(*generated)),
                        ("distinct", number(*distinct)),
                    ]),
                )],
            ),
            Progress::Search(counts) => add("progress", vec![("statistics", statistics(*counts))]),
            Progress::LivenessStarted {
                branches,
                states,
                current_counts,
            } => add(
                "liveness-started",
                vec![
                    ("branches", number(*branches)),
                    ("isComplete", HostValue::Bool(current_counts.is_none())),
                    ("states", number(*states)),
                    (
                        "statistics",
                        statistics(current_counts.unwrap_or(outcome.counts)),
                    ),
                ],
            ),
            Progress::LivenessFinished => add("liveness-finished", vec![]),
            Progress::Warning { code, text } => add(
                "warning",
                vec![
                    ("code", HostValue::Number(f64::from(*code))),
                    ("text", HostValue::text(text)),
                ],
            ),
            Progress::Violation { status, index } => {
                if *index < outcome.violations.len() {
                    add(
                        "violation",
                        vec![
                            ("status", HostValue::text(status)),
                            ("index", HostValue::Number(*index as f64)),
                        ],
                    );
                }
            }
        }
    }
    HostValue::Array(events)
}
