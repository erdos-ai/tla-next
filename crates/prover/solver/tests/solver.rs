//! The back end on a stand-in for a solver, a shell script, and on each solver that is installed.

use prove_decide::{DecideError, Limits, Statistic, Verdict};
use prove_solver::{decide, get_solver, is_installed};

const UNSAT: &str =
    "(set-logic UFNIA)\n(declare-fun p () Bool)\n(assert p)\n(assert (not p))\n(check-sat)\n(exit)";
const SAT: &str = "(set-logic UFNIA)\n(declare-fun p () Bool)\n(assert p)\n(check-sat)\n(exit)";

// The decision of an installed solver, or None, with a note, on a machine without it.
fn decide_installed(prover: &str, text: &str) -> Option<Verdict> {
    if !is_installed(prover) {
        let program = get_solver(prover).expect("a solver").program;
        eprintln!("skipped: {program} isn't installed");
        assert!(matches!(
            decide(prover, text, &Limits::new(f64::INFINITY, None, None)),
            Err(DecideError::Declined(reason)) if reason == format!("{program}, which isn't installed")
        ));
        return None;
    }
    let decision = decide(prover, text, &Limits::new(60_000.0, None, None)).expect("a decision");
    Some(decision.verdict)
}

#[test]
fn cvc4_decides_tlapms_text() {
    if let Some(verdict) = decide_installed("cvc3", UNSAT) {
        assert_eq!(verdict, Verdict::Unsat);
        assert_eq!(decide_installed("cvc3", SAT), Some(Verdict::Sat));
    }
}

#[test]
fn verit_decides_tlapms_text() {
    let uflia = UNSAT.replace("UFNIA", "UFLIA");
    if let Some(verdict) = decide_installed("verit", &uflia) {
        assert_eq!(verdict, Verdict::Unsat);
        assert_eq!(
            decide_installed("verit", &SAT.replace("UFNIA", "UFLIA")),
            Some(Verdict::Sat)
        );
    }
}

// tlapm hands Yices an SMT-LIB text as a file of Yices's own language (`yices -tc` on a `.ys`
// file), which no Yices reads as a proof: the method fails wherever Yices is installed.
#[test]
fn yices_fails_tlapms_text() {
    if let Some(verdict) = decide_installed("yices", UNSAT) {
        assert_ne!(verdict, Verdict::Unsat);
    }
}

#[cfg(unix)]
mod stand_in {
    use std::path::Path;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::time::Instant;

    use super::*;

    // `sh -c <script> sh <file>`: the script reads the file as `$1`.
    fn run_script(script: &str, text: &str, limits: &Limits) -> (Verdict, Vec<String>) {
        let decision = prove_solver::run_program(
            Path::new("/bin/sh"),
            &["-c", script, "sh"],
            ".smt2",
            text,
            limits,
        )
        .expect("a decision");
        let texts = decision
            .statistics
            .iter()
            .map(|(_, statistic)| match statistic {
                Statistic::Text(text) => text.clone(),
                Statistic::Count(count) => count.to_string(),
            })
            .collect();
        (decision.verdict, texts)
    }

    fn unlimited() -> Limits {
        Limits::new(f64::INFINITY, None, None)
    }

    #[test]
    fn the_solver_reads_the_text_from_a_file_with_the_suffix() {
        let (verdict, texts) = run_script(
            "case \"$1\" in *.smt2) cat \"$1\";; esac",
            "unsat",
            &unlimited(),
        );
        assert_eq!(verdict, Verdict::Unsat);
        assert_eq!(texts, ["answered", "unsat", ""]);
    }

    #[test]
    fn the_output_decides_as_tlapm_reads_it() {
        assert_eq!(run_script("echo sat", "", &unlimited()).0, Verdict::Sat);
        assert_eq!(
            run_script("echo unknown", "", &unlimited()).0,
            Verdict::Unknown
        );
        assert_eq!(
            run_script("echo '(error \"no\")'; exit 1", "", &unlimited()),
            (
                Verdict::Unknown,
                vec!["answered".into(), "(error \"no\")\n".into(), String::new()]
            )
        );
        assert_eq!(
            run_script("echo note; echo unsat", "", &unlimited()).0,
            Verdict::Unsat
        );
    }

    #[test]
    fn what_the_solver_writes_to_stderr_is_kept_apart() {
        let (verdict, texts) = run_script("echo warned >&2; echo unsat", "", &unlimited());
        assert_eq!(verdict, Verdict::Unsat);
        assert_eq!(texts, ["answered", "unsat\n", "warned\n"]);
    }

    #[test]
    fn a_solver_past_the_deadline_is_killed() {
        let started = Instant::now();
        let (verdict, texts) = run_script(
            "echo unsat; exec sleep 600",
            "",
            &Limits::new(50.0, None, None),
        );
        assert!(started.elapsed().as_secs() < 60);
        assert_eq!(verdict, Verdict::Unknown);
        assert_eq!(texts[0], "time limit");
    }

    #[test]
    fn a_canceled_decision_kills_the_solver() {
        let canceled = Arc::new(AtomicBool::new(true));
        let cancel = {
            let canceled = canceled.clone();
            Arc::new(move || canceled.load(Ordering::Relaxed))
        };
        let (verdict, texts) = run_script(
            "exec sleep 600",
            "",
            &Limits::new(f64::INFINITY, None, Some(cancel)),
        );
        assert_eq!(verdict, Verdict::Unknown);
        assert_eq!(texts[0], "canceled");
    }
}
