//! `tla-next tlapm` on the fixtures whose output tlapm 9ed0376 recorded (b91fb6c for FactTimes,
//! CaseSplit, FreshOperator, IntPowers, IsabelleMethods, IsaReuse and EnabledLevel):
//! `tests/fixtures/obligations` (what `tlapm -N` writes), and `tests/fixtures/tlapm-cli` (what
//! tlapm writes as it proves, and the theory and fingerprints it writes into its cache). Each run
//! works in a copy of the fixtures, since tlapm keeps its cache in the directory it runs in.

use crate::common;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

use prove_obligations::marshal::{MarshalValue, block, read_marshaled};

/// 2026-11-10 12:00:00 UTC.
const NOW: &str = "1794312000000";

const NOT_NATIVE: &str = "tla-next: not native yet: ";

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures")
}

fn read_recording(directory: &str, name: &str) -> String {
    fs::read_to_string(fixtures().join(directory).join(name)).expect("a recording")
}

fn copy_directory(from: &Path, to: &Path) {
    fs::create_dir_all(to).expect("a directory");
    for entry in fs::read_dir(from).expect("the fixtures") {
        let entry = entry.expect("an entry");
        let target = to.join(entry.file_name());
        if entry.file_type().expect("a type").is_dir() {
            copy_directory(&entry.path(), &target);
        } else {
            fs::copy(entry.path(), target).expect("a copy");
        }
    }
}

// A copy of a directory of fixtures.
fn copy_fixtures(directory: &str) -> PathBuf {
    static COUNT: AtomicUsize = AtomicUsize::new(0);
    let copy = std::env::temp_dir().join(format!(
        "tla-next-tlapm-{}-{}",
        std::process::id(),
        COUNT.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&copy);
    copy_directory(&fixtures().join(directory), &copy);
    copy
}

fn run_in(directory: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .arg("tlapm")
        .args(args)
        .current_dir(directory)
        .env("TLA_NEXT_TEST_NOW", NOW)
        .env("TZ", "UTC")
        .env_remove("TLAPM_CACHE_DIR")
        .output()
        .expect("the binary runs")
}

fn run(directory: &str, args: &[&str]) -> Output {
    run_in(&copy_fixtures(directory), args)
}

fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

// The time each backend took varies from run to run.
fn without_time_used(text: &str) -> String {
    text.lines()
        .map(|line| match line.find("; time-used: ") {
            Some(start) => format!("{}; time-used: <time>", &line[..start]),
            None => line.to_owned(),
        })
        .collect::<Vec<_>>()
        .join("\n")
}

fn header(command: &str) -> String {
    format!(
        "\n\\* TLAPM version 9ed0376\n\\* launched at 2026-11-10 12:00:00 with command line:\n\\* tla-next tlapm {command}\n\n"
    )
}

fn run_real_theorem(goal: &str, by: &str) -> Output {
    let module = format!(
        "---- MODULE M ----\nEXTENDS Reals, TLAPS\nCONSTANT x\nTHEOREM {goal}\nBY {by}\n====\n"
    );
    run_bytes(
        module.as_bytes(),
        &[
            "--strict",
            "--nofp",
            "--threads",
            "1",
            "--toolbox",
            "0",
            "0",
        ],
    )
}

#[test]
fn reports_the_backend_encoding_errors_for_reals() {
    let decimal = "0.25 + 0.25 < 1.0";
    for (goal, method, prover, reason) in [
        (decimal, "SMT", "smt", "Encode.Axioms: Not implemented"),
        (
            decimal,
            "Isa",
            "isabelle",
            "isabelle : unsupported operator real constants",
        ),
        (
            decimal,
            "Zenon",
            "zenon",
            "Zenon: unsupported operator Real number constants",
        ),
        (
            r"x \in Real",
            "SMT",
            "smt",
            "Encode.Standardize: Unexpected builtin 'Real'",
        ),
        (
            "x = Infinity",
            "SMT",
            "smt",
            "Encode.Standardize: Unexpected builtin 'Infinity'",
        ),
        (
            "x / 2 = x",
            "SMT",
            "smt",
            "Type.Synthesize: Unexpected left operand",
        ),
    ] {
        let output = run_real_theorem(goal, method);
        let messages = stderr(&output);
        assert_eq!(
            output.status.code(),
            Some(10),
            "{goal} BY {method}: {messages}"
        );
        assert!(
            messages.contains(&format!("@!!status:failed\n@!!prover:{prover}\n")),
            "{messages}"
        );
        assert!(
            messages.contains(&format!("@!!reason:{reason}\n@!!already:false\n")),
            "{messages}"
        );
    }
}

#[test]
fn continues_after_smt_cannot_encode_a_decimal_assumption() {
    for (method, prover) in [("Zenon", "zenon"), ("Isa", "isabelle")] {
        let output = run_real_theorem(
            "ASSUME x = 1.5 PROVE (x = 1 => 1 = x)",
            &format!("SMT, {method}"),
        );
        let messages = stderr(&output);
        assert!(output.status.success(), "{messages}");
        let (failed, remaining) = messages
            .split_once("@!!reason:Encode.Axioms: Not implemented\n")
            .expect("SMT's encoding error");
        assert!(
            failed.contains("@!!status:failed\n@!!prover:smt\n"),
            "{messages}"
        );
        assert!(
            remaining.contains(&format!("@!!status:proved\n@!!prover:{prover}\n")),
            "{messages}"
        );
    }
}

#[test]
fn proves_with_a_hidden_decimal_assumption() {
    for (method, prover) in [("SMT", "smt"), ("Isa", "isabelle"), ("Zenon", "zenon")] {
        let output = run_real_theorem(
            "ASSUME x = 1.5 PROVE (x = 1 => 1 = x)",
            &format!("ONLY {method}"),
        );
        let messages = stderr(&output);
        assert!(output.status.success(), "{method}: {messages}");
        assert!(
            messages.contains(&format!("@!!status:proved\n@!!prover:{prover}\n")),
            "{messages}"
        );
    }
}

#[test]
fn smt_omits_a_second_order_assumption_with_a_decimal_formula() {
    for (goal, status, exit) in [("x = 1 => 1 = x", "proved", 0), ("x /= x", "failed", 10)] {
        let output = run_real_theorem(
            &format!("ASSUME ASSUME NEW Op(_) PROVE 1.5 PROVE ({goal})"),
            "SMT",
        );
        let messages = stderr(&output);
        assert_eq!(output.status.code(), Some(exit), "{goal}: {messages}");
        assert!(
            messages.contains(&format!("@!!status:{status}\n@!!prover:smt\n")),
            "{goal}: {messages}"
        );
        if status == "failed" {
            assert!(messages.contains("@!!reason:false\n"), "{goal}: {messages}");
        }
    }
}

#[test]
fn selected_logic_controls_verdicts_with_an_omitted_decimal_assumption() {
    for (goal, horn_proves, qf_fd_proves) in [
        ("FALSE", false, false),
        ("TRUE", true, true),
        ("x = x", false, true),
        ("x = y => y = x", false, false),
    ] {
        let source = format!(
            "---- MODULE M ----\nEXTENDS Reals, TLAPS\nCONSTANTS x, y\n\
             THEOREM ASSUME ASSUME NEW Op(_) PROVE 1.5 PROVE {goal}\nBY SMT\n====\n"
        );
        for (logic, proved) in [("HORN", horn_proves), ("QF_FD", qf_fd_proves)] {
            let output = run_bytes(
                source.as_bytes(),
                &[
                    "--strict",
                    "--nofp",
                    "--threads",
                    "1",
                    "--toolbox",
                    "0",
                    "0",
                    "--smt-logic",
                    logic,
                ],
            );
            let messages = stderr(&output);
            let (exit, status) = if proved {
                (0, "proved")
            } else {
                (10, "failed")
            };
            assert_eq!(
                output.status.code(),
                Some(exit),
                "{logic}, {goal}: {messages}"
            );
            assert!(
                messages.contains(&format!("@!!status:{status}\n@!!prover:smt\n")),
                "{logic}, {goal}: {messages}"
            );
            if !proved {
                assert!(
                    messages.contains("@!!reason:false\n"),
                    "{logic}, {goal}: {messages}"
                );
            }
        }
    }
}

#[test]
fn proves_with_the_selected_smt_logic() {
    let directory = copy_fixtures("tlapm-methods");
    fs::write(
        directory.join("Cup.tla"),
        "---- MODULE Cup ----\nEXTENDS TLAPS\nCONSTANTS x, S, T\n\
         THEOREM x \\in S => x \\in S \\cup T\nBY SMT\n====\n",
    )
    .unwrap();
    fs::write(
        directory.join("Square.tla"),
        "---- MODULE Square ----\nEXTENDS TLAPS, Integers\nCONSTANT x\n\
         THEOREM x \\in Int => x * x >= 0\nBY SMT\n====\n",
    )
    .unwrap();
    fs::write(
        directory.join("Projection.tla"),
        "---- MODULE Projection ----\nEXTENDS TLAPS\nCONSTANT S\n\
         THEOREM [x, y \\in S |-> x] = S \\/ TRUE\nBY SMT\n====\n",
    )
    .unwrap();
    // Z3 drops the quantified union axioms in QF_UF, changing the verdict on the same theorem.
    for (logic, module, status, warning_line) in [
        ("UF", "Cup.tla", "proved", None),
        ("AUFLIA", "Cup.tla", "proved", None),
        ("AUFLIA", "Projection.tla", "proved", None),
        ("AUFLIA", "Square.tla", "failed", None),
        ("AUFLIRA", "Cup.tla", "proved", None),
        ("AUFNIRA", "Square.tla", "proved", None),
        ("UFLRA", "Cup.tla", "proved", None),
        ("BOGUS", "Cup.tla", "proved", Some(11)),
        ("BOGUS", "Square.tla", "proved", Some(8)),
        ("UFLIA", "Square.tla", "proved", None),
        ("QF_UF", "Cup.tla", "failed", None),
    ] {
        let output = run_in(
            &directory,
            &[
                "--toolbox",
                "0",
                "0",
                "--threads",
                "1",
                "--nofp",
                "--smt-logic",
                logic,
                module,
            ],
        );
        let messages = stderr(&output);
        let printed = stdout(&output);
        let warning = printed
            .lines()
            .find(|line| line.starts_with("; ignoring unsupported logic"));
        let expected = warning_line
            .map(|line| format!("; ignoring unsupported logic {logic} line: {line} position: 0"));
        assert_eq!(warning, expected.as_deref(), "{logic}: {module}");
        if logic == "QF_UF" {
            assert!(messages.contains("@!!reason:false\n@!!already:false\n@!!obl:\nASSUME"));
        }
        if logic == "AUFLIA" && module == "Square.tla" {
            assert_eq!(
                without_time_used(&messages),
                without_time_used(&read_recording("tlapm-cli", "Square.toolbox"))
            );
        }
        assert_eq!(output.status.code(), Some(0), "{logic}: {messages}");
        assert!(
            messages.contains(&format!("@!!status:{status}\n@!!prover:smt\n")),
            "{logic}: {messages}"
        );
    }
    let output = run_in(
        &directory,
        &[
            "--nofp",
            "--strict",
            "--threads",
            "1",
            "--smt-logic",
            "AUFLIA",
            "Square.tla",
        ],
    );
    assert_eq!(output.status.code(), Some(10));
    assert_eq!(
        stderr(&output),
        read_recording("tlapm-cli", "Square.strict")
    );
}

#[test]
fn reports_the_failed_uflra_obligation_after_parser_errors() {
    let output = run(
        "tlapm-cli",
        &[
            "--toolbox",
            "0",
            "0",
            "--threads",
            "1",
            "--nofp",
            "--smt-logic",
            "UFLRA",
            "Empty.tla",
        ],
    );
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(
        without_time_used(&stderr(&output)),
        without_time_used(&read_recording("tlapm-cli", "Empty.toolbox")),
    );
}

#[test]
fn reports_the_requested_smt_limit_after_the_scheduler_waits() {
    for (limit, method) in [(0, ""), (1, "@!!meth:time-limit: 1\n")] {
        let source = format!(
            "---- MODULE Square ----\nEXTENDS TLAPS, Integers\nCONSTANT x\n\
             THEOREM x \\in Int => x * x >= 0\nBY SMTT({limit})\n====\n"
        );
        let directory = write_files(&[("Square.tla", &source)]);
        let output = run_in(
            &directory,
            &[
                "--toolbox",
                "0",
                "0",
                "--threads",
                "1",
                "--nofp",
                "--smt-logic",
                "AUFLIA",
                "Square.tla",
            ],
        );
        let messages = stderr(&output);
        assert_eq!(output.status.code(), Some(0), "{messages}");
        assert!(
            messages.contains(&format!(
                "@!!status:being proved\n@!!prover:smt\n{method}@!!obl:\n"
            )),
            "{messages}"
        );
        assert_eq!(messages.matches("@!!status:being proved\n").count(), 1);
        assert!(messages.contains("@!!reason:timeout\n"), "{messages}");
    }
}

#[test]
fn reports_smt_operator_arguments_and_fact_references() {
    for module in ["SmtOperators", "SmtFact", "SmtShift"] {
        let output = run(
            "tlapm-cli",
            &[
                "--toolbox",
                "0",
                "0",
                "--threads",
                "1",
                "--nofp",
                &format!("{module}.tla"),
            ],
        );
        assert_eq!(output.status.code(), Some(0), "{module}");
        assert_eq!(
            without_time_used(&stderr(&output)),
            without_time_used(&read_recording("tlapm-cli", &format!("{module}.toolbox"))),
            "{module}"
        );
    }
}

#[test]
fn reports_the_omission_of_a_second_order_goal() {
    let output = run(
        "tlapm-cli",
        &[
            "--strict",
            "--threads",
            "1",
            "--nofp",
            "SmtOperatorGoal.tla",
        ],
    );
    assert_eq!(output.status.code(), Some(10));
    assert_eq!(
        stderr(&output),
        read_recording("tlapm-cli", "SmtOperatorGoal.strict")
    );
}

#[test]
fn reports_the_failure_of_a_nested_operator_assumption() {
    let directory = copy_fixtures("tlapm-cli");
    let output = run_in(
        &directory,
        &["--strict", "--threads", "1", "--nofp", "SmtNested.tla"],
    );
    assert_eq!(output.status.code(), Some(10));
    assert_eq!(
        stderr(&output),
        read_recording("tlapm-cli", "SmtNested.strict")
    );

    let output = run_in(
        &directory,
        &["--toolbox", "0", "0", "--threads", "1", "SmtNested.tla"],
    );
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(
        stderr(&output),
        read_recording("tlapm-cli", "SmtNested.reused")
    );

    let directory = copy_fixtures("tlapm-cli");
    let output = run_in(
        &directory,
        &[
            "--toolbox",
            "0",
            "0",
            "--threads",
            "1",
            "--nofp",
            "SmtNested.tla",
        ],
    );
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(stdout(&output), "");
    assert_eq!(
        stderr(&output),
        format!("{NOT_NATIVE}the backtrace tlapm prints for an unexpected SMT backend exception\n")
    );
    assert!(!directory.join(".tlacache").exists());
}

#[test]
fn declines_the_level_errors_for_an_applied_constant_and_a_bare_at() {
    for (goal, exception) in [
        ("c(1)", "Failure(\"Expr.Levels: ARITY\")"),
        ("@", "an assertion failure in Expr.Levels"),
    ] {
        let module =
            format!("---- MODULE M ----\nEXTENDS TLAPS\nCONSTANT c\nTHEOREM {goal} BY SMT\n====\n");
        let directory = write_files(&[("M.tla", &module)]);
        let output = run_in(&directory, &["M.tla"]);
        assert_eq!(output.status.code(), Some(1));
        assert_eq!(stdout(&output), "");
        assert_eq!(
            stderr(&output),
            format!("{NOT_NATIVE}the backtrace tlapm prints as it ends with {exception}\n")
        );
        assert!(!directory.join(".tlacache").exists());
    }
}

#[test]
fn prints_the_obligations_tlapm_prints() {
    let cases: [(&[&str], &str); 11] = [
        (
            &["-N", "--toolbox", "0", "0", "--printallobs", "Proofs.tla"],
            "Proofs.toolbox",
        ),
        // The suppression pragma before BY, OBVIOUS, USE and WITNESS (Proof.Parser's suppress):
        // the obligations are made but not emitted, a WITNESS's side conditions aren't made, and
        // a module-level USE emits its obligation from the pragma on.
        (
            &[
                "-N",
                "--toolbox",
                "0",
                "0",
                "--printallobs",
                "Suppressed.tla",
            ],
            "Suppressed.toolbox",
        ),
        (
            &[
                "-N",
                "--toolbox",
                "0",
                "0",
                "--printallobs",
                "SuppressedComments.tla",
            ],
            "SuppressedComments.toolbox",
        ),
        // A method pragma a definition or a proof owns (defn's read_new_method, Proof.Parser's
        // read_method) is no suppression of the HIDE or USE after it.
        (
            &[
                "-N",
                "--toolbox",
                "0",
                "0",
                "--printallobs",
                "OwnedPragma.tla",
            ],
            "OwnedPragma.toolbox",
        ),
        (&["-N", "--toolbox", "0", "0", "Omit.tla"], "Omit.toolbox"),
        (
            &["-N", "--toolbox", "6", "7", "Omit.tla"],
            "Omit-6-7.toolbox",
        ),
        (
            &["-N", "--toolbox", "0", "0", "--printallobs", "Renamed.tla"],
            "Renamed.toolbox",
        ),
        (
            &["-N", "--toolbox", "0", "0", "--printallobs", "Warnings.tla"],
            "Warnings.toolbox",
        ),
        (
            &[
                "-N",
                "--toolbox",
                "0",
                "0",
                "--printallobs",
                "InstanceFairness.tla",
            ],
            "InstanceFairness.toolbox",
        ),
        (
            &["-N", "--toolbox", "0", "0", "--printallobs", "Take.tla"],
            "Take.toolbox",
        ),
        (
            &["-N", "--toolbox", "0", "0", "--printallobs", "Primes.tla"],
            "Primes.toolbox",
        ),
    ];
    for (args, recording) in cases {
        let output = run("obligations", args);
        assert_eq!(output.status.code(), Some(0), "{recording}");
        // Where tlapm's stdout is recorded, what follows its header, as the port prints it after
        // its own.
        let printed = recording.replace(".toolbox", ".stdout");
        let rest = match fs::read_to_string(fixtures().join("obligations").join(&printed)) {
            Ok(text) => text.splitn(6, '\n').nth(5).unwrap_or_default().to_owned(),
            Err(_) => String::new(),
        };
        assert_eq!(
            stdout(&output),
            header(&args.join(" ")) + &rest,
            "{recording}"
        );
        assert_eq!(
            stderr(&output),
            read_recording("obligations", recording),
            "{recording}"
        );
    }
}

#[test]
fn reports_incomplete_proofs_and_empty_targets_under_strict() {
    let cases: [(&[&str], &str, i32); 2] = [
        (
            &["-N", "--strict", "Incomplete.tla"],
            "Incomplete.strict",
            11,
        ),
        (
            &["-N", "--strict", "--line", "2", "Proofs.tla"],
            "Proofs-2.strict",
            12,
        ),
    ];
    for (args, recording, status) in cases {
        let output = run("obligations", args);
        assert_eq!(output.status.code(), Some(status), "{recording}");
        assert_eq!(
            stderr(&output),
            read_recording("obligations", recording),
            "{recording}"
        );
    }
}

#[test]
fn prints_the_notes_and_the_summary_tlapm_prints() {
    let output = run("obligations", &["-N", "Notes.tla"]);
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(
        stdout(&output),
        read_recording("obligations", "Notes.stdout")
    );
    assert_eq!(
        stderr(&output),
        read_recording("obligations", "Notes.stderr")
    );
    let output = run("obligations", &["--summary", "Incomplete.tla"]);
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(
        stdout(&output),
        read_recording("obligations", "Incomplete.summary")
    );
    assert_eq!(stderr(&output), "");
    // The summary counts the suppressed obligations, which Proof.Gen.obligate made.
    for module in ["Suppressed", "SuppressedComments", "OwnedPragma"] {
        let output = run("obligations", &["--summary", &format!("{module}.tla")]);
        assert_eq!(output.status.code(), Some(0));
        assert_eq!(
            stdout(&output),
            read_recording("obligations", &format!("{module}.summary"))
        );
        assert_eq!(stderr(&output), "");
    }
    let output = run("obligations", &["-N", "Proofs.tla"]);
    assert_eq!(
        (stdout(&output), stderr(&output)),
        (String::new(), String::new())
    );
}

// tlapm ends with the backtrace of where it raised the error, which the recordings leave out.
#[test]
fn declines_an_error_tlapm_ends_with() {
    for name in [
        "Declaration",
        "Hide",
        "HideStep",
        "Label",
        "NotFound",
        "Recursive",
        "Tab",
        "Unexpected",
    ] {
        let recording = read_recording("obligation-errors", &format!("{name}.stderr"));
        let exception = recording
            .lines()
            .find_map(|line| line.strip_prefix(" tlapm ending abnormally with "))
            .expect("the error tlapm ends with");
        let output = run("obligation-errors", &["-N", &format!("{name}.tla")]);
        assert_eq!(output.status.code(), Some(1), "{name}");
        assert_eq!(stdout(&output), "", "{name}");
        assert_eq!(
            stderr(&output),
            format!("{NOT_NATIVE}the backtrace tlapm prints as it ends with {exception}\n"),
            "{name}"
        );
    }
}

#[cfg(unix)]
#[test]
fn declines_a_writable_recheck_log_when_isabelle_timings_are_unavailable() {
    let dir = copy_fixtures("obligations");
    let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .args(["tlapm", "-C", "--threads", "1", "Proofs.tla"])
        .env("PATH", &dir)
        .current_dir(&dir)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(stdout(&output), "");
    assert_eq!(
        stderr(&output),
        format!("{NOT_NATIVE}the tlapm option -C\n")
    );
    assert!(!dir.join(".tlacache").exists());
}

#[test]
fn rechecks_completed_theories_and_preserves_the_strict_status() {
    let trace = "(* Isabelle parsing \".tlacache/Check.tlaps/Check.thy\" ... done *)\n(* Obligation checking trace follows. *)\n(* *)\n";
    let feedback = "Checking the proofs with Isabelle. This may take a long time.\nProof checking done. No errors found.\n";
    for (theorem, strict, status, reached) in [
        ("THEOREM TRUE OBVIOUS", false, 0, true),
        ("THEOREM FALSE BY SMT", true, 10, true),
        ("THEOREM FALSE BY SMT", false, 3, false),
        ("THEOREM TRUE OMITTED", true, 11, true),
    ] {
        let source = format!("---- MODULE Check ----\nEXTENDS TLAPS\n{theorem}\n====\n");
        let mut args = vec!["--threads", "1", "Check"];
        if strict {
            args.push("--strict");
        }
        let plain = write_files(&[("Check.tla", &source)]);
        let expected = run_in(&plain, &args);
        let dir = write_files(&[("Check.tla", &source)]);
        fs::create_dir_all(dir.join(".tlacache/Check.tlaps/isabelle.log")).unwrap();
        args.push("-C");
        let output = run_in(&dir, &args);
        assert_eq!(output.status.code(), Some(status), "{}", stderr(&output));
        assert_eq!(
            stdout(&output),
            stdout(&expected) + if reached { trace } else { "" }
        );
        assert_eq!(
            stderr(&output),
            stderr(&expected) + if reached { feedback } else { "" }
        );
    }
}

#[cfg(unix)]
#[test]
fn rechecks_the_missing_theory_under_no_proving() {
    let dir = write_files(&[("NoProof.tla", "---- MODULE NoProof ----\n====\n")]);
    let output = run_in(&dir, &["-N", "-C", "NoProof"]);
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(
        stdout(&output),
        "(* Isabelle parsing \".tlacache/NoProof.tlaps/NoProof.thy\" ...*)\n"
    );
    assert_eq!(
        stderr(&output),
        "Checking the proofs with Isabelle. This may take a long time.\nProof checking done. No errors found.\nWarning: Isabelle/TLA+ returned non-zero exit code\n"
    );
    let log = fs::read_to_string(dir.join(".tlacache/NoProof.tlaps/isabelle.log")).unwrap();
    let (command, contents) = log.split_once('\n').unwrap();
    assert!(command.starts_with("% file='.tlacache/NoProof.tlaps/NoProof'; file_ml='\".tlacache/NoProof.tlaps/NoProof\"'; PATH="));
    assert_eq!(
        contents,
        format!(
            "Poly/ML 5.9.1 Release\n\nval it = (): unit\n\n*** No such file: \"{}/.tlacache/NoProof.tlaps/NoProof.thy\"\n\n*** The error(s) above occurred for theory \"Draft.NoProof\"\n\nException- TOPLEVEL_ERROR raised\n\n",
            dir.canonicalize().unwrap().display()
        )
    );
}

#[test]
fn declines_what_it_cant_do_as_tlapm_does() {
    let cases: &[(&[&str], &str)] = &[
        // tlapm's parser reads a pragma before OBVIOUS as tokens, so `sup(* c *)press` isn't
        // `suppress`: tlapm b91fb6c fails to parse the module (`Unexpected identifier press` at
        // the pragma, `Could not parse "./SplitPragma.tla" successfully.`, its backtrace, exit
        // 3), which the port doesn't word.
        (
            &[
                "-N",
                "--toolbox",
                "0",
                "0",
                "--printallobs",
                "SplitPragma.tla",
            ],
            "TlaUnsupportedError: a pragma before a proof or a USE that isn't a suppression",
        ),
    ];
    for (args, reason) in cases {
        let output = run("obligations", args);
        assert_eq!(output.status.code(), Some(1), "{reason}");
        assert_eq!(stderr(&output), format!("{NOT_NATIVE}{reason}\n"));
    }
    let output = run("obligations", &["--version"]);
    assert_eq!(
        (output.status.code(), stdout(&output)),
        (Some(0), "9ed0376\n".to_owned())
    );
}

const TLAPM_OPTIONS: &str = include_str!("../../../tla-next-check/src/tlapm/options.txt");

#[test]
fn reports_argument_errors_with_the_upstream_usage_and_exit_code() {
    let usage = format!("Usage: tlapm <options> FILE ...\noptions are:\n{TLAPM_OPTIONS}");
    let cases: &[(&[&str], &str)] = &[
        (&["--unknown", "--version"], "unknown option '--unknown'"),
        (&["-"], "unknown option '-'"),
        (&["--", "--version"], "unknown option '--'"),
        (&["A", "-I"], "option '-I' needs an argument"),
        (&["--toolbox", "3"], "option '--toolbox' needs an argument"),
        (
            &["--toolbox", "bad"],
            "wrong argument 'bad'; option '--toolbox' expects an integer",
        ),
        (
            &["--nofpl", "1", "--version"],
            "wrong argument '--version'; option '--nofpl' expects an integer",
        ),
        (
            &["--toolbox=0", "0"],
            "wrong argument '0'; option '--toolbox=0' expects no argument",
        ),
        (
            &["--help=x"],
            "wrong argument 'x'; option '--help=x' expects no argument",
        ),
        (
            &["--line=1.0"],
            "wrong argument '1.0'; option '--line=1.0' expects an integer",
        ),
        (
            &["--line", "9999999999999999999"],
            "wrong argument '9999999999999999999'; option '--line' expects an integer",
        ),
        (
            &["--threads", "-1", "--version"],
            "--threads requires a positive argument",
        ),
        (
            &["-N", "--threads", "0x7fffffffffffffff", "Proofs.tla"],
            "--threads requires a positive argument",
        ),
        (
            &["--stretch", "x"],
            "wrong argument 'x'; option '--stretch' expects a float",
        ),
        (
            &["--stretch", "nan(in!valid)"],
            "wrong argument 'nan(in!valid)'; option '--stretch' expects a float",
        ),
        (&["--parser", "alt"], "--parser: alt"),
        (&["--method", "bad"], "--method: unknown method \"bad\""),
        (
            &["--method", "smt:five"],
            "--method: bad timeout specification: not a number",
        ),
        (&["--module-jar"], "option '--module-jar' needs an argument"),
        (
            &["--erasefp", "absent", "unknown"],
            "File absent does not exist.",
        ),
    ];
    let directory = copy_fixtures("obligations");
    for (args, diagnostic) in cases {
        let output = run_in(&directory, args);
        assert_eq!(output.status.code(), Some(2), "{args:?}");
        assert_eq!(stdout(&output), "", "{args:?}");
        assert_eq!(
            stderr(&output),
            format!("tlapm: {diagnostic}.\n{usage}\n"),
            "{args:?}"
        );
    }
    for args in [&["--help"][..], &["-help", "--unknown"][..]] {
        let output = run_in(&directory, args);
        assert_eq!(
            (output.status.code(), stdout(&output), stderr(&output)),
            (Some(0), String::new(), usage.clone())
        );
    }
    let missing = run_in(&directory, &["-N"]);
    assert_eq!(missing.status.code(), Some(2));
    assert_eq!(
        stderr(&missing),
        format!("Need at least one module file.\n\n{usage}")
    );
    let stdin = run_in(&directory, &["--stdin", "A", "B"]);
    assert_eq!(stdin.status.code(), Some(2));
    assert_eq!(
        stderr(&stdin),
        format!(
            "Exactly 1 module has to be specified if TLAPM is invoked withthe --stdin option.\n{TLAPM_OPTIONS}"
        )
    );
}

#[test]
fn requires_one_module_for_the_sany_parser_before_opening_files() {
    let dir = copy_fixtures("obligations");
    let output = run_in(&dir, &["--parser=sAnY", "NotHere", "NorHere"]);
    assert_eq!(output.status.code(), Some(3));
    assert_eq!(stdout(&output), "");
    assert_eq!(
        stderr(&output),
        concat!(
            " tlapm ending abnormally with Failure(\"When using SANY parser backend, exactly one input file must be provided.\")\n",
            "Raised at Stdlib.failwith in file \"stdlib.ml\", line 29, characters 17-33\n",
            "Called from Tlapm_lib.init in file \"src/tlapm_lib.ml\", line 659, characters 8-59\n\n"
        )
    );
    assert!(!dir.join(".tlacache").exists());
}

#[test]
fn skips_solver_debug_flags_when_the_backends_are_disabled() {
    let dir = copy_fixtures("obligations");
    let flags = "oldsmt,tempfiles,abstract1,abstract2,disable_arithmetic,no_smt_set_extensionality,rw,rw+,rwsetext,smarter_types,types0,types1,types2,verbose0,verbose1,verbose2,verbose3,verbose4";
    for option in ["-N", "--summary"] {
        let expected = run_in(&dir, &[option, "Proofs.tla"]);
        let output = run_in(&dir, &["--debug", flags, option, "Proofs.tla"]);
        assert_eq!(output.status.code(), Some(0));
        assert_eq!(stdout(&output), stdout(&expected));
        assert_eq!(stderr(&output), stderr(&expected));
    }
    let legacy = "abstract1,abstract2,notypes,types0,types1,types2,verbose0,verbose1,verbose2,verbose3,verbose4";
    let plain = run("obligations", &["--threads", "1", "Proofs.tla"]);
    let output = run(
        "obligations",
        &["--threads", "1", "--debug", legacy, "Proofs.tla"],
    );
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(stdout(&output), stdout(&plain));
    assert_eq!(stderr(&output), stderr(&plain));
    for option in ["-C", "--timing"] {
        let output = run_in(&dir, &[option, "Missing.tla"]);
        assert_eq!(output.status.code(), Some(3));
        assert_eq!(stdout(&output), "");
        assert_eq!(
            stderr(&output),
            read_recording("obligation-errors", "Missing.stderr")
        );
    }
}

#[test]
fn stops_at_the_first_action_that_exits_and_preserves_prior_warnings() {
    let directory = copy_fixtures("obligations");
    let out = run_in(
        &directory,
        &[
            "-d",
            "--not-an-option",
            "--fpdir=old",
            "--fast-isabelle",
            "--isaprove",
            "--paranoid",
            "--method=fail:.1",
            "--stretch=0x1p0",
            "--version",
            "--threads",
            "-1",
        ],
    );
    assert_eq!(
        (out.status.code(), stdout(&out)),
        (Some(0), "9ed0376\n".into())
    );
    assert_eq!(
        stderr(&out),
        [
            "-d",
            "--fpdir",
            "--fast-isabelle",
            "--isaprove",
            "--paranoid"
        ]
        .map(|flag| format!("Warning: {flag} is deprecated (ignored)\n"))
        .concat()
    );
    let out = run_in(&directory, &["--method=help", "--bad"]);
    assert_eq!(out.status.code(), Some(0));
    assert_eq!(
        stdout(&out),
        include_str!("../../../tla-next-check/src/tlapm/methods.txt")
    );
    assert_eq!(stderr(&out), "");
    let out = run_in(
        &directory,
        &[
            "--parser=TLapM",
            "--module-jar",
            "missing.jar",
            "--method=fail",
            "--noflatten",
            "--nonormal",
            "-N",
            "Omit.tla",
        ],
    );
    let expected = run_in(&directory, &["-N", "Omit.tla"]);
    assert_eq!(
        (out.status.code(), stdout(&out), stderr(&out)),
        (expected.status.code(), stdout(&expected), stderr(&expected))
    );
}

#[test]
fn reports_an_empty_include_directory_before_reading_modules() {
    let expected = concat!(
        " tlapm ending abnormally with Invalid_argument(\"index out of bounds\")\n",
        "Raised by primitive operation at Tlapm_lib__Params.add_search_dir in file \"src/params.ml\", line 307, characters 7-14\n",
        "Called from Stdlib__Arg.parse_and_expand_argv_dynamic_aux.treat_action in file \"arg.ml\", line 194, characters 12-17\n",
        "Called from Stdlib__Arg.parse_and_expand_argv_dynamic_aux in file \"arg.ml\", line 266, characters 8-27\n",
        "Called from Tlapm_lib__Tlapm_args.parse_args in file \"src/tlapm_args.ml\", lines 64-65, characters 4-68\n",
        "Called from Tlapm_lib__Tlapm_args.init in file \"src/tlapm_args.ml\", line 267, characters 2-67\n",
        "Called from Tlapm_lib.init in file \"src/tlapm_lib.ml\", line 659, characters 13-59\n\n",
    );
    let directory = copy_fixtures("obligations");
    let output = run_in(&directory, &["Missing.tla", "-I", "", "--version"]);
    assert_eq!(
        (output.status.code(), stdout(&output), stderr(&output)),
        (Some(3), String::new(), expected.to_owned())
    );
    assert!(!directory.join(".tlacache").exists());
}

#[test]
fn overrides_default_methods_and_stretches_even_an_explicit_method() {
    let source = "---- MODULE M ----\nEXTENDS TLAPS\nCONSTANT x\nTHEOREM x = 0 OBVIOUS\nTHEOREM 1 = 1 BY Z3\n====\n";
    let directory = write_files(&[("M.tla", source)]);
    let run = |args: &[&str]| {
        run_in(
            &directory,
            &[
                &["--threads", "1", "--toolbox-vsn", "2", "--nofp"][..],
                args,
                &["M.tla"],
            ]
            .concat(),
        )
    };
    let output = run(&[
        "--method=fail,fail",
        "--solver=custom",
        "--debug",
        "unused,rep,rep,-rep,-rep",
    ]);
    assert_eq!(output.status.code(), Some(0));
    let output = stderr(&output);
    assert!(output.contains("@!!id:1\n@!!provers:fail\n"));
    assert!(output.contains("@!!id:2\n@!!provers:z3\n"));
    assert!(output.contains("@!!prover:fail\n@!!meth:time-limit: inf\n"));
    let output = run(&["--method=z3:3.25", "--stretch=0.5", "--noflatten"]);
    assert_eq!(output.status.code(), Some(0));
    let output = stderr(&output);
    assert!(output.contains("@!!id:1\n@!!provers:z3\n"));
    assert!(output.contains("@!!meth:time-limit: 1.625; time-used: "));
    assert!(output.contains("@!!meth:time-limit: 2.5; time-used: "));
}

#[test]
fn declines_a_custom_solver_only_when_it_would_be_launched() {
    let source = "---- MODULE M ----\nCONSTANT x\nTHEOREM x = 0 OBVIOUS\n====\n";
    let directory = write_files(&[("M.tla", source)]);
    let output = run_in(
        &directory,
        &["--threads=1", "--solver=custom", "--method=smt", "M.tla"],
    );
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(stdout(&output), "");
    assert_eq!(
        stderr(&output),
        format!("{NOT_NATIVE}the custom SMT command passed to --solver\n")
    );
    assert!(!directory.join(".tlacache").exists());
}

#[test]
fn prints_normalized_toolbox_obligations_with_nonormal() {
    let source = "---- MODULE M ----\nCONSTANT x\nTHEOREM x = 0 OBVIOUS\n====\n";
    let run = |extra: &[&str]| {
        let directory = write_files(&[("M.tla", source)]);
        let mut args = vec![
            "--threads=1",
            "--toolbox",
            "0",
            "0",
            "--method=fail",
            "--printallobs",
        ];
        args.extend_from_slice(extra);
        args.push("M.tla");
        let output = run_in(&directory, &args);
        assert_eq!(output.status.code(), Some(0));
        assert_eq!(
            stdout(&output),
            header(&args.join(" "))
                + "(* created new \".tlacache/M.tlaps/M.thy\" *)\n(* fingerprints written in \".tlacache/M.tlaps/fingerprints\" *)\n"
        );
        assert!(directory.join(".tlacache/M.tlaps/fingerprints").is_file());
        stderr(&output)
    };
    let messages = run(&["--nonormal"]);
    assert_eq!(messages, run(&[]));
    assert!(messages.contains("@!!status:normalized\n@!!meth:time-limit: inf\n@!!obl:ASSUME NEW CONSTANT x\nPROVE  x = 0\n\n@!!END"));
}

#[cfg(unix)]
#[test]
fn reports_the_installation_and_available_backends_for_config() {
    use std::os::unix::fs::PermissionsExt;
    let dir = write_files(&[
        ("decoy/tlapm", ""),
        ("lib/tlapm/stdlib/TLAPS.tla", ""),
        (
            "lib/tlapm/backends/bin/zenon",
            "#!/bin/sh\necho 'zenon version 0.8.4 [a268] 2017-11-14'\n",
        ),
    ])
    .canonicalize()
    .unwrap();
    let bin = dir.join("bin");
    install_script(&bin.join("tlapm"), "#!/bin/sh\n");
    let path = std::env::join_paths([dir.join("decoy"), bin.clone()]).unwrap();
    let backend = dir.join("lib/tlapm/backends");
    fs::set_permissions(backend.join("bin/zenon"), fs::Permissions::from_mode(0o755)).unwrap();
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_tla-next"))
            .arg("tlapm")
            .args(["--threads", "7", "--solver=custom", "-I", "one"])
            .args(args)
            .env("PATH", &path)
            .env("TLAPM_NORMALIZE", "no")
            .env_remove("TLAPM_FLATTEN")
            .output()
            .unwrap()
    };
    let config = run(&["--config"]);
    let search = format!("{}/bin:{}", backend.display(), path.to_string_lossy());
    let missing = |name: &str| format!("Executable \"{name}\" not found in this PATH:\n{search}\n");
    let poly = format!(
        "Executable \"{}/Isabelle-install/poly/poly\" not found.",
        backend.display()
    );
    let other = [
        "cvc4",
        "yices",
        "z3",
        "veriT",
        "SPASS",
        "zipperposition",
        "ls4",
    ]
    .map(missing);
    assert_eq!(config.status.code(), Some(0));
    assert_eq!(stderr(&config), format!("{poly}{}", other.concat()));
    let library = dir.join("lib/tlapm/stdlib");
    let expected = [
        "-------------------- tlapm configuration --------------------".to_owned(),
        "version == \"9ed0376\"".into(),
        "built_with == \"OCaml 5.5.2\"".into(),
        format!("tlapm_executable == \"{}/tlapm\"", bin.display()),
        "max_threads == 7".into(),
        format!("library_path == \"{}\"", library.display()),
        format!(
            "search_path == << \"one\"\n                , \"{}\" >>",
            library.display()
        ),
        poly,
        format!(r#"zenon == "PATH='{search}'; zenon -p0 -x tla -oisar -max-time 1d \"$file\"""#),
        "zenon version == \"zenon version 0.8.4 [a268] 2017-11-14\"".into(),
        other[..4].join("\n"),
        "SMT == \"custom\"".into(),
        other[4..].join("\n"),
        "flatten_obligations == TRUE".into(),
        "normalize == FALSE".into(),
        "=============================================================\n".into(),
    ]
    .join("\n");
    assert_eq!(stdout(&config), expected);
    for (args, status) in [
        (&[][..], 2),
        (&["--stdin", "one.tla", "two.tla"][..], 2),
        (&["Absent.tla"][..], 3),
    ] {
        let mut verbose = vec!["-v"];
        verbose.extend_from_slice(args);
        let output = run(&verbose);
        assert_eq!(output.status.code(), Some(status));
        assert_eq!(stdout(&output), expected);
        assert_eq!(stderr(&output), stderr(&config) + &stderr(&run(args)));
    }
    let decoy = dir.join("decoy/tlapm");
    fs::set_permissions(&decoy, fs::Permissions::from_mode(0o601)).unwrap();
    let executable = Command::new("/bin/sh")
        .args(["-c", "test -x \"$1\"", "sh"])
        .arg(decoy)
        .status()
        .unwrap();
    if !executable.success() {
        let output = run(&["--config"]);
        assert_eq!(output.stdout, config.stdout);
        assert_eq!(output.stderr, config.stderr);
    }
}

#[cfg(unix)]
#[test]
fn prints_the_scheduler_exception_with_its_toolbox_configuration() {
    let source = "---- MODULE M ----\nCONSTANT x\nTHEOREM x = 0 OBVIOUS\n====\n";
    for (threads, line) in [("0", 114), ("100", 115)] {
        let dir = write_files(&[("M.tla", source)]);
        let args = ["--threads", threads, "--toolbox", "0", "0", "M.tla"];
        let result = run_in(&dir, &args);
        assert_eq!(result.status.code(), Some(3));
        assert_eq!(stdout(&result), header(&args.join(" ")));
        let err = stderr(&result);
        let (announcements, report) = err.split_once(" tlapm ending abnormally with ").unwrap();
        assert_eq!(
            announcements,
            "@!!BEGIN\n@!!type:obligation\n@!!id:1\n@!!loc:3:15:3:22\n@!!status:to be proved\n@!!END\n\n@!!BEGIN\n@!!type:obligationsnumber\n@!!count:1\n@!!END\n\n"
        );
        let (trace, toolbox) = report.split_once("\n@!!BEGIN\n@!!type:error\n").unwrap();
        assert!(trace.starts_with(&format!(
            "File \"src/backend/schedule.ml\", line {line}, characters 2-8: Assertion failed\n"
        )));
        assert!(toolbox.contains(&format!("\n\n\n {trace}\nversion == \"9ed0376\"\n")));
        assert!(toolbox.contains(&format!("\nmax_threads == {threads}\n")));
        assert!(dir.join(".tlacache/M.tlaps/fingerprints").is_file());
    }
}

#[cfg(unix)]
#[test]
fn prints_where_and_uses_the_preceding_options_in_a_toolbox_argument_failure() {
    let directory = write_files(&[("bin/tlapm", ""), ("lib/tlapm/stdlib/TLAPS.tla", "")]);
    let base = directory.canonicalize().unwrap();
    let bin = base.join("bin");
    install_script(&bin.join("tlapm"), "#!/bin/sh\n");
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_tla-next"))
            .arg("tlapm")
            .args(args)
            .env("PATH", &bin)
            .env("TLAPM_NORMALIZE", "no")
            .output()
            .unwrap()
    };
    let output = run(&["--where", "--unknown"]);
    let library = format!("{}/lib/tlapm/stdlib", base.to_string_lossy());
    assert_eq!(
        (output.status.code(), stdout(&output), stderr(&output)),
        (Some(0), format!("{library}\n"), String::new())
    );
    let output = run(&[
        "--threads=2",
        "--toolbox-vsn=2",
        "-I",
        "one",
        "-I",
        "two",
        "-I",
        "one",
        "--noflatten",
        "-I",
        "",
        "--threads=3",
    ]);
    assert_eq!(output.status.code(), Some(3));
    assert!(stdout(&output).is_empty());
    let expected = format!(
        "max_threads == 2\nlibrary_path == \"{library}\"\nsearch_path == << \"one\"\n                , \"two\"\n                , \"{library}\" >>\nflatten_obligations == FALSE\nnormalize == FALSE\n@!!END\n\n"
    );
    assert!(stderr(&output).ends_with(&expected), "{}", stderr(&output));
}

// int_of_string reads 0x, 0o and 0b numbers, and _ between digits.
#[test]
fn reads_an_integer_as_tlapm_does() {
    let expected = run("obligations", &["-N", "--toolbox", "6", "7", "Omit.tla"]);
    let output = run(
        "obligations",
        &["-N", "--toolbox", "0x6", "0b111", "Omit.tla"],
    );
    assert_eq!(stderr(&output), stderr(&expected));
    assert_eq!(
        stderr(&output),
        read_recording("obligations", "Omit-6-7.toolbox")
    );
    let output = run(
        "obligations",
        &[
            "-N",
            "--toolbox",
            "0",
            "4_611_686_018_427_387_903",
            "Omit.tla",
        ],
    );
    assert_eq!(
        stderr(&output),
        read_recording("obligations", "Omit.toolbox")
    );
}

#[test]
fn proves_and_prints_what_tlapm_prints() {
    let output = run("obligations", &["Proofs.tla"]);
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(
        stdout(&output),
        read_recording("tlapm-cli", "Proofs.stdout")
    );
    assert_eq!(
        stderr(&output),
        read_recording("tlapm-cli", "Proofs.stderr")
    );
    let output = run("tlapm-cli", &["Failures.tla"]);
    assert_eq!(output.status.code(), Some(3));
    assert_eq!(
        stdout(&output),
        read_recording("tlapm-cli", "Failures.stdout")
    );
    assert_eq!(
        stderr(&output),
        read_recording("tlapm-cli", "Failures.stderr")
    );
    let output = run("tlapm-cli", &["--strict", "Failures.tla"]);
    assert_eq!(output.status.code(), Some(10));
    assert_eq!(
        stderr(&output),
        read_recording("tlapm-cli", "Failures.strict")
    );
}

// With one thread, tlapm launches one decision at a time; with four, it prints each result as it
// comes back, in an order that depends on timing, which declines.
#[test]
fn prints_each_provers_result_in_toolbox_mode() {
    for name in [
        "Failures",
        "Twice",
        "FactTimes",
        "CaseSplit",
        "FreshOperator",
        "IntPowers",
        "IsabelleMethods",
        "IsaReuse",
        "EnabledLevel",
        "IsaRules",
        "SmtTemporal",
    ] {
        let args = ["--toolbox", "0", "0", &format!("{name}.tla")];
        let output = run("tlapm-cli", &[&["--threads", "1"], &args[..]].concat());
        assert_eq!(output.status.code(), Some(0), "{name}");
        assert_eq!(
            without_time_used(&stderr(&output)),
            without_time_used(&read_recording("tlapm-cli", &format!("{name}.toolbox"))),
            "{name}"
        );
        let output = run("tlapm-cli", &[&["--threads", "4"], &args[..]].concat());
        assert_eq!(
            (output.status.code(), stderr(&output)),
            (
                Some(1),
                format!(
                    "{NOT_NATIVE}toolbox messages of two decisions in flight at once, whose order depends on timing\n"
                )
            ),
            "{name}"
        );
    }
}

// `BY ONLY Trivial` settles each obligation without a backend, so no two decisions are ever in
// flight and four threads print what one does.
#[test]
fn prints_the_trivial_methods_results_in_toolbox_mode() {
    for threads in ["1", "4"] {
        let output = run(
            "tlapm-cli",
            &[
                "--threads",
                threads,
                "--toolbox",
                "0",
                "0",
                "TrivialMethod.tla",
            ],
        );
        assert_eq!(output.status.code(), Some(0), "{threads}");
        assert_eq!(
            without_time_used(&stderr(&output)),
            without_time_used(&read_recording("tlapm-cli", "TrivialMethod.toolbox")),
            "{threads}"
        );
    }
}

// Zenon turns two of ZenonUnsupported's obligations down before it launches, so one decision is
// in flight at a time: tlapm's stream with one thread, and with four, where the trivial obligation
// 6 settles while obligation 5's Zenon runs (Record tlapm on Depot, run nd24rrr936: six runs at four
// threads, all alike).
#[test]
fn prints_a_declined_zenon_launch_in_toolbox_mode() {
    for (threads, recording) in [
        ("1", "ZenonUnsupported.toolbox"),
        ("4", "ZenonUnsupported-4.toolbox"),
    ] {
        let output = run(
            "tlapm-cli",
            &[
                "--threads",
                threads,
                "--toolbox",
                "0",
                "0",
                "ZenonUnsupported.tla",
            ],
        );
        assert_eq!(output.status.code(), Some(0), "{threads}");
        assert_eq!(
            without_time_used(&stderr(&output)),
            without_time_used(&read_recording("tlapm-cli", recording)),
            "{threads}"
        );
    }
}

// tlapm evaluates an obligation's methods as its scheduler starts them (Prep.already_processed in
// Schedule.run's thunks), and launches every decision it can before it takes a result: with two
// threads, the second of two obligations with one fingerprint starts while the first's Zenon runs,
// and runs Zenon itself, where with one it reuses the first's failure.
#[test]
fn reuses_a_result_when_tlapm_has_it() {
    let module = "---- MODULE D ----\nEXTENDS Naturals, TLAPS\nTHEOREM A1 == 1 + 1 = 2\n  BY Zenon\nTHEOREM A2 == 1 + 1 = 2\n  BY Zenon\n====\n";
    let note = "Zenon error: exhausted search space without finding a proof\n";
    for (threads, notes) in [("1", 1), ("2", 2)] {
        let directory = write_files(&[("D.tla", module)]);
        let output = run_in(&directory, &["--threads", threads, "D.tla"]);
        assert_eq!(output.status.code(), Some(3));
        assert_eq!(stdout(&output).matches(note).count(), notes, "{threads}");
    }
    let directory = write_files(&[("D.tla", module)]);
    let output = run_in(
        &directory,
        &["--threads", "1", "--toolbox", "0", "0", "D.tla"],
    );
    assert_eq!(stderr(&output).matches("@!!already:true").count(), 1);
}

#[test]
fn dispatches_the_next_method_after_fail_and_reports_the_scheduler_wait() {
    let module = "---- MODULE Scheduled ----\nEXTENDS TLAPS\nFail == TRUE (*{ by (prover:\"fail\") }*)\nTHEOREM Only == FALSE\n  BY ONLY Fail\nTHEOREM Next == TRUE\n  BY ONLY Fail, SMT\n====\n";
    for (wait, progress) in [("0", true), ("-1", true), ("30", false)] {
        let directory = write_files(&[("Scheduled.tla", module)]);
        let output = run_in(
            &directory,
            &[
                "--threads",
                "1",
                "--wait",
                wait,
                "--toolbox",
                "0",
                "0",
                "Scheduled.tla",
            ],
        );
        let messages = without_time_used(&stderr(&output));
        assert_eq!(output.status.code(), Some(0), "{messages}");
        assert!(messages.contains("@!!id:1\n@!!loc:5:3:5:5\n@!!status:failed\n@!!prover:fail\n@!!meth:time-limit: inf\n@!!reason:unexpected error"), "{messages}");
        assert!(
            messages.contains("@!!id:3\n@!!loc:7:3:7:5\n@!!status:proved\n@!!prover:smt\n"),
            "{messages}"
        );
        let expected = "@!!id:3\n@!!loc:7:3:7:5\n@!!status:being proved\n@!!prover:smt\n@!!meth:time-limit: 5\n@!!obl:\nASSUME TRUE ,\n       TRUE \nPROVE  TRUE\n\n@!!END";
        assert_eq!(messages.contains(expected), progress, "{wait}: {messages}");
        assert_eq!(
            messages.matches("@!!status:being proved").count(),
            usize::from(progress)
        );
    }
}

#[test]
fn reports_a_bad_method_while_other_obligations_are_in_flight() {
    let module = "---- MODULE Malformed ----\nEXTENDS TLAPS\nBad == TRUE (*{ by (prover:\"unknown\") }*)\nTHEOREM One == TRUE\n  BY ONLY SMT\nTHEOREM Two == FALSE => TRUE\n  BY ONLY SMT\nTHEOREM BadMethod == FALSE\n  BY ONLY Bad\n====\n";
    let output = run_in(
        &write_files(&[("Malformed.tla", module)]),
        &["--threads", "2", "--strict", "Malformed.tla"],
    );
    assert_eq!(output.status.code(), Some(10));
    assert_eq!(
        stderr(&output),
        concat!(
            "File \"./Malformed.tla\", line 3, characters 21-26 :\nUnknown prover: unknown\n",
            "File \"./Malformed.tla\", line 9, characters 3-4:\n[ERROR]: Could not prove or check:\n",
            "           ASSUME Bad \n           PROVE  FALSE\n",
            "File \"./Malformed.tla\", line 1, character 1 to line 10, character 4:\n",
            "[ERROR]: 1/6 obligations failed.\nThere were backend errors processing module `\"Malformed\"`.\n",
        )
    );
}

#[cfg(unix)]
#[test]
fn ignores_solver_output_that_tlapm_does_not_quote() {
    use std::os::unix::fs::PermissionsExt;
    let module = "---- MODULE External ----\nEXTENDS TLAPS\nTHEOREM FALSE\n  BY ONLY CVC4\n====\n";
    for (toolbox, response, status) in [
        (false, "unknown\nadditional details\n", 10),
        (true, "warning\nunknown\n", 10),
        (true, "sat\nadditional details\n", 1),
    ] {
        let directory = write_files(&[
            ("External.tla", module),
            ("cvc4", "#!/bin/sh\nprintf '%s' \"$SOLVER_RESPONSE\"\n"),
        ]);
        fs::set_permissions(directory.join("cvc4"), fs::Permissions::from_mode(0o700)).unwrap();
        let mut command = Command::new(env!("CARGO_BIN_EXE_tla-next"));
        command.args(["tlapm", "--threads", "1", "--strict"]);
        if toolbox {
            command.args(["--toolbox", "0", "0"]);
        }
        let output = command
            .arg("External.tla")
            .current_dir(&directory)
            .env("PATH", &directory)
            .env("SOLVER_RESPONSE", response)
            .env_remove("TLAPM_CACHE_DIR")
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(status), "{}", stderr(&output));
        let error = stderr(&output);
        if status == 1 {
            assert_eq!(
                error,
                format!("{NOT_NATIVE}what tlapm prints where cvc3 answers more than a status\n")
            );
        } else {
            assert!(error.contains("[ERROR]: 1/2 obligations failed."));
            assert!(!error.contains("SMT failed with status"));
            assert!(!error.contains(response));
        }
    }
}

// With the default methods, the second of two obligations with one fingerprint evaluates Zenon's
// thunk once SMT fails, before or after the first's Zenon comes back, as timing has it.
#[test]
fn declines_a_reuse_timing_decides() {
    let module = "---- MODULE D ----\nEXTENDS Naturals, TLAPS\nCONSTANT x\nTHEOREM A1 == x = x + 0\n  OBVIOUS\nTHEOREM A2 == x = x + 0\n  OBVIOUS\n====\n";
    let directory = write_files(&[("D.tla", module)]);
    let output = run_in(&directory, &["--threads", "2", "D.tla"]);
    assert_eq!(
        (output.status.code(), stdout(&output), stderr(&output)),
        (
            Some(1),
            String::new(),
            format!(
                "{NOT_NATIVE}two obligations with one fingerprint, where the order decisions come back in decides what one reuses\n"
            )
        )
    );
}

// A copy of the fixtures whose cache holds the fingerprints tlapm wrote.
fn copy_with_cache() -> PathBuf {
    let directory = copy_fixtures("tlapm-cli");
    fs::create_dir_all(directory.join(".tlacache/Failures.tlaps")).expect("the cache");
    fs::copy(
        directory.join("Failures.fingerprints"),
        directory.join(".tlacache/Failures.tlaps/fingerprints"),
    )
    .expect("the fingerprints");
    directory
}

// The fingerprints file without the date and the versions stored with each result.
fn read_fingerprints(path: &Path) -> MarshalValue {
    fn strip(value: &MarshalValue) -> MarshalValue {
        let stored = MarshalValue::Text("<stored>".into());
        match value {
            MarshalValue::Text(text)
                if text.as_ref() == "9ed0376"
                    || text.as_ref() == "Zenon version [268]"
                    || text.as_ref() == "Isabelle2025"
                    || text.starts_with("tla-ts ") =>
            {
                stored
            }
            MarshalValue::Block(inner)
                if inner.fields.len() == 6
                    && inner
                        .fields
                        .iter()
                        .all(|field| matches!(field, MarshalValue::Int(_))) =>
            {
                stored
            }
            MarshalValue::Block(inner) => {
                block(inner.tag, inner.fields.iter().map(strip).collect())
            }
            other => other.clone(),
        }
    }
    let bytes = fs::read(path).expect("a fingerprints file");
    let (_, next) = read_marshaled(&bytes, 0).expect("the magic number");
    strip(&read_marshaled(&bytes, next).expect("the table").0)
}

#[test]
fn writes_the_theory_and_the_fingerprints_tlapm_writes() {
    let directory = copy_fixtures("tlapm-cli");
    run_in(&directory, &["Failures.tla"]);
    let cache = directory.join(".tlacache/Failures.tlaps");
    assert_eq!(
        fs::read_to_string(cache.join("Failures.thy")).expect("the theory"),
        read_recording("tlapm-cli", "Failures.thy")
    );
    assert_eq!(
        read_fingerprints(&cache.join("fingerprints")),
        read_fingerprints(&directory.join("Failures.fingerprints"))
    );
    let history = cache.join("fingerprints.history/2026-11-10_12_00_00");
    assert_eq!(
        fs::read(history.join("Failures.tla")).expect("the module's copy"),
        fs::read(directory.join("Failures.tla")).expect("the module")
    );
}

#[test]
fn reuses_what_tlapm_concluded() {
    let output = run_in(
        &copy_with_cache(),
        &["--threads", "1", "--toolbox", "0", "0", "Failures.tla"],
    );
    assert_eq!(output.status.code(), Some(0));
    assert!(
        stdout(&output)
            .contains("(* loading fingerprints in \".tlacache/Failures.tlaps/fingerprints\" *)\n")
    );
    assert_eq!(
        stderr(&output),
        read_recording("tlapm-cli", "Failures.reused")
    );
}

#[test]
fn proves_again_under_nofp_and_cleanfp() {
    for option in ["nofp", "cleanfp"] {
        let output = run_in(
            &copy_with_cache(),
            &[&format!("--{option}"), "Failures.tla"],
        );
        assert_eq!(output.status.code(), Some(3), "{option}");
        assert_eq!(
            stdout(&output),
            read_recording("tlapm-cli", &format!("Failures.{option}")),
            "{option}"
        );
        assert_eq!(
            stderr(&output),
            read_recording("tlapm-cli", "Failures.stderr"),
            "{option}"
        );
    }
}

// Without proving, the fingerprints tlapm wrote are written back as the TypeScript wrote them back.
#[test]
fn writes_back_the_fingerprints_it_only_reuses() {
    let directory = copy_with_cache();
    let output = run_in(&directory, &["--noproving", "Failures.tla"]);
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(
        fs::read(directory.join(".tlacache/Failures.tlaps/fingerprints")).expect("written"),
        fs::read(
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../prover/prover/tests/fixtures/failures-tlapm.resaved")
        )
        .expect("the fixture")
    );
}

// tlapm's file holds Zenon's and Isabelle's results of their own versions, which --safefp distrusts.
#[test]
fn trusts_no_zenon_or_isabelle_result_of_other_versions_under_safefp() {
    for (option, expected) in [
        (None, ["smt", "zenon", "zenon", "isabelle"].as_slice()),
        (Some("--safefp"), ["smt"].as_slice()),
    ] {
        let args = ["--noproving", "--toolbox", "0", "0"];
        let output = run_in(
            &copy_with_cache(),
            &[&args[..], option.as_slice(), &["Failures.tla"]].concat(),
        );
        let reused: Vec<String> = stderr(&output)
            .split("@!!BEGIN\n")
            .filter(|message| message.contains("@!!already:true"))
            .filter_map(|message| {
                message
                    .lines()
                    .find_map(|line| line.strip_prefix("@!!prover:"))
                    .map(str::to_owned)
            })
            .collect();
        assert_eq!(reused, expected, "{option:?}");
    }
}

// Fpfile.fp_init keeps the latest ten runs of history.
#[test]
fn keeps_the_latest_ten_runs_of_history() {
    let directory = copy_fixtures("tlapm-cli");
    let history = directory.join(".tlacache/Failures.tlaps/fingerprints.history");
    for day in 1..=11 {
        let run = history.join(format!("2026-01-{day:02}_00_00_00"));
        fs::create_dir_all(&run).expect("a run");
        let modified = std::time::UNIX_EPOCH + std::time::Duration::from_secs(day * 86_400);
        common::set_modified(&run, modified);
    }
    run_in(&directory, &["--noproving", "Failures.tla"]);
    let mut kept: Vec<String> = fs::read_dir(&history)
        .expect("the history")
        .map(|entry| {
            entry
                .expect("an entry")
                .file_name()
                .to_string_lossy()
                .into_owned()
        })
        .collect();
    kept.sort();
    let mut expected: Vec<String> = (3..=11)
        .map(|day| format!("2026-01-{day:02}_00_00_00"))
        .collect();
    expected.push("2026-11-10_12_00_00".to_owned());
    assert_eq!(kept, expected);
}

// `ls -1td <history>/*` lists no dotfile, so `rm -rf` of what it lists past the tenth keeps them.
#[test]
fn keeps_the_dotfiles_of_the_history() {
    let directory = copy_fixtures("tlapm-cli");
    let history = directory.join(".tlacache/Failures.tlaps/fingerprints.history");
    for name in [".old", "2026-01-01_00_00_00"] {
        let run = history.join(name);
        fs::create_dir_all(&run).expect("a run");
        common::set_modified(&run, std::time::UNIX_EPOCH);
    }
    for day in 2..=10 {
        fs::create_dir_all(history.join(format!("2026-01-{day:02}_00_00_00"))).expect("a run");
    }
    run_in(&directory, &["--noproving", "Failures.tla"]);
    assert!(history.join(".old").exists());
    assert!(!history.join("2026-01-01_00_00_00").exists());
    assert!(history.join("2026-01-02_00_00_00").exists());
}

fn read_tree(directory: &Path) -> Vec<String> {
    let mut paths = Vec::new();
    for entry in fs::read_dir(directory).expect("a directory") {
        let path = entry.expect("an entry").path();
        paths.push(path.to_string_lossy().into_owned());
        if path.is_dir() {
            paths.extend(read_tree(&path));
        }
    }
    paths.sort();
    paths
}

#[cfg(unix)]
#[test]
fn restores_fingerprint_history_when_an_erase_cannot_commit() {
    let directory = copy_fixtures("tlapm-cli");
    let history = directory.join("Failures.fingerprints.history");
    for n in 0..10 {
        let old = history.join(n.to_string());
        fs::create_dir_all(&old).unwrap();
        fs::write(old.join("fingerprints"), [n]).unwrap();
    }
    let path = directory.join("Failures.fingerprints");
    let original = fs::read(&path).unwrap();
    std::os::unix::fs::symlink("absent/file", directory.join("Failures.fingerprints.tmp")).unwrap();
    let before = read_tree(&directory);
    let output = run_in(&directory, &["--erasefp", "Failures.fingerprints", "zenon"]);
    assert!(output.stdout.is_empty());
    assert_eq!(
        stderr(&output),
        format!("{NOT_NATIVE}a file tlapm can't write: Failures.fingerprints.tmp\n")
    );
    assert_eq!(read_tree(&directory), before);
    assert_eq!(fs::read(path).unwrap(), original);
    for n in 0..10 {
        assert_eq!(
            fs::read(history.join(n.to_string()).join("fingerprints")).unwrap(),
            [n]
        );
    }
}

// Tlapm_lib.mkdir_tlaps makes the cache directory with Unix.mkdir, which makes no directory above
// it, and ends abnormally when it can't make the module's.
#[test]
fn reports_cache_directory_errors() {
    let directory = copy_fixtures("obligations");
    let before = read_tree(&directory);
    let expected = read_recording("tlapm-cli", "missing-cache-dir.stderr");
    let output = run_in(
        &directory,
        &["--threads", "1", "--cache-dir", "missing/sub", "Proofs.tla"],
    );
    assert_eq!(output.status.code(), Some(3));
    assert_eq!(stdout(&output), "");
    assert_eq!(stderr(&output), expected);
    assert_eq!(read_tree(&directory), before);
    fs::write(directory.join("file"), "").expect("a file");
    let output = run_in(&directory, &["-N", "--cache-dir", "file", "Proofs.tla"]);
    assert_eq!(output.status.code(), Some(3));
    let trace = &expected[expected.find("Raised by primitive operation").unwrap()..];
    assert_eq!(
        stderr(&output),
        format!(
            " tlapm ending abnormally with Unix.Unix_error(Unix.ENOTDIR, \"mkdir\", \"file/Proofs.tlaps\")\n{trace}"
        )
    );
}

// With an empty cache directory, tlapm makes each module's directory at the root.
#[test]
fn declines_an_empty_cache_directory() {
    let directory = copy_fixtures("obligations");
    let before = read_tree(&directory);
    let reason =
        format!("{NOT_NATIVE}an empty cache directory, which has tlapm write its cache at /\n");
    let output = run_in(&directory, &["-N", "--cache-dir", "", "Proofs.tla"]);
    assert_eq!(
        (output.status.code(), stderr(&output)),
        (Some(1), reason.clone())
    );
    let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .args(["tlapm", "-N", "Proofs.tla"])
        .current_dir(&directory)
        .env("TLAPM_CACHE_DIR", "")
        .output()
        .expect("the binary runs");
    assert_eq!((output.status.code(), stderr(&output)), (Some(1), reason));
    assert_eq!(read_tree(&directory), before);
}

#[test]
fn preserves_a_loaded_shared_table_when_the_scheduler_refuses_threads() {
    let dir = copy_fixtures("obligations");
    let original = fs::read(fixtures().join("tlapm-cli/Failures.fingerprints")).unwrap();
    fs::write(dir.join("fp"), &original).unwrap();
    let output = run_in(&dir, &["--threads", "100", "--usefp", "fp", "Proofs.tla"]);
    assert_eq!(output.status.code(), Some(3));
    assert_eq!(stdout(&output), "(* loading fingerprints in \"fp\" *)\n");
    assert!(stderr(&output).starts_with(" tlapm ending abnormally with File \"src/backend/schedule.ml\", line 115, characters 2-8: Assertion failed\n"));
    assert_eq!(
        fs::read(dir.join(".tlacache/Proofs.tlaps/fingerprints")).unwrap(),
        original
    );
}

#[test]
fn preserves_the_initial_fingerprints_when_the_theory_is_a_directory() {
    let dir = copy_fixtures("obligations");
    let original = fs::read(fixtures().join("tlapm-cli/Failures.fingerprints")).unwrap();
    fs::write(dir.join("fp"), &original).unwrap();
    let cache = dir.join(".tlacache/Proofs.tlaps");
    fs::create_dir_all(cache.join("Proofs.thy")).unwrap();
    let output = run_in(&dir, &["--threads", "1", "--usefp", "fp", "Proofs.tla"]);
    assert_eq!(output.status.code(), Some(3));
    assert_eq!(stdout(&output), "(* loading fingerprints in \"fp\" *)\n");
    assert!(stderr(&output).starts_with(" tlapm ending abnormally with Sys_error(\".tlacache/Proofs.tlaps/Proofs.thy: Is a directory\")\n"));
    assert_eq!(fs::read(cache.join("fingerprints")).unwrap(), original);
    assert!(
        cache
            .join("fingerprints.history/2026-11-10_12_00_00/Proofs.tla")
            .exists()
    );
}

#[test]
fn loading_incremental_results_declines_without_writing_anything() {
    use prove_obligations::marshal::write_marshaled;
    let dir = copy_fixtures("obligations");
    let mut bytes = fs::read(fixtures().join("tlapm-cli/Failures.fingerprints")).unwrap();
    bytes.extend(write_marshaled(&block(
        0,
        vec![MarshalValue::Text("abc".into()), MarshalValue::Int(0)],
    )));
    fs::write(dir.join("fp"), &bytes).unwrap();
    let before = read_tree(&dir);
    let output = run_in(&dir, &["--threads", "1", "--usefp", "fp", "Proofs.tla"]);
    assert_eq!(output.status.code(), Some(1));
    assert!(output.stdout.is_empty());
    assert!(stderr(&output).starts_with(NOT_NATIVE));
    assert_eq!(read_tree(&dir), before);
    assert_eq!(fs::read(dir.join("fp")).unwrap(), bytes);
}

#[test]
fn prints_and_erases_fingerprints_like_tlapm() {
    let dir = copy_fixtures("tlapm-cli");
    let original = fs::read(dir.join("Failures.fingerprints")).unwrap();
    let output = run_in(&dir, &["--printfp", "Failures.fingerprints", "--unused"]);
    assert_eq!(
        stdout(&output),
        read_recording("tlapm-cli", "Failures.printfp")
    );
    assert_eq!(output.status.code(), Some(0));
    assert!(output.stderr.is_empty());
    for backend in ["isabelle", "cooper", "zenon"] {
        fs::write(dir.join("fp"), &original).unwrap();
        let output = run_in(&dir, &["--erasefp", "fp", backend, "--unused"]);
        assert_eq!(output.status.code(), Some(0));
        assert_eq!(stdout(&output), "(* fingerprints written in \"fp\" *)\n");
        assert!(output.stderr.is_empty());
        let expected = if backend == "zenon" {
            fs::read(dir.join("Failures.erased-zenon")).unwrap()
        } else {
            original.clone()
        };
        assert_eq!(fs::read(dir.join("fp")).unwrap(), expected, "{backend}");
        assert_eq!(
            fs::read(dir.join("fp.history/2026-11-10_12_00_00/fp")).unwrap(),
            original
        );
    }
}

#[cfg(unix)]
#[test]
fn safely_erases_after_filtering_the_installed_prover_versions() {
    use std::os::unix::fs::PermissionsExt;
    let dir = copy_fixtures("tlapm-cli");
    let bin = dir.join("bin");
    let backends = dir.join("lib/tlapm/backends");
    fs::create_dir(&bin).unwrap();
    for path in ["bin", "Isabelle-install/poly", "Isabelle-install/etc"] {
        fs::create_dir_all(backends.join(path)).unwrap();
    }
    install_script(&bin.join("tlapm"), "#!/bin/sh\n");
    let zenon = backends.join("bin/zenon");
    let poly = backends.join("Isabelle-install/poly/poly");
    fs::write(&poly, "").unwrap();
    fs::set_permissions(&poly, fs::Permissions::from_mode(0o755)).unwrap();
    let original = fs::read(dir.join("Failures.fingerprints")).unwrap();
    let original_dump = read_recording("tlapm-cli", "Failures.printfp");
    for (build, isa) in [(268, "Isabelle2025"), (123, "Isabelle2024")] {
        fs::write(
            &zenon,
            format!("#!/bin/sh\necho 'zenon version 0.8.4 [a{build}] 2017-11-14'\n"),
        )
        .unwrap();
        fs::set_permissions(&zenon, fs::Permissions::from_mode(0o755)).unwrap();
        fs::write(
            backends.join("Isabelle-install/etc/ISABELLE_IDENTIFIER"),
            format!("{isa}: release\n"),
        )
        .unwrap();
        fs::write(dir.join("fp"), &original).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
            .args(["tlapm", "--safefp", "--erasefp", "fp", "cooper"])
            .env("PATH", &bin)
            .current_dir(&dir)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(0), "{}", stderr(&output));
        assert_eq!(stdout(&output), "(* fingerprints written in \"fp\" *)\n");
        assert_eq!(stderr(&output), "");
        if build == 268 {
            assert_eq!(fs::read(dir.join("fp")).unwrap(), original);
        } else {
            let mut lines = original_dump.lines();
            let mut expected = String::new();
            while let Some(line) = lines.next() {
                if matches!(line, "    Zenon:" | "    Isabelle:") {
                    for _ in 0..5 {
                        lines.next().unwrap();
                    }
                } else {
                    expected.push_str(line);
                    expected.push('\n');
                }
            }
            assert_eq!(stdout(&run_in(&dir, &["--printfp", "fp"])), expected);
        }
    }
}

#[test]
fn reads_incremental_fingerprint_lines_and_rejects_unreadable_erases() {
    use prove_obligations::marshal::write_marshaled;
    let dir = copy_fixtures("tlapm-cli");
    let mut bytes = fs::read(dir.join("Failures.fingerprints")).unwrap();
    bytes.extend(write_marshaled(&block(
        0,
        vec![MarshalValue::Text("abc".into()), MarshalValue::Int(0)],
    )));
    fs::write(dir.join("fp"), &bytes).unwrap();
    let output = run_in(&dir, &["--printfp", "fp"]);
    assert_eq!(
        stdout(&output),
        format!(
            "{}  abc :\n",
            read_recording("tlapm-cli", "Failures.printfp")
        )
    );
    let before = read_tree(&dir);
    let output = run_in(&dir, &["--erasefp", "fp", "zenon"]);
    assert_eq!(output.status.code(), Some(1));
    assert!(stdout(&output).is_empty());
    assert!(stderr(&output).starts_with(NOT_NATIVE));
    assert_eq!(read_tree(&dir), before);
    assert_eq!(fs::read(dir.join("fp")).unwrap(), bytes);
}

#[test]
fn prints_the_fingerprint_table_before_an_incomplete_incremental_record() {
    let dir = copy_fixtures("tlapm-cli");
    let mut bytes = fs::read(dir.join("Failures.fingerprints")).unwrap();
    bytes.push(0x84);
    fs::write(dir.join("fp"), &bytes).unwrap();
    let output = run_in(&dir, &["--printfp", "fp"]);
    assert_eq!(output.status.code(), Some(3));
    assert_eq!(
        stdout(&output),
        read_recording("tlapm-cli", "Failures.printfp")
    );
    assert_eq!(
        stderr(&output),
        r#" tlapm ending abnormally with Failure("input_value: truncated object")
Raised by primitive operation at Tlapm_lib__Fpfile.iter_file in file "src/backend/fpfile.ml", line 846, characters 21-44
Called from Tlapm_lib__Fpfile.print in file "src/backend/fpfile.ml", line 875, characters 7-37
Called from Tlapm_lib__Tlapm_args.print_fp in file "src/tlapm_args.ml", line 87, characters 2-26
Called from Stdlib__Arg.parse_and_expand_argv_dynamic_aux.treat_action in file "arg.ml", line 194, characters 12-17
Called from Stdlib__Arg.parse_and_expand_argv_dynamic_aux in file "arg.ml", line 266, characters 8-27
Called from Tlapm_lib__Tlapm_args.parse_args in file "src/tlapm_args.ml", lines 64-65, characters 4-68
Called from Tlapm_lib__Tlapm_args.init in file "src/tlapm_args.ml", line 267, characters 2-67
Called from Tlapm_lib.init in file "src/tlapm_lib.ml", line 659, characters 13-59

"#
    );
    assert_eq!(fs::read(dir.join("fp")).unwrap(), bytes);
}

#[cfg(unix)]
#[test]
fn reports_permission_errors_when_printing_or_erasing_fingerprints() {
    use std::os::unix::fs::PermissionsExt;
    let dir = copy_fixtures("tlapm-cli");
    let fp = dir.join("fp");
    fs::write(&fp, b"saved fingerprints").unwrap();
    fs::set_permissions(&fp, fs::Permissions::from_mode(0o000)).unwrap();
    if fs::File::open(&fp).is_ok() {
        return;
    }
    let missing = run_in(&dir, &["--printfp", "absent"]);
    let expected =
        stderr(&missing).replace("absent: No such file or directory", "fp: Permission denied");
    let output = run_in(&dir, &["--printfp", "fp"]);
    assert_eq!(output.status.code(), Some(3));
    assert_eq!(stdout(&output), "");
    assert_eq!(stderr(&output), expected);
    let output = run_in(&dir, &["--erasefp", "fp", "isabelle"]);
    let expected = expected
        .replace("Fpfile.print in file \"src/backend/fpfile.ml\", line 853", "Fpfile.load_fingerprints_aux in file \"src/backend/fpfile.ml\", line 563")
        .replace("Tlapm_lib__Tlapm_args.print_fp in file \"src/tlapm_args.ml\", line 87, characters 2-26", "Tlapm_lib__Fpfile.erase_results in file \"src/backend/fpfile.ml\", line 890, characters 2-28\nCalled from Tlapm_lib__Tlapm_args.erase_fp in file \"src/tlapm_args.ml\", line 110, characters 5-39")
        .replace("Called from Stdlib__Arg.parse_and_expand_argv_dynamic_aux in", "Called from Stdlib__List.iter in file \"list.ml\", line 114, characters 12-15\nCalled from Stdlib__Arg.parse_and_expand_argv_dynamic_aux in");
    assert_eq!(output.status.code(), Some(3));
    assert_eq!(stdout(&output), "");
    assert_eq!(stderr(&output), expected);
    assert!(!dir.join("fp.history").exists());
}

#[test]
fn reports_a_newer_fingerprint_format_when_erasing_or_loading() {
    use prove_obligations::marshal::write_marshaled;
    let dir = copy_fixtures("tlapm-cli");
    let mut bytes = write_marshaled(&MarshalValue::Int(20210223));
    bytes.extend(write_marshaled(&block(1, vec![MarshalValue::Int(0)])));
    fs::write(dir.join("fp"), &bytes).unwrap();
    let message = "fingerprint file is from a newer version of tlapm\nAborting.";
    let end = "tlapm: Exiting because of the above error.\n";
    for (prefix, expected) in [
        (vec![], format!("{message}\n{end}")),
        (
            vec!["--toolbox-vsn", "2"],
            format!("@!!BEGIN\n@!!type:warning\n@!!msg:{message}\n@!!END\n\n{end}"),
        ),
    ] {
        let args = [prefix.as_slice(), &["--erasefp", "fp", "cooper"]].concat();
        let output = run_in(&dir, &args);
        assert_eq!(output.status.code(), Some(0));
        assert_eq!(stdout(&output), "");
        assert_eq!(stderr(&output), expected);
        assert_eq!(fs::read(dir.join("fp")).unwrap(), bytes);
        assert!(!dir.join("fp.history").exists());
    }
    let output = run_in(&dir, &["-N", "--usefp", "fp", "Failures.tla"]);
    assert_eq!(output.status.code(), Some(3));
    assert_eq!(stdout(&output), "(* loading fingerprints in \"fp\" *)\n");
    assert!(stderr(&output).starts_with(&format!("{message}\n tlapm ending abnormally with File \"src/backend/fpfile.ml\", line 652, characters 15-21: Assertion failed\n")));
    assert_eq!(fs::read(dir.join("fp")).unwrap(), bytes);
    fs::create_dir_all(dir.join("bad.history/run")).unwrap();
    fs::write(dir.join("bad.history/run/fingerprints"), &bytes).unwrap();
    fs::write(dir.join("bad"), b"x").unwrap();
    let output = run_in(&dir, &["-N", "--usefp", "bad", "Failures.tla"]);
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(stdout(&output), "(* loading fingerprints in \"bad\" *)\n");
    assert_eq!(
        stderr(&output),
        format!(
            "{message}\nCannot load fingerprints file: Failure(\"input_value: truncated object\"), so moved fingerprints file by appending `.corrupted` (bad -> bad.corrupted)\nCannot load older fingerprints file: Tlapm_lib__Errors.Fatal\n\n"
        )
    );
    assert_eq!(fs::read(dir.join("bad.corrupted")).unwrap(), b"x");
}

#[test]
fn ignores_an_incomplete_incremental_record_when_erasing_fingerprints() {
    let dir = copy_fixtures("tlapm-cli");
    let mut bytes = fs::read(dir.join("Failures.fingerprints")).unwrap();
    bytes.push(0x84);
    fs::write(dir.join("fp"), &bytes).unwrap();
    let output = run_in(&dir, &["--erasefp", "fp", "zenon"]);
    assert_eq!(output.status.code(), Some(0));
    assert!(output.stderr.is_empty());
    assert_eq!(
        fs::read(dir.join("fp")).unwrap(),
        fs::read(dir.join("Failures.erased-zenon")).unwrap()
    );
    assert_eq!(
        fs::read(dir.join("fp.history/2026-11-10_12_00_00/fp")).unwrap(),
        bytes
    );
}

#[test]
fn recovers_the_latest_fingerprints_by_file_modification_time() {
    use prove_obligations::marshal::write_marshaled;
    let dir = copy_fixtures("obligations");
    let fp = Path::new("fp");
    for (name, bytes, seconds) in [
        ("newer-directory", vec![], 1),
        (
            "older-directory",
            fs::read(fixtures().join("tlapm-cli/Failures.fingerprints")).unwrap(),
            2,
        ),
        (".hidden", vec![], 3),
    ] {
        let directory = dir.join("fp.history").join(name);
        fs::create_dir_all(&directory).unwrap();
        let previous = directory.join("fingerprints");
        fs::write(&previous, bytes).unwrap();
        common::set_modified(
            &previous,
            std::time::UNIX_EPOCH + std::time::Duration::from_secs(seconds),
        );
    }
    for (bytes, suffix, error) in [
        (vec![], "corrupted", "End_of_file"),
        (
            vec![1; 3],
            "corrupted",
            "Failure(\"input_value: truncated object\")",
        ),
        (
            vec![1; 20],
            "corrupted",
            "Failure(\"input_value: bad object\")",
        ),
        (
            write_marshaled(&MarshalValue::Int(123)),
            "corrupted",
            "corrupted fingerprint file",
        ),
        (
            write_marshaled(&MarshalValue::Int(20101013)),
            "old",
            "fingerprint file with an older magic number",
        ),
    ] {
        fs::write(dir.join(fp), &bytes).unwrap();
        let output = run_in(&dir, &["-N", "--usefp", "fp", "Proofs.tla"]);
        assert_eq!(output.status.code(), Some(0));
        assert_eq!(stdout(&output), "(* loading fingerprints in \"fp\" *)\n");
        assert_eq!(
            stderr(&output),
            format!(
                "Cannot load fingerprints file: {error}, so moved fingerprints file by appending `.{suffix}` (fp -> fp.{suffix})\nprevious fingerprints file (fp.history/older-directory/fingerprints) loaded (i.e., one with current magic number)\n\n"
            )
        );
        assert!(!dir.join(fp).exists());
        assert_eq!(
            fs::read(dir.join(fp.with_extension(suffix))).unwrap(),
            bytes
        );
    }
}

#[test]
fn handles_a_directory_in_place_of_fingerprints() {
    let dir = copy_fixtures("obligations");
    let fp = ".tlacache/Proofs.tlaps/fingerprints";
    fs::create_dir_all(dir.join(fp)).unwrap();
    let output = run_in(&dir, &["-N", "--cleanfp", "Proofs.tla"]);
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(
        stdout(&output),
        format!("(* did not succeed in removing fingerprints file %S *)%!{fp}\n")
    );
    assert!(output.stderr.is_empty());
    let output = run_in(&dir, &["-N", "Proofs.tla"]);
    assert_eq!(output.status.code(), Some(3));
    assert_eq!(
        stdout(&output),
        format!("(* loading fingerprints in \"{fp}\" *)\n")
    );
    assert!(stderr(&output).starts_with(" tlapm ending abnormally with File \"src/backend/fpfile.ml\", line 652, characters 15-21: Assertion failed\n"));
    let output = run_in(&dir, &["--threads", "1", "--cleanfp", "Proofs.tla"]);
    assert_eq!(output.status.code(), Some(3));
    assert!(stderr(&output).starts_with(&format!(
        " tlapm ending abnormally with Sys_error(\"{fp}: Is a directory\")\n"
    )));
    assert!(
        dir.join(format!("{fp}.history/2026-11-10_12_00_00/Proofs.tla"))
            .exists()
    );
}

// Where the file system refuses an operation the run's reads let it expect, it declines then.
#[test]
fn declines_an_operation_the_file_system_refuses() {
    if !Path::new("/proc/self").exists() {
        return;
    }
    let output = run(
        "obligations",
        &["-N", "--cache-dir", "/proc/tla-next-tlapm", "Proofs.tla"],
    );
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(stdout(&output), "");
    assert_eq!(
        stderr(&output),
        format!("{NOT_NATIVE}a directory tlapm can't make: /proc/tla-next-tlapm\n")
    );
}

// A directory of its own with the files given.
fn write_files(files: &[(&str, &str)]) -> PathBuf {
    static COUNT: AtomicUsize = AtomicUsize::new(0);
    let directory = std::env::temp_dir().join(format!(
        "tla-next-tlapm-files-{}-{}",
        std::process::id(),
        COUNT.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&directory);
    for (path, text) in files {
        let path = directory.join(path);
        fs::create_dir_all(path.parent().expect("a directory")).expect("a directory");
        fs::write(path, text).expect("a file");
    }
    directory
}

const MAIN: &str = "---- MODULE Main ----\nEXTENDS Defs\nTHEOREM X = 2\n  BY DEF X\n====\n";

fn get_defs(value: u32) -> String {
    format!("---- MODULE Defs ----\nX == {value}\n====\n")
}

fn get_defined(output: &Output) -> Vec<String> {
    stderr(output)
        .lines()
        .filter_map(|line| {
            line.find("X == ")
                .map(|start| line[start..].trim().to_owned())
        })
        .collect()
}

#[test]
fn reports_missing_modules_and_reads_arguments_as_literal_paths() {
    let directory = copy_fixtures("obligation-errors");
    let missing = read_recording("obligation-errors", "Missing.stderr");
    for file in ["Missing.tla", "Proof*.tla", "Missing"] {
        let output = run_in(&directory, &["-N", file]);
        assert_eq!(output.status.code(), Some(3));
        assert_eq!(stdout(&output), "");
        assert_eq!(stderr(&output), missing.replace("Missing.tla", file));
    }
    let output = run_in(&directory, &["-N", "Missing", "Declaration.tla"]);
    assert!(stderr(&output).starts_with(NOT_NATIVE));
    let output = run_in(
        &directory,
        &["-N", "--toolbox", "0", "0", "UnknownModule.tla"],
    );
    assert_eq!(output.status.code(), Some(3));
    assert_eq!(
        stderr(&output),
        read_recording("obligation-errors", "UnknownModule.toolbox")
    );
    assert!(!directory.join(".tlacache").exists());
}

#[cfg(unix)]
#[test]
fn reports_an_unreadable_module_on_its_diagnostic_channel() {
    use std::os::unix::fs::PermissionsExt;
    let directory = write_files(&[("M.tla", "")]);
    let module = directory.join("M.tla");
    fs::set_permissions(&module, fs::Permissions::from_mode(0o000)).unwrap();
    if fs::File::open(&module).is_ok() {
        return;
    }
    let error = "Cannot open file: ./M.tla: Permission denied\nAborting.";
    let ending = "tlapm: Exiting because of the above error.\n";
    let output = run_in(&directory, &["-N", "M"]);
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(stderr(&output), format!("{error}\n{ending}"));
    let output = run_in(&directory, &["-N", "--line", "0", "M"]);
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(
        stderr(&output),
        format!("@!!BEGIN\n@!!type:warning\n@!!msg:{error}\n@!!END\n\n{ending}")
    );
}

#[test]
fn reads_standard_input_and_keeps_module_search_relative_to_the_named_file() {
    use std::io::Write;
    use std::process::Stdio;
    let directory = write_files(&[("sub/Defs.tla", &get_defs(2)), ("sub/Main.tla", "invalid")]);
    let mut child = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .args(["tlapm", "--summary", "--stdin", "sub/Main"])
        .current_dir(&directory)
        .env_remove("TLAPM_CACHE_DIR")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(MAIN.replace('\n', "\r\n").as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    assert_eq!(stderr(&output), "");
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(
        stdout(&output),
        "---- summary of module \"Main\" ----\n  obligations_count = 1\n====\n"
    );
    let cr = "---- MODULE Cr ----\rTHEOREM TRUE OBVIOUS\r====";
    fs::write(directory.join("Cr.tla"), cr).unwrap();
    let output = run_in(&directory, &["-N", "--line", "2", "Cr"]);
    assert_eq!(output.status.code(), Some(0));
    assert!(stderr(&output).contains("@!!loc:2:14:2:21\n"));

    let output = run_in(&directory, &["-N", "--stdin", "Empty"]);
    assert_eq!(output.status.code(), Some(3));
    assert_eq!(
        stderr(&output),
        read_recording("obligation-errors", "Empty.stderr")
    );
}

#[cfg(unix)]
#[test]
fn declines_the_startup_diagnostic_if_installed_tlapm_lacks_zenon() {
    let directory = copy_fixtures("obligations");
    let bin = directory.join("bin");
    install_script(&bin.join("tlapm"), "#!/bin/sh\n");
    let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .args([
            "tlapm",
            "--threads",
            "1",
            "--stdin",
            "--toolbox-vsn",
            "2",
            "Empty",
        ])
        .current_dir(&directory)
        .env("PATH", &bin)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1));
    assert!(output.stdout.is_empty());
    assert_eq!(
        stderr(&output),
        format!("{NOT_NATIVE}the startup failure of a tlapm installation without Zenon\n")
    );
}

#[cfg(unix)]
#[test]
fn reports_empty_standard_input_in_toolbox_mode() {
    let dir = copy_fixtures("obligations");
    let args = ["--threads", "1", "--stdin", "--toolbox-vsn", "2", "Empty"];
    let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .arg("tlapm")
        .args(args)
        .current_dir(&dir)
        .env("TLA_NEXT_TEST_NOW", NOW)
        .env("TZ", "UTC")
        .env("PATH", ".")
        .env_remove("TLAPM_NORMALIZE")
        .env_remove("TLAPM_FLATTEN")
        .output()
        .unwrap();
    let trace = read_recording("obligation-errors", "Empty.stderr");
    let error = trace
        .strip_prefix(" tlapm ending abnormally with ")
        .unwrap()
        .trim_end_matches('\n');
    let config = concat!(
        "version == \"9ed0376\"\nbuilt_with == \"OCaml 5.5.2\"\ntlapm_executable == \"tlapm\"\n",
        "max_threads == 1\nlibrary_path == N/A\nsearch_path == << >>\n",
        "zenon == \"PATH='./lib/tlapm/backends/bin:.'; zenon -p0 -x tla -oisar -max-time 1d \\\"$file\\\"\"\n",
        "zenon version == \"zenon version 0.8.4 [a268] 2017-11-14\"\nflatten_obligations == TRUE\nnormalize == TRUE"
    );
    assert_eq!(output.status.code(), Some(3));
    assert_eq!(stdout(&output), header(&args.join(" ")));
    assert_eq!(
        stderr(&output),
        format!(
            "{trace}@!!BEGIN\n\
             @!!type:error\n\
             @!!url:http://tla.msr-inria.inria.fr/bugs\n\
             @!!msg:Oops, this seems to be a bug in TLAPM.\n\
             Please give feedback to developers.\n\n\n\
             \x20{error}\n\n\
             {config}\n\
             @!!END\n\n"
        )
    );
    assert!(!dir.join(".tlacache").exists());
}

#[test]
fn prefers_the_builtin_module_only_when_requested() {
    let directory = write_files(&[
        (
            "Main.tla",
            "---- MODULE Main ----\nEXTENDS Naturals\n====\n",
        ),
        ("Naturals.tla", "---- MODULE Replacement ----\n====\n"),
    ]);
    let output = run_in(&directory, &["-N", "Main"]);
    assert_eq!(output.status.code(), Some(0));
    assert!(stderr(&output).contains("module name \"Replacement\""));
    let output = run_in(&directory, &["-N", "--prefer-stdlib", "Main"]);
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(stderr(&output), "");
}

#[test]
fn reports_malformed_archive_paths_in_loader_order() {
    let dir = write_files(&[("Good.tla", "---- MODULE Good ----\n====\n")]);
    let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .args([
            "tlapm",
            "-N",
            "-I",
            "zip:inner!bad!path",
            "-I",
            "zip:also!!malformed",
            "Good",
        ])
        .env("PATH", &dir)
        .current_dir(&dir)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(3));
    assert_eq!(stdout(&output), "");
    assert_eq!(
        stderr(&output),
        r#" tlapm ending abnormally with Failure("unexpected path format: inner!bad!path")
Raised at Stdlib.failwith in file "stdlib.ml", line 29, characters 17-33
Called from Tlapm_lib__Loader.make.partition in file "src/loader.ml", line 44, characters 17-76
Called from Stdlib__List.fold_right in file "list.ml", line 130, characters 16-37
Called from Stdlib__List.fold_right in file "list.ml", line 130, characters 16-37
Called from Tlapm_lib__Loader.make in file "src/loader.ml", line 51, characters 19-59
Called from Tlapm_lib__Loader.Global.setup in file "src/loader.ml", line 119, characters 19-31
Called from Tlapm_lib.main in file "src/tlapm_lib.ml", line 618, characters 2-41
Called from Tlapm_lib.init in file "src/tlapm_lib.ml", line 659, characters 8-59

"#
    );
    assert!(!dir.join(".tlacache").exists());
}

#[cfg(unix)]
#[test]
fn reports_unreadable_archives_at_the_lookup_that_forces_them() {
    let dir = write_files(&[
        ("Good.tla", "---- MODULE Good ----\n====\n"),
        ("NoSource.xtla", ""),
        ("broken", "not a zip"),
    ]);
    let recording = read_recording("obligation-errors", "Missing.stderr");
    let trace = &recording[recording
        .find("Called from Tlapm_lib__M_save.clocking")
        .unwrap()..];
    let lookup = r#" CamlinternalLazy.do_force_block in file "camlinternalLazy.ml", line 56, characters 4-11
Called from CamlinternalLazy.force_lazy_block in file "camlinternalLazy.ml" (inlined), line 78, characters 27-67
Called from Tlapm_lib__Loader.load_from_zips.check in file "src/loader.ml", line 74, characters 19-42
Called from Stdlib__List.find_map in file "list.ml", line 250, characters 17-20
Called from Tlapm_lib__M_save.file_search'' in file "src/module/m_save.ml", line 54, characters 14-40
Called from Tlapm_lib__M_save.parse_file.(fun) in file "src/module/m_save.ml", line 191, characters 18-57
"#;
    for (path, error) in [
        (
            "broken",
            r#" tlapm ending abnormally with Zip.Error("broken", "", "end of central directory not found, not a ZIP file")
Raised at"#,
        ),
        (
            "absent.zip",
            r#" tlapm ending abnormally with Sys_error("absent.zip: No such file or directory")
Raised by primitive operation at Stdlib.open_in_gen in file "stdlib.ml", line 405, characters 28-54
Called from Stdlib.open_in_bin in file "stdlib.ml", line 413, characters 2-47
Called from CamlinternalLazy.do_force_block in file "camlinternalLazy.ml", line 49, characters 17-27
Re-raised at"#,
        ),
    ] {
        for (module, site) in [
            ("Good", "191, characters 18-57"),
            ("NoSource", "192, characters 17-55"),
        ] {
            let output = run_in(&dir, &["-N", "-I", &format!("zip:{path}"), module]);
            let lookup = lookup.replace("191, characters 18-57", site);
            assert_eq!(output.status.code(), Some(3));
            assert_eq!(stdout(&output), "");
            assert_eq!(stderr(&output), format!("{error}{lookup}{trace}"));
        }
    }
    assert!(!dir.join(".tlacache").exists());
}

#[test]
fn searches_archive_entries_after_directories() {
    let directory = write_files(&[("Main.tla", MAIN)]);
    fs::copy(
        fixtures().join("obligations/module-search.zip"),
        directory.join("defs.zip"),
    )
    .unwrap();
    let args = [
        "-N",
        "--toolbox",
        "0",
        "0",
        "--printallobs",
        "-I",
        "jar:file:defs.zip!/modules",
        "Main",
    ];
    let output = run_in(&directory, &args);
    assert_eq!(output.status.code(), Some(0), "{}", stderr(&output));
    assert_eq!(get_defined(&output), ["X == 2"]);
    fs::write(directory.join("Defs.tla"), get_defs(1)).unwrap();
    let output = run_in(&directory, &args);
    assert_eq!(get_defined(&output), ["X == 1"]);
}

// M_save.file_search' looks in the current directory, then each -I directory in the order given,
// then the standard library; only where none has the file does Loader look in the command line's
// directories.
#[test]
fn finds_a_module_where_tlapm_does() {
    let (one, two) = (get_defs(1), get_defs(2));
    let args = ["-N", "--toolbox", "0", "0", "--printallobs"];
    let directory = write_files(&[
        ("I1/Defs.tla", &one),
        ("I2/Defs.tla", &two),
        ("Main.tla", MAIN),
    ]);
    let output = run_in(
        &directory,
        &[&args[..], &["-I", "I1", "-I", "I2", "Main.tla"]].concat(),
    );
    assert_eq!(get_defined(&output), ["X == 1"]);
    let output = run_in(
        &directory,
        &[&args[..], &["-I", "I2", "-I", "I1", "Main.tla"]].concat(),
    );
    assert_eq!(get_defined(&output), ["X == 2"]);
    let directory = write_files(&[
        ("Defs.tla", &one),
        ("sub/Defs.tla", &two),
        ("sub/Main.tla", MAIN),
    ]);
    let output = run_in(&directory, &[&args[..], &["sub/Main.tla"]].concat());
    assert_eq!(get_defined(&output), ["X == 1"]);
}

// Loader names the module by the file it was asked for, without the directory it found it in.
#[test]
fn names_a_module_by_the_path_tlapm_finds_it_at() {
    let other = "---- MODULE Other ----\nX == 1\n====\n";
    let main = "---- MODULE Main ----\nEXTENDS Defs\n====\n";
    let warning = |file: &str| {
        format!(
            "File \"{file}\", line 1, character 1 to line 3, character 4 :\nWarning: module name \"Other\" does not match file name \"Defs.tla\".\n"
        )
    };
    let directory = write_files(&[("sub/Defs.tla", other), ("sub/Main.tla", main)]);
    let output = run_in(&directory, &["-N", "sub/Main.tla"]);
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(stderr(&output), warning("Defs.tla"));
    let directory = write_files(&[("Defs.tla", other), ("sub/Main.tla", main)]);
    let output = run_in(&directory, &["-N", "sub/Main.tla"]);
    assert_eq!(stderr(&output), warning("./Defs.tla"));
    let output = run_in(&directory.join("sub"), &["-N", "-I", "..", "Main.tla"]);
    assert_eq!(stderr(&output), warning("../Defs.tla"));
}

// tlapm adds ./ only to a path that Filename.is_implicit holds of.
#[test]
fn names_the_command_lines_module_as_tlapm_does() {
    let directory = copy_fixtures("obligations");
    let expected = read_recording("obligations", "Notes.stderr");
    let output = run_in(&directory, &["-N", "./Notes.tla"]);
    assert_eq!(stderr(&output), expected);
    let absolute = directory.join("Notes.tla").to_string_lossy().into_owned();
    let output = run_in(&directory, &["-N", &absolute]);
    // tlapm has no Windows build to say how it reads a path with a drive.
    if cfg!(windows) {
        assert_eq!(
            stderr(&output),
            format!(
                "tla-next: not native yet: a module named by an absolute Windows path, which tlapm reads only on Unix: {absolute}\n"
            )
        );
        return;
    }
    assert_eq!(stderr(&output), expected.replace("./Notes.tla", &absolute));
}

// Zenon's not_subseteq_cap rule (ext_tla.ml's newnodes_prop) assumes ~(U \subseteq T) on both
// branches where Zenon.thy's lemma has ~(U \subseteq S) and ~(U \subseteq T), so Zenon proves
// U \subseteq T => U \subseteq S \cap T and tlapm reports it proved. The port's search finds
// Zenon's proof, its check refuses it, and the run declines rather than print an unsound proof.
#[test]
fn declines_a_zenon_proof_the_check_refuses() {
    let directory = write_files(&[(
        "M.tla",
        "---- MODULE M ----\nEXTENDS TLAPS\nTHEOREM ASSUME NEW U, NEW S, NEW T, U \\subseteq T PROVE U \\subseteq S \\cap T\n  BY Zenon\n====\n",
    )]);
    let output = run_in(
        &directory,
        &["--toolbox", "0", "0", "--threads", "1", "M.tla"],
    );
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        stderr(&output),
        format!("{NOT_NATIVE}zenon declined: a proof Zenon finds that the port's check refuses\n")
    );
}

// Tlapm_args gathers the command line's modules last first, and Tlapm_lib.read_new_modules adds
// each to a map by its name, so the first of two with one name is the one tlapm proves.
#[test]
fn proves_the_first_of_two_modules_with_one_name() {
    let directory = write_files(&[
        (
            "d1/M.tla",
            "---- MODULE M ----\nTHEOREM 1 = 3\n  OBVIOUS\n====\n",
        ),
        (
            "d2/M.tla",
            "---- MODULE M ----\nTHEOREM 1 = 2\n  OBVIOUS\n====\n",
        ),
    ]);
    let args = ["-N", "--toolbox", "0", "0", "--printallobs"];
    let output = run_in(&directory, &[&args[..], &["d1/M.tla", "d2/M.tla"]].concat());
    assert!(
        stderr(&output).contains("@!!obl:1 = 3\n"),
        "{}",
        stderr(&output)
    );
    assert!(!stderr(&output).contains("1 = 2"));
    let output = run_in(&directory, &[&args[..], &["d2/M.tla", "d1/M.tla"]].concat());
    assert!(stderr(&output).contains("@!!obl:1 = 2\n"));
}

fn write_bytes(files: &[(&str, &[u8])]) -> PathBuf {
    let directory = write_files(&[]);
    for (path, bytes) in files {
        fs::create_dir_all(&directory).expect("a directory");
        fs::write(directory.join(path), bytes).expect("a file");
    }
    directory
}

fn not_utf8(path: &str) -> String {
    format!("{NOT_NATIVE}a byte that isn't UTF-8 outside a comment in {path}\n")
}

// tlapm reads bytes, so these two strings differ. Read with U+FFFD for each byte that isn't UTF-8,
// they would be one, and the theorem proved: ED A0 80 and ED B0 80 encode U+D800 and U+DC00.
#[test]
fn declines_a_string_that_isnt_utf8() {
    let cases: [(&[u8], &[u8], &str); 3] = [
        (b"\xff", b"\xfe", "="),
        (b"\xed\xa0\x80", b"\xed\xb0\x80", "="),
        (b"\xed\xa0\x80", b"\xed\xb0\x80", "#"),
    ];
    for (left, right, operator) in cases {
        let definitions = [b"L == \"", left, b"\"\nR == \"", right, b"\"\n"].concat();
        for (path, extended) in [("M.tla", ""), ("./Lib.tla", "Lib, ")] {
            let main = [
                format!("---- MODULE M ----\nEXTENDS {extended}TLAPS\n").as_bytes(),
                if extended.is_empty() {
                    &definitions
                } else {
                    b""
                },
                format!("THEOREM L {operator} R BY SMT DEF L, R\n====\n").as_bytes(),
            ]
            .concat();
            let library = [b"---- MODULE Lib ----\n", definitions.as_slice(), b"====\n"].concat();
            let directory = write_bytes(&[("M.tla", &main), ("Lib.tla", &library)]);
            let output = run_in(&directory, &["M.tla"]);
            assert_eq!(
                (output.status.code(), stdout(&output), stderr(&output)),
                (Some(1), String::new(), not_utf8(path)),
                "{path} {operator}"
            );
        }
    }
}

// An operator the INSTANCE replaces with a number is applied to an argument, which the printer
// refuses.
#[test]
fn declines_an_obligation_it_cant_print_in_every_mode() {
    let directory = write_files(&[
        (
            "B.tla",
            "---- MODULE B ----\nCONSTANT P(_)\nD == P(3)\nTHEOREM BT == P(3) OBVIOUS\n====\n",
        ),
        (
            "A2.tla",
            "---- MODULE A2 ----\nC(x, y) == x\nN == INSTANCE B WITH P <- 5\nTHEOREM T1 == N!D OBVIOUS\nTHEOREM T2 == N!D BY DEF N!D\nTHEOREM T3 == 1 = 1 BY N!BT\n====\n",
        ),
    ]);
    for args in [
        &["-N"][..],
        &["--summary"],
        &["--noproving"],
        &["-N", "--toolbox", "0", "0", "--printallobs"],
        &[],
    ] {
        let output = run_in(&directory, &[args, &["A2.tla"]].concat());
        assert_eq!(
            (output.status.code(), stdout(&output), stderr(&output)),
            (
                Some(1),
                String::new(),
                format!(
                    "{NOT_NATIVE}the backtrace tlapm prints as it ends with Failure(\"Cannot print this operator\")\n"
                )
            ),
            "{args:?}"
        );
    }
}

#[test]
fn names_the_module_whose_byte_an_obligation_shows() {
    let directory = write_bytes(&[
        (
            "M.tla",
            b"---- MODULE M ----\nEXTENDS Lib, TLAPS\nTHEOREM \"\xff\" = \"a\" OBVIOUS\n====\n",
        ),
        ("Lib.tla", b"---- MODULE Lib ----\nS == \"\xfe\"\n====\n"),
    ]);
    let output = run_in(&directory, &["-N", "M.tla"]);
    assert_eq!(
        (output.status.code(), stderr(&output)),
        (Some(1), not_utf8("M.tla"))
    );
}

fn run_bytes(text: &[u8], args: &[&str]) -> Output {
    let directory = write_bytes(&[("M.tla", text)]);
    run_in(&directory, &[args, &["M.tla"]].concat())
}

// tlapm's lexer skips what comes before a module's header, what a comment holds and what follows
// the module's end, so a byte that isn't UTF-8 there changes nothing: the run prints what it prints
// with an `e` in its place.
#[test]
fn reads_a_byte_that_isnt_utf8_where_tlapm_skips_it() {
    let cases: [(&[u8], &[u8], &[u8]); 9] = [
        (b"\xe9\n", b"", b""),
        (b"(*{ \xe9\n", b"", b""),
        (b"", b"\\* caf\xe9\n", b""),
        (b"", b"(* (* caf\xe9 *) \xe9 *)\n", b""),
        (b"", b"\\* (*{ \xe9\n", b""),
        (b"", b"(* (*{ \xe9 }*) *)\n", b""),
        (b"", b"", b"\xe9\n"),
        (b"", b"", b"\"\xe9\"\n"),
        (b"", b"---- MODULE Inner ----\n(* \xe9 *)\n====\n", b""),
    ];
    for (before, inside, after) in cases {
        let get_module = |byte: u8| {
            let replace = |bytes: &[u8]| -> Vec<u8> {
                bytes
                    .iter()
                    .map(|value| if *value == 0xe9 { byte } else { *value })
                    .collect()
            };
            [
                replace(before),
                b"---- MODULE M ----\nEXTENDS TLAPS\n".to_vec(),
                replace(inside),
                b"THEOREM 1 = 1 OBVIOUS\n====\n".to_vec(),
                replace(after),
            ]
            .concat()
        };
        let read = run_bytes(&get_module(0xe9), &["-N", "--toolbox", "0", "0"]);
        let expected = run_bytes(&get_module(b'e'), &["-N", "--toolbox", "0", "0"]);
        let case = String::from_utf8_lossy(&get_module(0xe9)).into_owned();
        assert_eq!(read.status.code(), Some(0), "{case}");
        assert_eq!(stderr(&read), stderr(&expected), "{case}");
    }
}

#[test]
fn a_carriage_return_ends_a_line_comment_before_the_next_byte() {
    let module = |byte| {
        [
            b"---- MODULE M ----\nEXTENDS TLAPS\n\\* abc\r".as_slice(),
            &[byte][..],
            b"\nTHEOREM 1 = 1 OBVIOUS\n====\n",
        ]
        .concat()
    };
    let args = ["-N", "--toolbox", "0", "0", "M.tla"];
    let ascii = write_bytes(&[("M.tla", &module(b'e'))]);
    let output = run_in(&ascii, &args);
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(stdout(&output), header(&args.join(" ")));
    assert_eq!(
        stderr(&output),
        "@!!BEGIN\n@!!type:obligation\n@!!id:1\n@!!loc:5:15:5:22\n@!!status:to be proved\n@!!END\n\n@!!BEGIN\n@!!type:obligationsnumber\n@!!count:1\n@!!END\n\n"
    );

    // TLAPM reports the raw byte at line 4, column 1 and exits before creating a cache.
    let directory = write_bytes(&[("M.tla", &module(0xe9))]);
    let before = read_tree(&directory);
    let output = run_in(&directory, &args);
    assert_eq!(output.status.code(), Some(1));
    assert!(output.stdout.is_empty());
    assert_eq!(
        stderr(&output),
        format!(
            "{NOT_NATIVE}the backtrace tlapm prints as it ends with Failure(\"Module.Parser.parse_file\")\n"
        )
    );
    assert_eq!(read_tree(&directory), before);
    assert_eq!(fs::read(directory.join("M.tla")).unwrap(), module(0xe9));
}

// tlapm's columns count bytes, so a comment holding two bytes of a three-byte sequence puts what
// follows it two columns on, as two ASCII characters do; and an `é` is two columns too.
#[test]
fn counts_columns_in_bytes() {
    let run = |comment: &[u8]| {
        let text = [
            b"---- MODULE M ----\nEXTENDS TLAPS\nTHEOREM ",
            comment,
            b" 1 = 1 OBVIOUS\n====\n",
        ]
        .concat();
        stderr(&run_bytes(&text, &["-N", "--toolbox", "0", "0"]))
    };
    let expected = run(b"(*ab*)");
    assert!(expected.contains("@!!loc:3:22:3:29\n"), "{expected}");
    assert_eq!(run(b"(*\xe2\x82*)"), expected);
    assert_eq!(run("(*é*)".as_bytes()), expected);
    assert_eq!(run("(*\u{20ac}*)".as_bytes()), run(b"(*abc*)"));
}

// What the obligations hold of a byte that isn't UTF-8 decides: a nested module's string the
// module uses, a string past a nested module's end, a theorem of a module it extends, and pragmas.
#[test]
fn judges_a_byte_that_isnt_utf8_by_what_the_obligations_hold() {
    let cases: [(&[u8], Option<&str>); 9] = [
        (b"---- MODULE Inner ----\nS == \"\xff\"\n====\nTHEOREM TRUE OBVIOUS\n====\n", None),
        (
            b"---- MODULE Inner ----\nS == \"\xff\"\n====\nI == INSTANCE Inner\nTHEOREM I!S = \"a\" OBVIOUS\n====\n",
            Some("M.tla"),
        ),
        (
            b"---- MODULE Inner ----\n====\nS == \"\xff\"\nTHEOREM TRUE OBVIOUS\n====\n",
            Some("M.tla"),
        ),
        (
            b"THEOREM TRUE OBVIOUS (*{ by (isabelle \"a}*)(*\xff*)(*\") }*)\n====\n",
            Some("M.tla"),
        ),
        (b"x == 1 (*{ note *)\n(* \xff *)\n====\n", None),
        (b"x == 1 = (*{ \xff }*) 1\n====\n", None),
        (
            b"F == TRUE (*{ by (prover:\"\xff\") }*)\nTHEOREM 1 = 1 BY F\n====\n",
            Some("M.tla"),
        ),
        (b"S == \"\xff\"\n====\n", None),
        (b"THEOREM 1 = 1 OBVIOUS \\* \xff\n====\n", None),
    ];
    for (body, declined) in cases {
        let text = [b"---- MODULE M ----\nEXTENDS TLAPS\n", body].concat();
        let output = run_bytes(&text, &["-N", "--toolbox", "0", "0", "--printallobs"]);
        let case = String::from_utf8_lossy(&text).into_owned();
        match declined {
            Some(path) => assert_eq!(
                (output.status.code(), stderr(&output)),
                (Some(1), not_utf8(path)),
                "{case}"
            ),
            None => assert!(
                !stderr(&output).contains(NOT_NATIVE),
                "{case}: {}",
                stderr(&output)
            ),
        }
    }
    // The lexer fails on the byte, which tlapm fails on too.
    let output = run_bytes(b"---- MODULE M ----\nS == \xff\n====\n", &["-N"]);
    assert_eq!(
        stderr(&output),
        format!(
            "{NOT_NATIVE}the backtrace tlapm prints as it ends with Failure(\"Module.Parser.parse_file\")\n"
        )
    );
    let directory = write_bytes(&[
        (
            "Lib.tla",
            b"---- MODULE Lib ----\nTHEOREM \"\xff\" = \"\xfe\" OBVIOUS\n====\n",
        ),
        (
            "M.tla",
            b"---- MODULE M ----\nEXTENDS Lib, TLAPS\nTHEOREM TRUE OBVIOUS\n====\n",
        ),
    ]);
    let output = run_in(&directory, &["-N", "M.tla"]);
    assert_eq!(stderr(&output), not_utf8("./Lib.tla"));
}

// A module that holds a character a byte that isn't UTF-8 reads as would read alike with it.
#[test]
fn declines_a_module_that_holds_a_marker() {
    let output = run_bytes(
        "---- MODULE M ----\nS == \"\u{10ffff}\"\n====\n".as_bytes(),
        &["-N"],
    );
    assert_eq!(
        stderr(&output),
        format!("{NOT_NATIVE}U+10FFFF in M.tla, which TLA Next reads a byte that isn't UTF-8 as\n")
    );
}

#[test]
fn isabelle_proves_the_expanded_let_goal() {
    let directory = copy_fixtures("tlapm-cli");
    let output = run_in(
        &directory,
        &["--threads", "1", "--toolbox", "0", "0", "LetIsa.tla"],
    );
    assert!(output.status.success(), "{}", stderr(&output));
    assert!(stderr(&output).contains("@!!status:proved\n@!!prover:isabelle\n"));
    assert_eq!(
        fs::read_to_string(directory.join(".tlacache/LetIsa.tlaps/LetIsa.thy")).unwrap(),
        read_recording("tlapm-cli", "LetIsa.thy")
    );
}

// tlapm sends Isabelle's stdout to a file, and Isabelle writes nothing to stderr for a proof it
// doesn't find, so the failure prints as any other.
#[test]
fn prints_a_proof_isabelle_doesnt_find_as_any_failure() {
    let module = "---- MODULE I ----\nEXTENDS Naturals, TLAPS\nCONSTANT x\nTHEOREM x = x + 0\n  BY Isa\n====\n";
    let output = run_in(
        &write_files(&[("I.tla", module)]),
        &["--threads", "1", "I.tla"],
    );
    assert_eq!(output.status.code(), Some(3));
    assert_eq!(
        stdout(&output),
        "(* created new \".tlacache/I.tlaps/I.thy\" *)\n(* fingerprints written in \".tlacache/I.tlaps/fingerprints\" *)\n"
    );
    assert!(stderr(&output).contains("[ERROR]: 1/2 obligations failed.\n"));
    let output = run_in(
        &write_files(&[("I.tla", module)]),
        &["--threads", "1", "--toolbox", "0", "0", "I.tla"],
    );
    assert!(
        stderr(&output).contains("@!!prover:isabelle\n@!!meth:auto; time-limit: 30; time-used: ")
    );
    assert!(stderr(&output).contains("@!!reason:false\n"));
}

// tlapm b91fb6c has no Cooper's method left: Prep.prove_with warns on stderr, saves a failure
// whose time limit is Method.timeout's infinity, and prints the warning before the obligation.
#[test]
fn fails_coopers_method_as_tlapm_does() {
    let output = run(
        "tlapm-methods",
        &["--threads", "1", "--toolbox", "0", "0", "Cooper.tla"],
    );
    assert_eq!(output.status.code(), Some(0));
    let failure = "Cooper's method is not available any more.\n\n@!!BEGIN\n@!!type:obligation\n@!!id:2\n@!!loc:9:1:9:3\n@!!status:failed\n@!!prover:cooper\n@!!meth:time-limit: inf\n@!!already:false\n@!!obl:\n\\* Cooper's method is not available any more.\n\nASSUME NEW CONSTANT XXX,\n       NEW CONSTANT i \\in Int\nPROVE  XXX \\in Int\n\n@!!END\n";
    assert!(stderr(&output).contains(failure), "{}", stderr(&output));
    // A reused failure prints neither the warning nor tlapm's note of it.
    let directory = copy_fixtures("tlapm-methods");
    run_in(&directory, &["--threads", "1", "Cooper.tla"]);
    let output = run_in(
        &directory,
        &["--threads", "1", "--toolbox", "0", "0", "Cooper.tla"],
    );
    assert!(
        !stderr(&output).contains("not available any more"),
        "{}",
        stderr(&output)
    );
    assert!(
        stderr(&output).contains("@!!prover:cooper\n@!!meth:time-limit: inf\n@!!already:true\n")
    );
}

fn has_spass() -> bool {
    std::env::var_os("PATH").is_some_and(|path| {
        std::env::split_paths(&path).any(|directory| directory.join("SPASS").is_file())
    })
}

// tlapm b91fb6c writes SPASS SMT-LIB under `-TPTP` (Prep.spass_solve), which SPASS rejects at the
// first `;;` comment, on stderr, which tlapm copies to its stdout; the method fails.
#[test]
fn fails_spass_as_tlapm_does() {
    if !has_spass() {
        eprintln!("SPASS isn't on the PATH: skipped");
        return;
    }
    let output = run(
        "tlapm-methods",
        &["--threads", "1", "--toolbox", "0", "0", "Spass.tla"],
    );
    assert_eq!(output.status.code(), Some(0), "{}", stderr(&output));
    assert!(
        stdout(&output).contains("\nsyntax error on line 3 at item \";\".\n(* created new"),
        "{}",
        stdout(&output)
    );
    assert!(
        stderr(&output)
            .contains("@!!status:failed\n@!!prover:spass\n@!!meth:time-limit: 5; time-used: "),
        "{}",
        stderr(&output)
    );
}

#[cfg(unix)]
fn spass_command(directory: &Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_tla-next"));
    command
        .args([
            "tlapm",
            "--threads",
            "1",
            "--toolbox",
            "0",
            "0",
            "Spass.tla",
        ])
        .current_dir(directory)
        .env("PATH", directory.join("bin"))
        .env("TZ", "UTC")
        .env_remove("TLAPM_CACHE_DIR");
    command
}

#[cfg(unix)]
fn install_script(path: &Path, script: &str) {
    use std::os::unix::fs::PermissionsExt;
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, script).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
}

#[cfg(unix)]
#[test]
fn reports_the_missing_spass_path_and_caches_the_failure() {
    let source = "---- MODULE Spass ----\nEXTENDS Reals, TLAPS\nTHEOREM 0.25 + 0.25 < 1.0\n  BY Spass\n====\n";
    let directory = write_files(&[("Spass.tla", source)])
        .canonicalize()
        .unwrap();
    install_script(&directory.join("bin/tlapm"), "#!/bin/sh\n");
    let reason = format!(
        "Executable \"SPASS\" not found in this PATH:\n{}:{}\n",
        directory.join("lib/tlapm/backends/bin").display(),
        directory.join("bin").display(),
    );
    let output = spass_command(&directory).output().unwrap();
    assert_eq!(output.status.code(), Some(0), "{}", stderr(&output));
    let failed = format!(
        "{reason}@!!BEGIN\n@!!type:obligation\n@!!id:1\n@!!loc:4:3:4:5\n@!!status:failed\n@!!prover:spass\n@!!meth:time-limit: 5\n@!!reason:{reason}\n@!!already:false\n@!!obl:\nASSUME TRUE \nPROVE  0.25 + 0.25 < 1.0\n\n@!!END\n"
    );
    assert!(stderr(&output).contains(&failed), "{}", stderr(&output));
    let reused = spass_command(&directory).output().unwrap();
    assert_eq!(reused.status.code(), Some(0));
    assert!(stderr(&reused).contains(&format!("@!!reason:{reason}\n@!!already:true\n")));
    assert_eq!(stderr(&reused).matches(&reason).count(), 1);
}

#[cfg(unix)]
#[test]
fn quotes_spass_status_output_verbatim_and_copies_stderr() {
    for status in ["sat", "unknown detail\nsecond line\n"] {
        let directory = copy_fixtures("tlapm-methods").canonicalize().unwrap();
        install_script(&directory.join("bin/tlapm"), "#!/bin/sh\n");
        install_script(
            &directory.join("lib/tlapm/backends/bin/SPASS"),
            "#!/bin/sh\nprintf '%s' \"$SPASS_RESULT\"\nprintf 'solver PATH %s\\n' \"$PATH\" >&2\n",
        );
        let output = spass_command(&directory)
            .env("SPASS_RESULT", status)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(0), "{}", stderr(&output));
        let search = format!(
            "{}:{}",
            directory.join("lib/tlapm/backends/bin").display(),
            directory.join("bin").display()
        );
        assert!(stdout(&output).contains(&format!("solver PATH {search}\n(* created new")));
        let expectation = format!(
            "@!!reason:false\n@!!already:false\n@!!obl:\n(* SMT failed with status = {status} *)\nASSUME TRUE \nPROVE  \\A x : x = x\n\n@!!END\n"
        );
        assert!(
            stderr(&output).contains(&expectation),
            "{}",
            stderr(&output)
        );
    }
}

#[cfg(not(unix))]
#[test]
fn declines_external_spass_on_non_unix_hosts() {
    let output = run("tlapm-methods", &["--threads", "1", "Spass.tla"]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        stderr(&output),
        format!("{NOT_NATIVE}spass declined: SPASS, which tlapm runs only on Unix\n")
    );
}

#[test]
fn fingerprints_prover_directives_in_state_and_action_proofs() {
    let result = run(
        "tlapm-cli",
        &[
            "--threads",
            "1",
            "--toolbox-vsn",
            "2",
            "--fpp",
            "--noproving",
            "EnabledLevel.tla",
        ],
    );
    assert_eq!(result.status.code(), Some(0));
    let stderr = stderr(&result);
    let fingerprints: Vec<_> = stderr
        .lines()
        .filter_map(|line| line.strip_prefix("@!!fp:"))
        .collect();
    assert_eq!(
        fingerprints,
        [
            "138f0d12748de7825495e7838081be7a",
            "b8f3a3c257798823c52b3be634d7c099",
            "c48afc691fd57eb98bc52674bc5f1cc2",
            "52f19f2c00cce6ed4161c1aa2d5b67fd",
            "b846b388c286398f76358fa267a421ee",
            "8c95b06b1e907b584e1fd6105e32c0e6",
            "68e1730f1d3252be2c3ae7588a0a71a4",
            "a8bf1452c22cef63c2b7c15d7dc22277",
            "8c95b06b1e907b584e1fd6105e32c0e6",
        ]
    );
}

#[test]
fn reports_normalized_new_and_cached_obligations_with_fingerprints() {
    let directory = copy_fixtures("obligations");
    let args = [
        "--threads",
        "1",
        "--line",
        "7",
        "--toolbox-vsn",
        "2",
        "--printallobs",
        "--fpp",
        "Proofs.tla",
    ];
    for suffix in ["toolbox", "reused"] {
        let result = run_in(&directory, &args);
        assert_eq!(result.status.code(), Some(0));
        let expected = read_recording("tlapm-cli", &format!("Proofs-7-fpp.{suffix}"));
        assert_eq!(
            without_time_used(&stderr(&result)),
            without_time_used(&expected)
        );
        let mut out = header(&args.join(" "));
        if suffix == "reused" {
            out.push_str("(* loading fingerprints in \".tlacache/Proofs.tlaps/fingerprints\" *)\n");
        }
        out.push_str(&read_recording("tlapm-cli", "Proofs.stdout"));
        assert_eq!(stdout(&result), out);
    }
    let result = run("obligations", &["--printallobs", "Proofs.tla"]);
    assert_eq!(result.status.code(), Some(0));
    assert_eq!(
        stdout(&result),
        read_recording("tlapm-cli", "Proofs.stdout")
    );
    assert_eq!(
        stderr(&result),
        read_recording("tlapm-cli", "Proofs.stderr")
    );
}

#[test]
fn refuses_out_of_range_worker_counts_when_the_scheduler_starts() {
    let zero = read_recording("tlapm-cli", "zero-threads.stderr");
    for (count, expected) in [
        ("0", zero.clone()),
        ("1_000", zero.replace("114", "115").replace("2-27", "2-28")),
    ] {
        let directory = copy_fixtures("obligations");
        let result = run_in(&directory, &["--threads", count, "Proofs.tla"]);
        assert_eq!(result.status.code(), Some(3));
        assert_eq!(stdout(&result), "");
        assert_eq!(stderr(&result), expected);
        let cache = directory.join(".tlacache/Proofs.tlaps");
        assert_eq!(
            fs::read(cache.join("fingerprints")).unwrap(),
            fs::read(fixtures().join("tlapm-cli/zero-threads.fingerprints")).unwrap()
        );
        assert_eq!(
            fs::read_to_string(cache.join("Proofs.thy")).unwrap(),
            read_recording("tlapm-cli", "zero-threads.thy")
        );
        let dry = run_in(&directory, &["-N", "--threads", count, "Proofs.tla"]);
        assert_eq!(dry.status.code(), Some(0));
    }
}

#[cfg(unix)]
#[test]
fn reports_a_missing_bundled_poly_when_rechecking_with_isabelle_on_path() {
    let directory = write_files(&[
        ("Probe.tla", "---- MODULE Probe ----\nCONSTANT a\n====\n"),
        (
            "lib/tlapm/stdlib/TLAPS.tla",
            "---- MODULE TLAPS ----\n====\n",
        ),
    ])
    .canonicalize()
    .unwrap();
    let bin = directory.join("bin");
    install_script(&bin.join("tlapm"), "#!/bin/sh\n");
    install_script(&bin.join("isabelle"), "#!/bin/sh\nexit 73\n");
    install_script(
        &directory.join("lib/tlapm/backends/bin/zenon"),
        "#!/bin/sh\necho 'zenon version 0.8.4 [a268] 2017-11-14'\n",
    );
    let poly = directory.join("lib/tlapm/backends/Isabelle-install/poly/poly");
    let poly = poly.display();
    let trace = format!(
        r#"Failure("Executable \"{poly}\" not found.")
Raised at Stdlib.failwith in file "stdlib.ml", line 29, characters 17-33
Called from Tlapm_lib__Params.solve_cmd in file "src/params.ml", line 509, characters 25-60
Called from Tlapm_lib__Isabelle.recheck in file "src/backend/isabelle.ml", line 750, characters 15-55
Called from Tlapm_lib__Ext.Std.finally in file "src/util/ext.ml", line 129, characters 16-20
Re-raised at Tlapm_lib__Ext.Std.finally in file "src/util/ext.ml", line 134, characters 8-16
Called from Tlapm_lib.process_module in file "src/tlapm_lib.ml", line 526, characters 16-79
Called from Tlapm_lib.main.f in file "src/tlapm_lib.ml", line 640, characters 23-43
Called from Stdlib__List.fold_left in file "list.ml", line 125, characters 24-34
Called from Tlapm_lib.main in file "src/tlapm_lib.ml", line 643, characters 13-40
Called from Tlapm_lib.init in file "src/tlapm_lib.ml", line 659, characters 8-59
"#
    );
    let fatal = format!("Executable \"{poly}\" not found. tlapm ending abnormally with {trace}\n");
    let warning = "Checking the proofs with Isabelle. This may take a long time.";
    for toolbox in [false, true] {
        let mut args = vec!["--threads", "1", "--strict", "-N", "-C"];
        if toolbox {
            args.extend(["--toolbox", "0", "0"]);
        }
        args.push("Probe.tla");
        let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
            .arg("tlapm")
            .args(&args)
            .current_dir(&directory)
            .env("PATH", &bin)
            .env("TLA_NEXT_TEST_NOW", NOW)
            .env("TZ", "UTC")
            .env_remove("TLAPM_CACHE_DIR")
            .output()
            .unwrap();
        let expected = if toolbox {
            let directory = directory.display();
            format!(
                r#"@!!BEGIN
@!!type:obligationsnumber
@!!count:0
@!!END

@!!BEGIN
@!!type:warning
@!!msg:{warning}
@!!END

{fatal}@!!BEGIN
@!!type:error
@!!url:http://tla.msr-inria.inria.fr/bugs
@!!msg:Oops, this seems to be a bug in TLAPM.
Please give feedback to developers.


 {trace}
version == "9ed0376"
built_with == "OCaml 5.5.2"
tlapm_executable == "{directory}/bin/tlapm"
max_threads == 1
library_path == "{directory}/lib/tlapm/stdlib"
search_path == << "{directory}/lib/tlapm/stdlib" >>
Executable "{directory}/lib/tlapm/backends/Isabelle-install/poly/poly" not found.
zenon == "PATH='{directory}/lib/tlapm/backends/bin:{directory}/bin'; zenon -p0 -x tla -oisar -max-time 1d \"$file\""
zenon version == "zenon version 0.8.4 [a268] 2017-11-14"
flatten_obligations == TRUE
normalize == TRUE
@!!END

"#
            )
        } else {
            format!("{warning}\n{fatal}")
        };
        assert_eq!(output.status.code(), Some(3), "{}", stderr(&output));
        assert_eq!(stderr(&output), expected);
        assert_eq!(
            stdout(&output),
            if toolbox {
                header(&args.join(" "))
            } else {
                String::new()
            }
        );
        assert!(
            !directory
                .join(".tlacache/Probe.tlaps/isabelle.log")
                .exists()
        );
    }
}
