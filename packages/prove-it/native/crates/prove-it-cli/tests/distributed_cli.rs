mod common;

use std::process::Command;

const SERVER: &str = "tlc2.tool.distributed.TLCServer";
const WORKER: &str = "tlc2.tool.distributed.TLCWorker";
const FP_SET: &str = "tlc2.tool.distributed.fp.DistributedFPSet";

#[test]
fn clients_require_one_hostname() {
    for (role, banner) in [
        (WORKER, "TLC Worker Version "),
        (FP_SET, "TLC Distributed FP Server Version "),
    ] {
        for args in [&[][..], &["host1", "host2"]] {
            let output = Command::new(env!("CARGO_BIN_EXE_prove-it"))
                .arg(role)
                .args(args)
                .output()
                .unwrap();
            let text = String::from_utf8(output.stdout).unwrap();
            let (version, rest) = text.split_once('\n').unwrap();
            assert!(version.starts_with(banner), "{text}");
            assert_eq!(
                rest,
                format!(
                    "Error: Missing hostname of the TLC server to be contacted.\nUsage: java {role} host\n"
                ),
            );
            assert_eq!(output.status.code(), Some(0));
            assert!(output.stderr.is_empty());
        }
    }
}

#[test]
fn server_parses_the_tlcapp_option_table() {
    for (args, message) in [
        (&[][..], "Missing input TLA+ module."),
        (&["-workers", "1"], "unrecognized option: -workers"),
        (&["-view"], "unrecognized option: -view"),
        (&["-generate"], "unrecognized option: -generate"),
        (&["-inv"], "unrecognized option: -inv"),
        (&["-debug"], "unrecognized option: -debug"),
        (&["-config"], "configuration file required."),
        (&["-fp"], "expect an integer for -workers option."),
        (
            &["-fpbits", "99"],
            "Value in interval [0, 30] for fpbits required. But encountered 99",
        ),
        (
            &["First.tla", "Second.tla"],
            "more than one input files: First and Second.tla",
        ),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_prove-it"))
            .current_dir(
                std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/debug-output"),
            )
            .args(["-cp", "manifest.jar", SERVER])
            .args(args)
            .output()
            .unwrap();
        let text = String::from_utf8(output.stdout).unwrap();
        let mut lines = text.lines();
        assert_eq!(
            lines.next(),
            Some("TLC2 TLC Server Version 2026.12.01.233015"),
            "{args:?}: {text}"
        );
        assert_eq!(lines.next(), Some(format!("Error: {message}").as_str()));
        assert_eq!(
            lines.next(),
            Some("Usage: java tlc2.tool.TLCServer [-option] inputfile")
        );
        assert_eq!(
            lines.collect::<Vec<_>>(),
            [
                "Error: TLC threw an unexpected exception.",
                "This was probably caused by an error in the spec or model.",
                "See the User Output or TLC Console for clues to what happened.",
                "The exception was a java.lang.NullPointerException",
                r#": Cannot invoke "tlc2.tool.distributed.TLCApp.getFileName()" because "app" is null"#,
            ]
        );
        assert_eq!(
            String::from_utf8(output.stderr).unwrap(),
            concat!(
                r#"Exception in thread "main" java.lang.NullPointerException: Cannot read field "es" because "server" is null"#,
                "\n\tat tlc2.tool.distributed.TLCServer.main(TLCServer.java:746)\n",
            )
        );
        assert_eq!(output.status.code(), Some(1), "{args:?}");
    }
}

fn run_counter(case: &str, args: &[&str], cfg: &str) -> String {
    let fixture =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../tests/fixtures/counter");
    let spec = std::fs::read_to_string(fixture.join("Counter.tla")).unwrap();
    let mut config = std::fs::read_to_string(fixture.join("Counter.cfg")).unwrap();
    config.push_str(cfg);
    run_cluster(case, args, "Counter", &spec, &config)
}

fn run_cluster(case: &str, args: &[&str], module: &str, spec: &str, cfg: &str) -> String {
    use std::io::{BufRead, BufReader, Read};
    use std::process::Stdio;

    let root = std::env::temp_dir().join(format!(
        "prove-it-dist-counter-{case}-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&root).unwrap();
    std::fs::write(root.join(format!("{module}.tla")), spec).unwrap();
    std::fs::write(root.join(format!("{module}.cfg")), cfg).unwrap();
    let mut server = common::Process::run(
        Command::new(env!("CARGO_BIN_EXE_prove-it"))
            .args(["-Dtlc2.tool.distributed.TLCServer.port=0", SERVER])
            .args(args)
            .arg(module)
            .current_dir(&root)
            .stdout(Stdio::piped()),
    );
    let mut reader = BufReader::new(server.0.stdout.take().unwrap());
    let mut text = String::new();
    let port = loop {
        let start = text.len();
        assert!(reader.read_line(&mut text).unwrap() > 0, "{text}");
        if let Some(address) = text[start..]
            .strip_prefix("TLC server at ")
            .and_then(|s| s.split_once(" is ready").map(|(addr, _)| addr))
        {
            break address.rsplit_once(':').unwrap().1.parse::<u16>().unwrap();
        }
    };

    let mut worker = common::Process::run(
        Command::new(env!("CARGO_BIN_EXE_prove-it"))
            .arg(format!("-Dtlc2.tool.distributed.TLCServer.port={port}"))
            .args([
                "-Dtlc2.tool.distributed.TLCWorker.threadCount=1",
                WORKER,
                "127.0.0.1",
            ])
            .stdout(Stdio::null()),
    );
    reader.read_to_string(&mut text).unwrap();
    server.finish();
    worker.finish();
    std::fs::remove_dir_all(root).unwrap();
    text
}

#[test]
fn counter_matches_the_distributed_summary() {
    let text = run_counter("complete", &["-coverage", "9", "-deadlock"], "");
    for line in [
        "Warning: coverage reporting not supported in distributed TLC, ignoring -coverage 9 parameter.",
        "Model checking completed. No error has been found.",
        "3 states generated, 4 distinct states found, 0 states left on queue.",
        "The depth of the complete state graph search is 4.",
    ] {
        assert!(text.lines().any(|s| s == line), "{text}");
    }
}

#[test]
fn a_terse_server_and_its_worker_compute_the_same_definition_separately() {
    let spec = r#"---- MODULE W ----
EXTENDS TLC
VARIABLE x
S == ToString(SUBSET {1})
Init == x = IF S = "SUBSET {1}" THEN 0 ELSE 2
Next == x' = IF x = 0 THEN IF S = "SUBSET {1}" THEN 2 ELSE 1 ELSE 2
====
"#;
    let text = run_cluster(
        "terse-worker",
        &["-terse"],
        "W",
        spec,
        "INIT Init\nNEXT Next\n",
    );
    assert!(
        text.contains("3 distinct states found, 0 states left on queue."),
        "{text}"
    );
    assert!(
        text.contains("The depth of the complete state graph search is 3."),
        "{text}"
    );
}

#[test]
fn only_the_server_command_line_can_disable_deadlock_checking() {
    let text = run_counter("deadlock", &[], "CHECK_DEADLOCK FALSE\n");
    assert!(
        text.contains("Error: The behavior up to this point is:"),
        "{text}"
    );
    assert!(text.contains("count = 3\n"), "{text}");
    assert!(!text.contains("No error has been found"), "{text}");
}

#[test]
fn server_refuses_features_that_require_a_shared_runtime() {
    let base = "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\n";
    for (case, body, cfg, reason) in [
        (
            "temporal",
            "Init == x = 0\nNext == UNCHANGED x\nLive == <>(x = 1)\n====\n",
            "PROPERTY Live\n",
            "distributed TLC does not check liveness properties",
        ),
        (
            "get-next",
            "Init == x = 0\nNext == x' = TLCGet(1)\n====\n",
            "",
            "TLCSet & TLCGet operators not supported by distributed TLC.",
        ),
        (
            "set-init",
            "Init == x = 0 /\\ TLCSet(1, 1)\nNext == UNCHANGED x\n====\n",
            "",
            "TLCSet & TLCGet operators not supported by distributed TLC.",
        ),
    ] {
        let (output, directory) = common::run_named(
            &format!("distributed-{case}"),
            "M",
            (
                &format!("{base}{body}"),
                &format!("INIT Init\nNEXT Next\n{cfg}"),
            ),
            &[SERVER, "M"],
        );
        common::assert_declined(&output, reason, case);
        std::fs::remove_dir_all(directory).unwrap();
    }
}

#[test]
fn initial_read_of_an_undefined_register_reports_tlcs_error() {
    let (output, directory) = common::run_named(
        "distributed-get-init",
        "M",
        (
            "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\nInit == x = TLCGet(1)\nNext == UNCHANGED x\n====\n",
            "INIT Init\nNEXT Next\n",
        ),
        &[SERVER, "-tool", "M"],
    );
    std::fs::remove_dir_all(directory).unwrap();
    let text = common::stdout(&output);
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert!(text.contains("@!@!@STARTMSG 2156:1 @!@!@\nTLCSet & TLCGet operators not supported by distributed TLC.\n@!@!@ENDMSG 2156 @!@!@"), "{text}");
    assert!(text.contains("@!@!@STARTMSG 2199:0 @!@!@\n0 states generated, 0 distinct states found, 0 states left on queue.\n@!@!@ENDMSG 2199 @!@!@"), "{text}");
}

#[test]
fn repeats_initial_predicate_output_after_a_server_invariant_violation() {
    let spec = r#"---- MODULE I ----
EXTENDS TLC
VARIABLE x
ASSUME PrintT(<<"assume", SUBSET {1, 2}>>)
Init == x = 0 /\ PrintT(<<"init", SUBSET {1, 2}>>)
Next == UNCHANGED x
Inv == x = 1
====
"#;
    for (case, args, printed) in [
        (
            "eager",
            &[SERVER, "I"][..],
            r#"<<"init", {{}, {1}, {2}, {1, 2}}>>"#,
        ),
        (
            "terse",
            &[SERVER, "-terse", "I"],
            r#"<<"init", SUBSET {1, 2}>>"#,
        ),
    ] {
        let (output, directory) = common::run_named(
            &format!("distributed-initial-replay-{case}"),
            "I",
            (spec, "INIT Init\nNEXT Next\nINVARIANT Inv\n"),
            &[&["-Dtlc2.tool.distributed.TLCServer.port=0"][..], args].concat(),
        );
        std::fs::remove_dir_all(directory).unwrap();
        let text = common::stdout(&output);
        assert_eq!(output.status.code(), Some(0), "{text}");
        assert!(output.stderr.is_empty(), "{}", common::stderr(&output));
        assert!(!text.contains(r#""assume""#), "{text}");
        let (_, text) = text.split_once("Computing initial states...\n").unwrap();
        let (body, _) = text.split_once("Finished in ").unwrap();
        assert_eq!(
            body,
            format!(
                "{printed}\nError: Error: Invariant Inv is violated.\nWhile working on the initial state:\nx = 0\n\n{printed}\n0 states generated, 1 distinct states found, 1 states left on queue.\n"
            ),
        );
    }
}

#[test]
fn declines_a_server_replay_that_visits_another_initial_state() {
    let spec = r#"---- MODULE M ----
EXTENDS TLC
VARIABLE x
Init == x \in {1, 2, 3} /\ PrintT(<<"in", x>>)
Next == UNCHANGED x
Inv == PrintT(<<"inv", x>>) /\ x = 1
====
"#;
    for (case, args) in [
        ("eager", &[SERVER, "M"][..]),
        ("terse", &[SERVER, "-terse", "M"]),
    ] {
        let (output, directory) = common::run_named(
            &format!("distributed-later-initial-{case}"),
            "M",
            (spec, "INIT Init\nNEXT Next\nINVARIANT Inv\n"),
            &[&["-Dtlc2.tool.distributed.TLCServer.port=0"][..], args].concat(),
        );
        std::fs::remove_dir_all(directory).unwrap();
        common::assert_declined(
            &output,
            "the engine stopped: the rest of Init after a distributed initial violation",
            case,
        );
    }
}
