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
    let (text, server, worker) = cluster(case, &[], args, module, spec, cfg);
    assert!(
        server.success() && worker.success(),
        "{server} {worker}: {text}"
    );
    text
}

fn cluster(
    case: &str,
    properties: &[&str],
    args: &[&str],
    module: &str,
    spec: &str,
    cfg: &str,
) -> (String, std::process::ExitStatus, std::process::ExitStatus) {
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
            .arg("-Dtlc2.tool.distributed.TLCServer.port=0")
            .args(properties)
            .arg(SERVER)
            .args(args)
            .arg(module)
            .current_dir(&root)
            .env("PROVE_IT_SHARED_LEVEL", "1")
            .stdout(Stdio::piped())
            .stderr(Stdio::piped()),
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
    server
        .0
        .stderr
        .take()
        .unwrap()
        .read_to_string(&mut text)
        .unwrap();
    let server = server.0.wait().unwrap();
    let worker = worker.0.wait().unwrap();
    std::fs::remove_dir_all(root).unwrap();
    (text, server, worker)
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
fn temporal_predicates_see_the_concrete_successor_under_a_view() {
    let (text, server, worker) = cluster(
        "view-lasso",
        &[],
        &[],
        "ViewLasso",
        include_str!("../../../../tests/fixtures/cli-output/ViewLasso.tla"),
        include_str!("../../../../tests/fixtures/cli-output/ViewLasso.cfg"),
    );
    assert_eq!(server.code(), Some(13), "{text}");
    assert!(worker.success(), "{text}");
    assert!(text.contains(" Sent: 1 Rcvd: 1 "), "{text}");
    for line in [
        "Error: Temporal properties were violated.",
        "State 1: <Initial predicate>",
        "/\\ y = 0",
        "State 2: Stuttering",
        "2 states generated, 1 distinct states found, 0 states left on queue.",
    ] {
        assert!(text.lines().any(|s| s == line), "{text}");
    }
}

#[test]
fn online_liveness_reads_and_writes_the_coordinators_registers() {
    let spec = r#"---- MODULE Register ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME TLCSet(1, 0)
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Counted == []<>(TLCSet(1, TLCGet(1) + 1) /\ TLCGet(1) > 0)
====
"#;
    let text = run_cluster(
        "online-register",
        &[],
        "Register",
        spec,
        "SPECIFICATION Spec\nPROPERTY Counted\n",
    );
    assert!(text.contains("Registration for worker at "), "{text}");
    assert!(text.contains(" Sent: 0 Rcvd: 0 "), "{text}");
    for line in [
        "Model checking completed. No error has been found.",
        "3 states generated, 2 distinct states found, 0 states left on queue.",
        "The depth of the complete state graph search is 2.",
    ] {
        assert!(text.lines().any(|s| s == line), "{text}");
    }
}

#[test]
fn server_refuses_features_that_require_a_shared_runtime() {
    let base = "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\n";
    for (case, body) in [
        ("get-next", "Init == x = 0\nNext == x' = TLCGet(1)\n====\n"),
        (
            "set-init",
            "Init == x = 0 /\\ TLCSet(1, 1)\nNext == UNCHANGED x\n====\n",
        ),
    ] {
        let (output, directory) = common::run_named(
            &format!("distributed-{case}"),
            "M",
            (&format!("{base}{body}"), "INIT Init\nNEXT Next\n"),
            &[SERVER, "M"],
        );
        common::assert_declined(
            &output,
            "TLCSet & TLCGet operators not supported by distributed TLC.",
            case,
        );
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

fn run_client(properties: &[&str], role: &str, host: &str) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_prove-it"))
        .args(properties)
        .args([role, host])
        .env("TZ", "UTC")
        .output()
        .unwrap()
}

#[test]
fn a_negative_worker_thread_count_throws_before_the_lookup() {
    let output = run_client(
        &[&format!("-D{WORKER}.threadCount=-1")],
        WORKER,
        "localhost",
    );
    let text = common::stdout(&output);
    assert!(text.starts_with("TLC Worker Version "), "{text}");
    assert_eq!(text.lines().count(), 1, "{text}");
    assert_eq!(
        common::stderr(&output),
        concat!(
            "Exception in thread \"main\" java.lang.IllegalArgumentException: count < 0\n",
            "\tat java.base/java.util.concurrent.CountDownLatch.<init>(CountDownLatch.java:198)\n",
            "\tat tlc2.tool.distributed.TLCWorker.main(TLCWorker.java:306)\n",
        )
    );
    assert_eq!(output.status.code(), Some(1));
}

#[test]
fn clients_report_a_server_they_cannot_look_up() {
    for (role, kind, name) in [
        (WORKER, "worker", "TLCServerWORKER"),
        (FP_SET, "FPSet", "TLCServer"),
    ] {
        for (host, port, exception, message) in [
            (
                "localhost",
                "70000",
                "java.lang.IllegalArgumentException",
                "port out of range:70000".to_string(),
            ),
            (
                "10.0.0.1",
                "-1",
                "java.net.MalformedURLException",
                format!("invalid authority: //10.0.0.1:-1/{name}"),
            ),
            (
                "my_host",
                "70000",
                "java.net.MalformedURLException",
                format!("invalid authority: //my_host:70000/{name}"),
            ),
            (
                "[::1]",
                "70000",
                "java.lang.IllegalArgumentException",
                "port out of range:70000".to_owned(),
            ),
            (
                "bad host",
                "10997",
                "java.net.MalformedURLException",
                format!("invalid URL String: //bad host:10997/{name}"),
            ),
            (
                "::1",
                "10997",
                "java.net.MalformedURLException",
                format!("invalid authority: //::1:10997/{name}"),
            ),
            (
                "user@localhost",
                "10997",
                "java.net.MalformedURLException",
                format!("invalid character, '@', in URL host: //user@localhost:10997/{name}"),
            ),
            (
                "host?q#fragment",
                "10997",
                "java.net.MalformedURLException",
                format!("invalid character, '#', in URL name: //host?q#fragment:10997/{name}"),
            ),
            (
                "a-.b",
                "10997",
                "java.net.MalformedURLException",
                format!("invalid authority: //a-.b:10997/{name}"),
            ),
        ] {
            let output = run_client(&[&format!("-D{SERVER}.port={port}")], role, host);
            let text = common::stdout(&output);
            let (_, rest) = text.split_once('\n').unwrap();
            assert_eq!(
                rest,
                format!(
                    "Error: TLC threw an unexpected exception.\nThis was probably caused by an error in the spec or model.\nSee the User Output or TLC Console for clues to what happened.\nThe exception was a {exception}\n: {message}\nError: Failed to start {kind}  for server {host}.\n{message}\n"
                ),
                "{role} {host}:{port}"
            );
            assert!(output.stderr.is_empty(), "{}", common::stderr(&output));
            assert_eq!(output.status.code(), Some(0));
        }
    }
}

#[test]
fn a_worker_without_threads_is_ready_once_it_finds_the_server() {
    let listener = std::net::TcpListener::bind(("127.0.0.1", 0)).unwrap();
    let port = listener.local_addr().unwrap().port();
    let output = run_client(
        &[
            &format!("-D{SERVER}.port={port}"),
            &format!("-D{WORKER}.threadCount=0"),
        ],
        WORKER,
        "127.0.0.1",
    );
    let text = common::stdout(&output);
    let (_, rest) = text.split_once('\n').unwrap();
    let date = rest
        .strip_prefix("TLC worker with 0 threads ready at: ")
        .and_then(|date| date.strip_suffix('\n'))
        .unwrap_or_else(|| panic!("{text}"));
    let fields = date.split(' ').collect::<Vec<_>>();
    assert!(fields.len() == 6 && fields[4] == "UTC", "{text}");
    assert!(output.stderr.is_empty(), "{}", common::stderr(&output));
    assert_eq!(output.status.code(), Some(0));
}

#[test]
fn worker_readiness_formats_a_non_utc_java_date() {
    let listener = std::net::TcpListener::bind(("127.0.0.1", 0)).unwrap();
    let port = listener.local_addr().unwrap().port();
    let output = Command::new(env!("CARGO_BIN_EXE_prove-it"))
        .args([
            &format!("-D{SERVER}.port={port}"),
            &format!("-D{WORKER}.threadCount=0"),
            WORKER,
            "127.0.0.1",
        ])
        .env("TZ", "Etc/GMT-3")
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{}", common::stderr(&output));
    let text = common::stdout(&output);
    let date = text
        .lines()
        .last()
        .unwrap()
        .strip_prefix("TLC worker with 0 threads ready at: ")
        .unwrap();
    assert_eq!(date.split(' ').nth(4), Some("GMT+03:00"), "{text}");
}

#[test]
fn the_server_throws_where_tlc_meets_its_port_and_report_interval() {
    let spec = "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n====\n";
    for (case, properties, before) in [
        (
            "port",
            &["-Dtlc2.tool.distributed.TLCServer.port=70000"][..],
            "Starting... (",
        ),
        (
            "report",
            &[
                "-Dtlc2.tool.distributed.TLCServer.port=0",
                "-Dtlc2.tool.distributed.TLCServer.report=-5",
            ],
            "TLC server at ",
        ),
    ] {
        let (output, directory) = common::run_named(
            &format!("distributed-throws-{case}"),
            "M",
            (spec, "INIT Init\nNEXT Next\n"),
            &[properties, &[SERVER, "M"]].concat(),
        );
        std::fs::remove_dir_all(directory).unwrap();
        let text = common::stdout(&output);
        let message = if case == "port" {
            "java.lang.IllegalArgumentException\n: Port value out of range: 70000"
        } else {
            "java.lang.IllegalArgumentException\n: timeout value is negative"
        };
        let (head, tail) = text
            .split_once("Error: TLC threw an unexpected exception.\n")
            .unwrap_or_else(|| panic!("{case}: {text}"));
        assert!(
            head.lines().last().unwrap().starts_with(before),
            "{case}: {text}"
        );
        let (thrown, host) = tail
            .strip_suffix(", work completed. Thank you!\n")
            .and_then(|tail| tail.rsplit_once('\n'))
            .unwrap_or_else(|| panic!("{case}: {text}"));
        assert_eq!(
            thrown,
            format!(
                "This was probably caused by an error in the spec or model.\nSee the User Output or TLC Console for clues to what happened.\nThe exception was a {message}"
            ),
            "{case}"
        );
        assert!(!host.contains('\n'), "{case}: {text}");
        assert!(output.stderr.is_empty(), "{}", common::stderr(&output));
        assert_eq!(output.status.code(), Some(0), "{case}");
    }
}

#[test]
fn workers_keep_tlcs_default_set_bound_under_a_raised_one() {
    let text = run_counter("raised", &["-deadlock", "-maxSetSize", "2000000"], "");
    assert!(
        text.contains("Model checking completed. No error has been found.\n"),
        "{text}"
    );
    // TLC's workers never read -maxSetSize, so a set they build past the default bound fails there.
    let spec = "---- MODULE Big ----\nEXTENDS Naturals, FiniteSets\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ Cardinality({n \\in 1..1500000 : TRUE}) > 0 /\\ x' = x + 1\n====\n";
    let (text, server, _) = cluster(
        "raised-past",
        &[],
        &["-deadlock", "-maxSetSize", "2000000"],
        "Big",
        spec,
        "INIT Init\nNEXT Next\n",
    );
    assert_eq!(server.code(), Some(1), "{text}");
    assert_eq!(
        text.matches("prove-it: not native yet: unsupported: a set past TLC's default bound under a larger -maxSetSize\n")
            .count(),
        1,
        "{text}"
    );
}

#[test]
fn a_zero_report_interval_waits_for_the_run_without_progress() {
    let fixture =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../tests/fixtures/counter");
    let (text, server, worker) = cluster(
        "report-zero",
        &["-Dtlc2.tool.distributed.TLCServer.report=0"],
        &["-deadlock"],
        "Counter",
        &std::fs::read_to_string(fixture.join("Counter.tla")).unwrap(),
        &std::fs::read_to_string(fixture.join("Counter.cfg")).unwrap(),
    );
    assert!(server.success() && worker.success(), "{text}");
    assert!(!text.contains("Progress("), "{text}");
    assert!(
        text.contains("Model checking completed. No error has been found.\n"),
        "{text}"
    );
}

#[test]
fn workers_fingerprint_states_under_symmetry_and_a_view() {
    let spec = r#"---- MODULE Sym ----
EXTENDS Naturals, TLC
CONSTANTS P
VARIABLES pc, n
Perms == Permutations(P)
Init == pc = [p \in P |-> 0] /\ n = 0
Next == \E p \in P : /\ pc[p] < 3
                     /\ pc' = [pc EXCEPT ![p] = pc[p] + 1]
                     /\ n' = (n + 1) % 5
Key == <<pc>>
====
"#;
    for (case, view) in [("symmetry", ""), ("symmetry-view", "VIEW Key\n")] {
        let text = run_cluster(
            case,
            &["-deadlock"],
            "Sym",
            spec,
            &format!(
                "CONSTANT P = {{a, b, c, d, e}}\nINIT Init\nNEXT Next\nSYMMETRY Perms\n{view}"
            ),
        );
        for line in [
            "210 states generated, 56 distinct states found, 0 states left on queue.",
            "The depth of the complete state graph search is 16.",
        ] {
            assert!(text.lines().any(|s| s == line), "{case}: {text}");
        }
    }
}

#[cfg(unix)]
#[test]
fn recovery_fails_before_loading_the_module_when_the_checkpoint_is_missing() {
    let output = Command::new(env!("CARGO_BIN_EXE_prove-it"))
        .args([SERVER, "-recover", "missing-checkpoint", "MissingModule"])
        .current_dir(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/debug-output"))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1));
    let text = common::stdout(&output);
    let (_, error) = text.split_once('\n').unwrap();
    assert_eq!(
        error,
        concat!(
            "Error: TLC threw an unexpected exception.\n",
            "This was probably caused by an error in the spec or model.\n",
            "See the User Output or TLC Console for clues to what happened.\n",
            "The exception was a java.io.FileNotFoundException\n",
            ": missing-checkpoint/vars.chkpt (No such file or directory)\n"
        )
    );
    assert_eq!(
        common::stderr(&output),
        concat!(
            "Exception in thread \"main\" java.lang.NullPointerException: Cannot read field \"es\" because \"server\" is null\n",
            "\tat tlc2.tool.distributed.TLCServer.main(TLCServer.java:746)\n"
        )
    );
}

#[test]
fn temporal_checkpoints_decline_before_the_server_accepts_peers() {
    let occupied = std::net::TcpListener::bind(("127.0.0.1", 0)).unwrap();
    let port = occupied.local_addr().unwrap().port();
    let (output, directory) = common::run_named(
        "distributed-temporal-checkpoint",
        "ViewLasso",
        (
            include_str!("../../../../tests/fixtures/cli-output/ViewLasso.tla"),
            include_str!("../../../../tests/fixtures/cli-output/ViewLasso.cfg"),
        ),
        &[
            &format!("-D{SERVER}.port={port}"),
            &format!("-D{SERVER}.expectedFPSetCount=2"),
            SERVER,
            "-checkpoint",
            "1",
            "-metadir",
            "meta",
            "ViewLasso",
        ],
    );
    common::assert_declined(
        &output,
        "the engine declined: unsupported: -checkpoint or -recover with temporal properties",
        "temporal checkpoint",
    );
    assert!(!directory.join("meta").exists());
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn a_server_reports_its_metadir_failure_after_sany() {
    let fixture =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../tests/fixtures/counter");
    let path = std::path::Path::new("Counter.cfg").join("70-01-01-00-00-00.000");
    let message = format!(
        "TLC could not make a directory {} for the disk files it needs to write.",
        path.display()
    );
    for tool in [false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_prove-it"));
        command
            .current_dir(&fixture)
            .args([SERVER, "-checkpoint", "1", "-metadir", "Counter.cfg"])
            .env("TZ", "UTC")
            .env("PROVE_IT_TEST_NOW", "0");
        if tool {
            command.arg("-tool");
        }
        let output = command.arg("Counter").output().unwrap();
        assert_eq!(output.status.code(), Some(1));
        let report = common::stdout(&output);
        let exception = if tool {
            format!("@!@!@STARTMSG 2163:0 @!@!@\n{message}\n@!@!@ENDMSG 2163 @!@!@")
        } else {
            message.clone()
        };
        let error = format!(
            "TLC threw an unexpected exception.\nThis was probably caused by an error in the spec or model.\nSee the User Output or TLC Console for clues to what happened.\nThe exception was a java.lang.RuntimeException\n: {exception}"
        );
        let error = if tool {
            format!("@!@!@STARTMSG 1000:1 @!@!@\n{error}\n@!@!@ENDMSG 1000 @!@!@\n")
        } else {
            format!("Error: {error}\n")
        };
        let startup = report
            .strip_suffix(&error)
            .unwrap_or_else(|| panic!("{report}"));
        assert!(
            startup
                .lines()
                .any(|line| line == "Semantic processing of module Counter"),
            "{startup}"
        );
        assert!(startup.contains("Starting... ("), "{startup}");
        let end = if cfg!(windows) { "\r\n" } else { "\n" };
        let stack = format!(
            "Exception in thread \"main\" java.lang.NullPointerException: Cannot read field \"es\" because \"server\" is null{end}\tat tlc2.tool.distributed.TLCServer.main(TLCServer.java:746){end}"
        );
        assert_eq!(output.stderr, stack.as_bytes());
    }
}
