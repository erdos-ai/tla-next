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
            .arg(SERVER)
            .args(args)
            .output()
            .unwrap();
        let text = String::from_utf8(output.stdout).unwrap();
        let mut lines = text.lines();
        assert!(
            lines
                .next()
                .unwrap()
                .starts_with("TLC2 TLC Server Version "),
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
    use std::io::{BufRead, BufReader, Read};
    use std::process::Stdio;

    let root = std::env::temp_dir().join(format!(
        "prove-it-dist-counter-{case}-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&root).unwrap();
    let fixture =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../tests/fixtures/counter");
    std::fs::copy(fixture.join("Counter.tla"), root.join("Counter.tla")).unwrap();
    let mut config = std::fs::read_to_string(fixture.join("Counter.cfg")).unwrap();
    config.push_str(cfg);
    std::fs::write(root.join("Counter.cfg"), config).unwrap();
    let mut server = common::Process::run(
        Command::new(env!("CARGO_BIN_EXE_prove-it"))
            .args(["-Dtlc2.tool.distributed.TLCServer.port=0", SERVER])
            .args(args)
            .arg("Counter")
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
