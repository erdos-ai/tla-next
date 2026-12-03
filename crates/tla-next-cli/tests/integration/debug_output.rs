use crate::common;

use crate::common::{get_working_path, run, run_named};
use std::{fs, path::Path};

const MODULE: &str = "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = 1\n====\n";

#[test]
fn debug_messages_in_a_breadth_first_search() {
    for (name, flags, expected) in [
        (
            "debug-bfs",
            &[
                "-debug",
                "-noTE",
                "-suppressMessages",
                "2187,2185,2186,2190,2262",
            ][..],
            include_str!("../debug-output/bfs.txt"),
        ),
        (
            "debug-tool",
            &[
                "-debug",
                "-tool",
                "-noTE",
                "-suppressMessages",
                "2187,2185,2186,2190,2200,2262",
            ],
            include_str!("../debug-output/bfs-tool.txt"),
        ),
    ] {
        let args = [flags, &["-fp", "0", "-seed", "42", "M"]].concat();
        let (output, directory) = run_named(name, "M", (MODULE, "INIT Init\nNEXT Next\n"), &args);
        let module = get_working_path(&directory).join("M.tla");
        fs::remove_dir_all(directory).unwrap();
        assert!(output.stderr.is_empty(), "{}", common::stderr(&output));
        assert_eq!(output.status.code(), Some(0));
        assert_eq!(
            output.stdout,
            expected
                .replace("{module}", &module.to_string_lossy())
                .as_bytes()
        );
    }
}

#[test]
fn debug_parameters_contain_the_multiline_initial_state() {
    let module = MODULE.replace("====", "Inv == x = 2\n====");
    let args = [
        "-debug",
        "-noTE",
        "-suppressMessages",
        "2187,2185,2186,2190,2262",
        "-fp",
        "0",
        "-seed",
        "42",
        "M",
    ];
    let (output, directory) = run_named(
        "debug-init",
        "M",
        (&module, "INIT Init\nNEXT Next\nINVARIANT Inv\n"),
        &args,
    );
    let module = get_working_path(&directory).join("M.tla");
    fs::remove_dir_all(directory).unwrap();
    assert!(output.stderr.is_empty(), "{}", common::stderr(&output));
    assert_eq!(output.status.code(), Some(12));
    assert_eq!(
        output.stdout,
        include_str!("../debug-output/initial-invariant.txt")
            .replace("{module}", &module.to_string_lossy())
            .as_bytes()
    );
}

#[test]
fn debug_diagnostics_use_the_options_in_effect_at_the_error() {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/debug-output");
    for (args, expected) in [
        (
            &[
                "-cp",
                "manifest.jar",
                "tlc2.TLC",
                "-debug",
                "-tool",
                "-bogus",
            ][..],
            include_bytes!("../debug-output/bad-option-tool.txt").as_slice(),
        ),
        (
            &["-debug", "-suppressMessages", "2262"],
            include_bytes!("../debug-output/missing.txt").as_slice(),
        ),
    ] {
        let output = run(&directory, args);
        assert!(output.stderr.is_empty(), "{}", common::stderr(&output));
        assert_eq!(output.status.code(), Some(1));
        assert_eq!(output.stdout, expected);
    }
    let output = run(
        &directory,
        &["-cp", "manifest.jar", "tlc2.TLC", "-debug", "-help"],
    );
    let usage = include_str!("../../../tla-next-check/src/tlc_usage.txt");
    assert_eq!(
        output.stdout,
        usage
            .replace("2026.11.16.210943", "2026.12.01.233015")
            .as_bytes()
    );
    assert!(output.stderr.is_empty());
    assert_eq!(output.status.code(), Some(1));
}

#[test]
fn restores_user_output_on_a_decline_and_commits_it_on_a_tlc_error() {
    let directory =
        std::env::temp_dir().join(format!("tla-next-debug-user-file-{}", std::process::id()));
    fs::create_dir_all(&directory).unwrap();
    for flags in [
        &["-debug"][..],
        &[
            "-generate",
            "num=1,file=sim",
            "-coverage",
            "1",
            "-workers",
            "2",
        ],
        &["-terse", "-workers", "2", "-dump", "dot", "out.dot"],
        &["-view", "-workers", "2", "-dump", "dot", "out.dot"],
        &["-inv", "TRUE", "-workers", "2", "-dump", "dot", "out.dot"],
    ] {
        fs::write(directory.join("out"), b"keep").unwrap();
        let args = [&["-userFile", "out", "-userFile", "new"][..], flags, &["M"]].concat();
        let output = run(&directory, &args);
        assert_eq!(output.status.code(), Some(1));
        assert!(output.stdout.is_empty(), "{args:?}");
        assert!(
            common::stderr(&output).starts_with("tla-next: not native yet:"),
            "{args:?}"
        );
        assert_eq!(
            fs::read(directory.join("out")).unwrap(),
            b"keep",
            "{args:?}"
        );
        assert!(!directory.join("new").exists(), "{args:?}");
    }
    let output = run(
        &directory,
        &["-userFile", "out", "-terse", "-bogus", "-userFile", "new"],
    );
    assert_eq!(output.status.code(), Some(1));
    assert!(common::stdout(&output).contains("Error: unrecognized option: -bogus"));
    assert!(output.stderr.is_empty());
    assert!(fs::read(directory.join("out")).unwrap().is_empty());
    assert!(!directory.join("new").exists());
    fs::write(directory.join("out"), b"keep").unwrap();
    let output = run(
        &directory,
        &[
            "-userFile",
            "out",
            "-userFile",
            "new",
            "-generate",
            "num=1,file=sim",
            "-coverage",
            "1",
            "M",
        ],
    );
    assert_eq!(output.status.code(), Some(151));
    assert!(common::stdout(&output).ends_with(
        "Error: TLC encountered the following error when trying to read the configuration file M.cfg:\nFile not found.\n"
    ));
    assert!(output.stderr.is_empty());
    for file in ["out", "new"] {
        assert!(fs::read(directory.join(file)).unwrap().is_empty());
    }
    fs::remove_dir_all(directory).unwrap();
}
