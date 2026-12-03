//! SANY's own command line, `tla2sany.SANY`: its switches, its report of each module it names and
//! its exit codes. Each case of `sany/cases.txt` runs in a copy of `sany/specs`, and
//! `sany/recorded` holds what `java -cp tla2tools.jar <case>` printed on stdout and stderr and its
//! exit status, with the directory as `{directory}`, recorded with TLC 40a7882, whose
//! `tla2sany.drivers` and `util` packages are d8fb231's.

use crate::common;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn run(directory: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .args(args)
        .current_dir(directory)
        .env_remove("CLASSPATH")
        .output()
        .expect("the binary runs")
}

fn copy_directory(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).expect("a directory");
    for entry in std::fs::read_dir(from).expect("the fixtures") {
        let path = entry.expect("an entry").path();
        let target = to.join(path.file_name().expect("a name"));
        if path.is_dir() {
            copy_directory(&path, &target);
        } else {
            std::fs::copy(&path, &target).expect("a fixture file");
        }
    }
}

fn get_specs(name: &str) -> PathBuf {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/sany");
    let directory =
        std::env::temp_dir().join(format!("tla-next-sany-{name}-{}", std::process::id()));
    copy_directory(&fixtures.join("specs"), &directory);
    common::get_working_path(&directory)
}

#[test]
fn runs_sanys_command_line_as_sany_does() {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/sany");
    let cases = std::fs::read_to_string(fixtures.join("cases.txt")).expect("the cases");
    let directory = get_specs("cases");
    let read = |name: &str, extension: &str| {
        let recorded = std::fs::read_to_string(
            fixtures
                .join("recorded")
                .join(format!("{name}.{extension}")),
        )
        .unwrap_or_default();
        recorded
            .split_inclusive('\n')
            .map(|line| {
                if line.starts_with("Parsing file ") {
                    line.replace('/', std::path::MAIN_SEPARATOR_STR)
                } else {
                    line.to_owned()
                }
            })
            .collect::<String>()
            .replace("{directory}", &directory.display().to_string())
    };
    for case in cases.lines() {
        let (name, args) = case.split_once('|').expect("a name and arguments");
        let output = run(&directory, &args.split(' ').collect::<Vec<_>>());
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(stdout, read(name, "out"), "{name}: {stderr}");
        assert_eq!(stderr, read(name, "err"), "{name}");
        let status: i32 = read(name, "status").trim().parse().expect("a status");
        assert_eq!(output.status.code(), Some(status), "{name}");
    }
}

/// SANY copies a standard module out of its jar into a directory `Files.createTempDirectory`
/// names at random, as TLC does, which the binary names as it does for TLC.
#[test]
fn names_a_standard_module_as_tlc_does() {
    let directory = get_specs("standard");
    std::fs::write(
        directory.join("N.tla"),
        "---- MODULE N ----\nEXTENDS Naturals\nA == 1 + 1\n====\n",
    )
    .expect("a module");
    let output = run(&directory, &["tla2sany.SANY", "N.tla"]);
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(0), "{stdout}");
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(
        lines[..4],
        [
            "",
            "****** SANY2 Version 2.2 created 08 July 2020",
            "",
            &format!("Parsing file {}", directory.join("N.tla").display())
        ]
    );
    let sep = std::path::MAIN_SEPARATOR;
    assert!(
        lines[4].starts_with("Parsing file ")
            && lines[4].contains(&format!("{sep}tlc-"))
            && lines[4].ends_with(&format!("{sep}Naturals.tla")),
        "{stdout}"
    );
    assert_eq!(
        lines[5..],
        [
            "Semantic processing of module Naturals",
            "Semantic processing of module N",
            "Linting of module N"
        ]
    );
}

#[test]
fn declines_what_it_doesnt_reproduce() {
    let directory = get_specs("declines");
    for (args, reason) in [
        (
            &["tla2sany.SANY", "-d", "M.tla"][..],
            "SANY's -d, its semantic graph explorer",
        ),
        (
            &["-cp", "tla2tools.jar:lib", "tla2sany.SANY", "U"],
            "SANY's modules on a class path other than the tools jar",
        ),
        (
            &["tla2sany.SANY", "SequencesExt"],
            "a module of the CommunityModules TLC's jar bundles",
        ),
        // SANY looks for a standard module by the whole name, so this one names none.
        (
            &["tla2sany.SANY", "nodir/Naturals.tla"],
            "SANY's message for a missing file named with a directory",
        ),
        (
            &["tla2sany.SANY", "-suppressMessages", "4800", "M.tla"],
            "SANY's message codes of -suppressMessages or -messagesAsErrors other than its linter's",
        ),
        (
            &[
                "-Dtla2sany.SANY.errors2stderr=true",
                "tla2sany.SANY",
                "M.tla",
            ],
            "the system property tla2sany.SANY.errors2stderr",
        ),
        (
            &["-Duser.dir=/", "tla2sany.SANY", "M.tla"],
            "SANY with the system property user.dir",
        ),
        (
            &["-Dtla-ts.tlc=1.7.4", "tla2sany.SANY", "M.tla"],
            "TLC 1.7.4",
        ),
    ] {
        let output = run(&directory, args);
        assert_eq!(output.status.code(), Some(1), "{args:?}");
        assert_eq!(output.stdout, b"", "{args:?}");
        assert_eq!(
            String::from_utf8_lossy(&output.stderr),
            format!("tla-next: not native yet: {reason}\n"),
            "{args:?}"
        );
    }
}

#[test]
fn declines_a_class_path_from_the_environment() {
    let directory = get_specs("declines-classpath");
    let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .args(["tla2sany.SANY", "U"])
        .current_dir(&directory)
        .env("CLASSPATH", "tla2tools.jar:lib")
        .output()
        .expect("the binary runs");
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        String::from_utf8_lossy(&output.stderr),
        "tla-next: not native yet: SANY's modules on a class path from CLASSPATH\n"
    );
}
