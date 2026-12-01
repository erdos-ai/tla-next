//! `pcal.trans` on the PlusCal fixtures (`fixtures/pluscal`): each run either declines or prints,
//! exits with and writes what the recorded translator did.

use std::path::Path;
use std::process::Command;

#[test]
fn translates_each_fixture_as_pcal_trans_does_or_declines() {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/pluscal");
    let mut names: Vec<_> = std::fs::read_dir(&fixtures)
        .expect("the fixtures")
        .flatten()
        .filter(|entry| entry.path().is_dir())
        .map(|entry| entry.file_name().to_string_lossy().into_owned())
        .collect();
    names.sort();
    let mut native = 0;
    for name in &names {
        let fixture = fixtures.join(name);
        let directory =
            std::env::temp_dir().join(format!("prove-it-pcal-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir_all(&directory).expect("a directory");
        let input =
            std::fs::read(fixture.join("input").join(format!("{name}.tla"))).expect("the input");
        std::fs::write(directory.join(format!("{name}.tla")), &input).expect("the module");
        let args: Vec<String> = std::fs::read_to_string(fixture.join("args"))
            .map(|text| text.lines().map(str::to_owned).collect())
            .unwrap_or_default();
        let output = Command::new(env!("CARGO_BIN_EXE_prove-it"))
            .arg("pcal.trans")
            .args(&args)
            .arg(name)
            .current_dir(&directory)
            .output()
            .expect("the binary runs");
        let stderr = String::from_utf8_lossy(&output.stderr);
        if stderr.contains("prove-it: not native yet: ") {
            // A declined run writes nothing.
            assert_eq!(
                std::fs::read(directory.join(format!("{name}.tla"))).unwrap(),
                input,
                "{name}"
            );
            assert!(!directory.join(format!("{name}.cfg")).exists(), "{name}");
            std::fs::remove_dir_all(&directory).ok();
            continue;
        }
        native += 1;
        let expected = fixture.join("expected");
        let log = std::fs::read_to_string(expected.join("stdout")).unwrap();
        assert_eq!(String::from_utf8_lossy(&output.stdout), log, "{name}");
        let status = std::fs::read_to_string(expected.join("status")).unwrap();
        assert_eq!(output.status.code(), status.trim().parse().ok(), "{name}");
        assert_eq!(
            stderr,
            std::fs::read_to_string(expected.join("stderr")).unwrap_or_default(),
            "{name}"
        );
        for file in [format!("{name}.tla"), format!("{name}.cfg")] {
            let written = std::fs::read(directory.join(&file)).ok();
            // The recorder omits a module whose translation was byte-identical to its input on Unix.
            let recorded = std::fs::read(expected.join(&file))
                .ok()
                .or_else(|| file.ends_with(".tla").then(|| input.clone()));
            let rewrote = log
                .lines()
                .any(|line| line == format!("New file {file} written."));
            let expected = recorded.map(|bytes| {
                if cfg!(windows) && rewrote {
                    String::from_utf8(bytes)
                        .unwrap()
                        .replace('\n', "\r\n")
                        .into_bytes()
                } else {
                    bytes
                }
            });
            assert_eq!(written, expected, "{name}: {file}");
        }
        std::fs::remove_dir_all(&directory).ok();
    }
    // The uniprocess algorithms, and the command line's options and errors.
    assert!(native >= 29, "{native} of {} ran natively", names.len());
}
