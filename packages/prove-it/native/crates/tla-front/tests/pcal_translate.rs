//! The native PlusCal translation against pcal.trans: each module in `tests/pcal-translations`
//! holds the translation pcal.trans wrote for it, at the commit `TLC_COMMIT` names, and the
//! native translation must match the lines between BEGIN TRANSLATION and END TRANSLATION.

use std::fs;
use std::path::Path;

use tla_front::pcal::{PcalSession, split_module_lines};

fn recorded_translation(source: &str) -> Vec<&str> {
    let lines = split_module_lines(source);
    let begin = lines
        .iter()
        .position(|line| line.contains("BEGIN TRANSLATION"))
        .expect("a BEGIN TRANSLATION line");
    let end = lines
        .iter()
        .position(|line| line.contains("END TRANSLATION"))
        .expect("an END TRANSLATION line");
    lines[begin + 1..end].to_vec()
}

#[test]
fn splits_lines_like_read_all_lines() {
    assert_eq!(
        split_module_lines("a\r\nb\rc\n\nd"),
        ["a", "b", "c", "", "d"]
    );
    assert_eq!(split_module_lines("a\n"), ["a"]);
    assert!(split_module_lines("").is_empty());
}

#[test]
fn translates_like_pcal_trans() {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/pcal-translations");
    let mut paths: Vec<_> = fs::read_dir(&directory)
        .expect("the translations directory")
        .map(|entry| entry.expect("an entry").path())
        .collect();
    paths.sort();
    assert!(!paths.is_empty());
    let mut failures = Vec::new();
    for path in &paths {
        let source = fs::read_to_string(path).expect("a module");
        let lines = split_module_lines(&source);
        let mut session = PcalSession::new();
        let expected = recorded_translation(&source);
        match session.translate(&lines) {
            Ok(actual) if actual == expected => {}
            Ok(actual) => failures.push(format!(
                "{}:\n--- expected\n{}\n--- actual\n{}",
                path.display(),
                expected.join("\n"),
                actual.join("\n")
            )),
            Err(failure) => failures.push(format!("{}: {failure:?}", path.display())),
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}
