use std::{fs, process::Command};

use super::transcript;

#[test]
fn depth_limit_and_incomplete_successor_leave_trace_files_untouched() {
    let directory = std::env::temp_dir().join(format!(
        "prove-it-dfid-incomplete-dump-{}",
        std::process::id()
    ));
    fs::create_dir_all(&directory).unwrap();
    fs::write(directory.join("M.tla"), include_str!("incomplete-dump.tla")).unwrap();
    fs::write(directory.join("M.cfg"), include_str!("incomplete.cfg")).unwrap();
    fs::write(directory.join("trace.json"), b"previous dump\n").unwrap();

    for (limit, exit, expected) in [
        ("3", 0, include_str!("incomplete-dump.3.out")),
        ("4", 75, include_str!("incomplete-dump.4.out")),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_prove-it"))
            .args(["-tool", "-workers", "1", "-fp", "0", "-seed", "4"])
            .args(["-dfid", limit, "-generateSpecTE"])
            .args(["-dumpTrace", "json", "trace.json"])
            .args(["-dumpTrace", "tlc", "trace.bin", "M"])
            .current_dir(&directory)
            .output()
            .unwrap();
        assert_eq!(
            output.status.code(),
            Some(exit),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(output.stderr.is_empty());
        assert_eq!(
            transcript(&String::from_utf8_lossy(&output.stdout)),
            expected
        );
        assert_eq!(
            fs::read(directory.join("trace.json")).unwrap(),
            b"previous dump\n"
        );
        assert!(!directory.join("trace.bin").exists());
        assert!(fs::read_dir(&directory).unwrap().all(|entry| {
            !entry
                .unwrap()
                .file_name()
                .to_string_lossy()
                .contains("_TTrace")
        }));
    }
    fs::remove_dir_all(directory).unwrap();
}
