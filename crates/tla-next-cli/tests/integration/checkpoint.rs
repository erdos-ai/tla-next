//! `-checkpoint` and `-recover` of the binary's own checkpoint: a run killed after it wrote one
//! goes on from it under `-recover` to the end a run straight through reaches.

use crate::common;

use std::path::{MAIN_SEPARATOR, Path};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use crate::common::{run, stdout};

const SPEC: &str = "---- MODULE Grid ----
EXTENDS Naturals
CONSTANT N
VARIABLES x, y
Init == x = 0 /\\ y = 0
Next == \\/ x < N /\\ x' = x + 1 /\\ UNCHANGED y
        \\/ y < N /\\ y' = y + 1 /\\ UNCHANGED x
        \\/ x = N /\\ y = N /\\ UNCHANGED <<x, y>>
====
";

const CONFIG: &str = "CONSTANT N = 60\nINIT Init\nNEXT Next\n";

// The lines of a run's end that don't depend on when it ran or how it got there.
fn ending(output: &str) -> Vec<&str> {
    output
        .lines()
        .filter(|line| {
            line.starts_with("Model checking completed")
                || line.contains("distinct states found")
                || line.starts_with("The depth of the complete state graph")
        })
        .map(|line| {
            // The generated states, which TLC counts from the recovered ones.
            line.split_once(" states generated, ")
                .map_or(line, |(_, rest)| rest)
        })
        .collect()
}

// The checkpoint directory under `meta` the run made, once it holds a checkpoint.
fn find_checkpoint(meta: &Path) -> Option<String> {
    let entry = std::fs::read_dir(meta).ok()?.flatten().next()?;
    entry.path().join("tla-next.chkpt").is_file().then(|| {
        Path::new("meta")
            .join(entry.file_name())
            .display()
            .to_string()
    })
}

// Wait past `transaction::HOLD` so checkpoint output has streamed before killing the run.
fn checkpoint_and_kill(directory: &Path, mut command: Command) -> (String, String) {
    let started = Instant::now();
    let mut child = command
        .args(["-noTE", "-checkpoint", "1", "-metadir", "meta", "Grid"])
        .env("TLA_NEXT_TEST_CHECKPOINT_EVERY_LEVEL", "1")
        .env("TLA_NEXT_TEST_CHECKPOINT_PAUSE_MS", "80")
        .current_dir(directory)
        .stdout(Stdio::piped())
        .spawn()
        .expect("the binary runs");
    let deadline = Instant::now() + Duration::from_secs(60);
    let checkpoint = loop {
        if let Some(checkpoint) = find_checkpoint(&directory.join("meta")) {
            break checkpoint;
        }
        assert!(Instant::now() < deadline, "no checkpoint was written");
        std::thread::sleep(Duration::from_millis(20));
    };
    std::thread::sleep(Duration::from_millis(3500).saturating_sub(started.elapsed()));
    child.kill().expect("the run is killed");
    let killed = stdout(&child.wait_with_output().expect("the killed run's output"));
    assert!(
        !killed.contains("Model checking completed"),
        "the run ended before it was killed:\n{killed}"
    );
    (checkpoint, killed)
}

fn recovered_counts(output: &str) -> Option<(u64, u64)> {
    let rest = output
        .lines()
        .find_map(|line| line.strip_prefix("Recovery completed. "))?;
    let (examined, queued) = rest.split_once(" states examined. ")?;
    let queued = queued.strip_suffix(" states on queue.")?;
    Some((examined.parse().ok()?, queued.parse().ok()?))
}

fn distinct_found(output: &str) -> Option<u64> {
    output.lines().find_map(|line| {
        let (_, rest) = line.split_once(" states generated, ")?;
        rest.strip_suffix(" distinct states found, 0 states left on queue.")?
            .parse()
            .ok()
    })
}

#[test]
fn recovers_a_spilled_multi_worker_checkpoint_with_either_budget() {
    let directory =
        std::env::temp_dir().join(format!("tla-next-cli-checkpoint-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).expect("a directory");
    let spec = SPEC.replace("Init == x = 0", "Init == x \\in 0..23");
    std::fs::write(directory.join("Grid.tla"), spec).expect("a spec");
    std::fs::write(directory.join("Grid.cfg"), CONFIG).expect("a configuration");

    let through = stdout(&run(&directory, &["-noTE", "Grid"]));
    let expected = ending(&through);
    assert_eq!(expected.len(), 3, "{through}");

    let spill = directory.join("spill");
    std::fs::create_dir(&spill).expect("a spill directory");
    let mut command = Command::new(env!("CARGO_BIN_EXE_tla-next"));
    command
        .args(["-workers", "4"])
        .env("TLA_NEXT_SPILL_AT", "8")
        .env("TLA_NEXT_SHARED_LEVEL", "1")
        .env("TLA_NEXT_TEST_PROGRESS_AT", "0")
        .env("TMPDIR", &spill)
        .env("TMP", &spill)
        .env("TEMP", &spill);
    let (checkpoint, killed) = checkpoint_and_kill(&directory, command);
    if std::thread::available_parallelism().is_ok_and(|n| n.get() > 1) {
        assert!(killed.contains("Progress("), "{killed}");
    }
    let files: Vec<_> = std::fs::read_dir(&spill)
        .expect("the spill directory")
        .map(|entry| entry.expect("a spill file").path())
        .collect();
    for extension in ["fps", "states"] {
        assert!(
            files
                .iter()
                .any(|file| file.extension().is_some_and(|ext| ext == extension)),
            "{files:?}"
        );
    }
    std::fs::remove_dir_all(spill).expect("removed the killed process's spill files");
    assert!(
        killed
            .lines()
            .any(|line| line == format!("Checkpointing of run {checkpoint}")),
        "{killed}"
    );
    assert!(killed.contains("Checkpointing completed at ("), "{killed}");
    let meta = directory.join(&checkpoint);
    let snapshot = std::fs::read(meta.join("tla-next.chkpt")).expect("the checkpoint");

    let recover = |threshold: &str| {
        std::fs::create_dir_all(&meta).expect("the recovery directory");
        std::fs::write(meta.join("tla-next.chkpt"), &snapshot).expect("restored the checkpoint");
        let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
            .env("TLA_NEXT_SPILL_AT", threshold)
            .args(["-workers", "4", "-noTE", "-recover", &checkpoint, "Grid"])
            .env("TLA_NEXT_SHARED_LEVEL", "1")
            .current_dir(&directory)
            .output()
            .expect("the binary runs");
        let recovered = stdout(&output);
        assert_eq!(output.status.code(), Some(0), "{recovered}");
        assert!(output.stderr.is_empty(), "{:?}", output.stderr);
        assert!(
            recovered.lines().any(|line| line
                == format!("Starting recovery from checkpoint {checkpoint}{MAIN_SEPARATOR}")),
            "{recovered}"
        );
        let (examined, queued) = recovered_counts(&recovered).expect("a recovery");
        assert!(examined > 17 && queued > 0, "{recovered}");
        assert!(
            !recovered.contains("Computing initial states"),
            "{recovered}"
        );
        assert_eq!(ending(&recovered), expected, "{recovered}");
        let counts = recovered
            .lines()
            .find(|line| line.contains(" states generated, "))
            .expect("the state counts");
        assert!(!meta.exists(), "{checkpoint}");
        counts.to_owned()
    };
    assert_eq!(recover("10000"), recover("17"));
    std::fs::remove_dir_all(&directory).ok();
}

#[test]
fn recovers_the_same_trace_from_spilled_and_in_memory_fingerprints() {
    let directory =
        std::env::temp_dir().join(format!("tla-next-checkpoint-trace-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).expect("a directory");
    let spec = SPEC.replace("        \\/ x = N /\\ y = N /\\ UNCHANGED <<x, y>>\n", "");
    std::fs::write(directory.join("Grid.tla"), spec).expect("a spec");
    std::fs::write(directory.join("Grid.cfg"), CONFIG.replace("60", "10"))
        .expect("a configuration");
    let check = |threshold, args: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_tla-next"))
            .args(["-noTE"])
            .args(args)
            .arg("Grid")
            .env("TLA_NEXT_SPILL_AT", threshold)
            .env("TLA_NEXT_FP_VERIFY", "1")
            .env("TLA_NEXT_TEST_CHECKPOINT_EVERY_LEVEL", "1")
            .current_dir(&directory)
            .output()
            .expect("the binary runs");
        let text = stdout(&output).replace("\r\n", "\n");
        assert_eq!(output.status.code(), Some(11), "{text}");
        assert!(output.stderr.is_empty(), "{:?}", output.stderr);
        let (_, trace) = text
            .split_once("Error: Deadlock reached.\n")
            .expect("a deadlock");
        trace
            .split_once(" states generated, ")
            .expect("the trace and counts")
            .0
            .rsplit_once('\n')
            .expect("the last trace state")
            .0
            .to_owned()
    };
    let expected = check("1000", &[]);
    assert!(expected.contains("State 21:"));
    let mut snapshots = Vec::new();
    for threshold in ["5", "1000"] {
        assert_eq!(
            check(threshold, &["-checkpoint", "1", "-metadir", "meta"]),
            expected
        );
        let checkpoint = find_checkpoint(&directory.join("meta")).expect("the last checkpoint");
        snapshots.push(
            std::fs::read(directory.join(&checkpoint).join("tla-next.chkpt"))
                .expect("a checkpoint"),
        );
        assert_eq!(check("7", &["-recover", &checkpoint]), expected);
        std::fs::remove_dir_all(directory.join("meta")).expect("removed the checkpoint");
    }
    assert_eq!(snapshots[0], snapshots[1]);
    std::fs::remove_dir_all(directory).expect("removed");
}

fn is_metadir_name(name: &str) -> bool {
    name.len() == 21
        && name.char_indices().all(|(index, character)| match index {
            2 | 5 | 8 | 11 | 14 => character == '-',
            17 => character == '.',
            _ => character.is_ascii_digit(),
        })
}

#[test]
fn recovers_as_tlc_with_assumptions_a_dump_and_other_settings() {
    let directory = std::env::temp_dir().join(format!(
        "tla-next-cli-recover-as-tlc-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).expect("a directory");
    let assumed = SPEC.replace("VARIABLES x, y\n", "VARIABLES x, y\nASSUME N > 2\n");
    std::fs::write(directory.join("Grid.tla"), assumed).expect("a spec");
    std::fs::write(directory.join("Grid.cfg"), CONFIG).expect("a configuration");
    let through = stdout(&run(&directory, &["-noTE", "Grid"]));
    let expected = ending(&through);

    let (checkpoint, _) =
        checkpoint_and_kill(&directory, Command::new(env!("CARGO_BIN_EXE_tla-next")));
    let name = Path::new(&checkpoint)
        .file_name()
        .unwrap()
        .to_str()
        .unwrap();
    assert!(is_metadir_name(name), "{name}");
    let saved =
        std::fs::read(directory.join(&checkpoint).join("tla-next.chkpt")).expect("the checkpoint");
    let restore = || {
        std::fs::create_dir_all(directory.join(&checkpoint)).expect("the run's directory");
        std::fs::write(directory.join(&checkpoint).join("tla-next.chkpt"), &saved)
            .expect("the checkpoint");
    };

    let dumped = stdout(&run(
        &directory,
        &[
            "-noTE",
            "-recover",
            &checkpoint,
            "-dump",
            "states.dump",
            "Grid",
        ],
    ));
    assert_eq!(ending(&dumped), expected, "{dumped}");
    let (examined, _) = recovered_counts(&dumped).expect("a recovery");
    let distinct = distinct_found(&dumped).expect("a count of states");
    let dump = std::fs::read_to_string(directory.join("states.dump")).expect("the dump");
    assert_eq!(dump.lines().next(), Some("State 1:"), "{dump}");
    assert_eq!(
        dump.lines()
            .filter(|line| line.starts_with("State "))
            .count() as u64,
        distinct - examined,
        "{dump}"
    );

    let warning = "Recovering this checkpoint with different settings can produce inconsistent \
                   state counts and counterexamples with missing or incorrect states. Results may \
                   be unreliable.\n\
                   The checkpoint was created with -seed 0 -fp 0 -workers 1 (fingerprint \
                   -7992595565342442794).\n\
                   This run is using -seed 7 -fp 0 -workers 1 (fingerprint \
                   -7992595565342442794).\n\
                   Changed: seed.\n\
                   To match the checkpoint, rerun with -seed 0 -fp 0 -workers 1.\n\
                   Recovery will continue with the current settings at your own risk.";
    restore();
    let reseeded = stdout(&run(
        &directory,
        &["-noTE", "-recover", &checkpoint, "-seed", "7", "Grid"],
    ));
    assert!(
        reseeded.contains(&format!(
            "Starting recovery from checkpoint {checkpoint}{MAIN_SEPARATOR}\nWarning: {warning}\n\
             (Use the -nowarning option to disable this warning.)\nRecovery completed. "
        )),
        "{reseeded}"
    );
    assert_eq!(ending(&reseeded), expected, "{reseeded}");
    restore();
    let tool = stdout(&run(
        &directory,
        &[
            "-noTE",
            "-tool",
            "-recover",
            &checkpoint,
            "-seed",
            "7",
            "Grid",
        ],
    ));
    assert!(
        tool.contains(&format!(
            "@!@!@ENDMSG 2197 @!@!@\n@!@!@STARTMSG 2285:3 @!@!@\n{warning}\n\
             @!@!@ENDMSG 2285 @!@!@\n@!@!@STARTMSG 2198:0 @!@!@\n"
        )),
        "{tool}"
    );

    restore();
    let workers = run(
        &directory,
        &["-noTE", "-recover", &checkpoint, "-workers", "2", "Grid"],
    );
    assert_eq!(
        String::from_utf8_lossy(&workers.stderr),
        "tla-next: not native yet: -recover with another number of workers than the \
         checkpoint's\n"
    );
    assert_eq!(
        std::fs::read(directory.join(&checkpoint).join("tla-next.chkpt")).ok(),
        Some(saved.clone())
    );

    restore();
    let large = std::fs::File::create(directory.join("large.dump")).expect("a dump");
    large.set_len((64 << 20) + 1).expect("a large dump");
    drop(large);
    let unkept = run(
        &directory,
        &[
            "-noTE",
            "-recover",
            &checkpoint,
            "-workers",
            "2",
            "-dump",
            "large.dump",
            "Grid",
        ],
    );
    assert_eq!(
        String::from_utf8_lossy(&unkept.stderr),
        "tla-next: not native yet: -recover with -dump into a file it can't keep\n"
    );
    assert_eq!(
        std::fs::metadata(directory.join("large.dump"))
            .expect("the dump")
            .len(),
        (64 << 20) + 1
    );
    assert_eq!(
        std::fs::read(directory.join(&checkpoint).join("tla-next.chkpt")).ok(),
        Some(saved)
    );
    std::fs::remove_dir_all(&directory).ok();
}

const EPOCH_METADIR: &str = "70-01-01-00-00-00.000";

fn at_epoch(directory: &Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_tla-next"));
    command
        .current_dir(directory)
        .env("TZ", "UTC")
        .env("TLA_NEXT_TEST_NOW", "0");
    command
}

#[test]
fn reports_a_metadir_it_cant_make_as_tlc() {
    let directory =
        std::env::temp_dir().join(format!("tla-next-cli-metadir-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).expect("a directory");
    std::fs::write(directory.join("Grid.tla"), SPEC).expect("a spec");
    std::fs::write(directory.join("Grid.cfg"), CONFIG).expect("a configuration");
    std::fs::write(directory.join("afile"), "").expect("a file in the metadir's way");
    let path = Path::new("afile").join("x").join(EPOCH_METADIR);
    let end = if cfg!(windows) { "\r\n" } else { "\n" };
    for is_tool in [false, true] {
        let mut args = vec!["-noTE", "-checkpoint", "1", "-metadir", "afile//x/"];
        if is_tool {
            args.push("-tool");
        }
        args.push("Grid");
        let output = at_epoch(&directory).args(args).output().unwrap();
        assert_eq!(output.status.code(), Some(1));
        assert!(output.stdout.is_empty(), "{}", stdout(&output));
        let stderr = String::from_utf8_lossy(&output.stderr);
        let message = format!(
            "TLC could not make a directory {} for the disk files it needs to write.",
            path.display()
        );
        let message = if is_tool {
            format!("@!@!@STARTMSG 2163:0 @!@!@\n{message}\n@!@!@ENDMSG 2163 @!@!@")
        } else {
            message
        };
        assert_eq!(
            stderr,
            format!(
                "Exception in thread \"main\" util.Assert$TLCRuntimeException: {message}{end}\
                 \tat util.Assert.fail(Assert.java:86){end}\
                 \tat util.FileUtil.makeMetaDir(FileUtil.java:300){end}\
                 \tat tlc2.TLC.handleParameters(TLC.java:1283){end}\
                 \tat tlc2.TLC.main(TLC.java:320){end}"
            )
        );
    }
    std::fs::remove_dir_all(&directory).ok();
}

#[test]
fn checkpoints_beside_an_existing_run() {
    let directory = std::env::temp_dir().join(format!(
        "tla-next-cli-metadir-collision-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&directory);
    let meta = directory.join("meta");
    let original = meta.join(EPOCH_METADIR);
    std::fs::create_dir_all(&original).unwrap();
    std::fs::write(original.join("keep"), "previous run").unwrap();
    std::fs::write(directory.join("Grid.tla"), SPEC).unwrap();
    std::fs::write(directory.join("Grid.cfg"), CONFIG.replace("60", "3")).unwrap();
    let args = ["-noTE", "-checkpoint", "1", "-metadir", "meta"];
    let output = at_epoch(&directory)
        .args(args)
        .arg("Grid")
        .env("TLA_NEXT_TEST_CHECKPOINT_EVERY_LEVEL", "1")
        .output()
        .unwrap();
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(0), "{text}");
    let run = text
        .lines()
        .find_map(|line| line.strip_prefix("Checkpointing of run "))
        .expect("a checkpoint");
    let reported = Path::new(run);
    assert_eq!(
        reported.parent().unwrap(),
        common::get_working_path(&directory).join("meta")
    );
    let name = reported.file_name().unwrap().to_str().unwrap();
    assert!(
        name.strip_prefix(EPOCH_METADIR)
            .and_then(|suffix| suffix.parse::<u64>().ok())
            .is_some(),
        "{name}"
    );
    assert_eq!(std::fs::read_dir(&meta).unwrap().count(), 1);

    let declined = at_epoch(&directory)
        .args(args)
        .args(["-workers", "2", "-dump", "dot", "graph", "Grid"])
        .output()
        .unwrap();
    common::assert_declined(
        &declined,
        "-dump dot with several workers",
        "after the collision",
    );
    assert_eq!(std::fs::read_dir(&meta).unwrap().count(), 1);
    assert!(!directory.join("graph.dot").exists());
    assert_eq!(
        std::fs::read_to_string(original.join("keep")).unwrap(),
        "previous run"
    );
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn cleans_up_the_states_directory() {
    let directory =
        std::env::temp_dir().join(format!("tla-next-cli-cleanup-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).expect("a directory");
    std::fs::write(directory.join("Grid.tla"), SPEC).expect("a spec");
    std::fs::write(
        directory.join("Grid.cfg"),
        "CONSTANT N = 3\nINIT Init\nNEXT Next\n",
    )
    .expect("a configuration");
    let states = directory.join("states");
    let fill = || {
        std::fs::create_dir_all(states.join("old/deeper")).expect("an old run");
        std::fs::write(states.join("old/deeper/Grid.st"), "trace").expect("a file");
        std::fs::write(states.join("top"), "").expect("a file");
    };

    fill();
    let cleaned = run(&directory, &["-noTE", "-cleanup", "Grid"]);
    assert_eq!(cleaned.status.code(), Some(0), "{}", stdout(&cleaned));
    assert!(!states.join("old").exists() && !states.join("top").exists());
    assert!(
        std::fs::read_dir(&directory)
            .expect("the directory")
            .all(|entry| !entry
                .expect("an entry")
                .file_name()
                .to_string_lossy()
                .starts_with('.')),
        "nothing left aside"
    );

    fill();
    let declined = run(
        &directory,
        &[
            "-noTE", "-cleanup", "-workers", "2", "-dump", "dot", "graph", "Grid",
        ],
    );
    assert_eq!(
        String::from_utf8_lossy(&declined.stderr),
        "tla-next: not native yet: -dump dot with several workers\n"
    );
    assert_eq!(
        std::fs::read_to_string(states.join("old/deeper/Grid.st"))
            .ok()
            .as_deref(),
        Some("trace")
    );

    #[cfg(unix)]
    {
        std::fs::create_dir_all(directory.join("kept")).expect("a directory");
        std::os::unix::fs::symlink("../kept", states.join("link")).expect("a link");
        let linked = run(&directory, &["-noTE", "-cleanup", "Grid"]);
        assert_eq!(
            String::from_utf8_lossy(&linked.stderr),
            "tla-next: not native yet: -cleanup of a states directory with a link, or what TLC \
             can't delete\n"
        );
        assert!(states.join("top").exists());
        std::fs::remove_file(states.join("link")).expect("the link removed");

        use std::os::unix::fs::PermissionsExt;
        let deeper = states.join("old/deeper");
        std::fs::set_permissions(&deeper, std::fs::Permissions::from_mode(0o555))
            .expect("a read-only directory");
        let read_only = run(&directory, &["-noTE", "-cleanup", "Grid"]);
        std::fs::set_permissions(&deeper, std::fs::Permissions::from_mode(0o755))
            .expect("a writable directory");
        assert_eq!(
            String::from_utf8_lossy(&read_only.stderr),
            "tla-next: not native yet: -cleanup of a states directory with a link, or what TLC \
             can't delete\n"
        );
        assert!(states.join("old/deeper/Grid.st").exists());
    }

    let recovering = run(
        &directory,
        &["-noTE", "-cleanup", "-recover", "nope", "Grid"],
    );
    assert_ne!(recovering.status.code(), Some(0));
    assert!(states.join("old/deeper/Grid.st").exists());
    std::fs::remove_dir_all(&directory).ok();
}
