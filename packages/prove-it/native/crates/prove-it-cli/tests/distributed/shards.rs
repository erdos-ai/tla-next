use super::{HeldReply, Process, SERVER, WORKER, kill_with_reply, peer, peer_command, trace};
use std::fs;
use std::io::{BufRead, BufReader, Read};
use std::net::{SocketAddr, TcpListener};
use std::path::{Path, PathBuf};
use std::process::{ChildStdout, Command, Output, Stdio};
use std::sync::mpsc;
use std::thread;

const SHARD: &str = "tlc2.tool.distributed.fp.DistributedFPSet";
const BITS: u8 = 5;
const SPEC: &str = r#"---- MODULE Grid ----
EXTENDS Naturals
VARIABLES x, y
Init == /\ x \in 0..6 /\ y = 0
Next == \/ /\ x' = (x + 1) % 7 /\ UNCHANGED y
        \/ /\ y < 12 /\ y' = y + 1 /\ UNCHANGED x
Safe == y < 12
====
"#;

fn directory(name: &str) -> PathBuf {
    let root = std::env::temp_dir().join(format!("prove-it-shards-{name}-{}", std::process::id()));
    for path in ["first", "second", "worker"] {
        fs::create_dir_all(root.join(path)).unwrap();
    }
    root
}

fn fixture(name: &str, invariant: bool) -> PathBuf {
    let root = directory(name);
    fs::write(root.join("Grid.tla"), SPEC).unwrap();
    let config = if invariant {
        "INIT Init\nNEXT Next\nINVARIANT Safe\n"
    } else {
        "INIT Init\nNEXT Next\n"
    };
    fs::write(root.join("Grid.cfg"), config).unwrap();
    root
}

fn single_node(root: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_prove-it"))
        .args(["-noTE", "-workers", "1", "-fp", "7", "Grid"])
        .current_dir(root)
        .env("PROVE_IT_WORKERS", "1")
        .env("PROVE_IT_STATE_LOG", root.join("single.ndjson"))
        .output()
        .unwrap()
}

struct Server {
    process: Process,
    address: SocketAddr,
    reader: BufReader<ChildStdout>,
    report: String,
}

impl Server {
    fn start(root: &Path, args: &[&str]) -> Self {
        Self::with_report(root, args, 60000)
    }

    fn with_report(root: &Path, args: &[&str], report_ms: u64) -> Self {
        let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
        let address = listener.local_addr().unwrap();
        let mut command = Command::new(env!("CARGO_BIN_EXE_prove-it"));
        command
            .current_dir(root)
            .arg(format!("-D{SERVER}.port={}", address.port()))
            .arg(format!("-D{SERVER}.expectedFPSetCount=2"))
            .arg(format!("-D{SERVER}.report={report_ms}"))
            .arg(SERVER)
            .args(args)
            .env("PROVE_IT_SHARED_LEVEL", "1")
            .env("PROVE_IT_STATE_LOG", root.join("distributed.ndjson"))
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        if args.contains(&"-checkpoint") {
            command
                .env("PROVE_IT_TEST_CHECKPOINT_EVERY_LEVEL", "1")
                .env("PROVE_IT_TEST_CHECKPOINT_PAUSE_MS", "200");
        }
        drop(listener);
        let mut process = Process::run(&mut command);
        let reader = BufReader::new(process.0.stdout.take().unwrap());
        let mut server = Self {
            process,
            address,
            reader,
            report: String::new(),
        };
        server.read_until("Waiting for 2 FPSet server(s) to register (");
        server
    }

    fn read_until(&mut self, text: &str) {
        loop {
            let start = self.report.len();
            assert!(
                self.reader.read_line(&mut self.report).unwrap() > 0,
                "expected {text:?} in {}",
                self.report
            );
            if self.report[start..].contains(text) {
                return;
            }
        }
    }

    fn start_worker(&mut self, root: &Path) -> Process {
        self.read_until("2 out of 2 FPSet server(s) registered (");
        self.read_until(" is ready");
        peer(&root.join("worker"), self.address.port(), WORKER)
    }

    fn start_shards(&mut self, root: &Path) -> [Process; 2] {
        let first = peer(&root.join("first"), self.address.port(), SHARD);
        self.read_until("1 out of 2 FPSet server(s) registered (");
        let second = peer(&root.join("second"), self.address.port(), SHARD);
        [first, second]
    }

    fn start_peers(&mut self, root: &Path) -> [Process; 3] {
        let [first, second] = self.start_shards(root);
        [first, second, self.start_worker(root)]
    }

    fn checkpoint_and_stop(&mut self, root: &Path) -> PathBuf {
        self.read_until("Checkpointing completed at (");
        self.process.0.kill().unwrap();
        self.process.0.wait().unwrap();
        let run = fs::read_dir(root.join("meta"))
            .unwrap()
            .next()
            .unwrap()
            .unwrap()
            .file_name();
        let checkpoint = Path::new("meta").join(run);
        let message = format!(
            "Checkpointing of run -- Checkpointing of run {} compl",
            checkpoint.display()
        );
        assert!(
            self.report.lines().any(|line| line == message),
            "{}",
            self.report
        );
        assert!(root.join(&checkpoint).join("prove-it.chkpt").is_file());
        checkpoint
    }

    fn finish(self) -> String {
        self.finish_with_code(0)
    }

    fn finish_with_code(mut self, code: i32) -> String {
        self.reader.read_to_string(&mut self.report).unwrap();
        assert_eq!(
            self.process.0.wait().unwrap().code(),
            Some(code),
            "{}",
            self.report
        );
        self.report
    }
}

#[test]
fn losing_a_shard_after_its_put_preserves_state_counts_and_the_bfs_log() {
    let root = fixture("loss", false);
    let local = single_node(&root);
    assert!(local.status.success(), "{local:?}");
    let distinct = "91 distinct states found, 0 states left on queue.";
    assert!(String::from_utf8(local.stdout).unwrap().contains(distinct));
    let expected_log = fs::read(root.join("single.ndjson")).unwrap();
    assert_eq!(
        expected_log.iter().filter(|&&byte| byte == b'\n').count(),
        92
    );
    for lose in [false, true] {
        let mut server = Server::start(&root, &["-fp", "7", "Grid"]);
        let address = server.address;
        let mut first = peer(&root.join("first"), address.port(), SHARD);
        server.read_until("1 out of 2 FPSet server(s) registered (");
        let second_dir = root.join("second");
        let (start, started) = mpsc::channel();
        let shard = thread::spawn(move || {
            if lose {
                let (second, mut held) = HeldReply::from_peer(&second_dir, address, SHARD, BITS);
                assert!(held.frame[1..].iter().any(|&byte| byte != 0));
                loop {
                    held.forward();
                    held.hold_next();
                    if held.frame[1..].iter().any(|&byte| byte != 0) && started.try_recv().is_ok() {
                        break;
                    }
                }
                kill_with_reply(second, held);
            } else {
                peer(&second_dir, address.port(), SHARD).finish();
            }
        });
        let mut worker = server.start_worker(&root);
        if lose {
            start.send(()).unwrap();
        }
        let report = server.finish();
        shard.join().unwrap();
        first.finish();
        worker.finish();
        assert_eq!(
            report.matches("Warning: Failed to connect from ").count(),
            usize::from(lose),
            "{report}"
        );
        assert!(
            report.contains(" Sent: 91 Rcvd: 43 CacheRatio: 0.92 ("),
            "{report}"
        );
        assert!(
            report.contains(concat!(
                "  calculated (optimistic):  val = 4.9E-18\n",
                "  based on the actual fingerprints:  val = 7.5E-18\n",
                "85 states generated, 91 distinct states found, 0 states left on queue.\n"
            )),
            "{report}"
        );
        assert!(
            report.contains("The depth of the complete state graph search is 13."),
            "{report}"
        );
        let log = fs::read(root.join("distributed.ndjson")).unwrap();
        assert!(log == expected_log, "state log changed (lose={lose})");
    }
    fs::remove_dir_all(root).unwrap();
}

fn check(root: &Path, args: &[&str]) -> String {
    let mut server = Server::start(root, args);
    let peers = server.start_peers(root);
    let report = server.finish();
    for mut child in peers {
        child.finish();
    }
    report
}

fn recover(root: &Path, checkpoint: &Path) -> String {
    let report = check(
        root,
        &["-fp", "7", "-recover", checkpoint.to_str().unwrap(), "Grid"],
    );
    assert!(
        report.contains(&format!(
            "Starting recovery from checkpoint {}{}\n",
            checkpoint.display(),
            std::path::MAIN_SEPARATOR
        )),
        "{report}"
    );
    assert!(
        report.contains("Recovery completed. 0 states examined. 7 states on queue.\n"),
        "{report}"
    );
    assert!(!report.contains("Computing initial states"), "{report}");
    report
}

#[test]
fn recovers_a_distributed_checkpoint_and_rebuilds_a_missing_shard() {
    let root = fixture("recover", true);
    let local = single_node(&root);
    assert_eq!(local.status.code(), Some(12), "{local:?}");
    let expected = String::from_utf8(local.stdout).unwrap();
    assert_eq!(trace(&expected).len(), 13 * 3);
    let mut server = Server::start(
        &root,
        &["-fp", "7", "-checkpoint", "1", "-metadir", "meta", "Grid"],
    );
    let peers = server.start_peers(&root);
    let checkpoint = server.checkpoint_and_stop(&root);
    drop(peers);
    for shard in ["first", "second"] {
        assert!(
            fs::read_dir(root.join(shard).join("FPSet"))
                .unwrap()
                .flatten()
                .any(|entry| entry.file_name().to_string_lossy().ends_with(".fp.chkpt")),
            "{shard} did not commit its range"
        );
    }
    fs::remove_dir_all(root.join("second").join("FPSet")).unwrap();
    let report = recover(&root, &checkpoint);
    assert_eq!(trace(&report), trace(&expected), "{report}");
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn checkpoints_the_initial_queue_while_waiting_for_a_worker() {
    let root = fixture("idle", false);
    let mut server = Server::with_report(
        &root,
        &["-fp", "7", "-checkpoint", "1", "-metadir", "meta", "Grid"],
        20,
    );
    let shards = server.start_shards(&root);
    server.read_until(" is ready");
    let checkpoint = server.checkpoint_and_stop(&root);
    drop(shards);
    let report = recover(&root, &checkpoint);
    assert!(
        report.contains("91 distinct states found, 0 states left on queue."),
        "{report}"
    );
    assert!(
        report.contains("The depth of the complete state graph search is 13."),
        "{report}"
    );
    assert!(!root.join(checkpoint).exists());
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn counter_matches_tlcs_two_fingerprint_servers() {
    let root = directory("counter");
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../tests/fixtures/counter");
    for file in ["Counter.tla", "Counter.cfg"] {
        fs::copy(fixture.join(file), root.join(file)).unwrap();
    }
    let mut server = Server::start(&root, &["-deadlock", "-fp", "0", "Counter"]);
    let port = server.address.port();
    let mut first = Process::run(
        peer_command(&root.join("first"), port, SHARD)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped()),
    );
    server.read_until("1 out of 2 FPSet server(s) registered (");
    let mut second = peer(&root.join("second"), port, SHARD);
    server.read_until("2 out of 2 FPSet server(s) registered (");
    server.read_until(" is ready");
    let extra = peer_command(&root.join("worker"), port, SHARD)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .unwrap();
    assert!(extra.status.success());
    let message = "RemoteException occurred in server thread; nested exception is: \n\ttlc2.tool.distributed.fp.FPSetManagerException: Limit for FPset servers reached (2). Cannot handle additional servers";
    let error = format!(
        "The exception was a java.rmi.ServerException\n: {message}\nError: Failed to start FPSet  for server 127.0.0.1.\n{message}\n"
    );
    let stdout = String::from_utf8(extra.stdout).unwrap();
    assert!(stdout.ends_with(&error), "{stdout}");
    let mut worker = peer(&root.join("worker"), port, WORKER);
    let report = server.finish();
    first.finish();
    second.finish();
    worker.finish();
    let stdout = std::io::read_to_string(first.0.stdout.take().unwrap()).unwrap();
    let mut lines = stdout.lines();
    assert!(
        lines
            .next()
            .unwrap()
            .starts_with("TLC Distributed FP Server Version "),
        "{stdout}"
    );
    let host = lines
        .next()
        .unwrap()
        .strip_prefix("Fingerprint set server at ")
        .and_then(|s| s.strip_suffix(" is ready."))
        .unwrap();
    let count = lines
        .next()
        .unwrap()
        .strip_prefix(&format!(
            "Progress: The number of fingerprints stored at {host} is "
        ))
        .and_then(|s| s.strip_suffix('.'))
        .unwrap();
    assert!(matches!(count, "0" | "1"), "{stdout}");
    let stderr = std::io::read_to_string(first.0.stderr.take().unwrap()).unwrap();
    assert_eq!(
        stderr,
        concat!(
            "FPSet instance type is: tlc2.tool.fp.MultiFPSet\n",
            "...with nested instance type: tlc2.tool.fp.MSBDiskFPSet\n",
            "...with nested instance type: tlc2.tool.fp.MSBDiskFPSet\n"
        )
    );
    assert!(
        report.contains(" Sent: 4 Rcvd: 0 CacheRatio: 0.25 ("),
        "{report}"
    );
    assert!(
        report.contains(concat!(
            "Model checking completed. No error has been found.\n",
            "  Estimates of the probability that TLC did not check all reachable states\n",
            "  because two distinct states had the same fingerprint:\n",
            "  calculated (optimistic):  val = 0.0\n",
            "  based on the actual fingerprints:  val = 6.7E-19\n",
            "-1 states generated, 4 distinct states found, 0 states left on queue.\n",
            "The depth of the complete state graph search is 4.\n"
        )),
        "{report}"
    );
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn coordinator_expansion_counts_each_workers_cache_probe() {
    let root = directory("coordinator");
    fs::write(
        root.join("Cycle.tla"),
        r#"---- MODULE Cycle ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == /\ IF x = 4 THEN PrintT(x) ELSE TRUE
        /\ x' \in {x, (x + 1) % 4}
====
"#,
    )
    .unwrap();
    fs::write(root.join("Cycle.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    let mut server = Server::start(&root, &["-fp", "7", "Cycle"]);
    let shards = server.start_shards(&root);
    server.read_until(" is ready");
    let (mut worker, mut replies) =
        HeldReply::connect(&root.join("worker"), server.address, WORKER, 3);
    let messages = thread::spawn(move || {
        let mut kinds = Vec::new();
        loop {
            match replies.read_frame() {
                Ok(()) => {
                    kinds.push(replies.frame[0]);
                    replies.forward();
                }
                Err(error) if error.kind() == std::io::ErrorKind::UnexpectedEof => return kinds,
                Err(error) => panic!("reading worker replies: {error}"),
            }
        }
    });
    let report = server.finish();
    worker.finish();
    for mut shard in shards {
        shard.finish();
    }
    assert_eq!(messages.join().unwrap(), [0, 8], "only Hello and Ready");
    assert!(
        report.contains(" Sent: 4 Rcvd: 1 CacheRatio: 1.00 ("),
        "{report}"
    );
    assert!(
        report.contains(concat!(
            "  calculated (optimistic):  val = 2.2E-19\n",
            "  based on the actual fingerprints:  val = 1.1E-19\n",
            "5 states generated, 4 distinct states found, 0 states left on queue.\n",
            "The depth of the complete state graph search is 4.\n",
        )),
        "{report}"
    );
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn a_failed_worker_queries_every_successor_before_checking_invariants() {
    let root = directory("failed-fingerprint-queries");
    let spec = r#"---- MODULE Counter ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == IF x = 0 THEN x' = 1 ELSE x = 1 /\ x' \in 2..7
Inv == x < 2
====
"#;
    fs::write(
        root.join("Counter.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    let scalar = spec.replace(
        "Next == IF",
        "Next == /\\ IF x = 99 THEN PrintT(x) ELSE TRUE\n        /\\ IF",
    );
    for spec in [spec, &scalar] {
        fs::write(root.join("Counter.tla"), spec).unwrap();
        let report = check(&root, &["-fp", "0", "Counter"]);
        assert!(report.contains("x = 2\n"), "{report}");
        assert!(
            report.contains(" Sent: 2 Rcvd: 0 CacheRatio: 0.13 ("),
            "{report}"
        );
        assert!(
            report.contains("7 states generated, 2 distinct states found, 0 states left on queue."),
            "{report}"
        );
    }
    fs::write(root.join("Counter.tla"), scalar.replace("x = 99", "x = 1")).unwrap();
    for config in [
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        "INIT Init\nNEXT Next\n",
    ] {
        fs::write(root.join("Counter.cfg"), config).unwrap();
        let mut server = Server::start(&root, &["-deadlock", "-fp", "0", "Counter"]);
        let peers = server.start_peers(&root);
        server.reader.read_to_string(&mut server.report).unwrap();
        let mut error = String::new();
        server
            .process
            .0
            .stderr
            .take()
            .unwrap()
            .read_to_string(&mut error)
            .unwrap();
        assert_eq!(server.process.0.wait().unwrap().code(), Some(1));
        assert_eq!(
            error.trim(),
            "prove-it: not native yet: the engine declined: unsupported: worker output during coordinator-only sharded expansion"
        );
        assert!(
            !server.report.lines().any(|line| line == "1"),
            "{}",
            server.report
        );
        for mut child in peers {
            child.finish();
        }
    }
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn sharded_workers_preserve_the_fair_cycle_in_the_liveness_graph() {
    let root = directory("fair-cycle");
    fs::write(root.join("Round.tla"), super::ROUND).unwrap();
    fs::write(
        root.join("Round.cfg"),
        "SPECIFICATION Fair\nPROPERTY Missing\n",
    )
    .unwrap();
    let mut server = Server::start(&root, &["-fp", "7", "Round"]);
    let address = server.address;
    let mut first = peer(&root.join("first"), address.port(), SHARD);
    server.read_until("1 out of 2 FPSet server(s) registered (");
    let second_dir = root.join("second");
    let second = thread::spawn(move || {
        let (mut shard, bits) = HeldReply::from_peer(&second_dir, address, SHARD, BITS);
        assert!(bits.frame[1..].iter().any(|&byte| byte != 0));
        bits.deliver();
        shard.finish();
    });
    server.read_until(" is ready");
    let (mut worker, mut reply) =
        HeldReply::from_peer(&root.join("worker"), server.address, WORKER, 3);
    while reply.level_and_run().1 == 0 {
        reply.forward();
        reply.hold_next();
    }
    reply.deliver();
    let report = server.finish_with_code(13);
    worker.finish();
    first.finish();
    second.join().unwrap();
    assert!(
        report.contains(" Sent: 258 Rcvd: 278 CacheRatio: 0.99 ("),
        "{report}"
    );
    assert!(
        report.contains(concat!(
            "Error: Temporal property Missing was violated.\n\n",
            "Error: The following behavior constitutes a counter-example:\n\n",
            "State 1: <Initial predicate>\nx = 0\n\n",
            "State 2: <Choose line 5, col 11 to line 5, col 32 of module Round>\nx = 1\n\n",
            "Back to state 1: <Return line 6, col 11 to line 6, col 48 of module Round>\n"
        )),
        "{report}"
    );
    assert!(
        report.contains(concat!(
            "514 states generated, 258 distinct states found, 0 states left on queue.\n",
            "The depth of the complete state graph search is 3.\n"
        )),
        "{report}"
    );
    fs::remove_dir_all(root).unwrap();
}
