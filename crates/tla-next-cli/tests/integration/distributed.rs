use crate::common;
#[path = "../distributed/shards.rs"]
mod shards;

use crate::common::Process;
use std::fs;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream};
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::mpsc;
use std::thread;
use std::time::Duration;

const SERVER: &str = "tlc2.tool.distributed.TLCServer";
const WORKER: &str = "tlc2.tool.distributed.TLCWorker";

const SPEC: &str = r#"---- MODULE Layers ----
EXTENDS Naturals, Tags
VARIABLES phase, id, tag
Init == /\ phase = 0 /\ id \in 1..256 /\ tag = Tag(0)
Next == \/ /\ phase = 0 /\ phase' = 1 /\ id' \in {0, id} /\ tag' = Tag(id)
        \/ /\ phase = 1 /\ phase' = 2 /\ id' = 0 /\ tag' = Tag(2)
        \/ /\ phase = 2 /\ UNCHANGED <<phase, id, tag>>
Key == <<phase, id>>
Inv == tag[1] = "layer"
Safe == id # 0 \/ tag[2] # {1}
====
"#;

fn peer_command(directory: &Path, port: u16, role: &str) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_tla-next"));
    command
        .current_dir(directory)
        .arg(format!("-D{SERVER}.port={port}"))
        .arg(format!("-D{WORKER}.threadCount=1"))
        .arg(format!("-Djava.io.tmpdir={}", directory.display()))
        .args([role, "127.0.0.1"])
        .stdout(Stdio::null());
    command
}

fn peer(directory: &Path, port: u16, role: &str) -> Process {
    Process::run(&mut peer_command(directory, port, role))
}

struct HeldReply {
    peer: TcpStream,
    kind: u8,
    server: TcpStream,
    frame: Vec<u8>,
}

impl HeldReply {
    fn connect(directory: &Path, address: SocketAddr, role: &str, kind: u8) -> (Process, Self) {
        let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
        let port = listener.local_addr().unwrap().port();
        let mut child = peer(directory, port, role);
        listener.set_nonblocking(true).unwrap();
        let (peer, _) = loop {
            match listener.accept() {
                Ok(pair) => break pair,
                Err(error) if error.kind() == io::ErrorKind::WouldBlock => {
                    if let Some(status) = child.0.try_wait().unwrap() {
                        panic!("{role} exited before connecting: {status}");
                    }
                    thread::sleep(Duration::from_millis(10));
                }
                Err(error) => panic!("accept {role}: {error}"),
            }
        };
        peer.set_nonblocking(false).unwrap();
        let server = TcpStream::connect(address).unwrap();
        let mut requests = server.try_clone().unwrap();
        let mut destination = peer.try_clone().unwrap();
        thread::spawn(move || {
            let _ = io::copy(&mut requests, &mut destination);
            let _ = destination.shutdown(Shutdown::Write);
        });

        peer.set_read_timeout(Some(Duration::from_secs(60)))
            .unwrap();
        (
            child,
            Self {
                peer,
                kind,
                server,
                frame: Vec::new(),
            },
        )
    }

    fn from_peer(directory: &Path, address: SocketAddr, role: &str, kind: u8) -> (Process, Self) {
        let (child, mut reply) = Self::connect(directory, address, role, kind);
        reply.hold_next();
        (child, reply)
    }

    fn read_frame(&mut self) -> io::Result<()> {
        let mut length = [0; 4];
        self.peer.read_exact(&mut length)?;
        self.frame.resize(u32::from_le_bytes(length) as usize, 0);
        self.peer.read_exact(&mut self.frame)
    }

    fn hold_next(&mut self) {
        loop {
            self.read_frame().expect("a peer reply");
            if self.frame[0] == self.kind {
                return;
            }
            self.forward();
        }
    }

    fn level_and_run(&self) -> (u64, u64) {
        (
            u64::from_le_bytes(self.frame[1..9].try_into().unwrap()),
            u64::from_le_bytes(self.frame[9..17].try_into().unwrap()),
        )
    }

    fn forward(&mut self) {
        self.server
            .write_all(&u32::try_from(self.frame.len()).unwrap().to_le_bytes())
            .unwrap();
        self.server.write_all(&self.frame).unwrap();
    }

    fn deliver(mut self) {
        self.forward();
        self.peer.set_read_timeout(None).unwrap();
        thread::spawn(move || {
            let _ = io::copy(&mut self.peer, &mut self.server);
            let _ = self.server.shutdown(Shutdown::Write);
        });
    }

    fn discard_after_loss(mut self) {
        match io::copy(&mut self.peer, &mut io::sink()) {
            Ok(_) => {}
            Err(error) if error.kind() == io::ErrorKind::ConnectionReset => {}
            Err(error) => panic!("read from killed peer: {error}"),
        }
        self.server.shutdown(Shutdown::Write).unwrap();
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Scenario {
    Join,
    LoseOne,
    LoseAll,
    Violate,
}

fn kill_with_reply(mut child: Process, reply: HeldReply) {
    child.0.kill().expect("kill a peer with a reply in flight");
    child.0.wait().unwrap();
    reply.discard_after_loss();
}

fn expand(directory: &Path, address: SocketAddr, scenario: Scenario) {
    let (mut first, held) = HeldReply::from_peer(directory, address, WORKER, 3);
    if scenario == Scenario::LoseAll {
        kill_with_reply(first, held);
        return;
    }

    let (mut second, mut later) = HeldReply::from_peer(directory, address, WORKER, 3);
    let (level, run) = held.level_and_run();
    let (later_level, later_run) = later.level_and_run();
    assert_eq!(level, later_level);
    assert!(
        run < later_run,
        "the joining worker expanded another run of the same level"
    );

    later.forward();
    later.hold_next();
    if scenario == Scenario::LoseOne {
        kill_with_reply(first, held);
        while later.level_and_run() != (level, run) {
            assert_eq!(later.level_and_run().0, level, "advanced past a lost run");
            later.forward();
            later.hold_next();
        }
        later.deliver();
    } else {
        later.deliver();
        held.deliver();
        first.finish();
    }
    second.finish();
}

fn trace(text: &str) -> Vec<&str> {
    text.lines()
        .filter(|line| line.starts_with("State ") || line.starts_with("/\\ "))
        .collect()
}

fn run_workers(
    directory: &Path,
    module: &str,
    scenario: Scenario,
) -> (String, std::process::ExitStatus) {
    let worker_directory = directory.join("worker");
    fs::create_dir_all(&worker_directory).unwrap();
    let mut server = Process::run(
        Command::new(env!("CARGO_BIN_EXE_tla-next"))
            .current_dir(directory)
            .args([&format!("-D{SERVER}.port=0"), SERVER, "-fp", "7", module])
            .env("TLA_NEXT_SHARED_LEVEL", "64")
            .env("TLA_NEXT_STATE_LOG", directory.join("distributed.ndjson"))
            .stdout(Stdio::piped()),
    );
    let stdout = server.0.stdout.take().unwrap();
    let (ready, address) = mpsc::channel();
    let output = thread::spawn(move || {
        let mut report = String::new();
        for line in BufReader::new(stdout).lines() {
            let line = line.unwrap();
            if let Some((_, rest)) = line.split_once("TLC server at ") {
                let (host, _) = rest.split_once(" is ready").unwrap();
                ready.send(host.parse::<SocketAddr>().unwrap()).unwrap();
            }
            report.push_str(&line);
            report.push('\n');
        }
        report
    });
    let address = address
        .recv_timeout(Duration::from_secs(60))
        .expect("coordinator's listening address");
    expand(&worker_directory, address, scenario);
    let status = server.0.wait().unwrap();
    let report = output.join().unwrap();
    assert_eq!(
        report.contains("TLC worker connection lost"),
        matches!(scenario, Scenario::LoseOne | Scenario::LoseAll),
        "{report}"
    );
    (report, status)
}

fn check_workers(scenario: Scenario) {
    let directory = std::env::temp_dir().join(format!(
        "tla-next-distributed-{scenario:?}-{}",
        std::process::id()
    ));
    fs::create_dir_all(&directory).unwrap();
    fs::write(directory.join("Layers.tla"), SPEC).unwrap();
    fs::write(
        directory.join("Tags.tla"),
        "---- MODULE Tags ----\nTag(n) == <<\"layer\", {n}>>\n====\n",
    )
    .unwrap();
    let mut config = String::from("INIT Init\nNEXT Next\nVIEW Key\nINVARIANT Inv\n");
    if scenario == Scenario::Violate {
        config.push_str("INVARIANT Safe\n");
    }
    fs::write(directory.join("Layers.cfg"), config).unwrap();

    let local_log = directory.join("local.ndjson");
    // TLCServer does not import the single-machine checker's trace-exploration modules.
    let local = Command::new(env!("CARGO_BIN_EXE_tla-next"))
        .current_dir(&directory)
        .args(["-noTE", "-workers", "1", "-fp", "7", "Layers"])
        .env("TLA_NEXT_WORKERS", "1")
        .env("TLA_NEXT_STATE_LOG", &local_log)
        .output()
        .unwrap();
    let local_status = if scenario == Scenario::Violate { 12 } else { 0 };
    assert_eq!(local.status.code(), Some(local_status), "{local:?}");
    let distributed_log = directory.join("distributed.ndjson");
    let (report, status) = run_workers(&directory, "Layers", scenario);
    assert!(status.success(), "{status}: {report}");
    if scenario == Scenario::Violate {
        let local = String::from_utf8(local.stdout).unwrap();
        assert!(
            local.contains("Error: Invariant Safe is violated."),
            "{local}"
        );
        assert!(
            report.contains("Error: The behavior up to this point is:"),
            "{report}"
        );
        let expected = trace(&local);
        assert_eq!(expected.len(), 8, "{local}");
        assert_eq!(trace(&report), expected, "{report}");
    } else {
        let expected = fs::read(local_log).expect("local state log");
        assert_eq!(expected.iter().filter(|&&b| b == b'\n').count(), 515);
        let actual = fs::read(distributed_log).expect("distributed state log");
        let first_difference = actual.iter().zip(&expected).position(|(a, b)| a != b);
        assert_eq!(first_difference, None, "first different state-log byte");
        assert_eq!(actual.len(), expected.len(), "state-log size");
    }
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn mid_level_join_preserves_the_one_thread_log() {
    check_workers(Scenario::Join);
}

#[test]
fn reassigns_a_lost_workers_run_before_merging_the_level() {
    check_workers(Scenario::LoseOne);
}

#[test]
fn finishes_locally_after_the_last_worker_is_lost() {
    check_workers(Scenario::LoseAll);
}

#[test]
fn reports_the_first_parents_invariant_violation_under_a_view() {
    check_workers(Scenario::Violate);
}

const ROUND: &str = r#"---- MODULE Round ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Choose == x = 0 /\ x' \in 1..256
Return == x > 0 /\ x' = IF x = 1 THEN 0 ELSE 257
Next == Choose \/ Return
Fair == Init /\ [][Next]_x /\ WF_x(Choose) /\ SF_x(Return)
Returns == (x \in 1..256) ~> (x \in {0, 257})
Visits == []<>(x \in {0, 257})
Missing == <>(x = 257)
====
"#;

fn check_temporal(case: &str, config: &str, scenario: Scenario, exit: i32, verdict: &str) {
    let (local, directory) = common::run_named(
        case,
        "Round",
        (ROUND, config),
        &["-noTE", "-workers", "1", "-fp", "7", "Round"],
    );
    let expected = common::stdout(&local);
    assert_eq!(local.status.code(), Some(exit), "{expected}");
    let (report, status) = run_workers(&directory, "Round", scenario);
    assert_eq!(status.code(), Some(exit), "{report}");
    assert!(expected.contains(verdict), "{expected}");
    let result_prefix = if exit == 0 {
        "Model checking completed."
    } else {
        "Error: Temporal property"
    };
    let (_, result) = expected
        .split_once(result_prefix)
        .unwrap_or_else(|| panic!("{expected}"));
    let counts = "514 states generated, 258 distinct states found, 0 states left on queue.";
    let (result, statistics) = result
        .split_once(counts)
        .unwrap_or_else(|| panic!("{expected}"));
    let result = result
        .split_once("Finished checking temporal properties")
        .map_or(result, |(trace, _)| trace);
    assert!(
        report.contains(&format!("{result_prefix}{result}")),
        "{report}"
    );
    let (statistics, _) = statistics
        .split_once("Finished in ")
        .unwrap_or_else(|| panic!("{expected}"));
    assert!(
        statistics.starts_with("\nThe depth of the complete state graph search is 3.\n"),
        "{expected}"
    );
    assert!(
        report.contains(&format!("{counts}{statistics}")),
        "{report}"
    );
    assert!(report.contains("Worker: rmi://"), "{report}");
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn weak_and_strong_fairness_satisfy_temporal_properties() {
    check_temporal(
        "fair-returns",
        "SPECIFICATION Fair\nPROPERTY Returns Visits\n",
        Scenario::Join,
        0,
        "Model checking completed. No error has been found.",
    );
}

#[test]
fn reassigning_a_run_preserves_the_fair_lasso() {
    check_temporal(
        "fair-lasso",
        "SPECIFICATION Fair\nPROPERTY Missing\n",
        Scenario::LoseOne,
        13,
        "x = 1\n\nBack to state 1: <Return",
    );
}

#[test]
fn reports_the_same_stuttering_counterexample_as_single_node() {
    check_temporal(
        "unfair-stutter",
        "INIT Init\nNEXT Next\nPROPERTY Returns\n",
        Scenario::Join,
        13,
        "x = 219\n\nState 3: Stuttering",
    );
}
