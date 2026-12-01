//! A prototype of `design/distributed.md`: a level-synchronous search whose expansion runs on
//! worker processes and whose fingerprint set is split over shard processes, all on one machine
//! over loopback TCP. The transition system is a stand-in, a ring of counters, not a TLA+ spec.
//!
//!     distributed local [options]            the one-process search, the reference
//!     distributed check [options]            the same search with workers and shards
//!
//! Options: `--counters <n>`, `--limit <n>`, `--workers <n>`, `--shards <n>` (a power of two),
//! `--run <states>`, `--log`, and to lose a process on purpose `--kill-worker-at <level>` and
//! `--kill-shard-at <level>`.

use std::collections::{HashMap, HashSet, VecDeque};
use std::io::{self, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::process::{Child, Command, ExitCode};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};

const HELLO: u8 = 0;
const WELCOME: u8 = 1;
const EXPAND: u8 = 2;
const EXPANDED: u8 = 3;
const PUT_BLOCK: u8 = 4;
const BITS: u8 = 5;
const LOAD: u8 = 6;
const EXIT: u8 = 7;

const WORKER: u64 = 0;
const SHARD: u64 = 1;

#[derive(Clone, Copy)]
struct Model {
    counters: u32,
    limit: u64,
}

impl Model {
    // The successors of a state in the order the search generates them: each counter in turn may
    // step up while it is no more than one ahead of the next around the ring, and may fall back
    // to zero from the limit.
    fn successors(self, state: u64, out: &mut Vec<u64>) {
        out.clear();
        for index in 0..self.counters {
            let shift = index * 4;
            let own = (state >> shift) & 0xf;
            let next = (state >> (((index + 1) % self.counters) * 4)) & 0xf;
            if own < self.limit && own <= next + 1 {
                out.push(state + (1 << shift));
            }
            if own == self.limit {
                out.push(state & !(0xf << shift));
            }
        }
    }
}

// A state's 64-bit fingerprint: splitmix64's finalizer.
fn fingerprint(state: u64) -> u64 {
    let mut mixed = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    mixed ^ (mixed >> 31)
}

// The shard of a fingerprint: its leading bits, as the engine's table takes a home slot.
fn shard_of(fingerprint: u64, bits: u32) -> usize {
    if bits == 0 {
        0
    } else {
        (fingerprint >> (64 - bits)) as usize
    }
}

fn send(stream: &mut TcpStream, kind: u8, words: &[u64]) -> io::Result<()> {
    let mut frame = Vec::with_capacity(5 + words.len() * 8);
    frame.extend_from_slice(&((words.len() * 8 + 1) as u32).to_le_bytes());
    frame.push(kind);
    for word in words {
        frame.extend_from_slice(&word.to_le_bytes());
    }
    stream.write_all(&frame)
}

fn receive(stream: &mut TcpStream) -> io::Result<(u8, Vec<u64>)> {
    let mut length = [0; 4];
    stream.read_exact(&mut length)?;
    let mut frame = vec![0; u32::from_le_bytes(length) as usize];
    stream.read_exact(&mut frame)?;
    let words = frame[1..]
        .as_chunks::<8>()
        .0
        .iter()
        .map(|&chunk| u64::from_le_bytes(chunk))
        .collect();
    Ok((frame[0], words))
}

fn expect(stream: &mut TcpStream, kind: u8) -> io::Result<Vec<u64>> {
    let (received, words) = receive(stream)?;
    if received == kind {
        Ok(words)
    } else {
        Err(io::Error::other(format!(
            "expected frame {kind}, received {received}"
        )))
    }
}

// What the search found: each state in the order found, its parent, and how many successors
// were generated.
#[derive(Default)]
struct Found {
    states: Vec<u64>,
    parents: Vec<u32>,
    fingerprints: Vec<u64>,
    generated: u64,
    depth: u64,
}

impl Found {
    fn add(&mut self, state: u64, parent: u32) {
        self.states.push(state);
        self.parents.push(parent);
        self.fingerprints.push(fingerprint(state));
    }

    fn print(&self, with_log: bool) {
        let mut digest = 0xcbf2_9ce4_8422_2325_u64;
        for (index, (&state, &parent)) in self.states.iter().zip(&self.parents).enumerate() {
            if with_log {
                println!("{index} {state:x} {}", parent as i32);
            }
            for word in [state, u64::from(parent)] {
                digest = (digest ^ word).wrapping_mul(0x0100_0000_01b3);
            }
        }
        println!(
            "{} states generated, {} distinct states found, depth {}, log {digest:016x}",
            self.generated,
            self.states.len(),
            self.depth
        );
    }
}

const NO_PARENT: u32 = u32::MAX;

fn search_locally(model: Model) -> Found {
    let mut found = Found::default();
    let mut seen = HashSet::from([fingerprint(0)]);
    found.add(0, NO_PARENT);
    found.generated = 1;
    let (mut start, mut successors) = (0, Vec::new());
    while start < found.states.len() {
        let end = found.states.len();
        found.depth += 1;
        for expanding in start..end {
            model.successors(found.states[expanding], &mut successors);
            found.generated += successors.len() as u64;
            for &successor in &successors {
                if seen.insert(fingerprint(successor)) {
                    found.add(successor, expanding as u32);
                }
            }
        }
        start = end;
    }
    found
}

// A worker's answer for a run: for each of its states in order, how many successors it
// generated and its candidates, each a state and the position in the run of its parent.
struct Run {
    generated: u64,
    candidates: Vec<(u64, u32)>,
}

fn to_candidates(words: &[u64]) -> Vec<(u64, u32)> {
    let pairs = words.as_chunks::<2>().0;
    pairs
        .iter()
        .map(|&[state, position]| (state, position as u32))
        .collect()
}

// Expands a run. `returned` is the worker's cache for the level: the earliest run in which it
// returned each fingerprint. A successor is dropped only where an earlier or the same run
// returned it, since a run handed back by a lost worker can come after a later one.
fn expand_run(
    model: Model,
    run: u64,
    states: &[u64],
    returned: &mut HashMap<u64, u64>,
) -> Vec<u64> {
    let mut words = vec![0];
    let mut successors = Vec::new();
    for (position, &state) in states.iter().enumerate() {
        model.successors(state, &mut successors);
        words[0] += successors.len() as u64;
        for &successor in &successors {
            let earliest = returned.entry(fingerprint(successor)).or_insert(u64::MAX);
            if *earliest > run {
                *earliest = run;
                words.extend([successor, position as u64]);
            }
        }
    }
    words
}

fn serve_worker(address: &str) -> io::Result<()> {
    let mut stream = TcpStream::connect(address)?;
    send(&mut stream, HELLO, &[WORKER, u64::from(std::process::id())])?;
    let welcome = expect(&mut stream, WELCOME)?;
    let model = Model {
        counters: welcome[0] as u32,
        limit: welcome[1],
    };
    let (mut level, mut returned) = (u64::MAX, HashMap::new());
    loop {
        let (kind, words) = receive(&mut stream)?;
        if kind != EXPAND {
            return Ok(());
        }
        if words[0] != level {
            level = words[0];
            returned.clear();
        }
        let mut reply = vec![words[0], words[1]];
        reply.extend(expand_run(model, words[1], &words[2..], &mut returned));
        send(&mut stream, EXPANDED, &reply)?;
    }
}

fn serve_shard(address: &str) -> io::Result<()> {
    let mut stream = TcpStream::connect(address)?;
    send(&mut stream, HELLO, &[SHARD, u64::from(std::process::id())])?;
    expect(&mut stream, WELCOME)?;
    let mut set = HashSet::new();
    loop {
        let (kind, words) = receive(&mut stream)?;
        let bits: Vec<u64> = match kind {
            PUT_BLOCK => words
                .iter()
                .map(|&word| u64::from(set.insert(word)))
                .collect(),
            LOAD => {
                set.extend(words);
                Vec::new()
            }
            _ => return Ok(()),
        };
        send(&mut stream, BITS, &bits)?;
    }
}

struct Peer {
    stream: TcpStream,
    process: u32,
}

struct Options {
    model: Model,
    workers: usize,
    shards: usize,
    run: usize,
    with_log: bool,
    kill_worker_at: Option<u64>,
    kill_shard_at: Option<u64>,
}

struct Coordinator<'o> {
    options: &'o Options,
    children: Mutex<Vec<Child>>,
    workers: Vec<Mutex<Option<Peer>>>,
    shards: Vec<Option<Peer>>,
    // The shard that holds each range of fingerprints.
    owners: Vec<usize>,
    found: Found,
}

impl Coordinator<'_> {
    fn kill(&self, process: u32) {
        let mut children = self.children.lock().expect("no thread panics holding it");
        if let Some(child) = children.iter_mut().find(|child| child.id() == process) {
            child.kill().expect("the child is this process's");
            child.wait().expect("the child is this process's");
        }
    }

    // Expands the level's runs on the workers, each taking the next run when it has answered
    // its last. A run whose worker is lost goes back for another, and what no worker is left
    // for is expanded here.
    fn expand_level(&self, level: u64, states: &[u64]) -> Vec<Run> {
        let runs: Vec<&[u64]> = states.chunks(self.options.run).collect();
        let unclaimed = Mutex::new((0..runs.len()).collect::<VecDeque<_>>());
        let answers: Vec<Mutex<Option<Run>>> = runs.iter().map(|_| Mutex::new(None)).collect();
        let killed = AtomicBool::new(false);
        std::thread::scope(|scope| {
            for worker in &self.workers {
                let (runs, unclaimed, answers, killed) = (&runs, &unclaimed, &answers, &killed);
                scope.spawn(move || {
                    let mut worker = worker.lock().expect("no thread panics holding it");
                    let Some(peer) = worker.as_mut() else {
                        return;
                    };
                    loop {
                        let claimed = unclaimed.lock().expect("held briefly").pop_front();
                        let Some(run) = claimed else {
                            return;
                        };
                        let mut words = vec![level, run as u64];
                        words.extend_from_slice(runs[run]);
                        let sent = send(&mut peer.stream, EXPAND, &words);
                        if self.options.kill_worker_at == Some(level)
                            && !killed.swap(true, Ordering::Relaxed)
                        {
                            self.kill(peer.process);
                        }
                        match sent.and_then(|()| expect(&mut peer.stream, EXPANDED)) {
                            Ok(reply) => {
                                let candidates = to_candidates(&reply[3..]);
                                *answers[run].lock().expect("held briefly") = Some(Run {
                                    generated: reply[2],
                                    candidates,
                                });
                            }
                            Err(_) => {
                                eprintln!(
                                    "worker {} connection lost at level {level}",
                                    peer.process
                                );
                                unclaimed.lock().expect("held briefly").push_front(run);
                                *worker = None;
                                return;
                            }
                        }
                    }
                });
            }
        });
        let mut returned = HashMap::new();
        answers
            .into_iter()
            .enumerate()
            .map(|(run, answer)| {
                answer
                    .into_inner()
                    .expect("its thread ended")
                    .unwrap_or_else(|| {
                        let words =
                            expand_run(self.options.model, run as u64, runs[run], &mut returned);
                        Run {
                            generated: words[0],
                            candidates: to_candidates(&words[1..]),
                        }
                    })
            })
            .collect()
    }

    // Puts a range's fingerprints into its shard, in order, and returns which were new. A shard
    // that is lost has its ranges rebuilt on the next one left, from the fingerprints of the
    // states found so far, before the put is repeated.
    fn put_block(&mut self, range: usize, fingerprints: &[u64]) -> io::Result<Vec<u64>> {
        loop {
            let owner = self.owners[range];
            let peer = self.shards[owner]
                .as_mut()
                .expect("an owner is a live shard");
            let put = send(&mut peer.stream, PUT_BLOCK, fingerprints)
                .and_then(|()| expect(&mut peer.stream, BITS));
            match put {
                Ok(bits) => return Ok(bits),
                Err(_) => self.replace_shard(owner)?,
            }
        }
    }

    fn replace_shard(&mut self, lost: usize) -> io::Result<()> {
        let process = self.shards[lost].take().expect("lost once").process;
        let count = self.shards.len();
        let heir = (1..count)
            .map(|step| (lost + step) % count)
            .find(|&shard| self.shards[shard].is_some())
            .ok_or_else(|| io::Error::other("no fingerprint shard is left"))?;
        let bits = self.owners.len().trailing_zeros();
        let moved: Vec<u64> = (self.found.fingerprints.iter().copied())
            .filter(|&fingerprint| self.owners[shard_of(fingerprint, bits)] == lost)
            .collect();
        eprintln!(
            "shard {process} connection lost, {} fingerprints rebuilt on shard {}",
            moved.len(),
            self.shards[heir].as_ref().expect("found live").process
        );
        for owner in &mut self.owners {
            if *owner == lost {
                *owner = heir;
            }
        }
        let peer = self.shards[heir].as_mut().expect("found live");
        // The heir may be lost in turn: the put that follows finds that out and replaces it.
        let _ = send(&mut peer.stream, LOAD, &moved).and_then(|()| expect(&mut peer.stream, BITS));
        Ok(())
    }

    // Admits a level's candidates: the runs in order, each run's candidates in the order its
    // worker generated them, each new where its shard, asked in that order, had not seen it.
    fn merge(&mut self, start: usize, answers: &[Run]) -> io::Result<()> {
        let bits = self.owners.len().trailing_zeros();
        let mut blocks = vec![Vec::new(); self.owners.len()];
        for answer in answers {
            self.found.generated += answer.generated;
            for &(state, _) in &answer.candidates {
                let fingerprint = fingerprint(state);
                blocks[shard_of(fingerprint, bits)].push(fingerprint);
            }
        }
        let mut news = Vec::with_capacity(blocks.len());
        for (range, block) in blocks.iter().enumerate() {
            news.push(self.put_block(range, block)?.into_iter());
        }
        for (run, answer) in answers.iter().enumerate() {
            for &(state, position) in &answer.candidates {
                let range = shard_of(fingerprint(state), bits);
                if news[range].next() == Some(1) {
                    let parent = start + run * self.options.run + position as usize;
                    self.found.add(state, parent as u32);
                }
            }
        }
        Ok(())
    }

    fn search(&mut self) -> io::Result<()> {
        let initial = self.put_block(
            shard_of(fingerprint(0), self.owners.len().trailing_zeros()),
            &[fingerprint(0)],
        )?;
        assert_eq!(initial, [1]);
        self.found.add(0, NO_PARENT);
        self.found.generated = 1;
        let mut start = 0;
        while start < self.found.states.len() {
            let end = self.found.states.len();
            self.found.depth += 1;
            let level = self.found.depth;
            let answers = self.expand_level(level, &self.found.states[start..end]);
            if self.options.kill_shard_at == Some(level) {
                let first = self
                    .shards
                    .iter()
                    .flatten()
                    .next()
                    .expect("a shard is left");
                self.kill(first.process);
            }
            self.merge(start, &answers)?;
            start = end;
        }
        Ok(())
    }
}

fn check(options: &Options) -> io::Result<()> {
    let listener = TcpListener::bind("127.0.0.1:0")?;
    let address = listener.local_addr()?.to_string();
    let program = std::env::current_exe()?;
    let mut children = Vec::new();
    for role in std::iter::repeat_n("worker", options.workers)
        .chain(std::iter::repeat_n("shard", options.shards))
    {
        children.push(Command::new(&program).args([role, &address]).spawn()?);
    }
    let (mut workers, mut shards) = (Vec::new(), Vec::new());
    for _ in 0..children.len() {
        let (mut stream, _) = listener.accept()?;
        stream.set_nodelay(true)?;
        let hello = expect(&mut stream, HELLO)?;
        send(
            &mut stream,
            WELCOME,
            &[u64::from(options.model.counters), options.model.limit],
        )?;
        let peer = Peer {
            stream,
            process: hello[1] as u32,
        };
        if hello[0] == WORKER {
            workers.push(Mutex::new(Some(peer)));
        } else {
            shards.push(Some(peer));
        }
    }
    let mut coordinator = Coordinator {
        options,
        children: Mutex::new(children),
        workers,
        owners: (0..shards.len()).collect(),
        shards,
        found: Found::default(),
    };
    let searched = coordinator.search();
    for worker in &coordinator.workers {
        if let Some(peer) = worker.lock().expect("the threads ended").as_mut() {
            let _ = send(&mut peer.stream, EXIT, &[]);
        }
    }
    for peer in coordinator.shards.iter_mut().flatten() {
        let _ = send(&mut peer.stream, EXIT, &[]);
    }
    for child in coordinator.children.get_mut().expect("the threads ended") {
        child.wait()?;
    }
    searched?;
    coordinator.found.print(options.with_log);
    Ok(())
}

fn parse(arguments: &[String]) -> Result<Options, String> {
    let mut options = Options {
        model: Model {
            counters: 6,
            limit: 3,
        },
        workers: 2,
        shards: 2,
        run: 64,
        with_log: false,
        kill_worker_at: None,
        kill_shard_at: None,
    };
    let mut rest = arguments.iter();
    while let Some(name) = rest.next() {
        if name == "--log" {
            options.with_log = true;
            continue;
        }
        let value: u64 = (rest.next())
            .and_then(|value| value.parse().ok())
            .ok_or_else(|| format!("{name} takes a number"))?;
        match name.as_str() {
            "--counters" if (1..=16).contains(&value) => options.model.counters = value as u32,
            "--limit" if (1..=15).contains(&value) => options.model.limit = value,
            "--workers" => options.workers = value as usize,
            "--shards" if value.is_power_of_two() => options.shards = value as usize,
            "--run" if value > 0 => options.run = value as usize,
            "--kill-worker-at" => options.kill_worker_at = Some(value),
            "--kill-shard-at" => options.kill_shard_at = Some(value),
            _ => return Err(format!("unknown or out of range: {name} {value}")),
        }
    }
    Ok(options)
}

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let ran = match arguments.split_first() {
        Some((role, [address])) if role == "worker" => serve_worker(address),
        Some((role, [address])) if role == "shard" => serve_shard(address),
        Some((mode, rest)) if mode == "local" || mode == "check" => match parse(rest) {
            Ok(options) if mode == "local" => {
                search_locally(options.model).print(options.with_log);
                Ok(())
            }
            Ok(options) => check(&options),
            Err(message) => Err(io::Error::other(message)),
        },
        _ => Err(io::Error::other("usage: distributed local|check [options]")),
    };
    match ran {
        Ok(()) => ExitCode::SUCCESS,
        // A worker or shard whose coordinator has gone has nothing left to do.
        Err(_)
            if matches!(
                arguments.first().map(String::as_str),
                Some("worker" | "shard")
            ) =>
        {
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("distributed: {error}");
            ExitCode::FAILURE
        }
    }
}
