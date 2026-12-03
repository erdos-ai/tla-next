mod shards;

use shards::ShardRegistry;
pub use shards::{ShardCheckpoints, serve_shard};

use std::collections::{BTreeMap, VecDeque};
use std::fmt;
use std::io::{self, BufWriter, Read, Write};
use std::net::{
    IpAddr, Ipv4Addr, Ipv6Addr, Shutdown, SocketAddr, TcpListener, TcpStream, ToSocketAddrs,
};
use std::sync::atomic::{AtomicBool, AtomicU8, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::thread;
use std::time::Duration;

const HELLO: u8 = 0;
const WELCOME: u8 = 1;
const EXPAND: u8 = 2;
const EXPANDED: u8 = 3;
const EXIT: u8 = 7;
const READY: u8 = 8;
const WORKER_CONNECTION: u8 = 1;
const SHARD_CONNECTION: u8 = 2;
const DECLINED: u8 = 9;
const MORE: u8 = 0x80;
const FRAME_BYTES: usize = 1 << 20;

fn invalid(reason: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, reason)
}

fn hello(role: u8) -> Vec<u8> {
    const PACKAGE: &str = include_str!("../../../js/package.json");
    let (_, version) = PACKAGE
        .split_once("\"version\": \"")
        .expect("package version");
    let (version, _) = version.split_once('"').expect("package version");
    let mut hello = vec![3, role];
    hello.extend_from_slice(version.as_bytes());
    hello
}

fn send(stream: &mut TcpStream, kind: u8, prefix: &[u8], body: &[u8]) -> io::Result<()> {
    let mut out = BufWriter::new(stream);
    let mut prefix = prefix;
    let mut remaining = body;
    loop {
        let n = remaining.len().min(FRAME_BYTES - 1 - prefix.len());
        let last = n == remaining.len();
        let len = (1 + prefix.len() + n) as u32;
        out.write_all(&len.to_le_bytes())?;
        out.write_all(&[if last { kind } else { kind | MORE }])?;
        out.write_all(prefix)?;
        out.write_all(&remaining[..n])?;
        if last {
            break;
        }
        prefix = &[];
        remaining = &remaining[n..];
    }
    out.flush()
}

fn receive(stream: &mut TcpStream) -> io::Result<(u8, Vec<u8>)> {
    let mut body = Vec::new();
    let mut previous = None;
    loop {
        let mut header = [0; 5];
        stream.read_exact(&mut header)?;
        let len = u32::from_le_bytes(header[..4].try_into().unwrap()) as usize;
        if !(1..=FRAME_BYTES).contains(&len) {
            return Err(invalid("invalid distributed frame length"));
        }
        let kind = header[4] & !MORE;
        let more = header[4] & MORE != 0;
        if previous.is_some_and(|k| k != kind)
            || (more
                && !matches!(
                    kind,
                    WELCOME
                        | EXPAND
                        | EXPANDED
                        | shards::CONTAINS
                        | shards::PUT
                        | shards::BITS
                        | shards::LOAD
                        | shards::RESTORED
                ))
        {
            return Err(invalid("invalid distributed frame continuation"));
        }
        let start = body.len();
        body.try_reserve(len - 1).map_err(io::Error::other)?;
        body.resize(start + len - 1, 0);
        stream.read_exact(&mut body[start..])?;
        if !more {
            return Ok((kind, body));
        }
        previous = Some(kind);
    }
}

fn expected(stream: &mut TcpStream, kind: u8) -> io::Result<Vec<u8>> {
    match receive(stream)? {
        (got, body) if got == kind => Ok(body),
        (DECLINED, reason) => Err(io::Error::other(
            String::from_utf8_lossy(&reason).into_owned(),
        )),
        _ => Err(invalid("unexpected distributed message")),
    }
}

fn request_id(level: u64, run: usize) -> [u8; 16] {
    let mut id = [0; 16];
    id[..8].copy_from_slice(&level.to_le_bytes());
    id[8..].copy_from_slice(&(run as u64).to_le_bytes());
    id
}

/// Register one connected worker, initialize its evaluator from Welcome, then expand each run.
pub fn serve_worker<F>(
    mut stream: TcpStream,
    initialize: impl FnOnce(&[u8]) -> io::Result<F>,
) -> io::Result<()>
where
    F: FnMut(u64, usize, &[u8]) -> io::Result<Vec<u8>>,
{
    stream.set_nodelay(true)?;
    send(&mut stream, HELLO, &[], &hello(0))?;
    let welcome = expected(&mut stream, WELCOME)?;
    let expand = match initialize(&welcome) {
        Ok(expand) => expand,
        Err(error) => {
            send(&mut stream, DECLINED, &[], error.to_string().as_bytes())?;
            return Err(error);
        }
    };
    send(&mut stream, READY, &[], &[])?;
    match serve_runs(&mut stream, expand) {
        Err(error) if is_disconnect(&error) => Ok(()),
        result => result,
    }
}

fn is_disconnect(error: &io::Error) -> bool {
    matches!(
        error.kind(),
        io::ErrorKind::UnexpectedEof
            | io::ErrorKind::ConnectionReset
            | io::ErrorKind::BrokenPipe
            | io::ErrorKind::ConnectionAborted
            | io::ErrorKind::NotConnected
    )
}

fn serve_runs(
    stream: &mut TcpStream,
    mut expand: impl FnMut(u64, usize, &[u8]) -> io::Result<Vec<u8>>,
) -> io::Result<()> {
    loop {
        match receive(stream)? {
            (EXPAND, request) if request.len() >= 16 => {
                let level = u64::from_le_bytes(request[..8].try_into().unwrap());
                let index = u64::from_le_bytes(request[8..16].try_into().unwrap());
                let run = usize::try_from(index).map_err(|_| invalid("invalid run index"))?;
                match expand(level, run, &request[16..]) {
                    Ok(reply) => send(stream, EXPANDED, &request[..16], &reply)?,
                    Err(_) => send(stream, DECLINED, &request[..16], &[])?,
                }
            }
            (EXIT, body) if body.is_empty() => return Ok(()),
            _ => return Err(invalid("expected distributed Expand or Exit")),
        }
    }
}

#[derive(Clone, Debug)]
pub enum Notice {
    Registered(SocketAddr),
    Lost(SocketAddr),
    ShardRegistered(usize),
    ShardLost {
        hostname: String,
        address: IpAddr,
        last: bool,
    },
}

#[derive(Clone, Copy, Debug)]
pub struct WorkerStats {
    pub address: SocketAddr,
    pub sent: u64,
    pub received: u64,
    pub cache_hits: u64,
    pub cache_misses: u64,
    pub lost: bool,
}

struct Request {
    id: [u8; 16],
    body: Arc<Vec<u8>>,
}

#[derive(Clone, Copy)]
enum Run {
    Pending(usize),
    Superseded,
}

struct Session {
    sender: mpsc::Sender<Request>,
    socket: Arc<TcpStream>,
}

struct Worker {
    session: Option<Session>,
    outstanding: Option<Run>,
    accounts_sharded_block: bool,
    stats: WorkerStats,
    local_hits: u64,
    local_misses: u64,
}

enum Event {
    Joined(usize, SocketAddr, mpsc::Sender<Request>, Arc<TcpStream>),
    Reply(usize, Option<Vec<u8>>),
    Lost(usize),
    RegistrationError(io::Error),
}

fn session(
    mut stream: TcpStream,
    id: usize,
    address: SocketAddr,
    welcome: &[u8],
    events: &mpsc::Sender<Event>,
    ready: &AtomicU8,
    socket: Arc<TcpStream>,
) -> io::Result<()> {
    stream.set_nodelay(true)?;
    send(&mut stream, WELCOME, &[], welcome)?;
    match receive(&mut stream)? {
        (READY, body) if body.is_empty() => {}
        (DECLINED, reason) => {
            let reason = String::from_utf8_lossy(&reason).into_owned();
            let _ = events.send(Event::RegistrationError(io::Error::other(reason)));
            return Ok(());
        }
        _ => return Err(invalid("unexpected worker registration payload")),
    }
    ready.store(WORKER_CONNECTION, Ordering::Release);
    let (sender, requests) = mpsc::channel();
    if events
        .send(Event::Joined(id, address, sender, socket))
        .is_err()
    {
        return send(&mut stream, EXIT, &[], &[]);
    }
    for Request {
        id: expected_id,
        body,
    } in requests
    {
        send(&mut stream, EXPAND, &expected_id, &body)?;
        let (kind, mut reply) = receive(&mut stream)?;
        if !reply.starts_with(&expected_id) {
            return Err(invalid("worker replied to a different run"));
        }
        let result = match kind {
            EXPANDED if reply.len() >= 40 && reply[32..40] != [0; 8] => {
                reply.drain(..16);
                Some(reply)
            }
            DECLINED if reply.len() == 16 => None,
            _ => return Err(invalid("expected distributed Expanded")),
        };
        if events.send(Event::Reply(id, result)).is_err() {
            break;
        }
    }
    send(&mut stream, EXIT, &[], &[])
}

struct Connection {
    socket: Arc<TcpStream>,
    ready: Arc<AtomicU8>,
    thread: thread::JoinHandle<()>,
}

fn accept_peers(
    listener: TcpListener,
    welcome: Arc<[u8]>,
    events: mpsc::Sender<Event>,
    closed: Arc<AtomicBool>,
    shards: Arc<ShardRegistry>,
) {
    let mut connections: Vec<Connection> = Vec::new();
    for (id, accepted) in listener.incoming().enumerate() {
        if closed.load(Ordering::Acquire) {
            break;
        }
        let stream = match accepted {
            Ok(stream) => stream,
            Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
            Err(error) => {
                let _ = events.send(Event::RegistrationError(error));
                shards.stop_registration();
                break;
            }
        };
        let (Ok(address), Ok(socket)) = (stream.peer_addr(), stream.try_clone()) else {
            continue;
        };
        connections.retain(|c| !c.thread.is_finished());
        let ready = Arc::new(AtomicU8::new(0));
        let registration = ready.clone();
        let socket = Arc::new(socket);
        let control = socket.clone();
        let (welcome, events) = (welcome.clone(), events.clone());
        let shards = shards.clone();
        let thread = thread::spawn(move || {
            let mut stream = stream;
            let Ok(peer) = expected(&mut stream, HELLO) else {
                return;
            };
            if let Some(hostname) = peer
                .strip_prefix(hello(1).as_slice())
                .and_then(|suffix| suffix.strip_prefix(&[0]))
                .and_then(|bytes| std::str::from_utf8(bytes).ok())
            {
                registration.store(SHARD_CONNECTION, Ordering::Release);
                let _ = shards.register(stream, hostname);
                return;
            }
            if peer != hello(0) {
                let _ = send(
                    &mut stream,
                    DECLINED,
                    &[],
                    b"incompatible distributed worker version or role",
                );
                return;
            }
            if session(
                stream,
                id,
                address,
                &welcome,
                &events,
                &registration,
                control,
            )
            .is_err()
                && registration.load(Ordering::Acquire) == WORKER_CONNECTION
            {
                let _ = events.send(Event::Lost(id));
            }
        });
        connections.push(Connection {
            socket,
            ready,
            thread,
        });
    }
    for connection in &connections {
        let how = match connection.ready.load(Ordering::Acquire) {
            SHARD_CONNECTION => continue,
            WORKER_CONNECTION => Shutdown::Read,
            _ => Shutdown::Both,
        };
        let _ = connection.socket.shutdown(how);
    }
    for connection in connections {
        let _ = connection.thread.join();
    }
}

enum Outcome {
    Retry(usize),
    Done(usize, usize, Option<Vec<u8>>),
}

struct State {
    events: mpsc::Receiver<Event>,
    workers: BTreeMap<usize, Worker>,
    registration_error: Option<io::Error>,
}

impl State {
    fn apply(&mut self, event: Event, notice: &dyn Fn(Notice)) -> Option<Outcome> {
        match event {
            Event::Joined(id, address, sender, socket) => {
                self.workers.insert(
                    id,
                    Worker {
                        session: Some(Session { sender, socket }),
                        outstanding: None,
                        accounts_sharded_block: false,
                        local_hits: 0,
                        local_misses: 0,
                        stats: WorkerStats {
                            address,
                            sent: 0,
                            received: 0,
                            cache_hits: 1,
                            cache_misses: 1,
                            lost: false,
                        },
                    },
                );
                notice(Notice::Registered(address));
            }
            Event::Reply(id, reply) => {
                let worker = self.workers.get_mut(&id)?;
                if let Some(bytes) = &reply {
                    if !worker.accounts_sharded_block {
                        worker.stats.received =
                            worker.stats.received.saturating_add(state_count(bytes));
                    }
                    worker.stats.cache_hits = u64::from_le_bytes(bytes[8..16].try_into().unwrap());
                    worker.stats.cache_misses =
                        u64::from_le_bytes(bytes[16..24].try_into().unwrap());
                }
                if let Some(Run::Pending(index)) = worker.outstanding.take() {
                    return Some(Outcome::Done(index, id, reply));
                }
            }
            Event::Lost(id) => {
                let worker = self.workers.get_mut(&id)?;
                if worker.session.take().is_some() {
                    worker.stats.lost = true;
                    notice(Notice::Lost(worker.stats.address));
                }
                if let Some(Run::Pending(index)) = worker.outstanding.take() {
                    return Some(Outcome::Retry(index));
                }
            }
            Event::RegistrationError(error) => self.registration_error = Some(error),
        }
        None
    }

    fn poll_idle(&mut self, notice: &dyn Fn(Notice)) {
        while let Ok(event) = self.events.try_recv() {
            let outcome = self.apply(event, notice);
            debug_assert!(outcome.is_none(), "runs belong to the active level");
        }
    }

    fn worker_count(&self) -> usize {
        self.workers
            .values()
            .filter(|w| w.session.is_some() && !matches!(w.outstanding, Some(Run::Superseded)))
            .count()
    }
}

fn state_count(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes[..8].try_into().unwrap())
}

#[derive(Clone, Copy, Debug)]
pub struct ShardCounts {
    pub seen: u64,
    pub generated: i64,
}

pub fn tlc_shard_index(fingerprint: u64, shards: usize) -> usize {
    let mask = u64::MAX >> (shards as u64).leading_zeros();
    ((fingerprint & mask) % shards as u64) as usize
}

pub struct Coordinator {
    counts: Mutex<ShardCounts>,
    address: SocketAddr,
    shards: Arc<ShardRegistry>,
    state: Mutex<State>,
    notice: Arc<dyn Fn(Notice) + Send + Sync>,
    closed: Arc<AtomicBool>,
    listener: Option<thread::JoinHandle<()>>,
}

impl fmt::Debug for Coordinator {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Coordinator")
            .field("address", &self.address)
            .finish_non_exhaustive()
    }
}

impl Coordinator {
    pub fn listen(
        address: impl ToSocketAddrs,
        welcome: Vec<u8>,
        notice: Arc<dyn Fn(Notice) + Send + Sync>,
    ) -> io::Result<Self> {
        Self::listen_with_shards(address, welcome, notice, 0)
    }

    pub fn listen_with_shards(
        address: impl ToSocketAddrs,
        welcome: Vec<u8>,
        notice: Arc<dyn Fn(Notice) + Send + Sync>,
        expected: usize,
    ) -> io::Result<Self> {
        let listener = TcpListener::bind(address)?;
        let address = listener.local_addr()?;
        let (send, events) = mpsc::channel();
        let closed = Arc::new(AtomicBool::new(false));
        let stop = closed.clone();
        let shards = Arc::new(ShardRegistry::new(expected, notice.clone()));
        let registry = shards.clone();
        let listener = thread::Builder::new().spawn(move || {
            accept_peers(listener, welcome.into(), send, stop, registry);
        })?;
        Ok(Self {
            address,
            shards,
            counts: Mutex::new(ShardCounts {
                seen: 1,
                generated: 1,
            }),
            state: Mutex::new(State {
                events,
                workers: BTreeMap::new(),
                registration_error: None,
            }),
            notice,
            closed,
            listener: Some(listener),
        })
    }

    pub fn local_addr(&self) -> SocketAddr {
        self.address
    }

    pub fn wait_for_workers(&self, count: usize) -> io::Result<()> {
        self.wait_for_registration(count, None).map(|_| ())
    }

    pub fn wait_for_worker_until(&self, timeout: Duration) -> io::Result<bool> {
        self.wait_for_registration(1, Some(timeout))
    }

    fn wait_for_registration(&self, count: usize, interval: Option<Duration>) -> io::Result<bool> {
        let started = std::time::Instant::now();
        let mut state = self.state.lock().unwrap();
        while state.worker_count() < count {
            if let Some(error) = state.registration_error.take() {
                return Err(error);
            }
            let event = if let Some(interval) = interval {
                match state
                    .events
                    .recv_timeout(interval.saturating_sub(started.elapsed()))
                {
                    Ok(event) => event,
                    Err(mpsc::RecvTimeoutError::Timeout) => return Ok(false),
                    Err(error) => return Err(io::Error::other(error)),
                }
            } else {
                state.events.recv().map_err(io::Error::other)?
            };
            state.apply(event, &*self.notice);
        }
        Ok(true)
    }

    pub fn worker_count(&self) -> usize {
        let mut state = self.state.lock().unwrap();
        state.poll_idle(&*self.notice);
        state.worker_count()
    }

    pub fn statistics(&self) -> Vec<WorkerStats> {
        let mut state = self.state.lock().unwrap();
        state.poll_idle(&*self.notice);
        state
            .workers
            .values()
            .map(|worker| WorkerStats {
                cache_hits: worker.stats.cache_hits + worker.local_hits,
                cache_misses: worker.stats.cache_misses + worker.local_misses,
                ..worker.stats
            })
            .collect()
    }

    pub fn shard_counts(&self) -> Option<ShardCounts> {
        (self.shard_count() > 0).then(|| *self.counts.lock().unwrap())
    }

    pub(crate) fn count_block(&self, queries: u64, successors: Option<u64>) {
        let mut counts = self.counts.lock().unwrap();
        counts.seen += queries;
        counts.generated += queries as i64;
        if let Some(successors) = successors {
            counts.generated += successors as i64 - self.shard_count() as i64;
        }
    }

    pub(crate) fn received(&self, worker: usize, fingerprints: &[u64]) {
        let mut state = self.state.lock().unwrap();
        state.workers.get_mut(&worker).unwrap().stats.received +=
            self.first_shard_count(fingerprints);
    }

    fn first_shard_count(&self, fingerprints: &[u64]) -> u64 {
        fingerprints
            .iter()
            .filter(|&&fp| tlc_shard_index(fp, self.shard_count()) == 0)
            .count() as u64
    }

    pub(crate) fn local_worker_statistics(&self, hits: u64, misses: u64, fingerprints: &[u64]) {
        let mut state = self.state.lock().unwrap();
        if let Some(worker) = state
            .workers
            .values_mut()
            .find(|worker| worker.session.is_some())
        {
            worker.stats.sent += 1;
            worker.stats.received += self.first_shard_count(fingerprints);
            worker.local_hits += hits;
            worker.local_misses += misses;
        }
    }

    /// Dispatches one run per available worker until all runs have answers or every worker is
    /// lost. Missing answers must be expanded on the coordinator before merging the level.
    /// The report callback can schedule a wake to report progress while a worker is busy.
    pub fn expand(
        &self,
        level: u64,
        runs: Vec<Vec<u8>>,
        is_complete: impl Fn(&[u8], &[u8]) -> bool,
        report: impl FnMut() -> Option<Duration>,
    ) -> Vec<Option<Vec<u8>>> {
        self.expand_with_workers(level, runs, false, is_complete, report)
            .into_iter()
            .map(|reply| reply.map(|(_, bytes)| bytes))
            .collect()
    }

    pub(crate) fn expand_with_workers(
        &self,
        level: u64,
        runs: Vec<Vec<u8>>,
        accounts_sharded_blocks: bool,
        is_complete: impl Fn(&[u8], &[u8]) -> bool,
        mut report: impl FnMut() -> Option<Duration>,
    ) -> Vec<Option<(usize, Vec<u8>)>> {
        let mut state = self.state.lock().unwrap();
        state.poll_idle(&*self.notice);
        let runs: Vec<_> = runs.into_iter().map(Arc::new).collect();
        let mut pending: VecDeque<_> = (0..runs.len()).collect();
        let mut answers = vec![None; runs.len()];
        loop {
            for worker in state.workers.values_mut() {
                let Some(session) = &worker.session else {
                    continue;
                };
                if worker.outstanding.is_some() {
                    continue;
                }
                let Some(index) = pending.pop_front() else {
                    break;
                };
                let request = Request {
                    id: request_id(level, index),
                    body: runs[index].clone(),
                };
                if session.sender.send(request).is_ok() {
                    worker.outstanding = Some(Run::Pending(index));
                    worker.accounts_sharded_block = accounts_sharded_blocks;
                    worker.stats.sent = worker.stats.sent.saturating_add(state_count(&runs[index]));
                } else {
                    pending.push_front(index);
                    worker.session = None;
                    worker.stats.lost = true;
                    (self.notice)(Notice::Lost(worker.stats.address));
                }
            }
            if !state
                .workers
                .values()
                .any(|w| matches!(w.outstanding, Some(Run::Pending(_))))
            {
                break;
            }
            let event = if let Some(wait) = report() {
                match state.events.recv_timeout(wait) {
                    Ok(event) => event,
                    Err(mpsc::RecvTimeoutError::Timeout) => continue,
                    Err(mpsc::RecvTimeoutError::Disconnected) => break,
                }
            } else {
                let Ok(event) = state.events.recv() else {
                    break;
                };
                event
            };
            match state.apply(event, &*self.notice) {
                Some(Outcome::Done(index, worker, body)) => {
                    if !body
                        .as_ref()
                        .is_some_and(|body| is_complete(&runs[index], body))
                    {
                        pending.retain(|&run| run < index);
                        for worker in state.workers.values_mut() {
                            if matches!(worker.outstanding, Some(Run::Pending(run)) if run > index)
                            {
                                worker.outstanding = Some(Run::Superseded);
                            }
                        }
                    }
                    answers[index] = body.map(|bytes| (worker, bytes));
                }
                Some(Outcome::Retry(index)) => pending.push_front(index),
                None => {}
            }
        }
        answers
    }
}

impl Drop for Coordinator {
    fn drop(&mut self) {
        self.closed.store(true, Ordering::Release);
        self.shards.close();
        let state = self
            .state
            .get_mut()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        for worker in state.workers.values() {
            if worker.outstanding.is_some()
                && let Some(session) = &worker.session
            {
                let _ = session.socket.shutdown(Shutdown::Both);
            }
        }
        state.workers.clear();
        state.events = mpsc::channel().1;
        let mut wake = self.address;
        if wake.ip().is_unspecified() {
            wake.set_ip(if wake.is_ipv4() {
                IpAddr::V4(Ipv4Addr::LOCALHOST)
            } else {
                IpAddr::V6(Ipv6Addr::LOCALHOST)
            });
        }
        let _ = TcpStream::connect(wake);
        if let Some(listener) = self.listener.take() {
            let _ = listener.join();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn transfers_runs_and_replies_larger_than_a_frame() {
        let server = Coordinator::listen(("127.0.0.1", 0), vec![42], Arc::new(|_| {})).unwrap();
        let address = server.local_addr();
        let worker = thread::spawn(move || {
            serve_worker(TcpStream::connect(address).unwrap(), |welcome| {
                assert_eq!(welcome, &[42]);
                Ok(|level, run, payload: &[u8]| {
                    assert_eq!((level, run), (9, 0));
                    Ok(payload.to_vec())
                })
            })
        });
        server.wait_for_workers(1).unwrap();
        let mut run = vec![0xab; 2 * FRAME_BYTES];
        run[..8].copy_from_slice(&79_u64.to_le_bytes());
        run[8..16].copy_from_slice(&7_u64.to_le_bytes());
        run[16..24].copy_from_slice(&11_u64.to_le_bytes());
        assert_eq!(
            server.expand(9, vec![run.clone()], |_, _| true, || None),
            [Some(run)]
        );
        let stats = server.statistics()[0];
        assert_eq!((stats.sent, stats.received), (79, 79));
        assert_eq!((stats.cache_hits, stats.cache_misses), (7, 11));
        assert!(!stats.lost);
        drop(server);
        worker.join().unwrap().unwrap();
    }

    #[test]
    fn reports_a_workers_initialization_error_before_registration() {
        let server = Coordinator::listen(("127.0.0.1", 0), Vec::new(), Arc::new(|_| {})).unwrap();
        let address = server.local_addr();
        let worker = thread::spawn(move || {
            serve_worker::<fn(u64, usize, &[u8]) -> io::Result<Vec<u8>>>(
                TcpStream::connect(address).unwrap(),
                |_| Err(invalid("unknown fingerprint polynomial")),
            )
        });
        assert_eq!(
            server.wait_for_workers(1).unwrap_err().to_string(),
            "unknown fingerprint polynomial"
        );
        assert_eq!(server.worker_count(), 0);
        assert!(worker.join().unwrap().is_err());
    }
    #[test]
    fn finishes_the_prefix_and_shuts_down_with_a_later_run_still_outstanding() {
        let server = Coordinator::listen(("127.0.0.1", 0), Vec::new(), Arc::new(|_| {})).unwrap();
        let address = server.local_addr();
        let (started, other_started) = mpsc::channel();
        let (release, released) = mpsc::channel();

        let first = thread::spawn(move || {
            serve_worker(TcpStream::connect(address).unwrap(), |_| {
                Ok(move |level, run, payload: &[u8]| {
                    assert_eq!(run, 0);
                    if level == 1 {
                        other_started.recv().unwrap();
                    }
                    Ok(payload.to_vec())
                })
            })
        });
        server.wait_for_workers(1).unwrap();
        let late = thread::spawn(move || {
            serve_worker(TcpStream::connect(address).unwrap(), |_| {
                Ok(move |level, run, payload: &[u8]| {
                    assert_eq!((level, run), (1, 1));
                    started.send(()).unwrap();
                    released.recv().unwrap();
                    Ok(payload.to_vec())
                })
            })
        });
        server.wait_for_workers(2).unwrap();

        let mut body = vec![0; 24];
        body[16..24].copy_from_slice(&1_u64.to_le_bytes());
        let answers = server.expand(1, vec![body.clone(); 2], |_, _| false, || None);
        assert_eq!(answers, [Some(body.clone()), None]);
        assert_eq!(server.worker_count(), 1);
        let answers = server.expand(2, vec![body.clone()], |_, _| true, || None);
        assert_eq!(answers, [Some(body)]);
        drop(server);
        release.send(()).unwrap();
        first.join().unwrap().unwrap();
        late.join().unwrap().unwrap();
    }

    #[test]
    fn malformed_requests_after_registration_are_worker_errors() {
        let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
        let address = listener.local_addr().unwrap();
        let worker = thread::spawn(move || {
            serve_worker(TcpStream::connect(address).unwrap(), |_| {
                Ok(|_, _, _: &[u8]| unreachable!("invalid request"))
            })
        });
        let (mut stream, _) = listener.accept().unwrap();
        expected(&mut stream, HELLO).unwrap();
        send(&mut stream, WELCOME, &[], &[]).unwrap();
        expected(&mut stream, READY).unwrap();
        send(&mut stream, EXPAND, &[], &[0]).unwrap();
        let error = worker.join().unwrap().unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::InvalidData);
    }
}
