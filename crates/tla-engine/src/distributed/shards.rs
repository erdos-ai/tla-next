use super::{
    Coordinator, DECLINED, EXIT, HELLO, Notice, WELCOME, expected, hello, invalid, is_disconnect,
    receive, send,
};
use crate::spill::Values;
use std::collections::{HashMap, HashSet};
use std::fs::{self, File};
use std::io::{self, BufWriter, Write};
use std::net::TcpStream;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, mpsc};
use std::thread;
use std::time::Duration;

pub(super) const PUT: u8 = 4;
pub(super) const BITS: u8 = 5;
pub(super) const LOAD: u8 = 6;
const CHECKPOINT: u8 = 10;
const COMMITTED: u8 = 11;
const RECOVER: u8 = 12;
pub(super) const RESTORED: u8 = 13;
const MISSING: u8 = 14;
const ROLLBACK: u8 = 15;
pub(super) const CONTAINS: u8 = 16;

fn words(bytes: &[u8]) -> io::Result<impl Iterator<Item = u64> + '_> {
    let (words, rest) = bytes.as_chunks::<8>();
    if !rest.is_empty() {
        return Err(invalid("incomplete distributed fingerprint"));
    }
    Ok(words.iter().map(|&bytes| u64::from_le_bytes(bytes)))
}

fn checkpoint_file(directory: &Path, name: &[u8], range: u64) -> PathBuf {
    let hash = name.iter().fold(0xcbf29ce484222325u64, |hash, &byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x100000001b3)
    });
    directory.join(format!("tla-next-{hash:016x}-{range}.fp.chkpt"))
}

fn save(path: &Path, set: &HashSet<u64>) -> io::Result<()> {
    tla_values::written::create_dir_all(path.parent().unwrap())?;
    tla_values::written::keep_file(path)?;
    let partial = path.with_extension(format!("{}.tmp", std::process::id()));
    tla_values::written::keep_file(&partial)?;
    let write = || {
        let mut out = BufWriter::new(File::create(&partial)?);
        for fp in set {
            out.write_all(&fp.to_le_bytes())?;
        }
        out.flush()?;
        out.get_ref().sync_all()?;
        drop(out);
        fs::rename(&partial, path)
    };
    let result = write();
    if result.is_err() {
        let _ = fs::remove_file(partial);
    }
    result
}

fn serve(stream: &mut TcpStream, directory: &Path, size: &AtomicUsize) -> io::Result<()> {
    let mut ranges = HashMap::<u64, HashSet<u64>>::new();
    let journal = tla_values::written::mark();
    loop {
        let (kind, body) = receive(stream)?;
        if body.is_empty() {
            match kind {
                EXIT => {
                    tla_values::written::release(journal);
                    return Ok(());
                }
                ROLLBACK => {
                    if let Some(failure) = tla_values::written::restore(journal).into_iter().next()
                    {
                        return send(
                            stream,
                            DECLINED,
                            &[],
                            format!("{}: {}", failure.path.display(), failure.error).as_bytes(),
                        );
                    }
                    return send(stream, COMMITTED, &[], &[]);
                }
                _ => {}
            }
        }
        let (range, data) = body
            .split_at_checked(8)
            .ok_or_else(|| invalid("missing fingerprint range"))?;
        let range = u64::from_le_bytes(range.try_into().unwrap());
        let set = ranges.entry(range).or_default();
        let old_size = set.len();
        match kind {
            PUT | CONTAINS => {
                let mut bits = vec![0; (data.len() / 8).div_ceil(8)];
                for (index, fp) in words(data)?.enumerate() {
                    let bit = if kind == PUT {
                        set.insert(fp)
                    } else {
                        set.contains(&fp)
                    };
                    if bit {
                        bits[index / 8] |= 1 << (index % 8);
                    }
                }
                send(stream, BITS, &[], &bits)?;
            }
            LOAD => {
                set.clear();
                set.extend(words(data)?);
                send(stream, BITS, &[], &[])?;
            }
            CHECKPOINT => match save(&checkpoint_file(directory, data, range), set) {
                Ok(()) => send(stream, COMMITTED, &[], &[])?,
                Err(error) => send(stream, DECLINED, &[], error.to_string().as_bytes())?,
            },
            RECOVER => {
                let file = fs::read(checkpoint_file(directory, data, range));
                if let Ok(bytes) = file
                    && let Ok(fps) = words(&bytes)
                {
                    set.clear();
                    set.extend(fps);
                    send(stream, RESTORED, &[], &bytes)?;
                } else {
                    send(stream, MISSING, &[], &[])?;
                }
            }
            _ => return Err(invalid("unexpected fingerprint server request")),
        }
        let total = size.load(Ordering::Relaxed) - old_size + set.len();
        size.store(total, Ordering::Relaxed);
    }
}

pub fn serve_shard(
    mut stream: TcpStream,
    directory: &Path,
    hostname: &str,
    mut progress: impl FnMut(usize),
) -> io::Result<()> {
    stream.set_nodelay(true)?;
    let mut peer = hello(1);
    peer.push(0);
    peer.extend_from_slice(hostname.as_bytes());
    send(&mut stream, HELLO, &[], &peer)?;
    expected(&mut stream, WELCOME)?;
    progress(0);
    let size = AtomicUsize::new(0);
    thread::scope(|scope| {
        let (finished, done) = mpsc::channel();
        let size = &size;
        scope.spawn(move || {
            let _ = finished.send(serve(&mut stream, directory, size));
        });
        loop {
            match done.recv_timeout(Duration::from_secs(300)) {
                Ok(Err(error)) if is_disconnect(&error) => return Ok(()),
                Ok(result) => return result,
                Err(mpsc::RecvTimeoutError::Timeout) => progress(size.load(Ordering::Relaxed)),
                Err(error) => return Err(io::Error::other(error)),
            }
        }
    })
}

#[derive(Default)]
struct Shards {
    peers: Vec<Option<TcpStream>>,
    hosts: Vec<(String, std::net::IpAddr)>,
    owners: Vec<usize>,
    checkpointed: Vec<bool>,
    closed: bool,
}

pub(super) struct ShardRegistry {
    expected: usize,
    state: Mutex<Shards>,
    registered: Condvar,
    checkpoints: Arc<ShardCheckpoints>,
    notice: Arc<dyn Fn(Notice) + Send + Sync>,
}

impl ShardRegistry {
    pub(super) fn new(expected: usize, notice: Arc<dyn Fn(Notice) + Send + Sync>) -> Self {
        Self {
            expected,
            state: Mutex::default(),
            registered: Condvar::new(),
            checkpoints: Arc::default(),
            notice,
        }
    }

    pub(super) fn register(&self, mut stream: TcpStream, hostname: &str) -> io::Result<()> {
        stream.set_nodelay(true)?;
        let mut shards = self.state.lock().unwrap();
        if shards.closed {
            return Ok(());
        }
        let index = shards.peers.len();
        if index >= self.expected {
            let message = if self.expected == 0 {
                "Not applicable for non-distributed TLCServer".to_owned()
            } else {
                format!(
                    "Limit for FPset servers reached ({}). Cannot handle additional servers",
                    self.expected
                )
            };
            return send(&mut stream, DECLINED, &[], message.as_bytes());
        }
        let address = stream.peer_addr()?.ip();
        send(&mut stream, WELCOME, &[], &[])?;
        shards.hosts.push((hostname.to_owned(), address));
        shards.owners.push(index);
        shards.peers.push(Some(stream));
        shards.checkpointed.push(false);
        (self.notice)(Notice::ShardRegistered(index + 1));
        self.registered.notify_all();
        Ok(())
    }

    fn ready(&self) -> io::Result<MutexGuard<'_, Shards>> {
        let state = self
            .registered
            .wait_while(self.state.lock().unwrap(), |shards| {
                !shards.closed && shards.peers.len() < self.expected
            })
            .unwrap();
        if state.peers.len() < self.expected {
            return Err(io::Error::other("fingerprint server registration stopped"));
        }
        Ok(state)
    }

    pub(super) fn stop_registration(&self) {
        self.state.lock().unwrap().closed = true;
        self.registered.notify_all();
    }

    pub(super) fn close(&self) {
        self.stop_registration();
        let mut shards = self.state.lock().unwrap();
        let shards = &mut *shards;
        let mut checkpoints = self.checkpoints.state.lock().unwrap();
        for (slot, &checkpointed) in shards.peers.iter_mut().zip(&shards.checkpointed) {
            match (slot.take(), checkpointed) {
                (Some(peer), true) => checkpoints.sessions.push(peer),
                (Some(mut peer), false) => {
                    let _ = send(&mut peer, EXIT, &[], &[]);
                }
                (None, true) => checkpoints.unrestorable = true,
                (None, false) => {}
            }
        }
    }
}

#[derive(Default)]
struct RollbackState {
    sessions: Vec<TcpStream>,
    unrestorable: bool,
}

#[derive(Default)]
pub struct ShardCheckpoints {
    state: Mutex<RollbackState>,
}

impl ShardCheckpoints {
    pub fn rollback(&self) -> io::Result<()> {
        let mut state = self.state.lock().unwrap();
        let mut error = None;
        for mut peer in state.sessions.drain(..) {
            if let Err(failure) =
                send(&mut peer, ROLLBACK, &[], &[]).and_then(|()| expected(&mut peer, COMMITTED))
            {
                error.get_or_insert(failure);
            }
        }
        if state.unrestorable {
            state.unrestorable = false;
            error.get_or_insert_with(|| {
                io::Error::other("a checkpointed fingerprint shard disconnected before rollback")
            });
        }
        error.map_or(Ok(()), Err)
    }
}

impl Drop for ShardCheckpoints {
    fn drop(&mut self) {
        for peer in &mut self.state.get_mut().unwrap().sessions {
            let _ = send(peer, EXIT, &[], &[]);
        }
    }
}

fn range_of(fp: u64, count: usize) -> usize {
    ((u128::from(fp) * count as u128) >> 64) as usize
}

fn partition(fps: &[u64], ranges: usize) -> Vec<Vec<u8>> {
    let mut blocks = vec![Vec::new(); ranges];
    add_to_blocks(fps, &mut blocks);
    blocks
}

fn add_to_blocks(fps: &[u64], blocks: &mut [Vec<u8>]) {
    let ranges = blocks.len();
    for &fp in fps {
        blocks[range_of(fp, ranges)].extend_from_slice(&fp.to_le_bytes());
    }
}

/// The fingerprints the servers hold already, which are read only to load them into another
/// server where one is lost, or to check what a server recovered.
pub(crate) trait Admitted {
    fn for_chunks(&self, visit: &mut dyn FnMut(&[u64])) -> io::Result<()>;

    fn partition(&self, ranges: usize) -> io::Result<Vec<Vec<u8>>> {
        let mut blocks = vec![Vec::new(); ranges];
        self.for_chunks(&mut |fps| add_to_blocks(fps, &mut blocks))?;
        Ok(blocks)
    }
}

/// The first rows of a search's fingerprints.
impl Admitted for (&Values<u64>, usize) {
    fn for_chunks(&self, visit: &mut dyn FnMut(&[u64])) -> io::Result<()> {
        let (fps, count) = *self;
        fps.for_chunks(count, |fps| {
            visit(fps);
            Ok(())
        })
    }
}

enum Operation<'a> {
    Block(u8, Vec<Vec<u8>>),
    Checkpoint(&'a [u8]),
    Recover(&'a [u8]),
}

impl Operation<'_> {
    fn request(&self, range: usize) -> (u8, &[u8]) {
        match self {
            Self::Block(kind, blocks) => (*kind, &blocks[range]),
            Self::Checkpoint(name) => (CHECKPOINT, name),
            Self::Recover(name) => (RECOVER, name),
        }
    }

    fn needs_request(&self, range: usize) -> bool {
        !matches!(self, Self::Block(_, blocks) if blocks[range].is_empty())
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Stage {
    Request,
    Load,
    Done,
}

impl Shards {
    fn reassign(
        &mut self,
        lost: usize,
        stages: &mut [Stage],
        notice: &dyn Fn(Notice),
    ) -> io::Result<()> {
        self.peers[lost] = None;
        let count = self.peers.len();
        let heir = (1..count)
            .map(|step| (lost + step) % count)
            .find(|&peer| self.peers[peer].is_some());
        let (hostname, address) = &self.hosts[lost];
        notice(Notice::ShardLost {
            hostname: hostname.clone(),
            address: *address,
            last: heir.is_none(),
        });
        let heir = heir.ok_or_else(|| io::Error::other("no fingerprint shard is left"))?;
        for (range, owner) in self.owners.iter_mut().enumerate() {
            if *owner == lost {
                *owner = heir;
                stages[range] = Stage::Load;
            }
        }
        Ok(())
    }

    fn apply(
        &mut self,
        op: Operation,
        admitted: &dyn Admitted,
        notice: &dyn Fn(Notice),
    ) -> io::Result<Vec<Vec<u8>>> {
        let count = self.owners.len();
        if count > 0 && self.peers.iter().all(Option::is_none) {
            return Err(io::Error::other("no fingerprint shard is left"));
        }
        let mut stages: Vec<_> = (0..count)
            .map(|range| {
                if op.needs_request(range) {
                    Stage::Request
                } else {
                    Stage::Done
                }
            })
            .collect();
        let mut results = vec![Vec::new(); count];
        let mut saved: Option<Vec<Vec<u8>>> = None;
        while stages.iter().any(|stage| *stage != Stage::Done) {
            // Keep one request in flight per socket, including when a survivor owns several ranges.
            let mut pending = vec![None; count];
            for (range, &owner) in self.owners.iter().enumerate() {
                if stages[range] != Stage::Done {
                    pending[owner].get_or_insert(range);
                }
            }
            let mut lost = Vec::new();
            for (owner, range) in pending.iter_mut().enumerate() {
                let Some(index) = *range else { continue };
                let (kind, data) = if stages[index] == Stage::Load {
                    let blocks = match &saved {
                        Some(blocks) => blocks,
                        None => saved.insert(admitted.partition(count)?),
                    };
                    (LOAD, blocks[index].as_slice())
                } else {
                    op.request(index)
                };
                let peer = self.peers[owner].as_mut().unwrap();
                if kind == CHECKPOINT {
                    self.checkpointed[owner] = true;
                }
                if send(peer, kind, &(index as u64).to_le_bytes(), data).is_err() {
                    lost.push(owner);
                    *range = None;
                }
            }
            let replies: Vec<_> = pending
                .into_iter()
                .enumerate()
                .filter_map(|(owner, range)| {
                    let range = range?;
                    match receive(self.peers[owner].as_mut().unwrap()) {
                        Ok(reply) => Some((range, reply)),
                        Err(_) => {
                            lost.push(owner);
                            None
                        }
                    }
                })
                .collect();
            for (range, (kind, body)) in replies {
                if kind == DECLINED {
                    return Err(io::Error::other(
                        String::from_utf8_lossy(&body).into_owned(),
                    ));
                }
                if stages[range] == Stage::Load && kind == BITS && body.is_empty() {
                    stages[range] =
                        if !matches!(op, Operation::Recover(_)) && op.needs_request(range) {
                            Stage::Request
                        } else {
                            Stage::Done
                        };
                    continue;
                }
                if stages[range] != Stage::Request {
                    return Err(invalid("invalid fingerprint load reply"));
                }
                stages[range] = Stage::Done;
                match &op {
                    Operation::Block(_, blocks)
                        if kind == BITS && body.len() == (blocks[range].len() / 8).div_ceil(8) =>
                    {
                        results[range] = body
                    }
                    Operation::Checkpoint(_) if kind == COMMITTED && body.is_empty() => {}
                    Operation::Recover(_) if kind == MISSING || kind == RESTORED => {
                        let blocks = match &saved {
                            Some(blocks) => blocks,
                            None => saved.insert(admitted.partition(count)?),
                        };
                        if kind == MISSING || !same_set(&blocks[range], &body)? {
                            stages[range] = Stage::Load;
                        }
                    }
                    _ => return Err(invalid("unexpected fingerprint server reply")),
                }
            }
            for owner in lost {
                self.reassign(owner, &mut stages, notice)?;
            }
        }
        Ok(results)
    }
}

fn same_set(expected: &[u8], restored: &[u8]) -> io::Result<bool> {
    if expected.len() != restored.len() {
        return Ok(false);
    }
    let mut fps: HashSet<_> = words(restored)?.collect();
    Ok(words(expected)?.all(|fp| fps.remove(&fp)))
}

impl Coordinator {
    pub fn shard_checkpoints(&self) -> Arc<ShardCheckpoints> {
        self.shards.checkpoints.clone()
    }

    pub fn shard_count(&self) -> usize {
        self.shards.expected
    }

    pub fn wait_for_shards(&self) -> io::Result<()> {
        drop(self.shards.ready()?);
        Ok(())
    }

    pub(crate) fn put_fingerprints(
        &self,
        admitted: &dyn Admitted,
        batch: &[u64],
    ) -> io::Result<Vec<bool>> {
        self.fingerprint_block(PUT, admitted, batch)
    }

    pub(crate) fn contains_fingerprint(
        &self,
        admitted: &dyn Admitted,
        fp: u64,
    ) -> io::Result<bool> {
        Ok(self.fingerprint_block(CONTAINS, admitted, &[fp])?[0])
    }

    fn fingerprint_block(
        &self,
        kind: u8,
        admitted: &dyn Admitted,
        batch: &[u64],
    ) -> io::Result<Vec<bool>> {
        let count = self.shard_count();
        if count == 0 {
            return Err(invalid("no fingerprint servers configured"));
        }
        let blocks = partition(batch, count);
        let bits =
            self.shards
                .ready()?
                .apply(Operation::Block(kind, blocks), admitted, &*self.notice)?;
        let mut indices = vec![0; count];
        Ok(batch
            .iter()
            .map(|&fp| {
                let range = range_of(fp, count);
                let index = indices[range];
                indices[range] += 1;
                bits[range][index / 8] & (1 << (index % 8)) != 0
            })
            .collect())
    }

    pub(crate) fn checkpoint_shards(&self, name: &str, admitted: &dyn Admitted) -> io::Result<()> {
        {
            let mut state = self.state.lock().unwrap();
            while state
                .workers
                .values()
                .any(|worker| worker.outstanding.is_some())
            {
                let event = state.events.recv().map_err(io::Error::other)?;
                state.apply(event, &*self.notice);
            }
        }
        self.shards.ready()?.apply(
            Operation::Checkpoint(name.as_bytes()),
            admitted,
            &*self.notice,
        )?;
        Ok(())
    }

    pub(crate) fn recover_shards(&self, name: &str, admitted: &dyn Admitted) -> io::Result<()> {
        self.shards
            .ready()?
            .apply(Operation::Recover(name.as_bytes()), admitted, &*self.notice)?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    impl<const N: usize> Admitted for [u64; N] {
        fn for_chunks(&self, visit: &mut dyn FnMut(&[u64])) -> io::Result<()> {
            visit(self);
            Ok(())
        }
    }
    use std::net::Shutdown;

    #[test]
    fn partitions_a_searchs_fingerprints_as_it_would_a_copy_of_them() {
        let fps: Vec<u64> = (1..=1000u64)
            .map(|fp| fp.wrapping_mul(0x9e37_79b9_7f4a_7c15))
            .collect();
        let mut values = Values::with_chunk_rows(1, 64, None);
        for &fp in &fps {
            values.push_one(fp);
        }
        for count in [0, 1, 64, 65, 640, 1000] {
            let blocks = (&values, count).partition(3).unwrap();
            assert_eq!(blocks, partition(&fps[..count], 3));
        }
    }

    #[test]
    fn restores_stale_shard_files_after_a_run_rolls_back() {
        let dir =
            std::env::temp_dir().join(format!("tla-next-shard-rollback-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let path = checkpoint_file(&dir, b"checkpoint", 0);
        let prior = 17u64.to_le_bytes();
        fs::write(&path, prior).unwrap();
        let coordinator =
            Coordinator::listen_with_shards(("127.0.0.1", 0), vec![], Arc::new(|_| {}), 1).unwrap();
        let checkpoints = coordinator.shard_checkpoints();
        thread::scope(|scope| {
            let stream = TcpStream::connect(coordinator.local_addr()).unwrap();
            scope.spawn(|| serve_shard(stream, &dir, "localhost", |_| {}).unwrap());
            coordinator.recover_shards("checkpoint", &[23]).unwrap();
            assert_eq!(
                coordinator.put_fingerprints(&[23], &[17, 23]).unwrap(),
                [true, false]
            );
            coordinator
                .checkpoint_shards("checkpoint", &[23, 17])
                .unwrap();
            assert_eq!(fs::metadata(&path).unwrap().len(), 16);
            drop(coordinator);
            checkpoints.rollback().unwrap();
        });
        assert_eq!(fs::read(path).unwrap(), prior);
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn reports_rollback_failure_when_a_checkpointed_shard_disconnects() {
        let root = std::env::temp_dir().join(format!(
            "tla-next-shard-disconnected-rollback-{}",
            std::process::id()
        ));
        let first_dir = root.join("first");
        let second_dir = root.join("second");
        fs::create_dir_all(&first_dir).unwrap();
        fs::create_dir_all(&second_dir).unwrap();
        let (registration, registered) = mpsc::channel();
        let coordinator = Coordinator::listen_with_shards(
            ("127.0.0.1", 0),
            vec![],
            Arc::new(move |notice| {
                if let Notice::ShardRegistered(n) = notice {
                    registration.send(n).unwrap();
                }
            }),
            2,
        )
        .unwrap();
        let checkpoints = coordinator.shard_checkpoints();
        thread::scope(|scope| {
            let mut sockets = Vec::new();
            for (n, dir) in [(1, &first_dir), (2, &second_dir)] {
                let stream = TcpStream::connect(coordinator.local_addr()).unwrap();
                sockets.push(stream.try_clone().unwrap());
                scope.spawn(move || serve_shard(stream, dir, "localhost", |_| {}).unwrap());
                assert_eq!(registered.recv().unwrap(), n);
            }
            let seen = [0u64, u64::MAX];
            assert_eq!(coordinator.put_fingerprints(&[], &seen).unwrap(), [true; 2]);
            coordinator.checkpoint_shards("checkpoint", &seen).unwrap();
            assert!(checkpoint_file(&first_dir, b"checkpoint", 0).exists());
            assert!(checkpoint_file(&second_dir, b"checkpoint", 1).exists());
            sockets[0].shutdown(Shutdown::Both).unwrap();
            assert!(coordinator.contains_fingerprint(&seen, 0).unwrap());
            drop(coordinator);
            assert!(checkpoints.rollback().is_err());
        });
        assert!(checkpoint_file(&first_dir, b"checkpoint", 0).exists());
        assert!(!checkpoint_file(&second_dir, b"checkpoint", 1).exists());
        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn rebuilds_all_ranges_after_multiple_shards_disconnect() {
        let (registration, registered) = mpsc::channel();
        let coordinator = Coordinator::listen_with_shards(
            ("127.0.0.1", 0),
            vec![],
            Arc::new(move |notice| {
                if let Notice::ShardRegistered(n) = notice {
                    registration.send(n).unwrap();
                }
            }),
            3,
        )
        .unwrap();
        thread::scope(|scope| {
            let mut sockets = Vec::new();
            for n in 1..=3 {
                let stream = TcpStream::connect(coordinator.local_addr()).unwrap();
                sockets.push(stream.try_clone().unwrap());
                scope.spawn(move || {
                    serve_shard(stream, Path::new("."), "localhost", |_| {}).unwrap()
                });
                assert_eq!(registered.recv().unwrap(), n);
            }
            let middle = u64::MAX / 2;
            let seen = [u64::MAX, middle, 0];
            assert_eq!(coordinator.put_fingerprints(&[], &seen).unwrap(), [true; 3]);
            for socket in &sockets[..2] {
                socket.shutdown(Shutdown::Both).unwrap();
            }
            assert!(coordinator.contains_fingerprint(&seen, 0).unwrap());
            assert!(!coordinator.contains_fingerprint(&seen, 1).unwrap());
            let next = [middle, 1, u64::MAX, 1, middle + 1, u64::MAX - 1, 0];
            assert_eq!(
                coordinator.put_fingerprints(&seen, &next).unwrap(),
                [false, true, false, false, true, true, false]
            );
            sockets[2].shutdown(Shutdown::Both).unwrap();
            for _ in 0..2 {
                assert_eq!(
                    coordinator
                        .put_fingerprints(&seen, &[1])
                        .unwrap_err()
                        .to_string(),
                    "no fingerprint shard is left"
                );
            }
            drop(coordinator);
        });
    }
}
