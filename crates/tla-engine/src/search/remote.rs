use std::collections::HashSet;
use std::io;
use std::ops::Range;

use super::*;
use crate::checkpoint::{read_length, read_shared, read_u64, write_shared};
use crate::distributed::Coordinator;
use tla_values::transfer::{UNENCODABLE, decode_shared_states};

pub(super) const REGISTRATION_FAILED: Bail =
    Bail("unsupported: distributed worker registration failed");
pub(super) const SCALAR_WORKER_PRINT: Bail =
    Bail("unsupported: worker output during coordinator-only sharded expansion");
pub(super) const INCOMPLETE_BLOCK: Bail =
    Bail("unsupported: the fingerprint queries of a failed coordinator-only worker block");
pub(super) const BAD_REPLY: Bail = Bail("unsupported: malformed distributed expansion");
pub(super) const BAD_SHARD: Bail =
    Bail("unsupported: distributed fingerprint shard unavailable or inconsistent");
const UNENCODABLE_REPLY: u8 = 0xff;

fn invalid() -> io::Error {
    io::ErrorKind::InvalidData.into()
}

fn byte(input: &mut &[u8]) -> io::Result<u8> {
    let (first, rest) = input.split_first().ok_or_else(invalid)?;
    *input = rest;
    Ok(*first)
}

fn read_states(
    input: &mut &[u8],
    store: &mut Store,
    width: usize,
    count: usize,
) -> io::Result<Vec<Id>> {
    let shared = read_shared(input)?;
    if width.checked_mul(count) != Some(shared.states.len())
        || shared.values.count as usize > shared.values.words.len()
    {
        return Err(invalid());
    }
    decode_shared_states(store, &shared, width).map_err(|_| invalid())
}

fn write_states(
    output: &mut Vec<u8>,
    store: &Store,
    ids: &[Id],
    width: usize,
    count: usize,
) -> Outcome<()> {
    let mut encoder = SharedEncoder::new(store);
    for index in 0..count {
        encoder.encode(store, &ids[index * width..(index + 1) * width])?;
    }
    write_shared(output, &encoder.finish()).expect("writing to a Vec");
    Ok(())
}

fn write_words(reply: &mut Vec<u8>, words: &[u32]) {
    for word in words {
        reply.extend_from_slice(&word.to_le_bytes());
    }
}

fn read_words(reply: &mut &[u8], count: usize) -> Outcome<Vec<u32>> {
    let bytes = reply
        .split_off(..count.checked_mul(4).ok_or(BAD_REPLY)?)
        .ok_or(BAD_REPLY)?;
    Ok(bytes
        .as_chunks::<4>()
        .0
        .iter()
        .copied()
        .map(u32::from_le_bytes)
        .collect())
}

impl Graph {
    fn write_run(
        &self,
        reply: &mut Vec<u8>,
        store: &Store,
        width: usize,
        parents: usize,
    ) -> Outcome<()> {
        write_words(reply, &self.edge_offsets[..=parents]);
        let end = self.edge_offsets[parents] as usize;
        write_words(reply, &self.edges[..end]);
        if let Some(labels) = &self.labels {
            write_words(reply, &labels[..end]);
        }
        if let Some(pieces) = &self.pieces {
            reply.extend_from_slice(&pieces[..end * self.piece_width]);
        }
        if let Some(reals) = &self.reals {
            write_states(reply, store, reals, width, end)?;
        }
        Ok(())
    }

    fn read_run(
        &self,
        reply: &mut &[u8],
        store: &mut Store,
        width: usize,
        parents: usize,
        actions: usize,
    ) -> Outcome<Graph> {
        let edge_offsets = read_words(reply, parents + 1)?;
        if edge_offsets[0] != 0 || !edge_offsets.is_sorted() {
            return Err(BAD_REPLY);
        }
        let end = edge_offsets[parents] as usize;
        let edges = read_words(reply, end)?;
        let labels = self
            .labels
            .as_ref()
            .map(|_| read_words(reply, end))
            .transpose()?;
        if labels
            .as_ref()
            .is_some_and(|labels| labels.iter().any(|&label| label as usize >= actions))
        {
            return Err(BAD_REPLY);
        }
        let pieces = if self.pieces.is_some() {
            Some(
                reply
                    .split_off(..end.checked_mul(self.piece_width).ok_or(BAD_REPLY)?)
                    .ok_or(BAD_REPLY)?
                    .to_vec(),
            )
        } else {
            None
        };
        let reals = if self.reals.is_some() {
            Some(read_states(reply, store, width, end).map_err(|_| BAD_REPLY)?)
        } else {
            None
        };
        Ok(Graph {
            edge_offsets,
            edges,
            labels,
            pieces,
            reals,
            piece_width: self.piece_width,
            ..Graph::default()
        })
    }
}

fn reply_header(reply: &mut &[u8]) -> Outcome<(usize, u8, usize)> {
    let candidates = read_length(reply).map_err(|_| BAD_REPLY)?;
    *reply = reply.get(16..).ok_or(BAD_REPLY)?;
    let flags = byte(reply).map_err(|_| BAD_REPLY)?;
    if flags == UNENCODABLE_REPLY {
        return Err(UNENCODABLE);
    }
    let completed = read_length(reply).map_err(|_| BAD_REPLY)?;
    if completed > reply.len() / 8 || flags > 7 {
        return Err(BAD_REPLY);
    }
    Ok((candidates, flags, completed))
}

fn completed_run(mut request: &[u8], mut reply: &[u8]) -> bool {
    matches!((read_length(&mut request), reply_header(&mut reply)),
        (Ok(sent), Ok((_, _, completed))) if sent == completed)
}

// TLC's SimpleCache is direct-mapped, with both counters initially one.
pub(super) struct Cache {
    queried: Option<HashSet<u64>>,
    pending: Option<Vec<u64>>,
    fingerprints_only: bool,
    slots: [u64; 1024],
    hits: u64,
    misses: u64,
}

impl Cache {
    pub(super) fn new() -> Self {
        Self {
            queried: None,
            pending: None,
            fingerprints_only: false,
            slots: [0; 1024],
            hits: 1,
            misses: 1,
        }
    }

    pub(super) fn begin_block(&mut self) {
        self.queried.get_or_insert_with(HashSet::new).clear();
    }

    pub(super) fn counts(&self) -> (u64, u64) {
        (self.hits, self.misses)
    }

    pub(super) fn queries(&self) -> u64 {
        self.queried.as_ref().map_or(0, |set| set.len() as u64)
    }

    pub(super) fn observe(&mut self, fingerprint: u64) -> bool {
        if let Some(pending) = &mut self.pending {
            pending.push(fingerprint);
        } else {
            self.record(fingerprint);
        }
        self.fingerprints_only
    }

    fn commit_parent(&mut self) {
        let mut pending = self.pending.take().expect("a sharded worker");
        for fingerprint in pending.drain(..) {
            self.record(fingerprint);
        }
        self.pending = Some(pending);
    }

    fn record(&mut self, fingerprint: u64) {
        let index = fingerprint as usize & (self.slots.len() - 1);
        if self.slots[index] == fingerprint {
            self.hits += 1;
        } else {
            self.slots[index] = fingerprint;
            self.misses += 1;
            if let Some(queried) = &mut self.queried {
                queried.insert(fingerprint);
            }
        }
    }

    fn header(&self, candidates: usize) -> Vec<u8> {
        let mut bytes = (candidates as u64).to_le_bytes().to_vec();
        bytes.extend_from_slice(&self.hits.to_le_bytes());
        bytes.extend_from_slice(&self.misses.to_le_bytes());
        bytes
    }
}

/// A worker's compiled model. The first run initializes the constants and symmetry group.
/// Each run evaluates on a fresh overlay of that store.
pub struct RemoteWorker {
    program: Program,
    context: EngineContext,
    settings: Settings,
    variable_order: Vec<usize>,
    inputs: States,
    initial: Option<Store>,
    prepared: Option<Prepared>,
    cache: Cache,
    check_deadlock: bool,
    recording: bool,
    labelled: bool,
    portable: bool,
}

struct Prepared {
    store: Arc<Store>,
    onces: Vec<Id>,
    deep_onces: Vec<(Id, u32)>,
    canonicalizer: Option<Canonicalizer>,
}

impl RemoteWorker {
    pub fn new(ir: &Ir, settings: &Settings) -> io::Result<Self> {
        let mut store = ranked_store(ir);
        let mut compiler = search_compiler(ir, &mut store, settings);
        let context = EngineContext::build(&mut compiler, ir)
            .map_err(|error| io::Error::other(describe(error)))?;
        let portable = !compiler.is_printing && compiler.adopted.is_empty();
        let mut inputs = States::new(ir, &context, settings, false, None, false, false);
        inputs.stores_keys = inputs.key_width.is_some();
        Ok(Self {
            program: compiler.finish(),
            context,
            settings: settings.clone(),
            variable_order: ir.tlc_order.iter().map(|&index| index as usize).collect(),
            inputs,
            initial: Some(store),
            prepared: None,
            cache: Cache::new(),
            check_deadlock: ir.model.check_deadlock,
            recording: ir.model.is_recording_graph,
            labelled: ir.model.is_labelled,
            portable,
        })
    }

    pub fn expand(&mut self, level: u64, _run: usize, mut input: &[u8]) -> io::Result<Vec<u8>> {
        if let Some(store) = self.initial.take() {
            if !self.portable || !self.program.delegated.is_empty() {
                return Err(io::Error::other("coordinator-only startup"));
            }
            let mut machine = Machine::new(&self.program, store);
            let group = start(
                &mut machine,
                &self.context,
                &self.settings,
                &mut Quiet,
                None,
            )
            .map_err(|_| io::Error::other("coordinator-only startup"))?;
            if group.is_some() && self.context.view.is_none() {
                self.inputs.key_width = Some(self.context.width);
                self.inputs.stores_keys = true;
            }
            let canonicalizer = group.map(|group| {
                Canonicalizer::new(&machine.store, group, self.variable_order.clone())
            });
            self.prepared = Some(Prepared {
                store: Arc::new(machine.store),
                onces: machine.onces,
                deep_onces: machine.deep_onces,
                canonicalizer,
            });
        }
        let prepared = self.prepared.as_ref().ok_or_else(invalid)?;
        let mut machine = Machine::new(&self.program, Store::overlay(prepared.store.clone()));
        machine.adopt_onces(&prepared.onces, &prepared.deep_onces);
        let count = read_length(&mut input)?;
        let mode = byte(&mut input)?;
        let is_pipelined = mode & 1 != 0;
        let sharded = mode & 2 != 0;
        if sharded {
            self.cache.begin_block();
            self.cache.pending.get_or_insert_with(Vec::new).clear();
        }
        if count > input.len() / 8 {
            return Err(invalid());
        }
        let before = &mut self.inputs;
        before.fingerprints = Values::from_ids(
            1,
            (0..count)
                .map(|_| read_u64(&mut input))
                .collect::<io::Result<_>>()?,
        );
        before.ids = Values::from_ids(
            before.width,
            read_states(&mut input, &mut machine.store, before.width, count)?,
        );
        if !input.is_empty() {
            return Err(invalid());
        }
        before.parents.resize_rows(count, -1);
        let mut quiet = Quiet;
        let mut search = Search::<_, Dense>::new(
            Candidates::new(before, None, usize::MAX),
            &mut quiet,
            false,
            is_pipelined,
            self.program.polynomial(),
        );
        search.graph = self
            .recording
            .then(|| Graph::for_search(&self.context, self.labelled, before.key_width.is_some()));
        let actions = self
            .context
            .actions
            .as_deref()
            .filter(|_| self.labelled && self.recording);
        machine.assigned_shapes = self.context.assigned_shapes();
        search.level = level;
        search.states.cache = Some(&mut self.cache);
        search.canonicalizer = prepared.canonicalizer.as_ref().map(Canonicalizer::fresh);
        let mut successors = Vec::with_capacity(count);
        let mut queries = 0;
        let mut failed_queries = None;
        for parent in 0..count {
            search.expanding = parent;
            search.current.clear();
            search
                .current
                .extend_from_slice(&before.state(parent as u32));
            let expand = |search: &mut Search<'_, Candidates<'_>>, machine: &mut Machine<'_>| {
                search.expand(
                    machine,
                    &self.context,
                    Some(before.fingerprints.get(parent)),
                    actions,
                    false,
                    self.check_deadlock,
                )
            };
            let expanded = expand(&mut search, &mut machine);
            let stopped = expanded.is_err()
                || !machine.output.is_empty()
                || !search.states.deferred.is_empty();
            if sharded {
                let cache = search.states.cache.as_deref_mut().unwrap();
                if stopped {
                    // TLC queries the whole block before checking its first invariant.
                    cache.begin_block();
                    if expanded.is_err() {
                        cache.pending.as_mut().unwrap().clear();
                        cache.fingerprints_only = true;
                        let generated = expand(&mut search, &mut machine);
                        let cache = search.states.cache.as_deref_mut().unwrap();
                        cache.fingerprints_only = false;
                        if generated.is_err() {
                            cache.pending.as_mut().unwrap().clear();
                        }
                    }
                    let cache = search.states.cache.as_deref_mut().unwrap();
                    cache.commit_parent();
                    failed_queries = Some(cache.queries());
                    break;
                }
                cache.commit_parent();
                queries = cache.queries();
            }
            if stopped {
                break;
            }
            if let Some(graph) = &mut search.graph {
                graph
                    .edge_offsets
                    .push(u32::try_from(graph.edges.len()).map_err(|_| invalid())?);
            }
            successors.push(search.successors);
        }
        let found = search.states;
        let candidates = found
            .parents
            .partition_point(|&p| (p as usize) < successors.len());
        let cache = found.cache.as_deref().expect("the remote cache");
        let mut reply = cache.header(candidates);
        let flags = u8::from(machine.is_past_walk)
            | (u8::from(machine.is_membership_unsafe) << 1)
            | (u8::from(self.program.holds_collapsed()) << 2);
        reply.push(flags);
        reply.extend_from_slice(&(successors.len() as u64).to_le_bytes());
        for count in &successors {
            reply.extend_from_slice(&count.to_le_bytes());
        }
        for (&parent, fingerprint) in found
            .parents
            .iter()
            .zip(&found.fingerprints)
            .take(candidates)
        {
            reply.extend_from_slice(&u64::from(parent).to_le_bytes());
            reply.extend_from_slice(&fingerprint.to_le_bytes());
        }
        let encoded: Outcome<()> = (|| {
            write_states(
                &mut reply,
                &machine.store,
                &found.ids,
                before.width,
                candidates,
            )?;
            if let Some(width) = before.key_width {
                write_states(&mut reply, &machine.store, &found.keys, width, candidates)?;
            }
            if let Some(graph) = &search.graph {
                graph.write_run(&mut reply, &machine.store, before.width, successors.len())?;
            }
            if let Some(joins) = &machine.assigned_shapes {
                let mut samples = Vec::new();
                for join in joins {
                    let values = join.widening();
                    reply.extend_from_slice(&(values.len() as u64).to_le_bytes());
                    samples.extend_from_slice(values);
                }
                write_states(&mut reply, &machine.store, &samples, 1, samples.len())?;
            }
            Ok(())
        })();
        if encoded.is_err() {
            reply = cache.header(0);
            reply.push(UNENCODABLE_REPLY);
        } else if sharded {
            reply.extend_from_slice(&queries.to_le_bytes());
            if let Some(queries) = failed_queries {
                reply.extend_from_slice(&queries.to_le_bytes());
            }
        }
        Ok(reply)
    }
}

impl Search<'_, States> {
    pub(super) fn expand_remote_level(
        &mut self,
        machine: &mut Machine<'_>,
        level: &Level,
        (coordinator, peers): (&Coordinator, usize),
        actions: usize,
        out_degrees: &mut [u64; OUT_DEGREE_BUCKETS],
        mut progress_at: Option<&mut Instant>,
    ) -> Outcome<()> {
        let end = level.stop.load(Ordering::Relaxed);
        let mut ranges = Vec::new();
        let mut requests = Vec::new();
        let mut start = level.start;
        while start < end {
            let length = claim_length(end - start, peers);
            let run = start..start + length;
            let mut bytes = (length as u64).to_le_bytes().to_vec();
            bytes
                .push(u8::from(level.is_pipelined) | (u8::from(self.accounts_sharded_blocks) << 1));
            for &fingerprint in self.states.fingerprints.range(run.clone()).iter() {
                bytes.extend_from_slice(&fingerprint.to_le_bytes());
            }
            let width = self.states.width;
            if let Err(reason) = write_states(
                &mut bytes,
                &machine.store,
                &self.states.ids.range(run.clone()),
                width,
                length,
            ) {
                if self.graph.is_some() && reason == UNENCODABLE {
                    break;
                }
                return Err(reason);
            }
            start = run.end;
            ranges.push(run);
            requests.push(bytes);
        }
        let replies = coordinator.expand_with_workers(
            level.number,
            requests,
            self.accounts_sharded_blocks,
            completed_run,
            || {
                let at = progress_at.as_deref_mut()?;
                let now = Instant::now();
                if now >= *at {
                    self.reporter.progress(
                        self.generated,
                        self.states.count() as u64,
                        (self.states.count() - self.expanding) as u64,
                        self.depth.max(1),
                    );
                    *at = now + level.progress_interval;
                }
                Some(*at - now)
            },
        );
        for (run, reply) in ranges.into_iter().zip(replies) {
            let Some((worker, reply)) = reply else { break };
            let end = run.end;
            self.merge_remote(
                machine,
                run,
                (worker, &reply),
                level.is_graph_bounded,
                actions,
                out_degrees,
            )?;
            if self.expanding < end {
                break;
            }
        }
        if self.expanding < level.end && level.stop_at == Some(self.expanding) {
            return Err(Bail("stopped where TLA_NEXT_STOP_AT asked"));
        }
        Ok(())
    }

    fn merge_remote(
        &mut self,
        machine: &mut Machine<'_>,
        run: Range<usize>,
        (worker, mut reply): (usize, &[u8]),
        graph_bounded: bool,
        actions: usize,
        out_degrees: &mut [u64; OUT_DEGREE_BUCKETS],
    ) -> Outcome<()> {
        let (candidates, flags, completed) = match reply_header(&mut reply) {
            Err(UNENCODABLE) if self.graph.is_some() => return Ok(()),
            header => header?,
        };
        if completed > run.len() {
            return Err(BAD_REPLY);
        }
        let Some((successors, rest)) = completed
            .checked_mul(8)
            .and_then(|n| reply.split_at_checked(n))
        else {
            return Err(BAD_REPLY);
        };
        if candidates > rest.len() / 16 {
            return Err(BAD_REPLY);
        }
        let (admissions, rest) = rest.split_at(candidates * 16);
        reply = rest;
        let admissions = admissions.as_chunks::<8>().0.as_chunks::<2>().0;
        let mut previous = 0;
        for &[parent, _] in admissions {
            let parent = u64::from_le_bytes(parent);
            if parent >= completed as u64 || parent < previous {
                return Err(BAD_REPLY);
            }
            previous = parent;
        }
        let width = self.states.width;
        let key_width = self.states.key_width.unwrap_or(0);
        let ids = read_states(&mut reply, &mut machine.store, width, candidates)
            .map_err(|_| BAD_REPLY)?;
        let keys = if self.states.key_width.is_some() {
            read_states(&mut reply, &mut machine.store, key_width, candidates)
                .map_err(|_| BAD_REPLY)?
        } else {
            Vec::new()
        };
        let steps = self
            .graph
            .as_ref()
            .map(|graph| graph.read_run(&mut reply, &mut machine.store, width, completed, actions))
            .transpose()?;
        if let Some(joins) = &mut machine.assigned_shapes {
            let lengths = (0..joins.len())
                .map(|_| read_length(&mut reply))
                .collect::<io::Result<Vec<_>>>()
                .map_err(|_| BAD_REPLY)?;
            let total = lengths
                .iter()
                .try_fold(0usize, |sum, &n| sum.checked_add(n))
                .ok_or(BAD_REPLY)?;
            let samples =
                read_states(&mut reply, &mut machine.store, 1, total).map_err(|_| BAD_REPLY)?;
            let mut samples = samples.as_slice();
            for (join, length) in joins.iter_mut().zip(lengths) {
                for &id in samples.split_off(..length).ok_or(BAD_REPLY)? {
                    machine.store.join_shape(join, id);
                }
            }
        }
        let queries = if self.accounts_sharded_blocks {
            read_u64(&mut reply).map_err(|_| BAD_REPLY)?
        } else {
            0
        };
        let failed_queries = if self.accounts_sharded_blocks && completed < run.len() {
            Some(read_u64(&mut reply).map_err(|_| BAD_REPLY)?)
        } else {
            None
        };
        if !reply.is_empty() {
            return Err(BAD_REPLY);
        }
        machine.is_past_walk |= flags & 1 != 0;
        machine.is_membership_unsafe |= flags & 2 != 0;
        if flags & 4 != 0 {
            machine.program.is_collapsed.store(true, Ordering::Relaxed);
        }
        if self.states.shards.is_some()
            && let (Some(graph), Some(steps)) = (&self.graph, &steps)
        {
            let count = self.states.count().saturating_add(candidates);
            if graph_bounded && count > MAXIMUM_GRAPH_STATES
                || count >= i32::MAX as usize
                || graph.edges.len().saturating_add(steps.edges.len()) >= i32::MAX as usize
            {
                return Ok(());
            }
        }
        let admitted = if let Some(shards) = &self.states.shards {
            let batch: Vec<_> = admissions
                .iter()
                .map(|&[_, fingerprint]| u64::from_le_bytes(fingerprint))
                .collect();
            Some(
                shards
                    .put_fingerprints(&self.states.fingerprints.all(self.states.count()), &batch)
                    .map_err(|_| BAD_SHARD)?,
            )
        } else {
            None
        };
        let previous = self.states.count();
        let generated_in_block = self.accounts_sharded_blocks.then(|| {
            successors
                .as_chunks::<8>()
                .0
                .iter()
                .map(|&bytes| u64::from_le_bytes(bytes))
                .sum()
        });
        let mut index = 0;
        let mut resolved = Vec::new();
        for (parent, &generated) in successors.as_chunks::<8>().0.iter().enumerate() {
            if self.graph.as_ref().is_some_and(|graph| {
                graph_bounded && self.states.count() > MAXIMUM_GRAPH_STATES
                    || self.states.count() >= i32::MAX as usize
                    || graph.edges.len() >= i32::MAX as usize
            }) {
                break;
            }
            let generated = u64::from_le_bytes(generated);
            let before = self.states.count();
            while let Some(&[at, fingerprint]) = admissions.get(index)
                && u64::from_le_bytes(at) == parent as u64
            {
                if admitted.is_none()
                    && let Some(&[_, ahead]) = admissions.get(index + MERGE_PREFETCH)
                {
                    self.states.set.touch(u64::from_le_bytes(ahead));
                }
                let fingerprint = u64::from_le_bytes(fingerprint);
                let state = &ids[index * width..(index + 1) * width];
                let key = &keys[index * key_width..(index + 1) * key_width];
                let found = match &admitted {
                    Some(bits) => self.states.admission(key, fingerprint, bits[index])?,
                    None => self.states.find(key, fingerprint)?,
                };
                match found {
                    Ok(index) => {
                        if steps.is_some() {
                            resolved.push(index);
                        }
                    }
                    Err(slot) => {
                        if self.states.count() >= u32::MAX as usize {
                            return Err(Bail(GRAPH_TOO_LARGE));
                        }
                        if steps.is_some() {
                            resolved.push(self.states.count() as u32);
                        }
                        self.states.add(
                            state,
                            key,
                            fingerprint,
                            slot,
                            (run.start + parent) as i32,
                            0,
                        )?;
                        self.depth = self.depth.max(self.level + 1);
                    }
                }
                index += 1;
            }
            let new = self.states.count() - before;
            if let (Some(graph), Some(steps)) = (&mut self.graph, &steps) {
                let range =
                    steps.edge_offsets[parent] as usize..steps.edge_offsets[parent + 1] as usize;
                for &target in &steps.edges[range.clone()] {
                    // A worker numbers its candidates immediately after the run's input states.
                    let candidate = (target as usize).checked_sub(run.len()).ok_or(BAD_REPLY)?;
                    graph.edges.push(*resolved.get(candidate).ok_or(BAD_REPLY)?);
                }
                if let (Some(labels), Some(source)) = (&mut graph.labels, &steps.labels) {
                    labels.extend_from_slice(&source[range.clone()]);
                }
                if let (Some(pieces), Some(source)) = (&mut graph.pieces, &steps.pieces) {
                    pieces.extend_from_slice(
                        &source[range.start * graph.piece_width..range.end * graph.piece_width],
                    );
                }
                if let (Some(reals), Some(source)) = (&mut graph.reals, &steps.reals) {
                    reals.extend_from_slice(&source[range.start * width..range.end * width]);
                }
                graph.edge_offsets.push(graph.edges.len() as u32);
                graph.successor_counts.push(generated as u32);
                graph.new_counts.push(new as u32);
                graph.diameters.push(self.depth.max(1) as u32);
            }
            self.generated += generated;
            out_degrees[new.min(OUT_DEGREE_BUCKETS - 1)] += 1;
            if self.chain_expansions == self.expanding && generated == 1 && new == 1 {
                self.chain_expansions += 1;
            }
            self.expanding += 1;
        }
        if let (Some(shards), Some(generated)) = (&self.states.shards, generated_in_block)
            && completed > 0
        {
            shards.count_block(queries, Some(generated));
            shards.received(
                worker,
                &self
                    .states
                    .fingerprints
                    .range(previous..self.states.count()),
            );
        }
        self.states.replayed_block = failed_queries.map(|queries| (worker, queries));
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::Cache;

    #[test]
    fn tlc_worker_cache_measures_repeats_and_replacements() {
        let mut cache = Cache::new();
        assert_eq!((cache.hits, cache.misses), (1, 1));
        for fingerprint in [0, 1, 1, 1025, 1] {
            cache.observe(fingerprint);
        }
        assert_eq!((cache.hits, cache.misses), (3, 4));
    }
}
