use std::io;
use std::ops::Range;

use super::*;
use crate::checkpoint::{read_length, read_shared, read_u64, write_shared};
use crate::distributed::Coordinator;
use tla_values::transfer::{UNENCODABLE, decode_shared_states};

pub(super) const BAD_REPLY: Bail = Bail("unsupported: malformed distributed expansion");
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
    slots: [u64; 1024],
    hits: u64,
    misses: u64,
}

impl Cache {
    fn new() -> Self {
        Self {
            slots: [0; 1024],
            hits: 1,
            misses: 1,
        }
    }

    pub(super) fn observe(&mut self, fingerprint: u64) {
        let index = fingerprint as usize & (self.slots.len() - 1);
        if self.slots[index] == fingerprint {
            self.hits += 1;
        } else {
            self.slots[index] = fingerprint;
            self.misses += 1;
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
        let inputs = States::new(ir, &context, settings, false, None);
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
        let is_pipelined = byte(&mut input)? != 0;
        if count > input.len() / 8 {
            return Err(invalid());
        }
        let before = &mut self.inputs;
        before.fingerprints = (0..count)
            .map(|_| read_u64(&mut input))
            .collect::<io::Result<_>>()?;
        before.ids = Values::from_ids(
            before.width,
            read_states(&mut input, &mut machine.store, before.width, count)?,
        );
        if !input.is_empty() {
            return Err(invalid());
        }
        before.parents.resize(count, -1);
        let mut quiet = Quiet;
        let mut search = Search::<_, Dense>::new(
            Candidates::new(before, None),
            &mut quiet,
            false,
            is_pipelined,
            self.program.polynomial(),
        );
        search.level = level;
        search.states.cache = Some(&mut self.cache);
        search.canonicalizer = prepared.canonicalizer.as_ref().map(Canonicalizer::fresh);
        let mut successors = Vec::with_capacity(count);
        for parent in 0..count {
            search.expanding = parent;
            search.current.clear();
            search
                .current
                .extend_from_slice(&before.state(parent as u32));
            if search
                .expand(
                    &mut machine,
                    &self.context,
                    before.fingerprints[parent],
                    None,
                    false,
                    self.check_deadlock,
                )
                .is_err()
                || !machine.output.is_empty()
                || !search.states.deferred.is_empty()
            {
                break;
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
        for count in successors {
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
        if write_states(
            &mut reply,
            &machine.store,
            &found.ids,
            before.width,
            candidates,
        )
        .is_err()
            || before.key_width.is_some_and(|width| {
                write_states(&mut reply, &machine.store, &found.keys, width, candidates).is_err()
            })
        {
            reply = cache.header(0);
            reply.push(UNENCODABLE_REPLY);
        }
        Ok(reply)
    }
}

impl Search<'_, States> {
    pub(super) fn expand_remote_level(
        &mut self,
        machine: &mut Machine<'_>,
        level: &Level,
        coordinator: &Coordinator,
        peers: usize,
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
            bytes.push(u8::from(level.is_pipelined));
            for fingerprint in &self.states.fingerprints[run.clone()] {
                bytes.extend_from_slice(&fingerprint.to_le_bytes());
            }
            let width = self.states.width;
            write_states(
                &mut bytes,
                &machine.store,
                &self.states.ids.memory()[start * width..run.end * width],
                width,
                length,
            )?;
            start = run.end;
            ranges.push(run);
            requests.push(bytes);
        }
        let replies = coordinator.expand(level.number, requests, completed_run, || {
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
        });
        for (run, reply) in ranges.into_iter().zip(replies) {
            let Some(reply) = reply else { break };
            let end = run.end;
            self.merge_remote(machine, run, &reply, out_degrees)?;
            if self.expanding < end {
                break;
            }
        }
        if self.expanding < level.end && level.stop_at == Some(self.expanding) {
            return Err(Bail("stopped where PROVE_IT_STOP_AT asked"));
        }
        Ok(())
    }

    fn merge_remote(
        &mut self,
        machine: &mut Machine<'_>,
        run: Range<usize>,
        mut reply: &[u8],
        out_degrees: &mut [u64; OUT_DEGREE_BUCKETS],
    ) -> Outcome<()> {
        let (candidates, flags, completed) = reply_header(&mut reply)?;
        if completed > run.len() {
            return Err(BAD_REPLY);
        }
        let successors = (0..completed)
            .map(|_| read_u64(&mut reply))
            .collect::<io::Result<Vec<_>>>()
            .map_err(|_| BAD_REPLY)?;
        if candidates > reply.len() / 16 {
            return Err(BAD_REPLY);
        }
        let mut admissions = Vec::with_capacity(candidates);
        for _ in 0..candidates {
            let parent = read_length(&mut reply).map_err(|_| BAD_REPLY)?;
            if parent >= completed
                || admissions
                    .last()
                    .is_some_and(|&(previous, _)| previous > parent)
            {
                return Err(BAD_REPLY);
            }
            admissions.push((parent, read_u64(&mut reply).map_err(|_| BAD_REPLY)?));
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
        if !reply.is_empty() {
            return Err(BAD_REPLY);
        }
        machine.is_past_walk |= flags & 1 != 0;
        machine.is_membership_unsafe |= flags & 2 != 0;
        if flags & 4 != 0 {
            machine.program.is_collapsed.store(true, Ordering::Relaxed);
        }
        let mut new_counts = vec![0usize; completed];
        for (index, (parent, fingerprint)) in admissions.into_iter().enumerate() {
            let state = &ids[index * width..(index + 1) * width];
            let key = &keys[index * key_width..(index + 1) * key_width];
            if let Err(slot) = self.states.find(key, fingerprint) {
                self.states
                    .add(state, key, fingerprint, slot, (run.start + parent) as i32);
                self.depth = self.depth.max(self.level + 1);
                new_counts[parent] += 1;
            }
        }
        for (generated, new) in successors.into_iter().zip(new_counts) {
            self.generated += generated;
            out_degrees[new.min(OUT_DEGREE_BUCKETS - 1)] += 1;
            if self.chain_expansions == self.expanding && generated == 1 && new == 1 {
                self.chain_expansions += 1;
            }
            self.expanding += 1;
        }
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
