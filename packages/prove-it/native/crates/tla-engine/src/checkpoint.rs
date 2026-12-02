//! The search's checkpoint on disk: what a breadth-first search has found when it starts a level,
//! which a later run of the same model reads back and goes on from, as TLC's `-checkpoint` and
//! `-recover` do (`ModelChecker.checkpoint`, `ModelChecker.recover`). The format is the binary's
//! own, not TLC's: TLC writes its queue and fingerprint set as Java's `DataOutputStream` of its
//! `TLCState`s, which a run of TLC reads, so a checkpoint TLC wrote isn't one this reads.
//!
//! The file is written beside itself and renamed over the last one, so that a run stopped while
//! it writes leaves the last checkpoint whole.

use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::time::Duration;

use tla_values::Store;
use tla_values::transfer::{EncodedStates, SharedEncoder, SharedStates, decode_shared_values};

use crate::search::OUT_DEGREE_BUCKETS;
use crate::spill::Values;

pub const FILE_NAME: &str = "prove-it.chkpt";

const MAGIC: &[u8; 8] = b"PVITCHK\0";
const VERSION: u32 = 3;

#[derive(Clone, Debug)]
pub struct CheckpointTo {
    /// The directory the checkpoint file is written in, which must exist.
    pub directory: PathBuf,
    /// The least time between two checkpoints, taken as a level starts: TLC's `-checkpoint`
    /// minutes. Zero checkpoints at the start of every level.
    pub every: Duration,
    pub settings: RunSettings,
}

impl CheckpointTo {
    pub(crate) fn due(&self, elapsed: Duration, report: Option<Duration>) -> bool {
        match report.filter(|interval| !interval.is_zero()) {
            Some(interval) => {
                let tick = interval.as_nanos();
                elapsed.as_nanos() / tick >= self.every.as_nanos().div_ceil(tick)
            }
            None => elapsed >= self.every,
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RunSettings {
    pub seed: i64,
    pub fingerprint_index: u64,
    pub workers: u64,
}

#[derive(Debug, Default, PartialEq, Eq)]
pub struct Saved {
    pub settings: RunSettings,
    /// What the search was of ([`identify`]): a checkpoint of another model, configuration or
    /// next-state relation, whose initial states may still be the same, doesn't recover.
    pub model: u64,
    pub width: u64,
    /// The width of what the search fingerprints in place of each state, when that isn't the
    /// state (a VIEW or SYMMETRY).
    pub key_width: Option<u64>,
    /// How many of the states are initial ones, which the run recovering computes again and
    /// checks against these, to tell a checkpoint of another model.
    pub initial_count: u64,
    /// The first state not expanded.
    pub expanding: u64,
    /// The level before the one starting, as `Search::level` is before the level starts.
    pub level: u64,
    pub depth: u64,
    pub generated: u64,
    pub initial_generated: u64,
    pub chain_expansions: u64,
    pub out_degrees: [u64; OUT_DEGREE_BUCKETS],
    pub parents: Vec<i32>,
    pub fingerprints: Vec<u64>,
    pub states: SharedStates,
    pub keys: Option<SharedStates>,
}

impl Saved {
    pub fn count(&self) -> usize {
        self.parents.len()
    }
}

/// What a checkpoint is of: FNV-1a of the IR's encoding, which holds the model, its configuration
/// and every definition the search evaluates except the seed. TLC allows a seed change on recovery.
pub fn identify(ir: &tla_ir::Ir) -> u64 {
    let mut ir = ir.clone();
    ir.model.random_seed = 0;
    tla_ir::encode(&ir)
        .iter()
        .fold(0xcbf2_9ce4_8422_2325, |hash, &byte| {
            (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3)
        })
}

pub(crate) fn shard_name(directory: &Path, model: u64) -> io::Result<String> {
    Ok(format!("{model:016x}/{:?}", directory.canonicalize()?))
}

pub fn file_in(directory: &Path) -> PathBuf {
    directory.join(FILE_NAME)
}

/// Writes a checkpoint into a directory, replacing the one there only once it is whole.
pub fn write(directory: &Path, saved: &Saved) -> io::Result<()> {
    write_coordinated(directory, |out| write_to(out, saved), || Ok(()))
}

pub(crate) fn write_coordinated(
    directory: &Path,
    write: impl FnOnce(&mut io::BufWriter<std::fs::File>) -> io::Result<()>,
    before_commit: impl FnOnce() -> io::Result<()>,
) -> io::Result<()> {
    let path = file_in(directory);
    let (file, partial) = crate::spill::create(directory, "chkpt.tmp")?;
    let partial = crate::spill::Removed(partial);
    {
        let mut out = io::BufWriter::new(file);
        write(&mut out)?;
        out.flush()?;
        out.get_ref().sync_all()?;
    }
    if tla_values::written::current().is_some() {
        tla_values::written::keep_replacement(&path)?;
    }
    before_commit()?;
    std::fs::rename(&partial.0, &path)
}

pub fn read(directory: &Path) -> io::Result<Saved> {
    let mut input = io::BufReader::new(std::fs::File::open(file_in(directory))?);
    read_from(&mut input)
}

fn write_to(out: &mut impl Write, saved: &Saved) -> io::Result<()> {
    write_header(out, saved, saved.count())?;
    for &parent in &saved.parents {
        out.write_all(&parent.to_le_bytes())?;
    }
    for &fingerprint in &saved.fingerprints {
        write_u64(out, fingerprint)?;
    }
    write_shared(out, &saved.states)?;
    if let Some(keys) = &saved.keys {
        write_shared(out, keys)?;
    }
    Ok(())
}

fn write_header(out: &mut impl Write, saved: &Saved, count: usize) -> io::Result<()> {
    out.write_all(MAGIC)?;
    out.write_all(&VERSION.to_le_bytes())?;
    for value in [
        saved.settings.seed as u64,
        saved.settings.fingerprint_index,
        saved.settings.workers,
        saved.model,
        saved.width,
        saved.key_width.unwrap_or(u64::MAX),
        saved.initial_count,
        saved.expanding,
        saved.level,
        saved.depth,
        saved.generated,
        saved.initial_generated,
        saved.chain_expansions,
    ] {
        write_u64(out, value)?;
    }
    for &count in &saved.out_degrees {
        write_u64(out, count)?;
    }
    write_u64(out, count as u64)
}

fn read_from(input: &mut impl Read) -> io::Result<Saved> {
    let (mut saved, count) = read_header(input)?;
    saved.parents = (0..count)
        .map(|_| read_i32(input))
        .collect::<io::Result<_>>()?;
    saved.fingerprints = (0..count)
        .map(|_| read_u64(input))
        .collect::<io::Result<_>>()?;
    saved.states = read_shared(input)?;
    saved.keys = saved.key_width.map(|_| read_shared(input)).transpose()?;
    Ok(saved)
}

pub(crate) fn read_header(input: &mut impl Read) -> io::Result<(Saved, usize)> {
    let mut magic = [0u8; 8];
    input.read_exact(&mut magic)?;
    if &magic != MAGIC {
        return Err(malformed("not a prove-it checkpoint"));
    }
    let mut version = [0u8; 4];
    input.read_exact(&mut version)?;
    if u32::from_le_bytes(version) != VERSION {
        return Err(malformed("a checkpoint of another version"));
    }
    let settings = RunSettings {
        seed: read_u64(input)? as i64,
        fingerprint_index: read_u64(input)?,
        workers: read_u64(input)?,
    };
    let model = read_u64(input)?;
    let width = read_u64(input)?;
    let key_width = Some(read_u64(input)?).filter(|&width| width != u64::MAX);
    let initial_count = read_u64(input)?;
    let expanding = read_u64(input)?;
    let level = read_u64(input)?;
    let depth = read_u64(input)?;
    let generated = read_u64(input)?;
    let initial_generated = read_u64(input)?;
    let chain_expansions = read_u64(input)?;
    let mut out_degrees = [0; OUT_DEGREE_BUCKETS];
    for count in &mut out_degrees {
        *count = read_u64(input)?;
    }
    let count = read_length(input)?;
    if expanding > count as u64 || initial_count > count as u64 {
        return Err(malformed("a checkpoint whose queue is past its states"));
    }
    Ok((
        Saved {
            settings,
            model,
            width,
            key_width,
            initial_count,
            expanding,
            level,
            depth,
            generated,
            initial_generated,
            chain_expansions,
            out_degrees,
            ..Saved::default()
        },
        count,
    ))
}

pub(crate) fn write_search(
    out: &mut impl Write,
    saved: &Saved,
    store: &Store,
    parents: &Values<i32>,
    fingerprints: &Values<u64>,
    states: &Values,
    keys: &Values,
) -> io::Result<()> {
    let count = parents.len();
    write_header(out, saved, count)?;
    parents.for_chunks(count, |parents| {
        for parent in parents {
            out.write_all(&parent.to_le_bytes())?;
        }
        Ok(())
    })?;
    fingerprints.for_chunks(count, |fingerprints| {
        for &fingerprint in fingerprints {
            write_u64(out, fingerprint)?;
        }
        Ok(())
    })?;
    let mut rows = |values: &Values, width: u64| {
        let mut encoder = SharedEncoder::new(store);
        values.for_chunks(count, |chunk| {
            encoder
                .collect_values(store, chunk)
                .map_err(|bail| malformed(bail.0))
        })?;
        let (table, positions) = encoder.into_value_table();
        write_table(out, &table)?;
        write_u64(out, width * count as u64)?;
        values.for_chunks(count, |chunk| {
            for &id in chunk {
                out.write_all(&positions[id as usize].to_le_bytes())?;
            }
            Ok(())
        })
    };
    rows(states, saved.width)?;
    if let Some(width) = saved.key_width {
        rows(keys, width)?;
    }
    Ok(())
}

pub(crate) fn read_rows(
    input: &mut impl Read,
    store: &mut Store,
    values: &mut Values,
    width: usize,
    count: usize,
    initial: usize,
) -> io::Result<()> {
    let ids = decode_shared_values(store, &read_table(input)?)
        .map_err(|_| malformed("an invalid value table"))?;
    let length = read_length(input)?;
    if count.checked_mul(width) != Some(length) {
        return Err(malformed("a state table of another length"));
    }
    let mut row = vec![0; width];
    for index in 0..count {
        for id in &mut row {
            let position = read_i32(input)?;
            *id = *ids
                .get(position as usize)
                .ok_or_else(|| malformed("a position outside the value table"))?;
        }
        if index >= initial {
            values.push(&row);
        }
    }
    Ok(())
}

pub(crate) fn write_shared(out: &mut impl Write, shared: &SharedStates) -> io::Result<()> {
    write_table(out, &shared.values)?;
    write_i32s(out, &shared.states)
}

fn write_table(out: &mut impl Write, table: &EncodedStates) -> io::Result<()> {
    out.write_all(&table.count.to_le_bytes())?;
    write_i32s(out, &table.words)?;
    write_u64(out, table.strings.len() as u64)?;
    for string in &table.strings {
        write_u64(out, string.len() as u64)?;
        for unit in string {
            out.write_all(&unit.to_le_bytes())?;
        }
    }
    Ok(())
}

pub(crate) fn read_shared(input: &mut impl Read) -> io::Result<SharedStates> {
    Ok(SharedStates {
        values: read_table(input)?,
        states: read_i32s(input)?,
    })
}

fn read_table(input: &mut impl Read) -> io::Result<EncodedStates> {
    let mut count = [0u8; 4];
    input.read_exact(&mut count)?;
    let words = read_i32s(input)?;
    let string_count = read_length(input)?;
    let mut strings = Vec::with_capacity(string_count.min(1 << 20));
    for _ in 0..string_count {
        let length = read_length(input)?;
        let mut string = Vec::with_capacity(length.min(1 << 20));
        for _ in 0..length {
            let mut unit = [0u8; 2];
            input.read_exact(&mut unit)?;
            string.push(u16::from_le_bytes(unit));
        }
        strings.push(string);
    }
    Ok(EncodedStates {
        words,
        strings,
        count: u32::from_le_bytes(count),
    })
}

fn write_i32s(out: &mut impl Write, values: &[i32]) -> io::Result<()> {
    write_u64(out, values.len() as u64)?;
    for &value in values {
        out.write_all(&value.to_le_bytes())?;
    }
    Ok(())
}

fn read_i32s(input: &mut impl Read) -> io::Result<Vec<i32>> {
    let length = read_length(input)?;
    (0..length).map(|_| read_i32(input)).collect()
}

fn write_u64(out: &mut impl Write, value: u64) -> io::Result<()> {
    out.write_all(&value.to_le_bytes())
}

pub(crate) fn read_u64(input: &mut impl Read) -> io::Result<u64> {
    let mut bytes = [0u8; 8];
    input.read_exact(&mut bytes)?;
    Ok(u64::from_le_bytes(bytes))
}

pub(crate) fn read_i32(input: &mut impl Read) -> io::Result<i32> {
    let mut bytes = [0u8; 4];
    input.read_exact(&mut bytes)?;
    Ok(i32::from_le_bytes(bytes))
}

pub(crate) fn read_length(input: &mut impl Read) -> io::Result<usize> {
    usize::try_from(read_u64(input)?).map_err(|_| malformed("a length past memory"))
}

fn malformed(message: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn spilled_columns_write_the_same_checkpoint() {
        let directory =
            std::env::temp_dir().join(format!("prove-it-checkpoint-pages-{}", std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        let spill = crate::spill::SpillTo {
            directory: directory.clone(),
            states: Some(4),
        };
        let (mut parents, mut fps) = (Values::new(1, Some(&spill)), Values::new(1, Some(&spill)));
        let (mut states, mut keys) = (Values::new(2, Some(&spill)), Values::new(1, Some(&spill)));
        let mut store = Store::new();
        let number = store.int(91).unwrap();
        let tuple = store.tuple_of(&[number, number]);
        let mut state_encoder = SharedEncoder::new(&store);
        let mut key_encoder = SharedEncoder::new(&store);
        let mut saved = Saved {
            width: 2,
            key_width: Some(1),
            initial_count: 1,
            ..Default::default()
        };
        for index in 0..25 {
            let state = [if index % 3 == 0 { tuple } else { number }, number];
            let key = &state[..1];
            let parent = index - 1;
            let fp = index as u64;
            parents.push(&[parent]);
            fps.push(&[fp]);
            states.push(&state);
            keys.push(key);
            saved.parents.push(parent);
            saved.fingerprints.push(fp);
            state_encoder.encode(&store, &state).unwrap();
            key_encoder.encode(&store, key).unwrap();
        }
        assert!(
            parents.is_spilled() && fps.is_spilled() && states.is_spilled() && keys.is_spilled()
        );
        saved.states = state_encoder.finish();
        saved.keys = Some(key_encoder.finish());
        let mut expected = Vec::new();
        write_to(&mut expected, &saved).unwrap();
        let mut actual = Vec::new();
        write_search(&mut actual, &saved, &store, &parents, &fps, &states, &keys).unwrap();
        assert_eq!(actual, expected);
        drop((parents, fps, states, keys));
        std::fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn distributed_checkpoints_fall_on_report_ticks() {
        let to = CheckpointTo {
            directory: PathBuf::new(),
            every: Duration::from_secs(60),
            settings: RunSettings::default(),
        };
        let report = Some(Duration::from_secs(45));
        assert!(to.due(Duration::from_secs(60), None));
        assert!(!to.due(Duration::from_secs(89), report));
        assert!(to.due(Duration::from_secs(90), report));
    }

    #[test]
    fn failed_shard_commit_preserves_the_previous_checkpoint() {
        let directory =
            std::env::temp_dir().join(format!("prove-it-shard-barrier-{}", std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        let previous = Saved::default();
        write(&directory, &previous).unwrap();
        let next = Saved {
            model: 1,
            ..Saved::default()
        };
        assert!(
            write_coordinated(
                &directory,
                |out| write_to(out, &next),
                || {
                    assert_eq!(read(&directory)?, previous);
                    Err(io::ErrorKind::BrokenPipe.into())
                }
            )
            .is_err()
        );
        assert_eq!(read(&directory).unwrap(), previous);
        std::fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn reads_back_what_it_writes() {
        let saved = Saved {
            settings: RunSettings {
                seed: -5,
                fingerprint_index: 4,
                workers: 2,
            },
            model: 3,
            width: 2,
            key_width: Some(1),
            initial_count: 1,
            expanding: 1,
            level: 1,
            depth: 2,
            generated: 7,
            initial_generated: 1,
            chain_expansions: 1,
            out_degrees: std::array::from_fn(|bucket| bucket as u64),
            parents: vec![-1, 0],
            fingerprints: vec![11, 12],
            states: SharedStates {
                values: EncodedStates {
                    words: vec![1, 2, 3],
                    strings: vec![vec![104, 105]],
                    count: 2,
                },
                states: vec![0, 1, 1, 0],
            },
            keys: Some(SharedStates::default()),
        };
        let mut bytes = Vec::new();
        write_to(&mut bytes, &saved).expect("a write to memory");
        assert_eq!(
            read_from(&mut bytes.as_slice()).expect("a checkpoint"),
            saved
        );
        for length in [0, 8, 20, bytes.len() - 1] {
            assert!(read_from(&mut &bytes[..length]).is_err(), "{length}");
        }
    }
}
