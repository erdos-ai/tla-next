use prove_obligations::errors::{ObligationError, Result};
use prove_obligations::marshal::{
    MarshalValue, block, input_error, read_marshaled, write_marshaled, write_shared_marshaled,
};
use prove_obligations::prep::methods::Method;
use prove_obligations::ship::ProofAttempt;
use prove_smt::util::ordered_map::OrderedMap;

use crate::driver::Attempt;

/// One optional result per prover, in V13.str's order, by fingerprint, in the order they were set.
pub type FingerprintTable = OrderedMap<String, Vec<MarshalValue>>;

/// A local date and time, with the month counted from 0, as JavaScript's `Date` gives it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LocalTime {
    pub year: i64,
    pub month: i64,
    pub day: i64,
    pub hours: i64,
    pub minutes: i64,
    pub seconds: i64,
}

const MAGIC_NUMBER: i64 = 20210223;

const RECORD_SIZE: usize = 23;

// Each prover's field in V13.str and constructor in V13.meth, in the order the TypeScript's
// `PROVERS` lists them, then SPASS and Cooper, then the frontends whose refusal
// Prep.normalize_expand saves. Cooper's constructor and the frontends' carry no argument.
const PROVERS: [(&str, usize, u8, bool); 15] = [
    ("zenon", 1, 1, false),
    ("isabelle", 2, 0, false),
    ("smt", 10, 8, false),
    ("z3", 11, 9, false),
    ("cvc3", 12, 10, false),
    ("yices", 13, 11, false),
    ("verit", 14, 12, false),
    ("ls4", 17, 16, false),
    ("spass", 15, 14, false),
    ("cooper", 4, 3, true),
    ("expandenabled", 18, 6, true),
    ("expandcdot", 19, 8, true),
    ("lambdify", 20, 9, true),
    ("enabledaxioms", 21, 10, true),
    ("levelcomparison", 22, 11, true),
];

const FAIL_METHOD: i64 = 5;

const REASONS: [&str; 2] = ["false", "timeout"];

// The fields of V13.str whose version --safefp compares: Zenon's and Isabelle's.
const CHECKED_VERSIONS: [(usize, usize); 2] = [(1, 3), (2, 4)];

fn corrupted() -> ObligationError {
    ObligationError::proof("corrupted fingerprint file")
}

fn get_prover(prover: &str) -> Option<(usize, u8, bool)> {
    PROVERS
        .iter()
        .find(|known| known.0 == prover)
        .map(|known| (known.1, known.2, known.3))
}

fn get_field(value: Option<&MarshalValue>, index: usize) -> Option<&MarshalValue> {
    match value {
        Some(MarshalValue::Block(inner)) => inner.fields.get(index),
        _ => None,
    }
}

fn get_float(value: Option<&MarshalValue>) -> f64 {
    match value {
        Some(MarshalValue::Float(float)) => **float,
        _ => f64::INFINITY,
    }
}

fn get_text(value: Option<&MarshalValue>) -> String {
    match value {
        Some(MarshalValue::Text(text)) => text.to_string(),
        Some(MarshalValue::Int(integer)) => integer.to_string(),
        Some(_) => "[object Object]".into(),
        None => "undefined".into(),
    }
}

// Hashtbl.hash on a string.
fn hash_key(key: &str) -> u32 {
    let bytes = key.as_bytes();
    let byte = |index: usize| u32::from(bytes.get(index).copied().unwrap_or(0));
    let mixed = (0..bytes.len().div_ceil(4))
        .map(|index| {
            byte(index * 4)
                | (byte(index * 4 + 1) << 8)
                | (byte(index * 4 + 2) << 16)
                | (byte(index * 4 + 3) << 24)
        })
        .fold(0u32, |hash, word| {
            let data = word
                .wrapping_mul(0xcc9e2d51)
                .rotate_left(15)
                .wrapping_mul(0x1b873593);
            (hash ^ data)
                .rotate_left(13)
                .wrapping_mul(5)
                .wrapping_add(0xe6546b64)
        });
    let length = bytes.len() as u32;
    let first = (mixed ^ length ^ ((mixed ^ length) >> 16)).wrapping_mul(0x85ebca6b);
    let second = (first ^ (first >> 13)).wrapping_mul(0xc2b2ae35);
    (second ^ (second >> 16)) & 0x3fffffff
}

fn read_table(bytes: &[u8]) -> Option<MarshalValue> {
    let (magic, offset) = read_marshaled(bytes, 0).ok()?;
    if magic != MarshalValue::Int(MAGIC_NUMBER) {
        return None;
    }
    let (contents, end) = read_marshaled(bytes, offset).ok()?;
    // Fpfile.iter_file stops at End_of_file or a truncated object after the table.
    input_error(&bytes[end..]).map(|_| contents)
}

type Entry<'a> = (&'a MarshalValue, &'a [MarshalValue]);

fn table_entries(contents: &MarshalValue, insertion_order: bool) -> Option<Vec<Entry<'_>>> {
    let [table] = record_fields(contents)? else {
        return None;
    };
    let [
        MarshalValue::Int(count),
        buckets,
        MarshalValue::Int(_),
        MarshalValue::Int(_),
    ] = record_fields(table)?
    else {
        return None;
    };
    let mut entries = Vec::new();
    for mut node in record_fields(buckets)? {
        let start = entries.len();
        while node != &MarshalValue::Int(0) {
            let [key @ MarshalValue::Text(_), record, next] = record_fields(node)? else {
                return None;
            };
            let fields = record_fields(record)?;
            if fields.len() != RECORD_SIZE {
                return None;
            }
            entries.push((key, fields));
            node = next;
        }
        if insertion_order {
            entries[start..].reverse();
        }
    }
    (entries.len() == usize::try_from(*count).ok()?).then_some(entries)
}

/// Returns the serialized table's graph, so fp_init can preserve sharing and bucket order.
pub fn load_fingerprints(
    table: &mut FingerprintTable,
    bytes: &[u8],
    is_safe: bool,
    version: &str,
) -> Result<MarshalValue> {
    let contents = read_table(bytes).ok_or_else(corrupted)?;
    let entries = table_entries(&contents, true).ok_or_else(corrupted)?;
    let is_trusted = |result: &MarshalValue, field: usize| {
        let Some(index) = CHECKED_VERSIONS.iter().find(|checked| checked.0 == field) else {
            return true;
        };
        !is_safe
            || get_field(get_field(Some(result), 0), index.1)
                == Some(&MarshalValue::Text(version.into()))
    };
    let mut loaded = FingerprintTable::new();
    for (key, record) in entries {
        let MarshalValue::Text(key) = key else {
            return Err(corrupted());
        };
        let mut fields = Vec::with_capacity(RECORD_SIZE);
        for (field, result) in record.iter().enumerate() {
            if result != &MarshalValue::Int(0)
                && !matches!(record_fields(result), Some([sti]) if matches!(record_fields(sti), Some([_, _, _, _, _])))
            {
                return Err(corrupted());
            }
            fields.push(if is_trusted(result, field) {
                result.clone()
            } else {
                MarshalValue::Int(0)
            });
        }
        loaded.insert(key.to_string(), fields);
    }
    *table = loaded;
    Ok(contents)
}

fn record_fields(value: &MarshalValue) -> Option<&[MarshalValue]> {
    match value {
        MarshalValue::Block(b) if b.tag == 0 => Some(&b.fields),
        _ => None,
    }
}

/// Fpfile.erase_results rebuilds a fresh hash table in OCaml iteration order.
pub fn erase_results(bytes: &[u8], backend: &str) -> Option<Vec<u8>> {
    erase_filtered_results(bytes, backend, None)
}

pub fn erase_filtered_results(
    bytes: &[u8],
    backend: &str,
    versions: Option<(&str, &str)>,
) -> Option<Vec<u8>> {
    let mut contents = read_table(bytes)?;
    if let Some((zenon, isabelle)) = versions {
        contents = filter_table(&contents, Filter::Versions { zenon, isabelle })?;
    }
    let erased = get_prover(backend)?.0;
    let cleaned = filter_table(&contents, Filter::Backend(erased))?;
    let mut bytes = write_marshaled(&MarshalValue::Int(MAGIC_NUMBER));
    bytes.extend(write_shared_marshaled(&cleaned));
    Some(bytes)
}

enum Filter<'a> {
    Backend(usize),
    Versions { zenon: &'a str, isabelle: &'a str },
}

fn filter_table(contents: &MarshalValue, filter: Filter<'_>) -> Option<MarshalValue> {
    let mut entries = Vec::new();
    let empty = block(0, vec![MarshalValue::Int(0); RECORD_SIZE]);
    for (key, fields) in table_entries(contents, false)? {
        let mut cleaned = vec![MarshalValue::Int(0); RECORD_SIZE];
        // Fpfile.record_to_list ends at LS4 and list_to_record allocates new Some cells.
        for (index, result) in fields.iter().enumerate() {
            if result == &MarshalValue::Int(0) {
                continue;
            }
            let [sti] = record_fields(result)? else {
                return None;
            };
            let [status, _, _, stored_zenon, stored_isabelle] = record_fields(sti)? else {
                return None;
            };
            if index >= 18 {
                continue;
            }
            let mut keep = true;
            if status != &MarshalValue::Int(0) {
                let [_, method] = record_fields(status)? else {
                    return None;
                };
                let field = match method {
                    MarshalValue::Int(tag) => *[3, 5, 6, 4].get(usize::try_from(*tag).ok()?)?,
                    MarshalValue::Block(b) => *[
                        2,
                        1,
                        3,
                        5,
                        6,
                        7,
                        8,
                        9,
                        10,
                        11,
                        12,
                        13,
                        14,
                        usize::MAX,
                        15,
                        16,
                        17,
                    ]
                    .get(usize::from(b.tag))?,
                    _ => return None,
                };
                if field != index {
                    return None;
                }
                if matches!(filter, Filter::Backend(erased) if field == erased) {
                    // Pisabelle includes the tactic; --erasefp isabelle asks for "".
                    keep = if field == 2 {
                        let tactic = get_field(get_field(Some(method), 0), 1)?;
                        let MarshalValue::Text(tactic) = tactic else {
                            return None;
                        };
                        !tactic.is_empty()
                    } else {
                        false
                    };
                } else if let Filter::Versions { zenon, isabelle } = filter {
                    keep = match field {
                        1 => matches!(stored_zenon, MarshalValue::Text(id) if id.as_ref() == zenon),
                        2 => {
                            matches!(stored_isabelle, MarshalValue::Text(id) if id.as_ref() == isabelle)
                        }
                        _ => true,
                    };
                }
            } else if index != 0 {
                return None;
            }
            if keep {
                cleaned[index] = block(0, vec![sti.clone()]);
            }
        }
        let record = if cleaned.iter().all(|v| *v == MarshalValue::Int(0)) {
            empty.clone()
        } else {
            block(0, cleaned)
        };
        entries.push((key.clone(), record));
    }
    Some(encode_buckets(entries))
}

fn decode_result(prover: &str, result: Option<&MarshalValue>) -> Option<Attempt> {
    let status = get_field(result, 0);
    let outcome = get_field(status, 0)?;
    if *outcome == MarshalValue::Int(1) {
        return None;
    }
    let argument = get_field(get_field(status, 1), 0);
    let is_isabelle = prover == "isabelle";
    let seconds = get_float(get_field(
        if is_isabelle {
            get_field(argument, 0)
        } else {
            argument
        },
        0,
    ));
    let tactic = match get_field(argument, 1) {
        Some(MarshalValue::Text(tactic)) if is_isabelle => Some(tactic.to_string()),
        _ => None,
    };
    let reason = get_field(get_field(Some(outcome), 0), 0).map(|reason| match reason {
        MarshalValue::Int(index) => usize::try_from(*index)
            .ok()
            .and_then(|index| REASONS.get(index))
            .map(|reason| reason.to_string()),
        other => Some(get_text(get_field(Some(other), 0))),
    });
    Some(Attempt {
        attempt: ProofAttempt {
            method: Method {
                prover: prover.into(),
                time_limit_ms: seconds * 1000.0,
                rlimit: None,
                tactic,
            },
            is_proved: *outcome == MarshalValue::Int(0),
            is_reused: false,
        },
        reason: reason.flatten(),
        verdict: None,
        starts_with_verdict: false,
        solver_output: None,
        time_used_ms: None,
        is_skipped: false,
    })
}

/// Fpfile.fp_writes, whose date counts months from 0. None for a prover the file has no field for.
fn encode_result(attempt: &Attempt, version: &str, now: LocalTime) -> Option<MarshalValue> {
    let method = &attempt.attempt.method;
    let (_, tag, is_constant) = get_prover(&method.prover)?;
    let timeout = MarshalValue::Float(
        method
            .rlimit
            .map_or(method.time_limit_ms / 1000.0, |rlimit| rlimit as f64)
            .into(),
    );
    let argument = match method.prover.as_str() {
        "zenon" => block(0, vec![timeout, MarshalValue::Int(FAIL_METHOD)]),
        "isabelle" => block(
            0,
            vec![
                block(0, vec![timeout]),
                MarshalValue::Text(method.tactic.as_deref().unwrap_or("auto").into()),
            ],
        ),
        _ => block(0, vec![timeout]),
    };
    let reason = match &attempt.reason {
        None => MarshalValue::Int(0),
        Some(reason) => block(
            0,
            vec![match REASONS.iter().position(|known| known == reason) {
                Some(index) => MarshalValue::Int(index as i64),
                None => block(0, vec![MarshalValue::Text(reason.as_str().into())]),
            }],
        ),
    };
    let outcome = if attempt.attempt.is_proved {
        MarshalValue::Int(0)
    } else {
        block(0, vec![reason])
    };
    let date = [
        now.year,
        now.month,
        now.day,
        now.hours,
        now.minutes,
        now.seconds,
    ]
    .map(MarshalValue::Int);
    Some(block(
        0,
        vec![block(
            0,
            vec![
                block(
                    0,
                    vec![
                        outcome,
                        if is_constant {
                            MarshalValue::Int(i64::from(tag))
                        } else {
                            block(tag, vec![argument])
                        },
                    ],
                ),
                block(0, date.to_vec()),
                MarshalValue::Text(version.into()),
                MarshalValue::Text(version.into()),
                MarshalValue::Text(version.into()),
            ],
        )],
    ))
}

pub fn write_initial_table(loaded: Option<&MarshalValue>) -> Vec<u8> {
    let mut bytes = write_marshaled(&MarshalValue::Int(MAGIC_NUMBER));
    match loaded {
        Some(contents) => bytes.extend(write_shared_marshaled(contents)),
        None => bytes.extend(write_shared_marshaled(&encode_buckets(Vec::new()))),
    }
    bytes
}

fn write_table(table: &FingerprintTable, marshal: fn(&MarshalValue) -> Vec<u8>) -> Vec<u8> {
    let mut bytes = write_marshaled(&MarshalValue::Int(MAGIC_NUMBER));
    bytes.extend(marshal(&encode_table(table)));
    bytes
}

fn encode_table(table: &FingerprintTable) -> MarshalValue {
    let entries = table
        .iter()
        .map(|(fingerprint, record)| {
            (
                MarshalValue::Text(fingerprint.as_str().into()),
                block(0, record.clone()),
            )
        })
        .collect();
    encode_buckets(entries)
}

fn encode_buckets(entries: Vec<(MarshalValue, MarshalValue)>) -> MarshalValue {
    let count = entries.len();
    let exponent = (count as f64 / 2.0).log2().ceil().max(9.0) as u32;
    let length = 1usize << exponent;
    let mut buckets = vec![MarshalValue::Int(0); length];
    for (key, record) in entries {
        let MarshalValue::Text(fingerprint) = &key else {
            unreachable!("fingerprints are strings")
        };
        let index = hash_key(fingerprint) as usize & (length - 1);
        let rest = std::mem::replace(&mut buckets[index], MarshalValue::Int(0));
        buckets[index] = block(0, vec![key, record, rest]);
    }
    block(
        0,
        vec![block(
            0,
            vec![
                MarshalValue::Int(count as i64),
                block(0, buckets),
                MarshalValue::Int(0),
                MarshalValue::Int(512),
            ],
        )],
    )
}

/// A prover's result for a fingerprint, with the field it was loaded from, which saving keeps
/// unchanged; a result recorded since has none and is encoded anew.
#[derive(Clone, Debug)]
pub struct KnownAttempt {
    pub attempt: Attempt,
    stored: Option<MarshalValue>,
}

impl KnownAttempt {
    pub fn new(attempt: Attempt) -> Self {
        Self {
            attempt,
            stored: None,
        }
    }
}

/// What each prover concluded for a fingerprint, with the record it was loaded from, which saving
/// keeps with its date, versions and other provers' results; a fingerprint set anew has none.
#[derive(Clone, Debug, Default)]
pub struct KnownAttempts {
    pub attempts: OrderedMap<String, KnownAttempt>,
    stored: Option<Vec<MarshalValue>>,
}

#[derive(Clone, Debug, Default)]
pub struct KnownResults {
    pub results: OrderedMap<String, KnownAttempts>,
}

impl KnownResults {
    pub fn new(table: &FingerprintTable) -> Self {
        let mut results = OrderedMap::new();
        for (fingerprint, record) in table.iter() {
            let mut attempts = OrderedMap::new();
            for (prover, field, _, _) in PROVERS {
                let stored = record.get(field);
                if let Some(attempt) = decode_result(prover, get_field(stored, 0)) {
                    attempts.insert(
                        prover.to_string(),
                        KnownAttempt {
                            attempt,
                            stored: stored.cloned(),
                        },
                    );
                }
            }
            results.insert(
                fingerprint.clone(),
                KnownAttempts {
                    attempts,
                    stored: Some(record.clone()),
                },
            );
        }
        Self { results }
    }

    /// Saving them, as fp_writes, add_to_table and fp_close_and_consolidate do, sets the table to
    /// the results and gives the file's bytes. Fails on a result of a prover the file has no field
    /// for, where the TypeScript throws.
    pub fn save(
        &self,
        table: &mut FingerprintTable,
        version: &str,
        now: LocalTime,
    ) -> Result<Vec<u8>> {
        table.clear();
        for (fingerprint, known) in self.results.iter() {
            let mut record = known
                .stored
                .clone()
                .unwrap_or_else(|| vec![MarshalValue::Int(0); RECORD_SIZE]);
            for (prover, known_attempt) in known.attempts.iter() {
                let (field, _, _) = get_prover(prover).ok_or_else(|| {
                    ObligationError::proof(format!("no fingerprint field for the prover {prover}"))
                })?;
                let result = match &known_attempt.stored {
                    Some(stored) => stored.clone(),
                    None => encode_result(&known_attempt.attempt, version, now)
                        .expect("the prover has a field"),
                };
                if record.len() <= field {
                    record.resize(field + 1, MarshalValue::Int(0));
                }
                record[field] = result;
            }
            table.insert(fingerprint.clone(), record);
        }
        Ok(write_table(table, write_marshaled))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn get_int(value: Option<&MarshalValue>) -> i64 {
        match value {
            Some(MarshalValue::Int(integer)) => *integer,
            other => panic!("not an int: {other:?}"),
        }
    }

    #[test]
    fn encodes_a_result_as_the_typescript_does() {
        let mut count = 0;
        for name in ["failures", "failures-nofp", "twice", "twice-nofp"] {
            let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("tests/fixtures")
                .join(format!("{name}.fingerprints"));
            let bytes = std::fs::read(path).expect("a fingerprints file");
            let mut table = FingerprintTable::new();
            load_fingerprints(&mut table, &bytes, false, "").expect("a fingerprints file");
            for (_, record) in table.iter() {
                for (prover, field, _, _) in PROVERS {
                    let stored = record.get(field);
                    let Some(attempt) = decode_result(prover, get_field(stored, 0)) else {
                        continue;
                    };
                    let result = get_field(stored, 0);
                    let date = get_field(result, 1);
                    let now = LocalTime {
                        year: get_int(get_field(date, 0)),
                        month: get_int(get_field(date, 1)),
                        day: get_int(get_field(date, 2)),
                        hours: get_int(get_field(date, 3)),
                        minutes: get_int(get_field(date, 4)),
                        seconds: get_int(get_field(date, 5)),
                    };
                    let Some(MarshalValue::Text(version)) = get_field(result, 2) else {
                        panic!("no version");
                    };
                    assert_eq!(
                        encode_result(&attempt, version, now).as_ref(),
                        stored,
                        "{name} {prover}"
                    );
                    count += 1;
                }
            }
        }
        assert!(count >= 4, "{count} results");
    }
}
