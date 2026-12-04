use crate::stack::map_on_threads;

pub fn optimistic_probability(distinct: u64, generated: u64) -> f64 {
    distinct as f64 * ((generated as f64 - distinct as f64) / 2f64.powi(64))
}

/// TLC computes the estimate from the actual fingerprints only when the optimistic one is this high.
pub const ACTUAL_PROBABILITY_THRESHOLD: f64 = 1e-10;

fn with_decimal_point(text: &str) -> String {
    if text.contains('.') {
        text.to_string()
    } else {
        format!("{text}.0")
    }
}

/// Java's Double.toString, which prints a number below 1E-3 or from 1E7 up in scientific notation.
fn to_java_string(value: f64) -> String {
    let magnitude = value.abs();
    if (1e-3..1e7).contains(&magnitude) {
        return with_decimal_point(&format!("{value}"));
    }
    let exponential = format!("{value:e}");
    let (mantissa, exponent) = exponential.split_once('e').unwrap_or((&exponential, "0"));
    format!("{}E{exponent}", with_decimal_point(mantissa))
}

fn round_up(digits: &str) -> String {
    let Some(last) = digits.chars().last() else {
        return "1".to_string();
    };
    let front = &digits[..digits.len() - 1];
    match last {
        '.' => format!("{}.", round_up(front)),
        '9' => format!("{}0", round_up(front)),
        _ => format!("{front}{}", char::from(last as u8 + 1)),
    }
}

/// TLC's ProbabilityToString, which keeps two significant digits and drops a leading zero.
pub fn format_probability(value: f64) -> String {
    if value == 0.0 {
        return "0.0".to_string();
    }
    let text = to_java_string(value);
    let bytes = text.as_bytes();
    let is_digit = |index: usize| bytes.get(index).is_some_and(u8::is_ascii_digit);
    let mut next = 0;
    let mut digits = 0;
    let mut result = String::new();
    while bytes.get(next) == Some(&b'0') {
        next += 1;
    }
    while is_digit(next) {
        result.push(bytes[next] as char);
        next += 1;
        digits += 1;
    }
    if next == bytes.len() {
        return result;
    }
    if bytes[next] != b'.' {
        return text;
    }
    next += 1;
    if digits >= 2 {
        while is_digit(next) {
            next += 1;
        }
    } else {
        result.push('.');
        if digits == 0 {
            while bytes.get(next) == Some(&b'0') {
                result.push('0');
                next += 1;
            }
        }
        while is_digit(next) && digits < 2 {
            result.push(bytes[next] as char);
            next += 1;
            digits += 1;
        }
        if is_digit(next) && bytes[next] >= b'5' {
            result = round_up(&result);
        }
        while is_digit(next) {
            next += 1;
        }
    }
    if next >= bytes.len() {
        return result;
    }
    if bytes[next] == b'E' {
        return format!("{result}{}", &text[next..]);
    }
    text
}

/// 1 divided by the distance, rounded half up to two significant digits like Java's BigDecimal.
pub fn actual_probability(distance: i64) -> f64 {
    let magnitude = u128::from(distance.unsigned_abs());
    let mut exponent = 0;
    while 10u128.pow(exponent + 1) < magnitude * 10 {
        exponent += 1;
    }
    let scale = 10u128.pow(exponent + 1);
    let quotient = scale / magnitude + u128::from((scale % magnitude) * 2 >= magnitude);
    format!("{quotient}e-{}", exponent + 1)
        .parse::<f64>()
        .expect("a number")
        .copysign(distance as f64)
}

/// TLC splits its fingerprints into two sets by their top bit and reports the smallest distance
/// between two fingerprints in the same set, when the optimistic estimate is high enough.
/// Partitioning by top bits keeps per-thread working memory bounded to a small reused buffer
/// sorted in place, avoiding full copies and double-buffered radix scratch.
pub fn minimum_fingerprint_distance(fingerprints: &[u64], threads: usize) -> i64 {
    if fingerprints.len() < 2 {
        return i64::MAX;
    }
    let ranges = threads.next_power_of_two();
    let desired = fingerprints
        .len()
        .div_ceil(PARTITION_TARGET)
        .next_power_of_two()
        .clamp(2, MAX_PARTITIONS);
    let partitions = desired.max(ranges);
    let per_thread = partitions / ranges;
    let shift = u64::BITS - partitions.trailing_zeros();
    let estimate = fingerprints.len() / partitions;
    let reserve = estimate + estimate / 16 + 256;
    let summaries = map_on_threads(0..ranges, |range| {
        let mut buf = Vec::with_capacity(reserve.min(fingerprints.len()));
        let mut best = i64::MAX;
        let mut first: Option<u64> = None;
        let mut prev_max: Option<u64> = None;
        let start = range * per_thread;
        let end = start + per_thread;
        for part in start..end {
            if best == 0 {
                break;
            }
            buf.clear();
            for &fp in fingerprints {
                if (fp >> shift) as usize == part {
                    buf.push(fp);
                }
            }
            if buf.is_empty() {
                continue;
            }
            sort_keys_from(&mut buf, shift);
            let cur_min = buf[0];
            let cur_max = buf[buf.len() - 1];
            first.get_or_insert(cur_min);
            if let Some(prev) = prev_max
                && (prev ^ cur_min) >> 63 == 0
            {
                best = best.min((cur_min - prev) as i64);
            }
            for pair in buf.windows(2) {
                best = best.min((pair[1] - pair[0]) as i64);
            }
            prev_max = Some(cur_max);
        }
        first.map(|min_fp| (best, min_fp, prev_max.unwrap()))
    });
    combine_partition_summaries(summaries)
}

pub fn minimum_search_fingerprint_distance(
    fingerprints: &mut tla_engine::search::SearchFingerprints,
    threads: usize,
) -> std::io::Result<i64> {
    if let Some(distance) = fingerprints.disk_distance()? {
        return Ok(distance as i64);
    }
    let len = fingerprints.len();
    if len < 2 {
        return Ok(i64::MAX);
    }
    let ranges = threads.next_power_of_two();
    let desired = len
        .div_ceil(PARTITION_TARGET)
        .next_power_of_two()
        .clamp(2, MAX_PARTITIONS);
    let partitions = desired.max(ranges);
    let per_thread = partitions / ranges;
    let shift = u64::BITS - partitions.trailing_zeros();
    let mut by_part = fingerprints.drain_partitioned(partitions, shift, ranges)?;
    let mut groups: Vec<Vec<Vec<Vec<u64>>>> = Vec::with_capacity(ranges);
    for _ in 0..ranges {
        let rest = by_part.split_off(per_thread.min(by_part.len()));
        groups.push(std::mem::replace(&mut by_part, rest));
    }
    let summaries = map_on_threads(groups.into_iter(), |parts| {
        let mut best = i64::MAX;
        let mut first: Option<u64> = None;
        let mut prev_max: Option<u64> = None;
        for mut pieces in parts {
            if best == 0 || pieces.is_empty() {
                continue;
            }
            let mut buf = if pieces.len() == 1 {
                pieces.pop().unwrap()
            } else {
                let total: usize = pieces.iter().map(Vec::len).sum();
                let mut combined = Vec::with_capacity(total);
                for piece in pieces {
                    combined.extend_from_slice(&piece);
                }
                combined
            };
            if buf.is_empty() {
                continue;
            }
            sort_keys_from(&mut buf, shift);
            let cur_min = buf[0];
            let cur_max = buf[buf.len() - 1];
            first.get_or_insert(cur_min);
            if let Some(prev) = prev_max
                && (prev ^ cur_min) >> 63 == 0
            {
                best = best.min((cur_min - prev) as i64);
            }
            for pair in buf.windows(2) {
                best = best.min((pair[1] - pair[0]) as i64);
            }
            prev_max = Some(cur_max);
        }
        first.map(|min_fp| (best, min_fp, prev_max.unwrap()))
    });
    Ok(combine_partition_summaries(summaries))
}

fn combine_partition_summaries(summaries: Vec<Option<(i64, u64, u64)>>) -> i64 {
    let mut best = i64::MAX;
    let mut prev_max: Option<u64> = None;
    for (local_best, cur_min, cur_max) in summaries.into_iter().flatten() {
        best = best.min(local_best);
        if let Some(prev) = prev_max
            && (prev ^ cur_min) >> 63 == 0
        {
            best = best.min((cur_min - prev) as i64);
        }
        prev_max = Some(cur_max);
    }
    best
}

pub fn sharded_fingerprint_distance(fingerprints: &[u64], shards: usize) -> i64 {
    if fingerprints.len() < 2 || shards == 0 {
        return i64::MAX;
    }
    if shards <= 32 {
        let estimate = fingerprints.len() / shards;
        let mut buf = Vec::with_capacity((estimate + estimate / 16 + 256).min(fingerprints.len()));
        let mut best = i64::MAX;
        for shard in 0..shards {
            if best == 0 {
                break;
            }
            buf.clear();
            for &fp in fingerprints {
                if tla_engine::distributed::tlc_shard_index(fp, shards) == shard {
                    buf.push(fp);
                }
            }
            sort_keys(&mut buf);
            for pair in buf.windows(2) {
                if (pair[0] ^ pair[1]) >> 63 == 0 {
                    best = best.min((pair[1] - pair[0]) as i64);
                }
            }
        }
        return best;
    }
    let mut groups = vec![Vec::new(); shards];
    for &fp in fingerprints {
        groups[tla_engine::distributed::tlc_shard_index(fp, shards)].push(fp);
    }
    let mut best = i64::MAX;
    for mut group in groups {
        sort_keys(&mut group);
        for pair in group.windows(2) {
            if (pair[0] ^ pair[1]) >> 63 == 0 {
                best = best.min((pair[1] - pair[0]) as i64);
            }
        }
    }
    best
}

const PARTITION_TARGET: usize = 1 << 21;
const MAX_PARTITIONS: usize = 64;
const RADIX_MINIMUM: usize = 256;

fn sort_keys(keys: &mut [u64]) {
    sort_keys_from(keys, u64::BITS);
}

fn sort_keys_from(keys: &mut [u64], known_top_shift: u32) {
    if keys.len() < RADIX_MINIMUM || known_top_shift == 0 {
        if known_top_shift != 0 {
            keys.sort_unstable();
        }
        return;
    }
    msd_radix_sort(keys, known_top_shift.saturating_sub(8));
}

fn msd_radix_sort(slice: &mut [u64], shift: u32) {
    if slice.len() < RADIX_MINIMUM {
        slice.sort_unstable();
        return;
    }
    let mut counts = [0usize; 256];
    for &key in slice.iter() {
        counts[((key >> shift) & 0xff) as usize] += 1;
    }
    let mut starts = [0usize; 256];
    let mut ends = [0usize; 256];
    let mut offset = 0;
    let mut non_empty = 0usize;
    for i in 0..256 {
        starts[i] = offset;
        offset += counts[i];
        ends[i] = offset;
        non_empty += usize::from(counts[i] > 0);
    }
    if non_empty > 1 {
        let mut cur = starts;
        for bucket in 0..256 {
            while cur[bucket] < ends[bucket] {
                let mut value = slice[cur[bucket]];
                let mut target = ((value >> shift) & 0xff) as usize;
                if target == bucket {
                    cur[bucket] += 1;
                    continue;
                }
                loop {
                    let dest = cur[target];
                    cur[target] += 1;
                    std::mem::swap(&mut value, &mut slice[dest]);
                    target = ((value >> shift) & 0xff) as usize;
                    if target == bucket {
                        break;
                    }
                }
                slice[cur[bucket]] = value;
                cur[bucket] += 1;
            }
        }
    }
    if shift == 0 {
        return;
    }
    let next_shift = shift.saturating_sub(8);
    for i in 0..256 {
        let len = ends[i] - starts[i];
        if len > 1 {
            msd_radix_sort(&mut slice[starts[i]..ends[i]], next_shift);
        }
    }
}

pub fn out_degree_summary(buckets: &[u64]) -> Option<OutDegree> {
    let observations: u64 = buckets.iter().sum();
    if observations == 0 {
        return None;
    }
    let degrees: Vec<usize> = (0..buckets.len())
        .filter(|&degree| buckets[degree] > 0)
        .collect();
    let total: u64 = buckets
        .iter()
        .enumerate()
        .map(|(degree, count)| count * degree as u64)
        .sum();
    let position = (observations as f64 * 0.95).floor() as u64;
    let mut cumulative = 0;
    let percentile = degrees.iter().find(|&&degree| {
        cumulative += buckets[degree];
        cumulative > position
    })?;
    Some(OutDegree {
        average: (total as f64 / observations as f64).round() as u64,
        minimum: degrees[0],
        maximum: degrees[degrees.len() - 1],
        percentile: *percentile,
    })
}

#[derive(Debug, PartialEq)]
pub struct OutDegree {
    average: u64,
    minimum: usize,
    maximum: usize,
    percentile: usize,
}

impl std::fmt::Display for OutDegree {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let Self {
            average,
            minimum,
            maximum,
            percentile,
        } = self;
        write!(
            f,
            "The average outdegree of the complete state graph is {average} (minimum is {minimum}, the maximum {maximum} and the 95th percentile is {percentile})."
        )
    }
}

impl OutDegree {
    pub fn print(&self, printer: &mut crate::messages::Printer) {
        use crate::messages::{Level, STATE_GRAPH_OUTDEGREE};
        printer.print_parameters(
            STATE_GRAPH_OUTDEGREE,
            Level::None,
            &self.to_string(),
            &[
                &self.minimum.to_string(),
                &self.average.to_string(),
                &self.percentile.to_string(),
                &self.maximum.to_string(),
            ],
        );
    }
}

pub fn format_signed_count(count: i64) -> String {
    let digits = format_count(count.unsigned_abs());
    if count < 0 {
        format!("-{digits}")
    } else {
        digits
    }
}

pub fn format_count(count: u64) -> String {
    let digits = count.to_string();
    let mut result = String::new();
    for (index, digit) in digits.chars().enumerate() {
        if index > 0 && (digits.len() - index).is_multiple_of(3) {
            result.push(',');
        }
        result.push(digit);
    }
    result
}

/// DFID's `MemFPIntSet.checkFPs` reconstructs the low word as a signed int and compares the
/// resulting longs in bucket order using Java's wrapping subtraction and absolute value.
pub fn dfid_fingerprint_distance(fingerprints: &[u64]) -> i64 {
    let capacity = fingerprints
        .len()
        .div_ceil(20)
        .next_power_of_two()
        .max(1 << 16);
    let mut ordered: Vec<(usize, i64)> = fingerprints
        .iter()
        .map(|&fp| {
            let high = ((fp >> 32) as u32 as i32 as i64) << 32;
            let low = fp as u32 as i32 as i64;
            ((fp as usize) & (capacity - 1), high | low)
        })
        .collect();
    ordered.sort_unstable();
    let mut distance = i64::MAX as u64;
    for bucket in ordered.chunk_by(|a, b| a.0 == b.0) {
        let (first, last) = (bucket[0].1, bucket[bucket.len() - 1].1);
        let span = first.abs_diff(last);
        if span >= 1 << 63 {
            // Within one bucket TLC takes Math.abs(x-y). The widest span gives the
            // smallest wrapped distance, but Math.abs(Long.MIN_VALUE) stays negative
            // and wins over every other distance, even for a pair inside the extrema.
            for &(index, value) in bucket.iter().take_while(|&&(_, value)| value < 0) {
                if bucket.binary_search(&(index, value ^ i64::MIN)).is_ok() {
                    return i64::MIN;
                }
            }
            distance = distance.min(span.wrapping_neg());
        }
    }
    // In every bucket pairing, a distance that fits in a signed long counts. The
    // smallest such distance is between neighbors in the complete signed order.
    ordered.sort_unstable_by_key(|&(_, value)| value);
    for pair in ordered.windows(2) {
        distance = distance.min(pair[0].1.abs_diff(pair[1].1));
    }
    distance as i64
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn formats_probabilities_as_tlc() {
        assert_eq!(format_probability(0.0), "0.0");
        assert_eq!(
            format_probability(optimistic_probability(34, 94)),
            "1.1E-16"
        );
        assert_eq!(format_probability(1.0 / 3.0), ".33");
        assert_eq!(format_probability(0.0996), ".100");
        assert_eq!(format_probability(0.00996), ".0100");
        assert_eq!(format_probability(12.345), "12");
        assert_eq!(format_probability(2.5e-7), "2.5E-7");
        assert_eq!(format_probability(1.96e-7), "2.0E-7");
        assert_eq!(format_probability(3e20), "3.0E20");
    }

    #[test]
    fn rounds_the_actual_probability_half_up() {
        assert_eq!(actual_probability(3), 0.33);
        assert_eq!(actual_probability(8), 0.13);
        assert_eq!(actual_probability(1 << 40), 9.1e-13);
    }

    #[test]
    fn measures_the_distance_within_each_half() {
        assert!(optimistic_probability(5, 10) < ACTUAL_PROBABILITY_THRESHOLD);
        assert!(optimistic_probability(1, 1 << 40) >= ACTUAL_PROBABILITY_THRESHOLD);
        let fingerprints = [10, 30, 25, 1 << 63, (1 << 63) + 2];
        for threads in [1, 3, 4] {
            assert_eq!(minimum_fingerprint_distance(&fingerprints, threads), 2);
            assert_eq!(minimum_fingerprint_distance(&[7], threads), i64::MAX);
        }
        let fingerprints = [u64::MAX - 1, (1 << 62) - 1, 1 << 62, 0, 5];
        for threads in [1, 2, 4, 16] {
            assert_eq!(minimum_fingerprint_distance(&fingerprints, threads), 1);
        }
    }

    #[test]
    fn dfid_distances_match_tlcs_pairwise_wrapping_arithmetic() {
        // The low word is signed in MemFPIntSet.checkFPs. These include different
        // fingerprints that reconstruct as the same long, pairs half the range apart,
        // and pairs whose distance wraps in the same bucket or overflows across buckets.
        let fingerprints = [
            0,
            1,
            1 << 63,
            (1 << 63) + 1,
            1 << 32,
            (1 << 63) + (1 << 32),
            0x7fff_ffff_0000_0000,
            0x7fff_ffff_0000_0001,
            0x4000_0000_8000_0001,
            0x6000_0000_8000_0001,
            0x8000_1234,
            u64::MAX,
        ];
        for subset in 0usize..1 << fingerprints.len() {
            let selected: Vec<u64> = fingerprints
                .iter()
                .enumerate()
                .filter(|(i, _)| subset & (1 << i) != 0)
                .map(|(_, &fp)| fp)
                .collect();
            let word = |fp: u64| (fp & 0xffff_ffff_0000_0000) as i64 | i64::from(fp as i32);
            let mut distance = i64::MAX;
            for (i, &a) in selected.iter().enumerate() {
                for &b in &selected[i + 1..] {
                    let (x, y) = (word(a), word(b));
                    if a as u16 == b as u16 {
                        distance = distance.min(x.wrapping_sub(y).wrapping_abs());
                    } else if let Some(diff) = x.max(y).checked_sub(x.min(y)) {
                        distance = distance.min(diff);
                    }
                }
            }
            assert_eq!(
                dfid_fingerprint_distance(&selected),
                distance,
                "{selected:x?}"
            );
        }
    }

    #[test]
    fn sorts_many_keys_as_a_comparison_sort() {
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut keys: Vec<u64> = (0..12_288)
            .map(|index| {
                state = state
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1);
                if index % 7 == 0 { index as u64 } else { state }
            })
            .collect();
        keys.extend([0, u64::MAX, 1 << 63, (1 << 63) - 1, 0]);
        let mut expected = keys.clone();
        expected.sort_unstable();
        sort_keys(&mut keys);
        assert_eq!(keys, expected);

        let mut all_same = vec![42u64; 1024];
        sort_keys(&mut all_same);
        assert!(all_same.iter().all(|&x| x == 42));
    }

    #[test]
    fn distance_matches_naive_on_edges_and_large_random_inputs() {
        fn naive_distance(fingerprints: &[u64]) -> i64 {
            let mut sorted: Vec<u64> = fingerprints.to_vec();
            sorted.sort_unstable();
            sorted
                .windows(2)
                .filter(|pair| (pair[0] ^ pair[1]) >> 63 == 0)
                .map(|pair| (pair[1] - pair[0]) as i64)
                .min()
                .unwrap_or(i64::MAX)
        }

        let edge_cases: [&[u64]; 8] = [
            &[],
            &[0],
            &[u64::MAX],
            &[0, u64::MAX],
            &[(1 << 63) - 1, 1 << 63],
            &[0, (1 << 63) - 1],
            &[1 << 63, u64::MAX],
            &[7, 100, 7, u64::MAX],
        ];
        for case in edge_cases {
            let expected = naive_distance(case);
            for threads in [1, 2, 3, 4, 8] {
                assert_eq!(
                    minimum_fingerprint_distance(case, threads),
                    expected,
                    "case {case:x?}, threads {threads}"
                );
            }
        }

        // Large random input spanning multiple partitions and threads.
        let mut state = 0xd1b5_4a32_d192_ed03u64;
        let large: Vec<u64> = (0..100_000)
            .map(|_| {
                state ^= state >> 12;
                state ^= state << 25;
                state ^= state >> 27;
                state.wrapping_mul(0x2545_f491_4f6c_dd1d)
            })
            .collect();
        let expected = naive_distance(&large);
        for threads in [1, 2, 4, 8] {
            assert_eq!(minimum_fingerprint_distance(&large, threads), expected);
        }
        // Sharded distance check against naive grouping.
        for shards in [1, 4, 7] {
            let mut groups = vec![Vec::new(); shards];
            for &fp in &large {
                groups[tla_engine::distributed::tlc_shard_index(fp, shards)].push(fp);
            }
            let expected_sharded = groups
                .iter_mut()
                .map(|g| {
                    g.sort_unstable();
                    g.windows(2)
                        .filter(|p| (p[0] ^ p[1]) >> 63 == 0)
                        .map(|p| (p[1] - p[0]) as i64)
                        .min()
                        .unwrap_or(i64::MAX)
                })
                .min()
                .unwrap_or(i64::MAX);
            assert_eq!(
                sharded_fingerprint_distance(&large, shards),
                expected_sharded
            );
        }
    }

    #[test]
    fn summarises_the_outdegree() {
        let mut buckets = [0; 32];
        buckets[0] = 10;
        buckets[1] = 12;
        buckets[4] = 2;
        buckets[6] = 1;
        assert_eq!(
            out_degree_summary(&buckets)
                .map(|d| d.to_string())
                .as_deref(),
            Some(
                "The average outdegree of the complete state graph is 1 (minimum is 0, the maximum 6 and the 95th percentile is 4)."
            )
        );
        assert_eq!(out_degree_summary(&[0; 32]), None);
    }

    #[test]
    fn groups_thousands() {
        assert_eq!(format_count(0), "0");
        assert_eq!(format_count(999), "999");
        assert_eq!(format_count(104_444), "104,444");
        assert_eq!(format_count(1_234_567), "1,234,567");
    }

    #[test]
    fn unordered_search_fingerprints_match_ordered_minimum_distance() {
        use tla_engine::search::{Reporter, SearchOutcome, Settings, search};
        use tla_front::model::{ModelOptions, ModelSources, lower_front_ranking_of};

        struct Quiet;
        impl Reporter for Quiet {
            fn initial_states_started(&mut self) {}
            fn initial_states_progress(&mut self, _count: u64) {}
            fn initial_states(&mut self, _generated: u64, _distinct: u64) {}
            fn progress(&mut self, _generated: u64, _distinct: u64, _queued: u64, _depth: u64) {}
            fn print(&mut self, _store: &tla_values::Store, _prints: &tla_engine::Prints) {}
        }

        let model = lower_front_ranking_of(
            &ModelSources {
                source: r"---- MODULE DistParity ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next ==
    \/ x < 20 /\ x' = x + 1 /\ y' = y
    \/ y < 20 /\ y' = y + 1 /\ x' = x
====
",
                load_module: &|_| None,
                load_class: &|_| None,
            },
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            &ModelOptions {
                libraries: &[],
                version: None,
                is_warning_enabled: false,
                is_spec_described: false,
                random_seed: 0,
                root_extendees: &[],
            },
            &|_, _, _| Vec::new(),
        )
        .unwrap();
        let ir = tla_ir::decode(&model.ir).unwrap();
        let run = |keeps_fingerprint_order| {
            let outcome = tla_engine::on_nesting_stack(|| {
                search(
                    &ir,
                    &Settings {
                        threads: 4,
                        minimum_shared_level: 1,
                        handoff_on_stop: false,
                        keeps_fingerprint_order,
                        ..Settings::default()
                    },
                    &mut Quiet,
                )
            });
            match outcome {
                SearchOutcome::Complete { fingerprints, .. } => fingerprints,
                _ => panic!("expected complete search"),
            }
        };
        let ordered_ref = run(true);
        let ordered_slice = ordered_ref.discovery_order().into_owned();
        assert_eq!(ordered_slice.len(), 441);
        for threads in [1, 2, 4, 8] {
            let expected = minimum_fingerprint_distance(&ordered_slice, threads);
            let mut unordered = run(false);
            assert_eq!(unordered.len(), 441);
            assert_eq!(
                minimum_search_fingerprint_distance(&mut unordered, threads).unwrap(),
                expected,
                "threads = {threads}"
            );
            let mut ordered = run(true);
            assert_eq!(
                minimum_search_fingerprint_distance(&mut ordered, threads).unwrap(),
                expected,
                "ordered search fps, threads = {threads}"
            );
        }
        let spill_dir = std::env::temp_dir().join(format!(
            "tla-next-summary-spilled-fps-{}",
            std::process::id()
        ));
        std::fs::create_dir_all(&spill_dir).unwrap();
        let run_spilled = |keeps_fingerprint_order| {
            let outcome = tla_engine::on_nesting_stack(|| {
                search(
                    &ir,
                    &Settings {
                        threads: 1,
                        handoff_on_stop: false,
                        keeps_fingerprint_order,
                        spill: Some(tla_engine::spill::SpillTo {
                            directory: spill_dir.clone(),
                            states: Some(10),
                        }),
                        ..Settings::default()
                    },
                    &mut Quiet,
                )
            });
            match outcome {
                SearchOutcome::Complete { fingerprints, .. } => fingerprints,
                _ => panic!("expected complete spilled search"),
            }
        };
        let expected = minimum_fingerprint_distance(&ordered_slice, 4);
        for keeps_fingerprint_order in [false, true] {
            let mut spilled = run_spilled(keeps_fingerprint_order);
            assert_eq!(spilled.len(), 441);
            assert_eq!(spilled.discovery_order().len(), 441);
            assert_eq!(
                minimum_search_fingerprint_distance(&mut spilled, 4).unwrap(),
                expected
            );
            // Corrupting the spill files must propagate read errors rather than dropping entries.
            for entry in std::fs::read_dir(&spill_dir).unwrap() {
                let path = entry.unwrap().path();
                if path.is_file() {
                    std::fs::write(&path, [0u8; 3]).unwrap();
                }
            }
            assert!(spilled.try_discovery_order().is_err());
            assert!(spilled.drain_partitioned(4, 62, 2).is_err());
            assert!(minimum_search_fingerprint_distance(&mut spilled, 4).is_err());
            drop(spilled);
        }

        // Draining an ordered, spilled result consumes both backing stores so a second drain is empty.
        let mut ordered_spilled = run_spilled(true);
        assert_eq!(ordered_spilled.len(), 441);
        let first_count: usize = ordered_spilled
            .drain_partitioned(4, 62, 2)
            .unwrap()
            .iter()
            .flat_map(|parts| parts.iter())
            .map(Vec::len)
            .sum();
        assert_eq!(first_count, 441);
        assert!(ordered_spilled.is_empty());
        assert!(ordered_spilled.discovery_order().is_empty());
        let second_count: usize = ordered_spilled
            .drain_partitioned(4, 62, 2)
            .unwrap()
            .iter()
            .flat_map(|parts| parts.iter())
            .map(Vec::len)
            .sum();
        assert_eq!(second_count, 0);
        drop(ordered_spilled);
        std::fs::remove_dir_all(&spill_dir).ok();
    }
}
