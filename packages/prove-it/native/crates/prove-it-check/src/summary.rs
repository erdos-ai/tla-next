use crate::stack::map_on_threads;

pub fn optimistic_probability(distinct: u64, generated: u64) -> f64 {
    distinct as f64 * ((generated as f64 - distinct as f64) / 2f64.powi(64))
}

/// TLC computes the estimate from the actual fingerprints only when the optimistic one is this high.
const ACTUAL_PROBABILITY_THRESHOLD: f64 = 1e-10;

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
/// between two fingerprints in the same set, when the optimistic estimate is high enough. The
/// fingerprints are sorted on threads, each taking those whose top bits, in the order of the signed
/// fingerprints, are its own, so that their runs follow one another in the order.
pub fn fingerprint_distance(
    distinct: u64,
    generated: u64,
    fingerprints: &[u64],
    threads: usize,
) -> Option<i64> {
    if optimistic_probability(distinct, generated) < ACTUAL_PROBABILITY_THRESHOLD {
        return None;
    }
    Some(minimum_fingerprint_distance(fingerprints, threads))
}

pub fn minimum_fingerprint_distance(fingerprints: &[u64], threads: usize) -> i64 {
    let ranges = threads.next_power_of_two();
    let shift = u64::BITS - ranges.trailing_zeros();
    let sorted = map_on_threads(0..ranges, |range| {
        let mut keys: Vec<u64> = fingerprints
            .iter()
            .map(|&fingerprint| fingerprint ^ 1 << 63)
            .filter(|&key| key.checked_shr(shift).unwrap_or(0) as usize == range)
            .collect();
        sort_keys(&mut keys);
        keys
    });
    let sorted = sorted.iter().flatten().map(|&key| (key ^ 1 << 63) as i64);
    sorted
        .clone()
        .zip(sorted.skip(1))
        .filter(|(low, high)| (*low < 0) == (*high < 0))
        .map(|(low, high)| high - low)
        .fold(i64::MAX, i64::min)
}

pub fn sharded_fingerprint_distance(fingerprints: &[u64], shards: usize) -> i64 {
    let mut groups = vec![Vec::new(); shards];
    for &fp in fingerprints {
        groups[tla_engine::distributed::tlc_shard_index(fp, shards)].push(fp);
    }
    for group in &mut groups {
        sort_keys(group);
    }
    groups
        .iter()
        .flat_map(|group| group.windows(2))
        .filter(|pair| (pair[0] ^ pair[1]) >> 63 == 0)
        .map(|pair| (pair[1] - pair[0]) as i64)
        .min()
        .unwrap_or(i64::MAX)
}

const RADIX_BITS: u32 = 16;
const RADIX_MINIMUM: usize = 1 << 12;

fn sort_keys(keys: &mut Vec<u64>) {
    if keys.len() < RADIX_MINIMUM {
        keys.sort_unstable();
        return;
    }
    let mut other = vec![0; keys.len()];
    let mut starts = vec![0usize; 1 << RADIX_BITS];
    let mask = (1u64 << RADIX_BITS) - 1;
    for pass in 0..u64::BITS / RADIX_BITS {
        let shift = pass * RADIX_BITS;
        starts.fill(0);
        for &key in keys.iter() {
            starts[(key >> shift & mask) as usize] += 1;
        }
        let mut start = 0;
        for slot in &mut starts {
            (*slot, start) = (start, start + *slot);
        }
        for &key in keys.iter() {
            let slot = &mut starts[(key >> shift & mask) as usize];
            other[*slot] = key;
            *slot += 1;
        }
        std::mem::swap(keys, &mut other);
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
        let fingerprints = [10, 30, 25, 1 << 63, (1 << 63) + 2];
        for threads in [1, 3, 4] {
            assert_eq!(
                fingerprint_distance(5, 1 << 40, &fingerprints, threads),
                Some(2)
            );
            assert_eq!(fingerprint_distance(5, 10, &fingerprints, threads), None);
            assert_eq!(
                fingerprint_distance(1, 1 << 40, &[7], threads),
                Some(i64::MAX)
            );
        }
        let fingerprints = [u64::MAX - 1, (1 << 62) - 1, 1 << 62, 0, 5];
        for threads in [1, 2, 4, 16] {
            assert_eq!(
                fingerprint_distance(5, 1 << 40, &fingerprints, threads),
                Some(1)
            );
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
        let mut keys: Vec<u64> = (0..3 * RADIX_MINIMUM)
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
}
