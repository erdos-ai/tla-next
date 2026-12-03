//! FP64's product modulo its polynomial on the CPU's carry-less multiply: `PCLMULQDQ` on x86_64
//! and `PMULL` on aarch64, where the CPU has it.
//!
//! A fingerprint holds a polynomial of degree under 64 with x^0 in its top bit, so the 128-bit
//! carry-less product of two holds x^m at bit 126 - m. Shifted left once, its high half holds
//! x^0..x^63 and its low half x^64..x^127, each with its lowest power in the top bit. Barrett
//! reduction folds the low half H back: with Q = x^128 div P, H x^64 mod P is (H + (H Q div x^64))
//! P mod x^64, where the x^64 of both Q and P is applied as the xor of H.
//!
//! A factor M known ahead keeps M' = M x^64 div P with it, so a M div P is (a M') div x^64 and
//! a M mod P takes two products that wait on each other, not three.
//!
//! Extending by value after value keeps the fingerprint unreduced, as a 128-bit product does: its
//! low word L holds x^126..x^63 and its high word H x^62..x^-1, so it is x^63 L + x^-1 H.
//! Multiplying it by M is then L (x^63 M mod P) + H (x^-1 M mod P), as a 128-bit product again:
//! each value waits on one product, and its F, shifted into place, on none.

/// A factor M known ahead, with what multiplying by it takes.
#[derive(Clone, Copy, Default)]
#[repr(C, align(16))]
pub struct Factor {
    // x^63 M and x^-1 M mod P, which multiply the low and the high word of an unreduced fingerprint.
    words: [u64; 2],
    pub value: u64,
    // M x^64 div P.
    quotient: u64,
}

#[derive(Clone, Copy)]
pub struct CarryLess {
    polynomial: u64,
    // x^128 div P less its x^64, as a fingerprint holds it.
    quotient: u64,
    // x^-1 mod P: P's x^0 is 1, so x^-1 is x^63 + (P - 1) / x.
    inverse: u64,
}

impl CarryLess {
    pub fn detect(polynomial: u64, quotient: u64) -> Option<CarryLess> {
        is_supported().then_some(CarryLess {
            polynomial,
            quotient,
            inverse: polynomial << 1 | 1,
        })
    }

    #[inline(always)]
    pub fn multiply(self, a: u64, b: u64) -> u64 {
        // SAFETY: `detect` makes a CarryLess only where the CPU multiplies carry-less.
        unsafe { multiply(a, b, self.polynomial, self.quotient) }
    }

    pub fn factor(self, value: u64) -> Factor {
        // SAFETY: as for `multiply`.
        let quotient = value ^ unsafe { halves(value, self.quotient) }.1;
        Factor {
            words: [self.multiply(value, 1), self.multiply(value, self.inverse)],
            value,
            quotient,
        }
    }

    #[inline(always)]
    pub fn multiply_by(self, a: u64, b: &Factor) -> u64 {
        // SAFETY: as for `multiply`.
        unsafe { multiply_by(a, b, self.polynomial) }
    }

    /// Extends `start` by each of `parts`, a factor and an F, calling `each` with the fingerprint
    /// after each.
    #[inline(always)]
    pub fn extend<'f>(
        self,
        start: u64,
        parts: impl Iterator<Item = (&'f Factor, u64)>,
        each: impl FnMut(u64),
    ) -> u64 {
        // SAFETY: as for `multiply`.
        unsafe { extend(start, parts, each, self.polynomial, self.quotient) }
    }
}

#[cfg(target_arch = "x86_64")]
fn is_supported() -> bool {
    std::arch::is_x86_feature_detected!("pclmulqdq")
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
fn is_supported() -> bool {
    std::arch::is_aarch64_feature_detected!("pmull")
}

#[cfg(not(any(
    target_arch = "x86_64",
    all(target_arch = "aarch64", target_endian = "little")
)))]
fn is_supported() -> bool {
    false
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "pclmulqdq")]
#[inline]
fn product(a: u64, b: u64) -> u128 {
    use std::arch::x86_64::{_mm_clmulepi64_si128, _mm_cvtsi64_si128};
    to_u128(_mm_clmulepi64_si128(
        _mm_cvtsi64_si128(a as i64),
        _mm_cvtsi64_si128(b as i64),
        0,
    ))
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "pclmulqdq")]
#[inline]
fn to_u128(words: std::arch::x86_64::__m128i) -> u128 {
    use std::arch::x86_64::{_mm_cvtsi128_si64, _mm_unpackhi_epi64};
    let high = _mm_cvtsi128_si64(_mm_unpackhi_epi64(words, words)) as u64;
    u128::from(high) << 64 | u128::from(_mm_cvtsi128_si64(words) as u64)
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[target_feature(enable = "neon,aes")]
#[inline]
fn product(a: u64, b: u64) -> u128 {
    std::arch::aarch64::vmull_p64(a, b)
}

/// The coefficients of x^0..x^63 and of x^64..x^127 of a b.
#[cfg(any(
    target_arch = "x86_64",
    all(target_arch = "aarch64", target_endian = "little")
))]
#[cfg_attr(target_arch = "x86_64", target_feature(enable = "pclmulqdq"))]
#[cfg_attr(
    all(target_arch = "aarch64", target_endian = "little"),
    target_feature(enable = "neon,aes")
)]
#[inline]
fn halves(a: u64, b: u64) -> (u64, u64) {
    split(product(a, b))
}

#[cfg(any(
    target_arch = "x86_64",
    all(target_arch = "aarch64", target_endian = "little")
))]
#[inline]
fn split(product: u128) -> (u64, u64) {
    let product = product << 1;
    ((product >> 64) as u64, product as u64)
}

#[cfg(any(
    target_arch = "x86_64",
    all(target_arch = "aarch64", target_endian = "little")
))]
#[cfg_attr(target_arch = "x86_64", target_feature(enable = "pclmulqdq"))]
#[cfg_attr(
    all(target_arch = "aarch64", target_endian = "little"),
    target_feature(enable = "neon,aes")
)]
#[inline]
fn reduce((low, high): (u64, u64), polynomial: u64, quotient: u64) -> u64 {
    let folded = high ^ halves(high, quotient).1;
    low ^ halves(folded, polynomial).0
}

#[cfg(any(
    target_arch = "x86_64",
    all(target_arch = "aarch64", target_endian = "little")
))]
#[cfg_attr(target_arch = "x86_64", target_feature(enable = "pclmulqdq"))]
#[cfg_attr(
    all(target_arch = "aarch64", target_endian = "little"),
    target_feature(enable = "neon,aes")
)]
unsafe fn multiply(a: u64, b: u64, polynomial: u64, quotient: u64) -> u64 {
    reduce(halves(a, b), polynomial, quotient)
}

#[cfg(any(
    target_arch = "x86_64",
    all(target_arch = "aarch64", target_endian = "little")
))]
#[cfg_attr(target_arch = "x86_64", target_feature(enable = "pclmulqdq"))]
#[cfg_attr(
    all(target_arch = "aarch64", target_endian = "little"),
    target_feature(enable = "neon,aes")
)]
unsafe fn multiply_by(a: u64, b: &Factor, polynomial: u64) -> u64 {
    let quotient = halves(a, b.quotient).1;
    halves(a, b.value).0 ^ halves(quotient, polynomial).0
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "pclmulqdq")]
unsafe fn extend<'f>(
    start: u64,
    parts: impl Iterator<Item = (&'f Factor, u64)>,
    mut each: impl FnMut(u64),
    polynomial: u64,
    quotient: u64,
) -> u64 {
    use std::arch::x86_64::{_mm_clmulepi64_si128, _mm_set_epi64x, _mm_xor_si128};
    let unreduced = |value: u64| _mm_set_epi64x((value >> 1) as i64, (value << 63) as i64);
    let mut fingerprint = unreduced(start);
    for (factor, value) in parts {
        let words = _mm_set_epi64x(factor.words[1] as i64, factor.words[0] as i64);
        let product = _mm_xor_si128(
            _mm_clmulepi64_si128(fingerprint, words, 0x00),
            _mm_clmulepi64_si128(fingerprint, words, 0x11),
        );
        fingerprint = _mm_xor_si128(product, unreduced(value));
        each(reduce(split(to_u128(fingerprint)), polynomial, quotient));
    }
    reduce(split(to_u128(fingerprint)), polynomial, quotient)
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[target_feature(enable = "neon,aes")]
unsafe fn extend<'f>(
    start: u64,
    parts: impl Iterator<Item = (&'f Factor, u64)>,
    mut each: impl FnMut(u64),
    polynomial: u64,
    quotient: u64,
) -> u64 {
    let mut fingerprint = u128::from(start) << 63;
    for (factor, value) in parts {
        fingerprint = product(fingerprint as u64, factor.words[0])
            ^ product((fingerprint >> 64) as u64, factor.words[1])
            ^ u128::from(value) << 63;
        each(reduce(split(fingerprint), polynomial, quotient));
    }
    reduce(split(fingerprint), polynomial, quotient)
}

#[cfg(not(any(
    target_arch = "x86_64",
    all(target_arch = "aarch64", target_endian = "little")
)))]
unsafe fn multiply(_: u64, _: u64, _: u64, _: u64) -> u64 {
    unreachable!("a CPU without carry-less multiply")
}

#[cfg(not(any(
    target_arch = "x86_64",
    all(target_arch = "aarch64", target_endian = "little")
)))]
unsafe fn halves(_: u64, _: u64) -> (u64, u64) {
    unreachable!("a CPU without carry-less multiply")
}

#[cfg(not(any(
    target_arch = "x86_64",
    all(target_arch = "aarch64", target_endian = "little")
)))]
unsafe fn multiply_by(_: u64, _: &Factor, _: u64) -> u64 {
    unreachable!("a CPU without carry-less multiply")
}

#[cfg(not(any(
    target_arch = "x86_64",
    all(target_arch = "aarch64", target_endian = "little")
)))]
unsafe fn extend<'f>(
    _: u64,
    _: impl Iterator<Item = (&'f Factor, u64)>,
    _: impl FnMut(u64),
    _: u64,
    _: u64,
) -> u64 {
    unreachable!("a CPU without carry-less multiply")
}

#[cfg(test)]
mod tests {
    use super::super::{POLYNOMIALS, Polynomial};

    #[test]
    #[cfg_attr(miri, ignore)]
    fn multiply_as_bit_by_bit_with_every_polynomial() {
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut random = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for index in 0..POLYNOMIALS.len() {
            let polynomial = Polynomial::get(index);
            let Some(carryless) = polynomial.carryless else {
                return;
            };
            assert_eq!(carryless.multiply(carryless.inverse, 1 << 62), 1 << 63);
            let edges = [
                0,
                1,
                u64::MAX,
                1 << 63,
                polynomial.value,
                polynomial.squares[63],
            ];
            let pairs = edges
                .iter()
                .flat_map(|&a| edges.iter().map(move |&b| (a, b)))
                .chain((0..if index == 0 { 200_000 } else { 2_000 }).map(|_| (random(), random())));
            let pairs: Vec<(u64, u64)> = pairs.collect();
            let mut by_products = Vec::new();
            let factors: Vec<_> = pairs
                .iter()
                .map(|&(factor, _)| carryless.factor(factor))
                .collect();
            let parts = factors
                .iter()
                .zip(&pairs)
                .map(|(factor, &(_, value))| (factor, value));
            let extended = carryless.extend(polynomial.value, parts, |fingerprint| {
                by_products.push(fingerprint)
            });
            let mut fingerprint = polynomial.value;
            for (&(factor, value), &after) in pairs.iter().zip(&by_products) {
                fingerprint = polynomial.multiply(fingerprint, factor) ^ value;
                assert_eq!(after, fingerprint, "polynomial {index}");
            }
            assert_eq!(extended, fingerprint, "polynomial {index}");
            for (a, b) in pairs {
                let expected = polynomial.multiply(a, b);
                assert_eq!(carryless.multiply(a, b), expected, "{index}: {a:#x} {b:#x}");
                let factor = carryless.factor(b);
                assert_eq!(
                    carryless.multiply_by(a, &factor),
                    expected,
                    "{index}: {a:#x} {b:#x}"
                );
            }
        }
    }
}
