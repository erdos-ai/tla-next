//! JavaScript permits unpaired surrogates. During a parse of such a string each surrogate
//! code unit (paired or unpaired) occupies one private-use scalar. This keeps Rust strings valid
//! and the encoding reversible, even when the original text uses those same private-use scalars.

use std::cell::Cell;

thread_local! {
    static ENCODED: Cell<bool> = const { Cell::new(false) };
}

const BASE: u32 = 0xf0000;

fn source_string(units: &[u16]) -> String {
    units
        .iter()
        .map(|&unit| {
            char::from_u32(u32::from(unit)).unwrap_or_else(|| {
                char::from_u32(BASE + u32::from(unit - 0xd800)).expect("a private-use scalar")
            })
        })
        .collect()
}

pub fn with_source<R>(source: &[u16], run: impl FnOnce(&str) -> R) -> R {
    struct Reset(bool);
    impl Drop for Reset {
        fn drop(&mut self) {
            ENCODED.set(self.0);
        }
    }
    let (source, encoded) = match String::from_utf16(source) {
        Ok(text) => (text, false),
        Err(_) => (source_string(source), true),
    };
    let _reset = Reset(ENCODED.replace(encoded));
    run(&source)
}

pub(crate) fn surrogate(character: char) -> Option<u16> {
    let offset = u32::from(character).wrapping_sub(BASE);
    (offset < 0x800 && ENCODED.get()).then(|| 0xd800 + offset as u16)
}

pub(crate) fn width(character: char) -> usize {
    if surrogate(character).is_some() {
        1
    } else {
        character.len_utf16()
    }
}

pub(crate) fn first_unit(text: &str) -> Option<u16> {
    let first = text.chars().next()?;
    Some(surrogate(first).unwrap_or_else(|| first.encode_utf16(&mut [0; 2])[0]))
}

pub(crate) fn from_units(units: &[u16]) -> String {
    if ENCODED.get() {
        source_string(units)
    } else {
        String::from_utf16_lossy(units)
    }
}

pub fn to_units(text: &str) -> Vec<u16> {
    if !ENCODED.get() {
        return text.encode_utf16().collect();
    }
    let mut result = Vec::new();
    for character in text.chars() {
        if let Some(unit) = surrogate(character) {
            result.push(unit);
        } else {
            result.extend_from_slice(character.encode_utf16(&mut [0; 2]));
        }
    }
    result
}
