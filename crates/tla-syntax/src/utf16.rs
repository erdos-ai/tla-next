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

pub fn surrogate(character: char) -> Option<u16> {
    let offset = u32::from(character).wrapping_sub(BASE);
    (offset < 0x800 && ENCODED.get()).then(|| 0xd800 + offset as u16)
}

pub fn width(character: char) -> usize {
    if surrogate(character).is_some() {
        1
    } else {
        character.len_utf16()
    }
}

pub fn first_unit(text: &str) -> Option<u16> {
    let first = text.chars().next()?;
    Some(surrogate(first).unwrap_or_else(|| first.encode_utf16(&mut [0; 2])[0]))
}

pub fn from_units(units: &[u16]) -> String {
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

pub fn escape_lexeme(text: &str) -> String {
    let mut escaped = String::new();
    for unit in to_units(text) {
        match unit {
            0 => {}
            0x08 => escaped.push_str("\\b"),
            0x09 => escaped.push_str("\\t"),
            0x0a => escaped.push_str("\\n"),
            0x0c => escaped.push_str("\\f"),
            0x0d => escaped.push_str("\\r"),
            0x22 => escaped.push_str("\\\""),
            0x27 => escaped.push_str("\\'"),
            0x5c => escaped.push_str("\\\\"),
            0x01..=0x1f | 0x7f.. => escaped.push_str(&format!("\\u{unit:04x}")),
            _ => escaped.push(char::from(unit as u8)),
        }
    }
    escaped
}
