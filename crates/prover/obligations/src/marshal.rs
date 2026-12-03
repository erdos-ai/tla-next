//! Ported from OCaml: LGPL-2.1 with OCaml's linking exception, not MIT (THIRD_PARTY_NOTICES.md).

use std::collections::HashMap;
use std::rc::Rc;

use crate::errors::{ObligationError, Result};

/// An OCaml value: an immediate int, a string, a block with a tag and fields, or a float.
#[derive(Clone, Debug, PartialEq)]
pub enum MarshalValue {
    Int(i64),
    Text(Rc<str>),
    Block(Rc<MarshalBlock>),
    Float(Rc<f64>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct MarshalBlock {
    pub tag: u8,
    pub fields: Vec<MarshalValue>,
}

const MAGIC_NUMBER_SMALL: u32 = 0x8495a6be;

const CODE_INT8: u8 = 0x0;
const CODE_INT16: u8 = 0x1;
const CODE_INT32: u8 = 0x2;
const CODE_SHARED8: u8 = 0x4;
const CODE_SHARED16: u8 = 0x5;
const CODE_SHARED32: u8 = 0x6;
const CODE_BLOCK32: u8 = 0x8;
const CODE_STRING8: u8 = 0x9;
const CODE_STRING32: u8 = 0xa;
const CODE_DOUBLE_LITTLE: u8 = 0xc;

const PREFIX_SMALL_INT: u8 = 0x40;
const PREFIX_SMALL_STRING: u8 = 0x20;
const PREFIX_SMALL_BLOCK: u8 = 0x80;

const HEADER_SIZE: usize = 20;

const MAX_DEPTH: usize = 256;

const MAX_WRITTEN_SIZE: usize = 1 << 28;

pub fn block(tag: u8, fields: Vec<MarshalValue>) -> MarshalValue {
    MarshalValue::Block(Rc::new(MarshalBlock { tag, fields }))
}

fn corrupted() -> ObligationError {
    ObligationError::proof("corrupted fingerprint file")
}

#[derive(Clone)]
struct Measured {
    value: MarshalValue,
    height: usize,
    size: usize,
}

impl Measured {
    fn new(value: MarshalValue, size: usize) -> Measured {
        Measured {
            value,
            height: 0,
            size,
        }
    }
}

/// The values read so far that a shared code can refer to: blocks with fields, strings and floats,
/// in the order they started, as intern.c numbers them.
struct Reader<'b> {
    bytes: &'b [u8],
    position: usize,
    end: usize,
    objects: Vec<Option<Measured>>,
    depth: usize,
}

impl Reader<'_> {
    fn take(&mut self, length: usize) -> Result<&[u8]> {
        let start = self.position;
        self.position = match start.checked_add(length) {
            Some(position) if position <= self.end => position,
            _ => return Err(corrupted()),
        };
        self.bytes.get(start..self.position).ok_or_else(corrupted)
    }

    fn take_array<const N: usize>(&mut self) -> Result<[u8; N]> {
        let bytes = self.take(N)?;
        Ok(bytes.try_into().expect("take returns the length asked"))
    }

    fn read_string(&mut self, length: usize) -> Result<Measured> {
        let text = std::str::from_utf8(self.take(length)?).map_err(|_| corrupted())?;
        let size = get_text_header_size(text.len()) + text.len();
        let measured = Measured::new(MarshalValue::Text(text.into()), size);
        self.objects.push(Some(measured.clone()));
        Ok(measured)
    }

    fn read_block(&mut self, tag: u8, size: usize) -> Result<Measured> {
        if self.depth == MAX_DEPTH {
            return Err(corrupted());
        }
        self.depth += 1;
        // A block is numbered when it starts and complete once its fields are read; a shared
        // reference to it from inside itself cannot occur in what extern.c writes without cycles.
        let index = self.objects.len();
        if size > 0 {
            self.objects.push(None);
        }
        // Each field takes a byte at least, so a header claiming more fields than bytes remain is
        // corrupt; reserving for it could exhaust memory.
        if size > self.end - self.position {
            return Err(corrupted());
        }
        let mut fields = Vec::with_capacity(size);
        let mut height = 1;
        let mut written_size = get_block_header_size(tag, size);
        for _ in 0..size {
            let field = self.read()?;
            fields.push(field.value);
            height = height.max(field.height + 1);
            written_size = written_size.saturating_add(field.size);
        }
        if height > MAX_DEPTH || written_size > MAX_WRITTEN_SIZE {
            return Err(corrupted());
        }
        self.depth -= 1;
        let measured = Measured {
            value: block(tag, fields),
            height,
            size: written_size,
        };
        if size > 0 {
            self.objects[index] = Some(measured.clone());
        }
        Ok(measured)
    }

    fn read_shared(&self, distance: usize) -> Result<Measured> {
        self.objects
            .len()
            .checked_sub(distance)
            .and_then(|index| self.objects.get(index).cloned().flatten())
            .ok_or_else(corrupted)
    }

    fn read(&mut self) -> Result<Measured> {
        let code = self.take(1)?[0];
        if code >= PREFIX_SMALL_BLOCK {
            return self.read_block(code & 0xf, usize::from((code >> 4) & 0x7));
        }
        if code >= PREFIX_SMALL_INT {
            return Ok(get_int(i64::from(code & 0x3f)));
        }
        if code >= PREFIX_SMALL_STRING {
            return self.read_string(usize::from(code & 0x1f));
        }
        match code {
            CODE_INT8 => Ok(get_int(i64::from(i8::from_be_bytes(self.take_array()?)))),
            CODE_INT16 => Ok(get_int(i64::from(i16::from_be_bytes(self.take_array()?)))),
            CODE_INT32 => Ok(get_int(i64::from(i32::from_be_bytes(self.take_array()?)))),
            CODE_SHARED8 => {
                let distance = usize::from(u8::from_be_bytes(self.take_array()?));
                self.read_shared(distance)
            }
            CODE_SHARED16 => {
                let distance = usize::from(u16::from_be_bytes(self.take_array()?));
                self.read_shared(distance)
            }
            CODE_SHARED32 => {
                let distance = u32::from_be_bytes(self.take_array()?) as usize;
                self.read_shared(distance)
            }
            CODE_BLOCK32 => {
                let header = u32::from_be_bytes(self.take_array()?);
                self.read_block((header & 0xff) as u8, (header >> 10) as usize)
            }
            CODE_STRING8 => {
                let length = usize::from(u8::from_be_bytes(self.take_array()?));
                self.read_string(length)
            }
            CODE_STRING32 => {
                let length = u32::from_be_bytes(self.take_array()?) as usize;
                self.read_string(length)
            }
            CODE_DOUBLE_LITTLE => {
                let float = f64::from_le_bytes(self.take_array()?);
                let measured = Measured::new(MarshalValue::Float(Rc::new(float)), 9);
                self.objects.push(Some(measured.clone()));
                Ok(measured)
            }
            _ => Err(corrupted()),
        }
    }
}

const TRUNCATED: &str = "Failure(\"input_value: truncated object\")";

/// The OCaml input_value exception for a missing, incomplete or unrecognized Marshal header.
pub fn input_error(bytes: &[u8]) -> Option<&'static str> {
    if bytes.is_empty() {
        return Some("End_of_file");
    }
    if bytes.len() < 5 {
        return Some(TRUNCATED);
    }
    let header = u32::from_be_bytes(bytes[..4].try_into().ok()?);
    let length = match header {
        0x8495_a6bf => 32,
        0x8495_a6bd => usize::from(bytes[4] & 0x3f),
        _ => 20,
    };
    if length <= 5 || bytes.len() < length {
        return Some(TRUNCATED);
    }
    match header {
        0x8495_a6be => {
            let size = u32::from_be_bytes(bytes[4..8].try_into().ok()?);
            (u64::from(size) > (bytes.len() - length) as u64).then_some(TRUNCATED)
        }
        0x8495_a6bd | 0x8495_a6bf => None,
        _ => Some("Failure(\"input_value: bad object\")"),
    }
}

/// readMarshaled: the value marshaled at `offset`, and where the next one starts.
pub fn read_marshaled(bytes: &[u8], offset: usize) -> Result<(MarshalValue, usize)> {
    let get_word = |at: usize| {
        bytes
            .get(at..at + 4)
            .map(|word| u32::from_be_bytes(word.try_into().expect("four bytes")))
    };
    if bytes.len() < offset + HEADER_SIZE || get_word(offset) != Some(MAGIC_NUMBER_SMALL) {
        return Err(corrupted());
    }
    let length = get_word(offset + 4).ok_or_else(corrupted)? as usize;
    let end = (offset + HEADER_SIZE)
        .checked_add(length)
        .ok_or_else(corrupted)?;
    if end > bytes.len() {
        return Err(corrupted());
    }
    let mut reader = Reader {
        bytes,
        position: offset + HEADER_SIZE,
        end,
        objects: Vec::new(),
        depth: 0,
    };
    Ok((reader.read()?.value, end))
}

fn get_int(integer: i64) -> Measured {
    Measured::new(MarshalValue::Int(integer), get_int_size(integer))
}

fn get_int_size(integer: i64) -> usize {
    match integer {
        0..0x40 => 1,
        -0x80..0x80 => 2,
        -0x8000..0x8000 => 3,
        _ => 5,
    }
}

fn get_text_header_size(length: usize) -> usize {
    match length {
        0..0x20 => 1,
        0x20..0x100 => 2,
        _ => 5,
    }
}

fn get_block_header_size(tag: u8, size: usize) -> usize {
    if tag < 16 && size < 8 { 1 } else { 5 }
}

#[derive(Default)]
struct Sizes {
    objects: u32,
    words32: u32,
    words64: u32,
}

fn push_integer(bytes: &mut Vec<u8>, integer: i64, length: u32) {
    let word = integer as u32;
    for shift in (0..length).rev() {
        bytes.push((word >> (shift * 8)) as u8);
    }
}

fn write(
    bytes: &mut Vec<u8>,
    sizes: &mut Sizes,
    seen: &mut Option<HashMap<*const (), u32>>,
    value: &MarshalValue,
) {
    if let Some(seen) = seen {
        let address = match value {
            MarshalValue::Int(_) => None,
            MarshalValue::Text(s) => Some(Rc::as_ptr(s).cast::<()>()),
            MarshalValue::Float(f) => Some(Rc::as_ptr(f).cast::<()>()),
            MarshalValue::Block(b) if !b.fields.is_empty() => Some(Rc::as_ptr(b).cast::<()>()),
            MarshalValue::Block(_) => None,
        };
        if let Some(address) = address {
            let first = seen.entry(address).or_insert(sizes.objects);
            let distance = sizes.objects - *first;
            if distance != 0 {
                let (code, length) = match distance {
                    1..=0xff => (CODE_SHARED8, 1),
                    0x100..=0xffff => (CODE_SHARED16, 2),
                    _ => (CODE_SHARED32, 4),
                };
                bytes.push(code);
                push_integer(bytes, i64::from(distance), length);
                return;
            }
        }
    }
    match value {
        MarshalValue::Int(integer) => {
            let integer = *integer;
            if (0..0x40).contains(&integer) {
                bytes.push(PREFIX_SMALL_INT + integer as u8);
            } else if (-0x80..0x80).contains(&integer) {
                bytes.extend([CODE_INT8, integer as u8]);
            } else if (-0x8000..0x8000).contains(&integer) {
                bytes.push(CODE_INT16);
                push_integer(bytes, integer, 2);
            } else {
                bytes.push(CODE_INT32);
                push_integer(bytes, integer, 4);
            }
        }
        MarshalValue::Text(text) => {
            sizes.objects += 1;
            let encoded = text.as_bytes();
            let length = encoded.len();
            if length < 0x20 {
                bytes.push(PREFIX_SMALL_STRING + length as u8);
            } else if length < 0x100 {
                bytes.extend([CODE_STRING8, length as u8]);
            } else {
                bytes.push(CODE_STRING32);
                push_integer(bytes, length as i64, 4);
            }
            bytes.extend_from_slice(encoded);
            sizes.words32 += 1 + (length as u32 + 4) / 4;
            sizes.words64 += 1 + (length as u32 + 8) / 8;
        }
        MarshalValue::Float(float) => {
            sizes.objects += 1;
            bytes.push(CODE_DOUBLE_LITTLE);
            bytes.extend(float.to_le_bytes());
            sizes.words32 += 3;
            sizes.words64 += 2;
        }
        MarshalValue::Block(inner) => {
            let size = inner.fields.len();
            if size > 0 {
                sizes.objects += 1;
                sizes.words32 += 1 + size as u32;
                sizes.words64 += 1 + size as u32;
            }
            if inner.tag < 16 && size < 8 {
                bytes.push(PREFIX_SMALL_BLOCK + inner.tag + ((size as u8) << 4));
            } else {
                bytes.push(CODE_BLOCK32);
                let color = if seen.is_some() { 0x300 } else { 0 };
                push_integer(bytes, size as i64 * 1024 + color + i64::from(inner.tag), 4);
            }
            for field in &inner.fields {
                write(bytes, sizes, seen, field);
            }
        }
    }
}

/// writeMarshaled: the value with its header, without sharing.
pub fn write_marshaled(value: &MarshalValue) -> Vec<u8> {
    marshal(value, None)
}

/// OCaml's output_value, retaining shared strings, floats and blocks.
pub fn write_shared_marshaled(value: &MarshalValue) -> Vec<u8> {
    marshal(value, Some(HashMap::new()))
}

fn marshal(value: &MarshalValue, mut seen: Option<HashMap<*const (), u32>>) -> Vec<u8> {
    let mut data = Vec::new();
    let mut sizes = Sizes::default();
    write(&mut data, &mut sizes, &mut seen, value);
    let mut bytes = Vec::with_capacity(HEADER_SIZE + data.len());
    for field in [
        MAGIC_NUMBER_SMALL,
        data.len() as u32,
        sizes.objects,
        sizes.words32,
        sizes.words64,
    ] {
        bytes.extend(field.to_be_bytes());
    }
    bytes.extend(data);
    bytes
}
