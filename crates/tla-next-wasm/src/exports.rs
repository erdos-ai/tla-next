use tla_next_host::ABI_VERSION;
use tla_next_host::hooks::{self, HookResult};
use tla_next_host::value::HostValue;

use crate::encoding::{decode, encode};

const RESULT: u8 = 0;
const TYPE_ERROR: u8 = 1;

/// A buffer of `length` bytes, for the loader to write a call's arguments into.
#[unsafe(no_mangle)]
pub extern "C" fn tla_next_alloc(length: usize) -> *mut u8 {
    Box::into_raw(vec![0u8; length].into_boxed_slice()).cast()
}

/// Frees a buffer `tla_next_alloc` or a call returned.
///
/// # Safety
///
/// The buffer is one of those, of that length, and not yet freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tla_next_free(pointer: *mut u8, length: usize) {
    drop(unsafe { Box::from_raw(std::ptr::slice_from_raw_parts_mut(pointer, length)) });
}

#[unsafe(no_mangle)]
pub extern "C" fn tla_next_abi_version() -> i32 {
    ABI_VERSION
}

unsafe fn call(
    pointer: *mut u8,
    length: usize,
    body: impl FnOnce(Vec<HostValue>) -> HookResult,
) -> *mut u8 {
    let bytes = unsafe { Box::from_raw(std::ptr::slice_from_raw_parts_mut(pointer, length)) };
    let result = match decode(&bytes) {
        Ok(HostValue::Array(arguments)) => body(arguments),
        Ok(_) => Err("the arguments must be an array".into()),
        Err(error) => Err(error),
    };
    let mut out = vec![0; 4];
    match result {
        Ok(value) => {
            out.push(RESULT);
            encode(&value, &mut out);
        }
        Err(message) => {
            out.push(TYPE_ERROR);
            encode(&HostValue::text(&message), &mut out);
        }
    }
    let rest = (out.len() - 4) as u32;
    out[..4].copy_from_slice(&rest.to_le_bytes());
    Box::into_raw(out.into_boxed_slice()).cast()
}

fn get<const N: usize>(arguments: Vec<HostValue>) -> [HostValue; N] {
    let mut arguments = arguments;
    arguments.resize(N, HostValue::Undefined);
    arguments.try_into().unwrap_or_else(|_| unreachable!())
}

fn get_int32s(value: HostValue, what: &str) -> Result<Vec<i32>, String> {
    match value {
        HostValue::Int32s(words) => Ok(words),
        _ => Err(format!("{what} must be an Int32Array")),
    }
}

fn get_index(value: &HostValue, what: &str) -> Result<usize, String> {
    match *value {
        HostValue::Number(number)
            if number >= 0.0 && number.fract() == 0.0 && number <= u32::MAX as f64 =>
        {
            Ok(number as usize)
        }
        _ => Err(format!("{what} must be a whole number")),
    }
}

fn get_text(value: HostValue, what: &str) -> Result<Vec<u16>, String> {
    match value {
        HostValue::Text(units) => Ok(units),
        _ => Err(format!("{what} must be a string")),
    }
}

/// # Safety
///
/// The arguments are a buffer from `tla_next_alloc` of that length.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tla_next_parse_module(pointer: *mut u8, length: usize) -> *mut u8 {
    unsafe {
        call(pointer, length, |args| {
            tla_next_host::parser::parse_module(&args)
        })
    }
}

/// # Safety
/// As for `tla_next_parse_module`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tla_next_parse_config(pointer: *mut u8, length: usize) -> *mut u8 {
    unsafe {
        call(pointer, length, |args| {
            tla_next_host::parser::parse_config(&args)
        })
    }
}

/// # Safety
/// As for `tla_next_parse_module`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tla_next_format_config(pointer: *mut u8, length: usize) -> *mut u8 {
    unsafe {
        call(pointer, length, |args| {
            tla_next_host::config::format_config(&args)
        })
    }
}

/// `checkSources(args, known, machine)`, as tla-next-host's `check` describes it.
///
/// # Safety
///
/// As for `tla_next_parse_module`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tla_next_check_sources(pointer: *mut u8, length: usize) -> *mut u8 {
    unsafe {
        call(pointer, length, |arguments| {
            tla_next_host::check::check_sources(&get::<3>(arguments))
        })
    }
}

/// `decide(prover, text, timeLimitMs, stepLimit)`, as tla-next-host's `prover` describes it. There
/// is no cancel cell: the decision runs on the thread that would set it.
///
/// # Safety
///
/// As for `tla_next_parse_module`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tla_next_decide(pointer: *mut u8, length: usize) -> *mut u8 {
    unsafe {
        call(pointer, length, |arguments| {
            tla_next_host::prover::decide(&get::<4>(arguments), None)
        })
    }
}

/// `prove(file, source, known)`, as tla-next-host's `prove` describes it.
///
/// # Safety
///
/// As for `tla_next_parse_module`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tla_next_prove(pointer: *mut u8, length: usize) -> *mut u8 {
    unsafe {
        call(pointer, length, |arguments| {
            tla_next_host::prove::prove(&get::<3>(arguments))
        })
    }
}

/// # Safety
///
/// As for `tla_next_parse_module`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tla_next_read_toolbox(pointer: *mut u8, length: usize) -> *mut u8 {
    unsafe {
        call(pointer, length, |arguments| {
            let [text] = get::<1>(arguments);
            tla_next_host::toolbox::read_toolbox(&text)
        })
    }
}

/// `obligations(file, source, known, encode)`, as tla-next-host's `obligations` describes it.
///
/// # Safety
///
/// As for `tla_next_parse_module`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tla_next_obligations(pointer: *mut u8, length: usize) -> *mut u8 {
    unsafe {
        call(pointer, length, |arguments| {
            tla_next_host::obligations::obligations(&get::<4>(arguments))
        })
    }
}

/// `fingerprint(file, source, known)`, as tla-next-host's `obligations` describes it.
///
/// # Safety
///
/// As for `tla_next_parse_module`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tla_next_fingerprint(pointer: *mut u8, length: usize) -> *mut u8 {
    unsafe {
        call(pointer, length, |arguments| {
            tla_next_host::obligations::fingerprint(&get::<3>(arguments))
        })
    }
}

/// `storePerform(name, args)`.
///
/// # Safety
///
/// As for `tla_next_parse_module`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tla_next_store_perform(pointer: *mut u8, length: usize) -> *mut u8 {
    unsafe {
        call(pointer, length, |arguments| {
            let [name, list] = get(arguments);
            let name = get_text(name, "storePerform takes an operation's name; it")?;
            let HostValue::Array(elements) = list else {
                return Err("storePerform takes its arguments as an array".into());
            };
            let arguments = elements
                .iter()
                .map(hooks::get_argument)
                .collect::<Result<_, _>>()?;
            hooks::store_perform(String::from_utf16_lossy(&name), arguments)
        })
    }
}

/// `storeFingerprints(states, width, order, parents, isReference, fingerprints)`, which returns
/// the fingerprints rather than write them.
///
/// # Safety
///
/// As for `tla_next_parse_module`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tla_next_store_fingerprints(pointer: *mut u8, length: usize) -> *mut u8 {
    unsafe {
        call(pointer, length, |arguments| {
            let [states, width, order, parents, is_reference, out] = get(arguments);
            let parents = match parents {
                HostValue::Undefined | HostValue::Null => None,
                parents => Some(get_int32s(parents, "parents")?),
            };
            let HostValue::BigInt64s(out) = out else {
                return Err("fingerprints must be a BigInt64Array".into());
            };
            hooks::store_fingerprints(
                get_int32s(states, "states")?,
                get_index(&width, "width")?,
                &get_int32s(order, "order")?,
                parents,
                is_reference == HostValue::Bool(true),
                out.len(),
            )
        })
    }
}

/// `storeResetFingerprints()`.
///
/// # Safety
///
/// As for `tla_next_parse_module`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn tla_next_store_reset_fingerprints(
    pointer: *mut u8,
    length: usize,
) -> *mut u8 {
    unsafe {
        call(pointer, length, |_| {
            hooks::store_reset_fingerprints();
            Ok(HostValue::Undefined)
        })
    }
}
