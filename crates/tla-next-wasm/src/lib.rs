//! TLA Next's native engine as a WebAssembly module, which `src/engine/wasm.ts` instantiates where
//! there is no `process.dlopen`, as in a browser. It offers what the N-API addon does, through a
//! hand-written ABI over the module's memory: the loader writes each call's arguments as one
//! array in `encoding`'s format, and reads back the result in it.
//!
//! - `tla_next_alloc(length)` and `tla_next_free(pointer, length)` manage buffers in the memory;
//! - `tla_next_abi_version()` is the addon's `abiVersion()`;
//! - `tla_next_check`, `tla_next_sany_text`, `tla_next_resolve_files`, `tla_next_check_sources`,
//!   `tla_next_store_perform`, `tla_next_store_decode`, `tla_next_store_encode`,
//!   `tla_next_store_fingerprints` and `tla_next_store_reset_fingerprints` each take the buffer
//!   of their arguments, which they free, and return a buffer of a u32 length, a status byte, 0
//!   for a result or 1 for the message of a TypeError, and the value.
//!   Where the addon writes into an array it is given, the hook returns the new elements instead.
//!
//! The module imports `tla_next_now()`, the host's clock in milliseconds, and, while `check` runs,
//! `tla_next_report(kind, a, b, c, d, e, f)` and `tla_next_print(pointer, length)`, the latter with
//! `[width, words, strings]` encoded, and `tla_next_write(path, pathLength, bytes, length,
//! isAppended)` for the state log, the path in UTF-8. WebAssembly has one thread, so the search
//! uses one.

pub mod encoding;

#[cfg(target_arch = "wasm32")]
mod exports;
