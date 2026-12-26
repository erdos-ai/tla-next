//! TLA Next's native engine as a WebAssembly module, which `src/engine/wasm.ts` instantiates where
//! there is no `process.dlopen`, as in a browser. It offers what the N-API addon does, through a
//! hand-written ABI over the module's memory: the loader writes each call's arguments as one
//! array in `encoding`'s format, and reads back the result in it.
//!
//! - `tla_next_alloc(length)` and `tla_next_free(pointer, length)` manage buffers in the memory;
//! - `tla_next_abi_version()` is the addon's `abiVersion()`;
//! - `tla_next_parse_module`, `tla_next_parse_config`, `tla_next_format_config`,
//!   `tla_next_check_sources`, `tla_next_decide`, `tla_next_prove`, `tla_next_read_toolbox`,
//!   `tla_next_obligations`, `tla_next_fingerprint`, `tla_next_store_perform`,
//!   `tla_next_store_fingerprints` and `tla_next_store_reset_fingerprints` each take the buffer
//!   of their arguments, which they free, and return a buffer of a u32 length, a status byte, 0
//!   for a result or 1 for the message of a TypeError, and the value.
//!   Where the addon writes into an array it is given, the hook returns the new elements instead.
//!
//! The module imports `tla_next_now()`, the host's clock in milliseconds, and
//! `tla_next_write(path, pathLength, bytes, length, isAppended)`, the path in UTF-8. WebAssembly has
//! one thread, so the search uses one.

pub mod encoding;

#[cfg(target_arch = "wasm32")]
mod exports;
