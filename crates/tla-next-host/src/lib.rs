pub mod check;
pub mod config;
pub mod files;
pub mod hooks;
pub mod obligations;
pub mod parser;
pub mod prove;
pub mod prover;
pub mod sources;
pub mod toolbox;
pub mod value;

/// The version of the contract between the loader and the addon: the exports, their arguments
/// and the engine IR. The loader rejects incompatible engines.
pub const ABI_VERSION: i32 = 31;
