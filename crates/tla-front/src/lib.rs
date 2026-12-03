pub use tla_syntax::TlcVersion;
pub use tla_syntax::ast;
pub mod config;
pub mod dependencies;
pub mod describe;
pub mod dump;
pub mod environment;
pub mod errors;
pub mod eval;
pub use tla_syntax::hash;
pub mod instances;
pub mod java_overrides;
pub mod java_parent;
pub use tla_syntax::json;
pub mod levels;
pub use tla_syntax::lexer;
pub mod linter;
pub mod live;
pub mod lower;
pub mod model;
mod operator_tables;
pub mod order;
pub use tla_syntax::ordered_map;
mod ordinary_liveness;
pub mod parser;
pub mod pcal;
pub mod recursive;
pub mod report;
pub mod resolve;
pub mod sany;
pub use tla_syntax::sany_parse_error;
pub mod source_reads;
pub mod spec;
#[rustfmt::skip]
pub mod standard_builtins;
pub mod standard_modules;
pub mod startup;
pub mod subexpressions;
#[rustfmt::skip]
pub mod tlc_data;
pub mod tlc_messages;
pub use tla_syntax::utf16;
pub mod values;

/// The text of a standard module of SANY in this version of TLC.
pub fn get_standard_module(name: &str, version: TlcVersion) -> Option<&'static str> {
    let modules = match version {
        TlcVersion::Master => standard_modules::MASTER,
        TlcVersion::V1_7_4 => standard_modules::TLC_174,
    };
    modules
        .iter()
        .find(|module| module.0 == name)
        .map(|module| module.1)
}
