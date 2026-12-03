use crate::TlcVersion;
use crate::ast::Module;
use crate::errors::SanyError;
use crate::lexer::Token;
use crate::standard_modules::is_standard_text;

pub use tla_syntax::parser::{
    Parsed, extract_module, get_numeral_value, is_infix, parse_tlapm_module,
};

pub fn parse_module(source: &str) -> Parsed<Module> {
    tla_syntax::parser::parse_module_with_standard(source, is_standard_text)
}

pub fn parse_library_module(source: &str, tokens: &[Token]) -> Parsed<Module> {
    tla_syntax::parser::parse_library_module_with_standard(source, tokens, is_standard_text)
}

/// Parses a module as `parse_module_tokens` does, and collects the errors of SANY's semantic
/// analysis that the parser finds, for SANY's messages.
pub fn parse_module_for_sany(
    source: &str,
    tokens: &[Token],
    version: TlcVersion,
) -> Parsed<(Module, Vec<SanyError>)> {
    tla_syntax::parser::parse_module_for_sany_with_standard(
        source,
        tokens,
        version,
        is_standard_text,
    )
}

/// Parses a module the caller has tokenized already, as SANY in a version of TLC does.
pub fn parse_module_tokens(source: &str, tokens: &[Token], version: TlcVersion) -> Parsed<Module> {
    tla_syntax::parser::parse_module_tokens_with_standard(source, tokens, version, is_standard_text)
}

pub fn parse_sany_module(
    source: &str,
    tokens: Option<&[Token]>,
    version: TlcVersion,
) -> Parsed<Module> {
    tla_syntax::parser::parse_sany_module_with_standard(source, tokens, version, is_standard_text)
}
