use tla_dap::Location;
use tla_front::TlcVersion;
use tla_front::report::{ReportOptions, get_sany_text_of};
use tla_ir::{Ir, NodeKind};

use super::{Sources, describe, evaluate};
use crate::front::insert_before_module_end;
use crate::stack::on_search_stack;

pub(super) fn validate(
    sources: &Sources,
    ir: &Ir,
    location: &Location,
    expression: &str,
) -> Result<(), String> {
    evaluate::validate(expression)?;
    let module = &location.module;
    let Some((_, source)) = sources.modules.get(module) else {
        return Ok(());
    };
    let mut name = String::from("__DebuggerCondition__");
    while source.contains(&name) || expression.contains(&name) {
        name.push('_');
    }
    let line = location.end_line;
    let requested = location.begin_column;
    let column = ir
        .nodes
        .arena
        .iter()
        .filter(|node| !matches!(node.kind, NodeKind::Definition(_) | NodeKind::Reference(_)))
        .filter_map(|node| node.range)
        .filter(|at| {
            ir.texts[at.module as usize].as_ref() == module
                && at.start_line == line as i32
                && at.start_column > 0
        })
        .map(|at| at.start_column as u32)
        .min_by_key(|&c| (c < requested, c.abs_diff(requested)));
    let checked = match column.and_then(|col| Some((col, byte_offset(source, line, col)?))) {
        Some((col, offset)) => {
            let (head, tail) = source.split_at(offset);
            format!(
                "{head}LET {name} == (\n{expression}\n) IN\n{}{tail}",
                " ".repeat((col - 1) as usize)
            )
        }
        None => {
            let declaration = format!("{name} == (\n{expression}\n)\n");
            let Some((text, _)) = insert_before_module_end(source, &declaration) else {
                return Ok(());
            };
            text
        }
    };
    let report = on_search_stack(|| {
        get_sany_text_of(
            module,
            &checked,
            &ReportOptions {
                version: TlcVersion::Master,
                file_name: None,
                load_module: &|name| sources.modules.get(name).map(|(_, text)| text.clone()),
                describe_file: &|name, _| Ok(format!("{name}.tla")),
                root_extendees: &[],
                is_xml_export: true,
                lint_codes: Default::default(),
                phases: Default::default(),
                sany_callers: None,
            },
        )
        .is_ok_and(|report| report.is_failed && !report.is_parse_failed)
    });
    if report {
        Err(format!(
            "{}\n\nSemantic error while parsing breakpoint expression \"{expression}\"",
            describe(location)
        ))
    } else {
        Ok(())
    }
}

pub(super) fn byte_offset(source: &str, line: u32, column: u32) -> Option<usize> {
    let mut offset = 0;
    for (index, text) in source.split_inclusive('\n').enumerate() {
        if index + 1 == line as usize {
            let mut col = 1;
            for (byte, c) in text.char_indices() {
                if col == column {
                    return Some(offset + byte);
                }
                col += if c == '\t' {
                    8 - (col - 1) % 8
                } else {
                    c.len_utf16() as u32
                };
            }
            return None;
        }
        offset += text.len();
    }
    None
}
