//! The changes a check makes to the files, as its result hands them to JavaScript to apply in order
//! (`["mkdir", path]` makes a directory and those above it, `["write", path, bytes]`,
//! `["append", path, bytes]`, `["remove", path]` removes a file or a directory with what it holds,
//! `["rename", from, to]`, and `["copy", from, to]` copies a file with the time it was last
//! modified), each with why the run declines where it can't be made, and the entries of a directory
//! as JavaScript lists them.

use std::path::{Path, PathBuf};

use tla_next_check::{Entry, FileOperation};

use crate::value::HostValue;

/// A change to the files: what the check writes itself, or an operation it asks for. They are kept
/// in one list, since one can depend on another: `pcal.trans` renames the module and then writes the
/// translation in its place.
pub enum Change {
    Write {
        path: PathBuf,
        bytes: Vec<u8>,
        is_appended: bool,
    },
    Operation(FileOperation),
}

pub fn get_changes(changes: Vec<Change>) -> HostValue {
    let path = |path: &Path| HostValue::text(&path.to_string_lossy());
    HostValue::Array(
        changes
            .into_iter()
            .map(|change| {
                let operation = match change {
                    Change::Write {
                        path: target,
                        bytes,
                        is_appended,
                    } => {
                        let kind = if is_appended { "append" } else { "write" };
                        let failure = format!("a file it can't write: {}", target.display());
                        return HostValue::Array(vec![
                            HostValue::Array(vec![
                                HostValue::text(kind),
                                path(&target),
                                HostValue::Uint8s(bytes),
                            ]),
                            HostValue::text(&failure),
                        ]);
                    }
                    Change::Operation(operation) => operation,
                };
                let failure = operation.get_failure();
                let fields = match &operation {
                    FileOperation::MakeDirectory(target) => {
                        vec![HostValue::text("mkdir"), path(target)]
                    }
                    FileOperation::Write(target, bytes) => vec![
                        HostValue::text("write"),
                        path(target),
                        HostValue::Uint8s(bytes.clone()),
                    ],
                    FileOperation::Remove(target) => vec![HostValue::text("remove"), path(target)],
                    FileOperation::Rename(from, to) => {
                        vec![HostValue::text("rename"), path(from), path(to)]
                    }
                    FileOperation::Copy(from, to) => {
                        vec![HostValue::text("copy"), path(from), path(to)]
                    }
                };
                HostValue::Array(vec![HostValue::Array(fields), HostValue::text(&failure)])
            })
            .collect(),
    )
}

/// The entries of a directory as JavaScript answers `entries:<path>`: each entry's `mtimeMs` and
/// name, every one of them ended by a NUL, which no name holds.
pub fn parse_entries(text: &str) -> Option<Vec<Entry>> {
    let mut fields = text.split('\0');
    let mut entries = Vec::new();
    loop {
        let modified = fields.next()?;
        if modified.is_empty() {
            return fields.next().is_none().then_some(entries);
        }
        let name = fields.next()?;
        entries.push(Entry {
            name: name.to_owned(),
            modified: modified.parse().ok()?,
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hands_javascript_the_changes_in_order() {
        assert_eq!(
            get_changes(vec![
                Change::Operation(FileOperation::MakeDirectory("cache/new".into())),
                Change::Operation(FileOperation::Write("cache/new/f".into(), b"x".to_vec())),
                Change::Operation(FileOperation::Rename(
                    "cache/new/f".into(),
                    "cache/new/g".into()
                )),
                Change::Write {
                    path: "cache/new/f".into(),
                    bytes: b"y".to_vec(),
                    is_appended: false,
                },
                Change::Write {
                    path: "cache/new/f".into(),
                    bytes: b"z".to_vec(),
                    is_appended: true,
                },
                Change::Operation(FileOperation::Remove("cache/old".into())),
                Change::Operation(FileOperation::Copy(
                    "Spec.tla".into(),
                    "cache/new/Spec.tla".into()
                )),
            ]),
            HostValue::Array(
                vec![
                    HostValue::Array(vec![HostValue::text("mkdir"), HostValue::text("cache/new")]),
                    HostValue::Array(vec![
                        HostValue::text("write"),
                        HostValue::text("cache/new/f"),
                        HostValue::Uint8s(b"x".to_vec())
                    ]),
                    HostValue::Array(vec![
                        HostValue::text("rename"),
                        HostValue::text("cache/new/f"),
                        HostValue::text("cache/new/g")
                    ]),
                    HostValue::Array(vec![
                        HostValue::text("write"),
                        HostValue::text("cache/new/f"),
                        HostValue::Uint8s(b"y".to_vec())
                    ]),
                    HostValue::Array(vec![
                        HostValue::text("append"),
                        HostValue::text("cache/new/f"),
                        HostValue::Uint8s(b"z".to_vec())
                    ]),
                    HostValue::Array(vec![
                        HostValue::text("remove"),
                        HostValue::text("cache/old")
                    ]),
                    HostValue::Array(vec![
                        HostValue::text("copy"),
                        HostValue::text("Spec.tla"),
                        HostValue::text("cache/new/Spec.tla")
                    ]),
                ]
                .into_iter()
                .zip([
                    "a directory tlapm can't make: cache/new",
                    "a file tlapm can't write: cache/new/f",
                    "a file tlapm can't write: cache/new/g",
                    "a file it can't write: cache/new/f",
                    "a file it can't write: cache/new/f",
                    "a file tlapm can't remove: cache/old",
                    "a file tlapm can't copy into its history: Spec.tla",
                ])
                .map(|(operation, failure)| HostValue::Array(vec![
                    operation,
                    HostValue::text(failure)
                ]))
                .collect()
            ),
        );
    }

    #[test]
    fn reads_the_entries_javascript_lists() {
        assert_eq!(parse_entries(""), Some(Vec::new()));
        assert_eq!(
            parse_entries("1.5\0a\x002\0b\0"),
            Some(vec![
                Entry {
                    name: "a".to_owned(),
                    modified: 1.5
                },
                Entry {
                    name: "b".to_owned(),
                    modified: 2.0
                },
            ])
        );
        assert_eq!(parse_entries("x\0a\0"), None);
        assert_eq!(parse_entries("1\0"), None);
    }
}
