use crate::hooks::HookResult;
use crate::sources::get_text;
use crate::value::HostValue;

const BEGIN: &str = "@!!BEGIN\n";
const END: &str = "@!!END";

fn obligation(message: &str) -> Option<HostValue> {
    let mut kind = "";
    let mut id = None;
    let mut status = "";
    let mut prover = "";
    let mut reason = "";
    for field in message.strip_prefix("@!!")?.split("\n@!!") {
        let Some((name, value)) = field.split_once(':') else {
            continue;
        };
        let value = value.strip_suffix('\n').unwrap_or(value);
        match name {
            "type" => kind = value,
            "id" => id = value.parse::<u32>().ok(),
            "status" => status = value,
            "prover" => prover = value,
            "reason" => reason = value,
            _ => (),
        }
    }
    if kind != "obligation" {
        return None;
    }
    let fields = match status {
        "proved" => vec![
            ("status", HostValue::text(status)),
            ("prover", HostValue::text(prover)),
        ],
        "trivial" => vec![("status", HostValue::text(status))],
        "failed" | "interrupted" => vec![
            ("status", HostValue::text("failed")),
            (
                "reason",
                HostValue::text(if reason.is_empty() { status } else { reason }),
            ),
        ],
        _ => return None,
    };
    Some(HostValue::Array(vec![
        HostValue::Number(id?.into()),
        HostValue::Object(fields),
    ]))
}

/// Returns complete results, and the unfinished part to prepend to the next chunk.
pub fn read_toolbox(text: &HostValue) -> HookResult {
    let text = get_text(text, "Toolbox output")?;
    let mut remaining = text.as_str();
    let mut results = Vec::new();
    while let Some((block, next)) = remaining.split_once(END) {
        if let Some((_, message)) = block.rsplit_once(BEGIN)
            && let Some(result) = obligation(message)
        {
            results.push(result);
        }
        remaining = next;
    }
    let pending = match remaining.rfind(BEGIN) {
        Some(start) => &remaining[start..],
        None => (1..BEGIN.len())
            .rev()
            .map(|length| &BEGIN[..length])
            .find(|prefix| remaining.ends_with(prefix))
            .unwrap_or(""),
    };
    Ok(HostValue::Object(vec![
        ("results", HostValue::Array(results)),
        ("pending", HostValue::text(pending)),
    ]))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_each_complete_result_once_at_every_chunk_boundary() {
        let stream = concat!(
            "diagnostic\n@!!BEGIN\n@!!type:warning\n@!!END\n",
            "@!!BEGIN\n@!!type:obligation\n@!!status:to be proved\n@!!id:2\n@!!END\n",
            "@!!BEGIN\n@!!type:obligation\n@!!status:failed\n@!!id:2\n",
            "@!!reason:non-ASCII λ\nsecond line: detail\n@!!END\n",
            "@!!BEGIN\n@!!type:obligation\n@!!status:interrupted\n@!!id:3\n@!!END\n",
            "@!!BEGIN\n@!!type:obligation\n@!!status:trivial\n@!!id:4\n",
        );
        let failed = |id, reason| {
            HostValue::Array(vec![
                HostValue::Number(id),
                HostValue::Object(vec![
                    ("status", HostValue::text("failed")),
                    ("reason", HostValue::text(reason)),
                ]),
            ])
        };
        let expected = [
            failed(2.0, "non-ASCII λ\nsecond line: detail"),
            failed(3.0, "interrupted"),
        ];
        for (index, _) in stream.char_indices() {
            let mut pending = String::new();
            let mut all = Vec::new();
            for chunk in [&stream[..index], &stream[index..]] {
                let HostValue::Object(output) =
                    read_toolbox(&HostValue::text(&(pending + chunk))).unwrap()
                else {
                    panic!("expected Toolbox output")
                };
                let [("results", HostValue::Array(results)), ("pending", rest)] = &output[..]
                else {
                    panic!("expected results and pending output")
                };
                pending = get_text(rest, "pending").unwrap();
                all.extend_from_slice(results);
            }
            assert_eq!(all, expected, "split at {index}");
            assert_eq!(
                pending,
                "@!!BEGIN\n@!!type:obligation\n@!!status:trivial\n@!!id:4\n"
            );
        }
    }
}
