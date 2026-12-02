use std::path::Path;

use crate::host::{FileKind, Host};
use crate::host_path::Platform;
use crate::zip::read_entry;

const MANIFEST: &str = "META-INF/MANIFEST.MF";

/// The jar on the class path: its first entry that ends with `.jar` (`getToolsJar`).
pub fn get_tools_jar(class_path: &str, platform: Platform) -> Option<&str> {
    class_path
        .split(platform.delimiter())
        .find(|entry| entry.ends_with(".jar"))
}

/// Whether the jar is TLC 1.7.4, by the Git tag its manifest records; any other tag, or no jar at
/// the path, is the master build. Otherwise why its manifest can't be read with certainty.
pub fn is_174(host: &dyn Host, jar: &str) -> Result<bool, String> {
    let Some(archive) = host.read_bytes(Path::new(jar)) else {
        return Ok(false);
    };
    let manifest = read_entry(&archive, MANIFEST)?.ok_or("a jar without META-INF/MANIFEST.MF")?;
    let manifest = String::from_utf8(manifest).map_err(|_| "a manifest that isn't UTF-8")?;
    // The first line `X-Git-Tag: *(\S*)` matches, as JavaScript's multiline mode finds lines.
    let tag = manifest
        .split(['\n', '\r', '\u{2028}', '\u{2029}'])
        .find_map(|line| line.strip_prefix("X-Git-Tag:"))
        .map(|tag| {
            tag.trim_start_matches(' ')
                .split(char::is_whitespace)
                .next()
                .unwrap_or_default()
        });
    Ok(tag == Some("v1.7.4"))
}

/// TLC.printWelcome includes the short revision. The distributed launchers use Version.get().
pub fn version_parameter(
    java: &crate::args::Java,
    host: &dyn Host,
    with_revision: bool,
) -> Option<String> {
    let jar = java
        .class_path
        .as_deref()
        .filter(|path| Some(*path) == get_tools_jar(path, host.platform()))?;
    if crate::front::java_profile(java.origin_profile(Some(jar)), host, true)
        != tla_front::model::JavaProfile::Default
    {
        return None;
    }
    let archive = host.read_bytes(Path::new(jar))?;
    let bytes = read_entry(&archive, MANIFEST).ok()??;
    let manifest = String::from_utf8(bytes)
        .ok()?
        .replace("\r\n", "\n")
        .replace("\n ", "");
    let main = manifest.split("\n\n").next()?;
    let attribute = |name: &str| {
        main.lines()
            .filter_map(|line| line.split_once(": "))
            .find(|(key, _)| key.eq_ignore_ascii_case(name))
            .map(|(_, value)| value)
    };
    if attribute("Implementation-Title")? != "TLA+ Tools" {
        return None;
    }
    let stamp = attribute("Build-TimeStamp")?.strip_suffix('Z')?;
    let (date, time) = stamp.split_once('T')?;
    let (time, millis) = time.split_once('.')?;
    fn numbers(text: &str, separator: char) -> Option<[i64; 3]> {
        text.split(separator)
            .map(|field| {
                if field.is_empty() || field.len() > 4 || !field.bytes().all(|b| b.is_ascii_digit())
                {
                    return None;
                }
                field.parse().ok()
            })
            .collect::<Option<Vec<_>>>()?
            .try_into()
            .ok()
    }
    let [year, month, day] = numbers(date, '-')?;
    let [hour, minute, second] = numbers(time, ':')?;
    if year < 1583
        || !(1..=12).contains(&month)
        || crate::time::civil_from_days(crate::zone::days_from_civil(year, month, day))
            != (year, month, day)
        || hour > 23
        || minute > 59
        || second > 59
        || !(1..=3).contains(&millis.len())
        || !millis.bytes().all(|b| b.is_ascii_digit())
    {
        return None;
    }
    let mut version =
        format!("Version {year:04}.{month:02}.{day:02}.{hour:02}{minute:02}{second:02}");
    if with_revision && let Some(revision) = attribute("X-Git-ShortRevision") {
        version.push_str(&format!(" (rev: {revision})"));
    }
    Some(version)
}

/// Whether a JVM whose class path is this jar alone holds no `<module>.tla` for TLC's resolver,
/// which looks among the jar's standard modules and at the root of each class path entry
/// (`SimpleFilenameToStream.getInstallationBasePath`): the jar holds neither, and none of the
/// jars its manifest's Class-Path adds beside it is there, as TLC's names CommunityModules.jar.
/// False where that isn't certain.
pub fn lacks_module(host: &dyn Host, jar: &str, module: &str) -> bool {
    let jar = Path::new(jar);
    let (Some(archive), Some(directory)) = (host.read_bytes(jar), jar.parent()) else {
        return false;
    };
    let file = format!("{module}.tla");
    let is_held = [format!("tla2sany/StandardModules/{file}"), file]
        .iter()
        .any(|name| !matches!(read_entry(&archive, name), Ok(None)));
    let Ok(Some(manifest)) = read_entry(&archive, MANIFEST)
        .map(|bytes| bytes.and_then(|bytes| String::from_utf8(bytes).ok()))
    else {
        return false;
    };
    // A line that starts with a space continues the one before.
    let manifest = manifest
        .replace("\r\n", "\n")
        .replace('\r', "\n")
        .replace("\n ", "");
    let name = "Class-Path:";
    !is_held
        && manifest
            .lines()
            .filter(|line| {
                line.get(..name.len())
                    .is_some_and(|start| start.eq_ignore_ascii_case(name))
            })
            .map(|line| &line[name.len()..])
            .flat_map(str::split_whitespace)
            .all(|entry| {
                entry
                    .bytes()
                    .all(|byte| byte.is_ascii_alphanumeric() || b"-_.".contains(&byte))
                    && host.kind(&directory.join(entry)) == FileKind::Absent
            })
}

/// `jar:file:<absolute path>!/tla2sany/StandardModules/`, with the path written and encoded as
/// Node's `pathToFileURL` writes the pathname.
pub fn get_standard_modules_url(jar: &Path) -> String {
    format!(
        "jar:file:{}!/tla2sany/StandardModules/",
        get_url_path(&jar.display().to_string(), cfg!(windows))
    )
}

// A path as a file URL's pathname: on Windows with forward slashes, a drive's path from the root
// (`C:\work` as `/C:/work`), then percent-encoded.
fn get_url_path(path: &str, is_windows: bool) -> String {
    let path = if is_windows {
        let slashed = path.replace('\\', "/");
        if slashed.starts_with('/') {
            slashed
        } else {
            format!("/{slashed}")
        }
    } else {
        path.to_owned()
    };
    path.bytes()
        .map(|byte| match byte {
            b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' => char::from(byte).to_string(),
            b'/' | b'!' | b'$' | b'&' | b'\'' | b'(' | b')' | b'*' | b'+' | b',' | b'-' | b'.'
            | b':' | b';' | b'=' | b'@' | b'_' => char::from(byte).to_string(),
            _ => format!("%{byte:02X}"),
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::SystemHost;

    #[test]
    fn reads_which_tlc_a_jar_is() {
        let host = SystemHost::new(None);
        let fixture = |name: &str| format!("{}/fixtures/{name}", env!("CARGO_MANIFEST_DIR"));
        assert_eq!(is_174(&host, &fixture("tla2tools.jar")), Ok(false));
        assert_eq!(is_174(&host, &fixture("tla2tools-1.7.4.jar")), Ok(true));
        assert_eq!(is_174(&host, &fixture("missing.jar")), Ok(false));
        assert_eq!(
            is_174(&host, &format!("{}/Cargo.toml", env!("CARGO_MANIFEST_DIR"))),
            Err("no end of central directory record".into())
        );
    }

    #[test]
    fn names_the_jar_and_its_standard_modules_as_the_typescript_cli_does() {
        assert_eq!(
            get_tools_jar("classes:lib/tla2tools.jar:other.jar", Platform::Unix),
            Some("lib/tla2tools.jar")
        );
        assert_eq!(
            get_tools_jar("C:\\classes;C:\\lib\\tla2tools.jar", Platform::Windows),
            Some("C:\\lib\\tla2tools.jar")
        );
        assert_eq!(get_tools_jar("classes", Platform::Unix), None);
        assert_eq!(
            get_standard_modules_url(Path::new("/lib/tla2tools.jar")),
            "jar:file:/lib/tla2tools.jar!/tla2sany/StandardModules/"
        );
        assert_eq!(
            get_url_path("/a b/%#?[]^|~\"<>`{}\\\u{e9}/x!$&'()*+,-.:;=@_.jar", false),
            "/a%20b/%25%23%3F%5B%5D%5E%7C%7E%22%3C%3E%60%7B%7D%5C%C3%A9/x!$&'()*+,-.:;=@_.jar"
        );
        assert_eq!(
            get_url_path(r"C:\work dir\tla2tools.jar", true),
            "/C:/work%20dir/tla2tools.jar"
        );
    }
}
