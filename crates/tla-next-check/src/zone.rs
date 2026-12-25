//! The local time zone, as the TypeScript CLI's JavaScript runtime finds it: `TZ`, or else
//! `/etc/localtime`, read as a TZif file (RFC 8536) with the POSIX TZ rule in its footer for the
//! times after its last transition.

#[cfg(unix)]
use std::path::Path;

/// A POSIX TZ rule, such as `EST5EDT,M3.2.0,M11.1.0`: the standard offset east of UTC, and the
/// daylight offset with when it starts and ends, in seconds.
#[derive(Debug, PartialEq)]
pub struct Rule {
    standard: i64,
    daylight: Option<(i64, Transition, Transition)>,
}

#[derive(Debug, PartialEq, Clone, Copy)]
struct Transition {
    day: Day,
    time: i64,
}

#[derive(Debug, PartialEq, Clone, Copy)]
enum Day {
    /// `Jn`: day 1 to 365, February 29th never counted.
    Julian(i64),
    /// `n`: day 0 to 365, February 29th counted in leap years.
    Zero(i64),
    /// `Mm.w.d`: weekday d (0 is Sunday) of week w (5 is the last) of month m.
    Month(i64, i64, i64),
}

/// A zone: its transitions as (UTC second, offset), and the rule after them.
#[derive(Debug, PartialEq)]
pub struct Zone {
    transitions: Vec<(i64, i64)>,
    /// The offset before the first transition.
    initial: i64,
    rule: Option<Rule>,
}

/// `TZ`, which the JVM takes for unset where it is empty (`findJavaTZ_md`).
pub(crate) fn get_variable() -> Option<String> {
    std::env::var("TZ").ok().filter(|name| !name.is_empty())
}

/// The zone's id, as the JVM reads it from `TZ`, unless that is empty, or else from where
/// `/etc/localtime` links to (`getPlatformTimeZoneID`).
pub fn read_id(variable: Option<&str>, link: Option<&str>) -> Option<String> {
    let id = match variable.filter(|name| !name.is_empty()) {
        Some(name) => name.strip_prefix(':').unwrap_or(name),
        None => link?.split_once("zoneinfo/")?.1,
    };
    Some(id.strip_prefix("posix/").unwrap_or(id).to_owned())
}

const DIRECTORY: &str = "/usr/share/zoneinfo";

pub const LOCAL: &str = "/etc/localtime";

/// The zone's id on this system, with the link at `LOCAL` or what it leads to. For a copy of a
/// zone's file it is that of the file under `zoneinfo` with the same bytes, UTC and GMT before any
/// other, which are the two known here, and where none has them, or there is no `/etc/localtime`,
/// the JVM takes the offset from GMT.
#[cfg(unix)]
pub fn get_id(variable: Option<&str>, link: Option<&str>, _zone: &Zone) -> Option<String> {
    read_id(variable, link).or_else(|| {
        let link = std::fs::read_link(LOCAL).ok();
        let link = link.as_ref().and_then(|link| link.to_str());
        if let Some(id) = read_id(None, link).or_else(|| read_target_id(Path::new(LOCAL))) {
            return Some(id);
        }
        let Ok(bytes) = std::fs::read(LOCAL) else {
            return Some("GMT".to_owned());
        };
        get_copied_id(&bytes, Path::new(DIRECTORY)).map(str::to_owned)
    })
}

/// As on Unix, but for a system whose own zone isn't read, only its offset is known.
#[cfg(not(unix))]
pub fn get_id(variable: Option<&str>, link: Option<&str>, zone: &Zone) -> Option<String> {
    read_id(variable, link).or_else(|| zone.is_utc().then(|| "UTC".to_owned()))
}

/// The id of the zone's file the links at the path lead to, one after another. The JVM reads the
/// first, and then looks for a file with the same bytes, which is that one or an alias of it.
#[cfg(unix)]
fn read_target_id(path: &Path) -> Option<String> {
    read_id(None, std::fs::canonicalize(path).ok()?.to_str())
}

#[cfg(unix)]
fn get_copied_id(bytes: &[u8], directory: &Path) -> Option<&'static str> {
    let is_like = |file: &Path| std::fs::read(file).is_ok_and(|other| other == bytes);
    if let Some(id) = ["UTC", "GMT"]
        .into_iter()
        .find(|id| is_like(&directory.join(id)))
    {
        return Some(id);
    }
    let is_gmt = read_tzif(bytes).is_none_or(|zone| zone.is_utc());
    (is_gmt && !has_copy(bytes, directory)).then_some("GMT")
}

/// Whether the JVM finds a file with the bytes (`findZoneinfoFile`), which leaves out hidden files
/// and three names, such as `localtime`, a link to the file it looks for.
#[cfg(unix)]
fn has_copy(bytes: &[u8], directory: &Path) -> bool {
    std::fs::read_dir(directory).is_ok_and(|entries| {
        entries.flatten().any(|entry| {
            let name = entry.file_name();
            let name = name.to_string_lossy();
            if name.starts_with('.') || ["ROC", "posixrules", "localtime"].contains(&&*name) {
                return false;
            }
            let path = entry.path();
            match std::fs::metadata(&path) {
                Ok(metadata) if metadata.is_dir() => has_copy(bytes, &path),
                Ok(metadata) => {
                    metadata.len() == bytes.len() as u64
                        && std::fs::read(&path).is_ok_and(|other| other == bytes)
                }
                Err(_) => false,
            }
        })
    })
}

impl Zone {
    pub const UTC: Self = Self {
        transitions: Vec::new(),
        initial: 0,
        rule: None,
    };

    pub fn local() -> Self {
        match get_variable() {
            Some(name) => read_id(Some(&name), None)
                .and_then(|id| Self::named(&id))
                .unwrap_or(Self::UTC),
            None => Self::read(LOCAL).unwrap_or(Self::UTC),
        }
    }

    /// The zone of the file at the path, or, where the path is a link that leads nowhere, such as to
    /// `zoneinfo/posix` on a system without one, of the zone the link names, as the JVM has it.
    fn read(path: &str) -> Option<Self> {
        match std::fs::read(path) {
            Ok(bytes) => read_tzif(&bytes),
            Err(_) => {
                let link = std::fs::read_link(path).ok()?;
                Self::named(&read_id(None, link.to_str())?)
            }
        }
    }

    pub fn named(name: &str) -> Option<Self> {
        if name.is_empty() {
            return Some(Self::UTC);
        }
        let path = if name.starts_with('/') {
            name.to_string()
        } else {
            format!("{DIRECTORY}/{name}")
        };
        let is_safe = !name.split('/').any(|part| part == "..");
        is_safe
            .then(|| std::fs::read(path).ok())
            .flatten()
            .and_then(|bytes| read_tzif(&bytes))
    }

    /// The zone Java has by the id, a name in the zone database or an offset such as `GMT+5:30`.
    /// For another text it takes the offset of the system's zone.
    pub fn from_java_id(id: &str) -> Option<Self> {
        if let Some(offset) = id.strip_prefix("GMT").filter(|rest| !rest.is_empty())
            && let Some(seconds) = parse_java_offset(offset)
        {
            return Some(Self {
                initial: seconds,
                ..Self::UTC
            });
        }
        let is_file_only = id.starts_with(['/', '.'])
            || id.starts_with("posix/")
            || id.starts_with("right/")
            || ["Factory", "ROC", "localtime", "posixrules"].contains(&id);
        (!is_file_only).then(|| Self::named(id)).flatten()
    }

    pub fn from_rule(rule: Rule) -> Self {
        Self {
            transitions: Vec::new(),
            initial: rule.standard,
            rule: Some(rule),
        }
    }

    pub fn is_utc(&self) -> bool {
        self.transitions.iter().all(|&(_, offset)| offset == 0)
            && self.initial == 0
            && self
                .rule
                .as_ref()
                .is_none_or(|rule| rule.standard == 0 && rule.daylight.is_none())
    }

    /// The offset east of UTC, in seconds, at a UTC second.
    pub fn offset(&self, utc: i64) -> i64 {
        let after = self.transitions.partition_point(|&(at, _)| at <= utc);
        match (after, &self.rule) {
            (count, Some(rule)) if count == self.transitions.len() => rule.offset(utc),
            (0, _) => self.initial,
            (count, _) => self.transitions[count - 1].1,
        }
    }
}

/// The seconds of `+h`, `+hh`, `+hmm`, `+hhmm`, `+h:mm` or `+hh:mm`, or of the same with `-`
/// (`TimeZone.parseCustomTimeZone`).
fn parse_java_offset(text: &str) -> Option<i64> {
    let (sign, digits) = match text.strip_prefix('-') {
        Some(digits) => (-1, digits),
        None => (1, text.strip_prefix('+')?),
    };
    let (hours, minutes) = match digits.split_once(':') {
        Some((hours, minutes)) if minutes.len() == 2 => (hours, minutes),
        Some(_) => return None,
        None if matches!(digits.len(), 3 | 4) => digits.split_at_checked(digits.len() - 2)?,
        None => (digits, "0"),
    };
    let is_number = |text: &str| !text.is_empty() && text.bytes().all(|b| b.is_ascii_digit());
    if hours.len() > 2 || !is_number(hours) || !is_number(minutes) {
        return None;
    }
    let (hours, minutes): (i64, i64) = (hours.parse().ok()?, minutes.parse().ok()?);
    (hours < 24 && minutes < 60).then_some(sign * (hours * 3600 + minutes * 60))
}

fn be_u32(bytes: &[u8], at: usize) -> Option<usize> {
    Some(u32::from_be_bytes(bytes.get(at..at + 4)?.try_into().ok()?) as usize)
}

fn be_i64(bytes: &[u8], at: usize) -> Option<i64> {
    Some(i64::from_be_bytes(bytes.get(at..at + 8)?.try_into().ok()?))
}

/// Reads a TZif file: its version 2 data with 64-bit times when it has them, and its footer.
pub fn read_tzif(bytes: &[u8]) -> Option<Zone> {
    let header = |at: usize| -> Option<[usize; 6]> {
        if bytes.get(at..at + 4)? != b"TZif" {
            return None;
        }
        let mut counts = [0; 6];
        for (index, count) in counts.iter_mut().enumerate() {
            *count = be_u32(bytes, at + 20 + index * 4)?;
        }
        Some(counts)
    };
    // isutcnt, isstdcnt, leapcnt, timecnt, typecnt, charcnt.
    let [utc, std, leap, times, types, chars] = header(0)?;
    let version = *bytes.get(4)?;
    let v1_size = times * 5 + types * 6 + chars + leap * 8 + std + utc;
    let (start, width) = if version >= b'2' {
        (44 + v1_size, 8)
    } else {
        (0, 4)
    };
    let [utc, std, leap, times, types, chars] = header(start)?;
    let data = start + 44;
    let indices = data + times * width;
    let records = indices + times;
    let offset_of = |index: usize| -> Option<i64> {
        let at = records + index * 6;
        Some(i64::from(i32::from_be_bytes(
            bytes.get(at..at + 4)?.try_into().ok()?,
        )))
    };
    let mut transitions = Vec::with_capacity(times);
    for index in 0..times {
        let at = data + index * width;
        let time = if width == 8 {
            be_i64(bytes, at)?
        } else {
            i64::from(i32::from_be_bytes(bytes.get(at..at + 4)?.try_into().ok()?))
        };
        transitions.push((time, offset_of(usize::from(*bytes.get(indices + index)?))?));
    }
    let end = records + types * 6 + chars + leap * (width + 4) + std + utc;
    let rule = (width == 8)
        .then(|| {
            let footer = bytes.get(end..)?.strip_prefix(b"\n")?;
            let text = std::str::from_utf8(footer.split(|&byte| byte == b'\n').next()?).ok()?;
            parse_rule(text)
        })
        .flatten();
    Some(Zone {
        transitions,
        initial: offset_of(0)?,
        rule,
    })
}

/// Parses a POSIX TZ rule; `None` for a text that isn't one.
pub fn parse_rule(text: &str) -> Option<Rule> {
    let mut rest = text;
    skip_name(&mut rest)?;
    let standard = -parse_time(&mut rest)?;
    if rest.is_empty() {
        return Some(Rule {
            standard,
            daylight: None,
        });
    }
    skip_name(&mut rest)?;
    let daylight = if rest.starts_with(',') || rest.is_empty() {
        standard + 3600
    } else {
        -parse_time(&mut rest)?
    };
    // Without dates, POSIX leaves them to the implementation; tzcode uses the US rules.
    let (start, end) = match rest.strip_prefix(',') {
        Some(dates) => {
            rest = dates;
            let start = parse_transition(&mut rest)?;
            rest = rest.strip_prefix(',')?;
            (start, parse_transition(&mut rest)?)
        }
        None => (
            Transition {
                day: Day::Month(3, 2, 0),
                time: 7200,
            },
            Transition {
                day: Day::Month(11, 1, 0),
                time: 7200,
            },
        ),
    };
    rest.is_empty().then_some(Rule {
        standard,
        daylight: Some((daylight, start, end)),
    })
}

fn skip_name(rest: &mut &str) -> Option<()> {
    let length = if let Some(quoted) = rest.strip_prefix('<') {
        quoted.find('>')? + 2
    } else {
        rest.find(|character: char| !character.is_ascii_alphabetic())
            .unwrap_or(rest.len())
    };
    (length >= 3).then(|| *rest = &rest[length..])
}

fn parse_number(rest: &mut &str) -> Option<i64> {
    let end = rest
        .find(|character: char| !character.is_ascii_digit())
        .unwrap_or(rest.len());
    let number = rest[..end].parse().ok()?;
    *rest = &rest[end..];
    Some(number)
}

fn parse_time(rest: &mut &str) -> Option<i64> {
    let sign = match rest.chars().next() {
        Some('-') => -1,
        _ => 1,
    };
    *rest = rest.trim_start_matches(['+', '-']);
    let mut seconds = parse_number(rest)? * 3600;
    for scale in [60, 1] {
        let Some(after) = rest.strip_prefix(':') else {
            break;
        };
        *rest = after;
        seconds += parse_number(rest)? * scale;
    }
    Some(sign * seconds)
}

fn parse_transition(rest: &mut &str) -> Option<Transition> {
    let day = if let Some(after) = rest.strip_prefix('J') {
        *rest = after;
        Day::Julian(parse_number(rest)?)
    } else if let Some(after) = rest.strip_prefix('M') {
        *rest = after;
        let month = parse_number(rest)?;
        *rest = rest.strip_prefix('.')?;
        let week = parse_number(rest)?;
        *rest = rest.strip_prefix('.')?;
        Day::Month(month, week, parse_number(rest)?)
    } else {
        Day::Zero(parse_number(rest)?)
    };
    let time = match rest.strip_prefix('/') {
        Some(after) => {
            *rest = after;
            parse_time(rest)?
        }
        None => 7200,
    };
    Some(Transition { day, time })
}

fn is_leap(year: i64) -> bool {
    year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)
}

/// The day counted from 1970-01-01 of a proleptic Gregorian date (Howard Hinnant's algorithm).
pub fn days_from_civil(year: i64, month: i64, day: i64) -> i64 {
    let year = if month <= 2 { year - 1 } else { year };
    let era = year.div_euclid(400);
    let year_of_era = year.rem_euclid(400);
    let day_of_year = (153 * (if month > 2 { month - 3 } else { month + 9 }) + 2) / 5 + day - 1;
    let day_of_era = year_of_era * 365 + year_of_era / 4 - year_of_era / 100 + day_of_year;
    era * 146_097 + day_of_era - 719_468
}

impl Transition {
    fn at(self, year: i64, offset: i64) -> i64 {
        let january = days_from_civil(year, 1, 1);
        let day = match self.day {
            Day::Julian(day) => january + day - 1 + i64::from(is_leap(year) && day >= 60),
            Day::Zero(day) => january + day,
            Day::Month(month, week, weekday) => {
                let first = days_from_civil(year, month, 1);
                let first_weekday = (first + 4).rem_euclid(7);
                let next_month = if month == 12 {
                    days_from_civil(year + 1, 1, 1)
                } else {
                    days_from_civil(year, month + 1, 1)
                };
                let mut day = first + (weekday - first_weekday).rem_euclid(7) + (week - 1) * 7;
                while day >= next_month {
                    day -= 7;
                }
                day
            }
        };
        day * 86_400 + self.time - offset
    }
}

impl Rule {
    fn offset(&self, utc: i64) -> i64 {
        let Some((daylight, start, end)) = self.daylight else {
            return self.standard;
        };
        let year = crate::time::civil_from_days((utc + self.standard).div_euclid(86_400)).0;
        let starts = start.at(year, self.standard);
        let ends = end.at(year, daylight);
        let is_daylight = if starts < ends {
            starts <= utc && utc < ends
        } else {
            utc < ends || starts <= utc
        };
        if is_daylight { daylight } else { self.standard }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn utc(year: i64, month: i64, day: i64, hour: i64) -> i64 {
        days_from_civil(year, month, day) * 86_400 + hour * 3600
    }

    // As java.util.TimeZone.getDefault().getID() printed with JDK 21.
    #[test]
    fn reads_the_id_as_the_jvm_does() {
        let link = Some("/usr/share/zoneinfo/posix/America/New_York");
        for (variable, id) in [
            (None, "America/New_York"),
            (Some(""), "America/New_York"),
            (Some(":UTC"), "UTC"),
            (Some("posix/UTC"), "UTC"),
        ] {
            assert_eq!(read_id(variable, link).as_deref(), Some(id), "{variable:?}");
        }
        assert_eq!(read_id(None, Some("/etc/zone")), None);
        assert_eq!(
            read_id(None, Some("/zoneinfo/a/zoneinfo/UTC")).as_deref(),
            Some("a/zoneinfo/UTC")
        );
    }

    // As java.util.TimeZone.getDefault().getID() printed with JDK 21 for each file copied to
    // /etc/localtime.
    #[cfg(unix)]
    #[test]
    fn names_a_copied_zone_file_by_the_one_it_is_like() {
        fn tzif(offset: i32, name: &str, rule: &str) -> Vec<u8> {
            let block = |version: u8| {
                let mut bytes = [b"TZif".as_slice(), &[version], &[0; 15]].concat();
                for count in [0, 0, 0, 0, 1, name.len() as u32 + 1] {
                    bytes.extend(count.to_be_bytes());
                }
                bytes.extend(offset.to_be_bytes());
                bytes.extend([0, 0]);
                bytes.extend(name.as_bytes());
                bytes.push(0);
                bytes
            };
            [&block(b'2'), &block(b'2'), format!("\n{rule}\n").as_bytes()].concat()
        }
        let directory =
            std::env::temp_dir().join(format!("tla-next-zoneinfo-{}", std::process::id()));
        let zones = directory.join("Etc");
        std::fs::create_dir_all(&zones).expect("a directory");
        let (utc, gmt) = (tzif(0, "UTC", "UTC0"), tzif(0, "GMT", "GMT0"));
        let (wet, tokyo) = (tzif(0, "WET", "WET0"), tzif(32_400, "JST", "JST-9"));
        assert_eq!(get_copied_id(&utc, &directory), Some("GMT"));
        std::fs::write(directory.join("UTC"), &utc).expect("a file");
        std::fs::write(directory.join("GMT"), &gmt).expect("a file");
        assert_eq!(get_copied_id(&utc, &directory), Some("UTC"));
        assert_eq!(get_copied_id(&gmt, &directory), Some("GMT"));
        assert_eq!(get_copied_id(b"", &directory), Some("GMT"));
        assert_eq!(get_copied_id(b"junk", &directory), Some("GMT"));
        std::fs::write(directory.join("localtime"), &wet).expect("a file");
        assert_eq!(get_copied_id(&wet, &directory), Some("GMT"));
        std::fs::write(zones.join("WET"), &wet).expect("a file");
        assert_eq!(get_copied_id(&wet, &directory), None);
        assert_eq!(get_copied_id(&tokyo, &directory), None);
        std::fs::remove_dir_all(directory).expect("a removed directory");
    }

    #[cfg(unix)]
    #[test]
    fn follows_a_chain_of_links_to_a_zone_file() {
        use std::os::unix::fs::symlink;
        let directory = std::env::temp_dir().join(format!("tla-next-links-{}", std::process::id()));
        let zones = directory.join("zoneinfo/America");
        std::fs::create_dir_all(&zones).expect("a directory");
        std::fs::write(zones.join("New_York"), "").expect("a file");
        symlink(zones.join("New_York"), directory.join("between")).expect("a link");
        symlink("between", directory.join("localtime")).expect("a link");
        assert_eq!(
            read_target_id(&directory.join("localtime")).as_deref(),
            Some("America/New_York")
        );
        assert_eq!(read_target_id(&directory.join("absent")), None);
        std::fs::remove_dir_all(directory).expect("a removed directory");
    }

    #[cfg(unix)]
    #[test]
    fn reads_the_zone_a_dangling_link_names() {
        if Zone::named("Asia/Tokyo").is_none() {
            return;
        }
        let path = std::env::temp_dir().join(format!("tla-next-dangling-{}", std::process::id()));
        std::os::unix::fs::symlink("/nowhere/zoneinfo/posix/Asia/Tokyo", &path).expect("a link");
        let zone = Zone::read(path.to_str().expect("a path"));
        std::fs::remove_file(path).expect("a removed link");
        assert_eq!(zone.map(|zone| zone.offset(1_794_371_200)), Some(32_400));
    }

    // As java.util.TimeZone.getDefault() gave for -Duser.timezone in UTC with JDK 21.
    #[test]
    fn reads_an_offset_as_java_does_and_no_path() {
        for (id, seconds) in [
            ("GMT+5", Some(18_000)),
            ("GMT+05:30", Some(19_800)),
            ("GMT-0530", Some(-19_800)),
            ("GMT+530", Some(19_800)),
            ("GMT+25", None),
            ("GMT+5:3", None),
            ("/usr/share/zoneinfo/UTC", None),
            ("right/UTC", None),
            ("localtime", None),
            ("Factory", None),
            ("ROC", None),
        ] {
            let zone = Zone::from_java_id(id);
            assert_eq!(zone.map(|zone| zone.offset(0)), seconds, "{id}");
        }
    }

    #[test]
    fn follows_northern_and_southern_rules() {
        let new_york = parse_rule("EST5EDT,M3.2.0,M11.1.0").expect("a rule");
        assert_eq!(new_york.offset(utc(2026, 1, 15, 12)), -5 * 3600);
        assert_eq!(new_york.offset(utc(2026, 7, 15, 12)), -4 * 3600);
        assert_eq!(new_york.offset(utc(2026, 3, 8, 7) - 1), -5 * 3600);
        assert_eq!(new_york.offset(utc(2026, 3, 8, 7)), -4 * 3600);
        assert_eq!(new_york.offset(utc(2026, 11, 1, 6) - 1), -4 * 3600);
        assert_eq!(new_york.offset(utc(2026, 11, 1, 6)), -5 * 3600);
        let sydney = parse_rule("AEST-10AEDT,M10.1.0,M4.1.0/3").expect("a rule");
        assert_eq!(sydney.offset(utc(2026, 1, 15, 0)), 11 * 3600);
        assert_eq!(sydney.offset(utc(2026, 6, 15, 0)), 10 * 3600);
        assert_eq!(sydney.offset(utc(2026, 12, 31, 20)), 11 * 3600);
    }

    #[test]
    fn reads_fixed_and_quoted_offsets() {
        assert_eq!(parse_rule("UTC0").map(|rule| rule.offset(0)), Some(0));
        assert_eq!(
            parse_rule("<+0530>-5:30").map(|rule| rule.offset(0)),
            Some(5 * 3600 + 1800)
        );
        assert_eq!(parse_rule("America/New_York"), None);
        assert_eq!(parse_rule("X5"), None);
    }

    #[test]
    fn reads_a_tzif_file_and_its_footer() {
        let mut bytes = b"TZif2".to_vec();
        bytes.resize(44, 0);
        bytes.extend(b"TZif2");
        bytes.resize(44 + 20, 0);
        for count in [0u32, 0, 0, 1, 2, 8] {
            bytes.extend(count.to_be_bytes());
        }
        bytes.extend(631_152_000i64.to_be_bytes());
        bytes.push(1);
        bytes.extend(0i32.to_be_bytes());
        bytes.extend([0, 0]);
        bytes.extend(3600i32.to_be_bytes());
        bytes.extend([0, 4]);
        bytes.extend(b"LMT\0ONE\0");
        bytes.extend(b"\nCET-1CEST,M3.5.0,M10.5.0/3\n");
        let zone = read_tzif(&bytes).expect("a zone");
        assert_eq!(zone.offset(0), 0);
        assert_eq!(zone.offset(631_152_000 - 1), 0);
        assert_eq!(zone.offset(utc(2026, 1, 1, 0)), 3600);
        assert_eq!(zone.offset(utc(2026, 7, 1, 0)), 7200);
    }
}
