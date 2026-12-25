use std::time::{SystemTime, UNIX_EPOCH};

use crate::zone::Zone;

pub fn format_duration(milliseconds: u128) -> String {
    let seconds = milliseconds / 1000 % 60;
    let minutes = milliseconds / 60_000 % 60;
    let hours = milliseconds / 3_600_000;
    if milliseconds > 86_400_000 {
        format!("{}d {:02}h", hours / 24, hours % 24)
    } else if milliseconds > 3_600_000 {
        format!("{:02}h {minutes:02}min", hours % 24)
    } else if milliseconds > 60_000 {
        format!("{minutes:02}min {seconds:02}s")
    } else {
        format!("{seconds:02}s")
    }
}

pub fn format_date(time: SystemTime, zone: &Zone) -> String {
    let utc = time
        .duration_since(UNIX_EPOCH)
        .map_or(0, |duration| duration.as_secs() as i64);
    let seconds = utc + zone.offset(utc);
    let (days, second) = (seconds.div_euclid(86_400), seconds.rem_euclid(86_400));
    let (year, month, day) = civil_from_days(days);
    format!(
        "{year:04}-{month:02}-{day:02} {:02}:{:02}:{:02}",
        second / 3600,
        second / 60 % 60,
        second % 60
    )
}

/// Formats the local timestamp using TLC's metadir pattern, `yy-MM-dd-HH-mm-ss.SSS`.
pub fn format_metadir_date(time: SystemTime, zone: &Zone) -> String {
    let since = time.duration_since(UNIX_EPOCH).unwrap_or_default();
    let utc = since.as_secs() as i64;
    let seconds = utc + zone.offset(utc);
    let (days, second) = (seconds.div_euclid(86_400), seconds.rem_euclid(86_400));
    let (year, month, day) = civil_from_days(days);
    format!(
        "{:02}-{month:02}-{day:02}-{:02}-{:02}-{:02}.{:03}",
        year.rem_euclid(100),
        second / 3600,
        second / 60 % 60,
        second % 60,
        since.subsec_millis()
    )
}

/// The time as `java.util.logging.SimpleFormatter` writes it in the zone
/// (`%1$tb %1$td, %1$tY %1$tl:%1$tM:%1$tS %1$Tp`): `Dec 01, 2026 4:44:37 AM`.
pub fn format_logged_date(time: SystemTime, zone: &Zone) -> String {
    const MONTHS: [&str; 12] = [
        "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
    ];
    let utc = time
        .duration_since(UNIX_EPOCH)
        .map_or(0, |duration| duration.as_secs() as i64);
    let seconds = utc + zone.offset(utc);
    let (days, second) = (seconds.div_euclid(86_400), seconds.rem_euclid(86_400));
    let (year, month, day) = civil_from_days(days);
    let hour = second / 3600;
    format!(
        "{} {day:02}, {year} {}:{:02}:{:02} {}",
        MONTHS[(month - 1) as usize],
        (hour + 11) % 12 + 1,
        second / 60 % 60,
        second % 60,
        if hour < 12 { "AM" } else { "PM" }
    )
}

pub fn zone_date(time: SystemTime, id: &str) -> Option<String> {
    let (offset, name) = match id {
        "UTC" | "Etc/UTC" | "Etc/UCT" | "UCT" | "Universal" | "Zulu" | "Etc/Universal"
        | "Etc/Zulu" => (0, "UTC"),
        "GMT" | "Etc/GMT" | "GMT0" | "Greenwich" | "Etc/GMT0" | "Etc/Greenwich" => (0, "GMT"),
        id if id.starts_with("Etc/GMT") => {
            let hours: i32 = id.strip_prefix("Etc/GMT")?.parse().ok()?;
            if !(-14..=12).contains(&hours) || id != format!("Etc/GMT{hours:+}") {
                return None;
            }
            let offset = -i64::from(hours) * 3600;
            let name = if hours == 0 {
                "GMT".to_owned()
            } else {
                format!("GMT{:+03}:00", -hours)
            };
            return Some(format_java_date(time, offset, &name));
        }
        _ => {
            let seconds = time.duration_since(UNIX_EPOCH).ok()?.as_secs() as i64;
            let offset = Zone::named(id)?.offset(seconds);
            let name = match (id, offset) {
                ("America/Los_Angeles" | "US/Pacific", -28800) => "PST",
                ("America/Los_Angeles" | "US/Pacific", -25200) => "PDT",
                ("America/Denver" | "US/Mountain", -25200) => "MST",
                ("America/Denver" | "US/Mountain", -21600) => "MDT",
                ("America/Chicago" | "US/Central", -21600) => "CST",
                ("America/Chicago" | "US/Central", -18000) => "CDT",
                ("America/New_York" | "US/Eastern", -18000) => "EST",
                ("America/New_York" | "US/Eastern", -14400) => "EDT",
                ("Europe/London", 0) => "GMT",
                ("Europe/London", 3600) => "BST",
                ("Europe/Berlin" | "Europe/Paris", 3600) => "CET",
                ("Europe/Berlin" | "Europe/Paris", 7200) => "CEST",
                ("Asia/Kathmandu" | "Asia/Katmandu", 20700) => "NPT",
                ("Asia/Kolkata" | "Asia/Calcutta", 19800) => "IST",
                ("Asia/Tokyo", 32400) => "JST",
                ("Australia/Sydney", 36000) => "AEST",
                ("Australia/Sydney", 39600) => "AEDT",
                ("Pacific/Auckland", 43200) => "NZST",
                ("Pacific/Auckland", 46800) => "NZDT",
                _ => return None,
            };
            (offset, name)
        }
    };
    Some(format_java_date(time, offset, name))
}

pub fn format_java_date(time: SystemTime, offset: i64, name: &str) -> String {
    const WEEKDAYS: [&str; 7] = ["Thu", "Fri", "Sat", "Sun", "Mon", "Tue", "Wed"];
    const MONTHS: [&str; 12] = [
        "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
    ];
    let seconds = time
        .duration_since(UNIX_EPOCH)
        .map_or(0, |duration| duration.as_secs() as i64)
        + offset;
    let (days, second) = (seconds.div_euclid(86_400), seconds.rem_euclid(86_400));
    let (year, month, day) = civil_from_days(days);
    format!(
        "{} {} {day:02} {:02}:{:02}:{:02} {name} {year}",
        WEEKDAYS[days.rem_euclid(7) as usize],
        MONTHS[(month - 1) as usize],
        second / 3600,
        second / 60 % 60,
        second % 60
    )
}

/// The proleptic Gregorian date of a day counted from 1970-01-01 (Howard Hinnant's algorithm).
pub fn civil_from_days(days: i64) -> (i64, i64, i64) {
    let shifted = days + 719_468;
    let era = shifted.div_euclid(146_097);
    let day_of_era = shifted.rem_euclid(146_097);
    let year_of_era =
        (day_of_era - day_of_era / 1460 + day_of_era / 36_524 - day_of_era / 146_096) / 365;
    let day_of_year = day_of_era - (365 * year_of_era + year_of_era / 4 - year_of_era / 100);
    let month_index = (5 * day_of_year + 2) / 153;
    let day = day_of_year - (153 * month_index + 2) / 5 + 1;
    let month = if month_index < 10 {
        month_index + 3
    } else {
        month_index - 9
    };
    let year = year_of_era + era * 400 + i64::from(month <= 2);
    (year, month, day)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::zone::parse_rule;
    use std::time::Duration;

    #[test]
    fn formats_a_date_as_java_in_utc() {
        let time = UNIX_EPOCH + Duration::from_secs(1_794_362_816);
        assert_eq!(
            format_java_date(time, 0, "UTC"),
            "Wed Nov 11 02:06:56 UTC 2026"
        );
    }

    #[test]
    fn formats_java_dates_in_fixed_offset_zones() {
        let time = UNIX_EPOCH + Duration::from_secs(1_794_362_816);
        assert_eq!(
            zone_date(time, "Etc/GMT+5").as_deref(),
            Some("Tue Nov 10 21:06:56 GMT-05:00 2026")
        );
    }

    // As java.util.Date printed the time in each zone under JDK 21.
    #[test]
    fn uses_javas_names_for_utc_and_gmt() {
        let time = UNIX_EPOCH + Duration::from_secs(1_794_362_816);
        for (name, ids) in [
            (
                "UTC",
                &[
                    "UTC",
                    "Etc/UTC",
                    "Zulu",
                    "Etc/Zulu",
                    "Universal",
                    "Etc/Universal",
                ][..],
            ),
            (
                "GMT",
                &[
                    "GMT",
                    "Etc/GMT",
                    "GMT0",
                    "Etc/GMT0",
                    "Greenwich",
                    "Etc/Greenwich",
                ][..],
            ),
        ] {
            for id in ids {
                assert_eq!(
                    zone_date(time, id),
                    Some(format!("Wed Nov 11 02:06:56 {name} 2026")),
                    "{id}"
                );
            }
        }
    }

    #[test]
    fn uses_java_short_names_for_named_zones() {
        for (seconds, id, expected) in [
            (
                1_794_362_816,
                "America/Chicago",
                "Tue Nov 10 20:06:56 CST 2026",
            ),
            (
                1_783_810_016,
                "America/Chicago",
                "Sat Jul 11 17:46:56 CDT 2026",
            ),
            (
                1_783_810_016,
                "Asia/Kathmandu",
                "Sun Jul 12 04:31:56 NPT 2026",
            ),
        ] {
            if Zone::named(id).is_some() {
                assert_eq!(
                    zone_date(UNIX_EPOCH + Duration::from_secs(seconds), id).as_deref(),
                    Some(expected)
                );
            }
        }
    }

    #[test]
    fn formats_durations_in_two_units() {
        assert_eq!(format_duration(88), "00s");
        assert_eq!(format_duration(5_000), "05s");
        assert_eq!(format_duration(60_000), "00s");
        assert_eq!(format_duration(125_000), "02min 05s");
        assert_eq!(format_duration(3_720_000), "01h 02min");
        assert_eq!(format_duration(90_000_000), "1d 01h");
    }

    #[test]
    fn formats_dates_in_utc() {
        let at = |seconds| UNIX_EPOCH + Duration::from_secs(seconds);
        assert_eq!(format_date(at(0), &Zone::UTC), "1970-01-01 00:00:00");
        assert_eq!(
            format_date(at(1_794_191_943), &Zone::UTC),
            "2026-11-09 02:39:03"
        );
        assert_eq!(
            format_date(at(951_782_400), &Zone::UTC),
            "2000-02-29 00:00:00"
        );
    }

    #[test]
    fn formats_dates_in_a_zone() {
        let zone = |rule| Zone::from_rule(parse_rule(rule).expect("a rule"));
        let at = UNIX_EPOCH + Duration::from_secs(1_794_191_943);
        assert_eq!(
            format_date(at, &zone("EST5EDT,M3.2.0,M11.1.0")),
            "2026-11-08 21:39:03"
        );
        assert_eq!(
            format_date(at, &zone("<+0530>-5:30")),
            "2026-11-09 08:09:03"
        );
    }
}
