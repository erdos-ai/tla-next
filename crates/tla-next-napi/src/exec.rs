//! `exec(binary, args, environment)`: replaces the process with the package's native binary, which
//! checks as this addon does but reads files itself and prints as it goes. It returns where that
//! can't be, and the CLI checks with the addon.

use std::ffi::{CString, c_char, c_int};
use std::path::Path;
use std::ptr::null;

unsafe extern "C" {
    fn execve(path: *const c_char, argv: *const *const c_char, envp: *const *const c_char)
    -> c_int;
    fn fcntl(descriptor: c_int, command: c_int, ...) -> c_int;
}

const F_GETFD: c_int = 1;
const F_SETFD: c_int = 2;
const F_GETFL: c_int = 3;
const FD_CLOEXEC: c_int = 1;
#[cfg(target_os = "macos")]
const O_NONBLOCK: c_int = 0x4;
#[cfg(not(target_os = "macos"))]
const O_NONBLOCK: c_int = 0o4000;

/// The dynamic loader the package's binary names.
#[cfg(all(target_os = "linux", target_env = "gnu", target_arch = "x86_64"))]
const LOADER: &str = "/lib64/ld-linux-x86-64.so.2";
#[cfg(all(target_os = "linux", target_env = "gnu", target_arch = "aarch64"))]
const LOADER: &str = "/lib/ld-linux-aarch64.so.1";
#[cfg(all(target_os = "linux", target_env = "musl", target_arch = "x86_64"))]
const LOADER: &str = "/lib/ld-musl-x86_64.so.1";
#[cfg(all(target_os = "linux", target_env = "musl", target_arch = "aarch64"))]
const LOADER: &str = "/lib/ld-musl-aarch64.so.1";

/// Whether the loader the binary names would start it as this process's loaded the addon: a
/// failure after `execve` can't be taken back. NixOS keeps its loader elsewhere, with one that only
/// prints an error in its place, and a Node of its own, such as conda's, can bring the libgcc_s
/// that the addon found, where the system has none.
#[cfg(target_os = "linux")]
fn is_loader_shared(maps: &str, loader: &Path) -> bool {
    let mapped = || {
        maps.lines()
            .filter_map(|line| line.find('/').map(|start| Path::new(&line[start..])))
    };
    mapped().any(|path| path == loader)
        && mapped()
            .filter(|path| {
                path.file_name()
                    .is_some_and(|name| name.to_string_lossy().starts_with("libgcc_s"))
            })
            .all(|path| {
                path.parent() == loader.parent() || path.parent() == Some(Path::new("/usr/lib"))
            })
}

#[cfg(target_os = "linux")]
fn can_start() -> bool {
    std::fs::canonicalize(LOADER).is_ok_and(|loader| {
        std::fs::read_to_string("/proc/self/maps")
            .is_ok_and(|maps| is_loader_shared(&maps, &loader))
    })
}

#[cfg(not(target_os = "linux"))]
fn can_start() -> bool {
    true
}

// The binary writes to a stream as if it blocks. Whoever made the stream may have left it not to,
// which only the addon's host handles.
fn is_blocking(descriptor: c_int) -> bool {
    let flags = unsafe { fcntl(descriptor, F_GETFL) };
    flags != -1 && flags & O_NONBLOCK == 0
}

/// Has the binary inherit what this process did, and returns each descriptor it changed with its
/// flags before. Node marks the descriptors it inherits to close as it starts another program, up
/// to the first past 15 that isn't open (`uv_disable_stdio_inheritance`), which leaves them looking
/// like those it opened itself. Bun marks only its own.
fn keep_descriptors() -> Vec<(c_int, c_int)> {
    let mut kept = Vec::new();
    if unsafe { fcntl(0, F_GETFD) } & FD_CLOEXEC == 0 {
        return kept;
    }
    let own = get_own_descriptors();
    for descriptor in 0.. {
        let flags = unsafe { fcntl(descriptor, F_GETFD) };
        if flags == -1 && descriptor > 15 {
            break;
        }
        if flags != -1 && flags & FD_CLOEXEC != 0 && !own.contains(&descriptor) {
            unsafe { fcntl(descriptor, F_SETFD, flags & !FD_CLOEXEC) };
            kept.push((descriptor, flags));
        }
    }
    kept
}

/// The descriptors past standard error that are the runtime's own by what they are: an event loop's,
/// and the pipes it holds both ends of. Elsewhere than on Linux, and for any other file it holds
/// open, the binary inherits them too, and leaves them alone.
#[cfg(target_os = "linux")]
fn get_own_descriptors() -> Vec<c_int> {
    let open: Vec<_> = std::fs::read_dir("/proc/self/fd")
        .into_iter()
        .flatten()
        .flatten()
        .filter_map(|entry| {
            let descriptor = entry.file_name().to_str()?.parse().ok()?;
            let target = std::fs::read_link(entry.path()).ok()?;
            let is_written = unsafe { fcntl(descriptor, F_GETFL) } & 1 != 0;
            Some((descriptor, target.to_str()?.to_owned(), is_written))
        })
        .collect();
    find_own(&open)
}

#[cfg(not(target_os = "linux"))]
fn get_own_descriptors() -> Vec<c_int> {
    Vec::new()
}

/// Those of the open descriptors, each with what it leads to and whether it writes there.
#[cfg(target_os = "linux")]
fn find_own(open: &[(c_int, String, bool)]) -> Vec<c_int> {
    open.iter()
        .filter(|(descriptor, target, is_written)| {
            *descriptor > 2
                && (target.starts_with("anon_inode:")
                    || target.starts_with("pipe:")
                        && open
                            .iter()
                            .any(|(_, other, writes)| other == target && writes != is_written))
        })
        .map(|&(descriptor, ..)| descriptor)
        .collect()
}

pub fn exec(binary: &str, args: Vec<String>, environment: Vec<String>) {
    let to_c = |texts: Vec<String>| {
        texts
            .into_iter()
            .map(CString::new)
            .collect::<Result<_, _>>()
    };
    let (Ok(path), Ok(args), Ok(environment)) =
        (CString::new(binary), to_c(args), to_c(environment))
    else {
        return;
    };
    let (args, environment): (Vec<CString>, Vec<CString>) = (args, environment);
    if !(0..3).all(is_blocking) || !can_start() {
        return;
    }
    let argv: Vec<_> = std::iter::once(&path)
        .chain(&args)
        .map(|text| text.as_ptr())
        .chain([null()])
        .collect();
    let envp: Vec<_> = environment
        .iter()
        .map(|text| text.as_ptr())
        .chain([null()])
        .collect();
    let kept = keep_descriptors();
    // SAFETY: each array ends in a null pointer, and its strings outlive the call.
    unsafe { execve(path.as_ptr(), argv.as_ptr(), envp.as_ptr()) };
    for (descriptor, flags) in kept {
        unsafe { fcntl(descriptor, F_SETFD, flags) };
    }
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;

    const LOADER_PATH: &str = "/usr/lib/x86_64-linux-gnu/ld-linux-x86-64.so.2";

    fn is_shared(files: &[&str]) -> bool {
        let maps: String = files
            .iter()
            .map(|file| format!("7f00-7f10 r--p 00000000 08:01 123    {file}\n"))
            .collect();
        is_loader_shared(&maps, Path::new(LOADER_PATH))
    }

    #[test]
    fn the_loader_this_binary_names_is_the_one_it_runs_with() {
        let executable = std::fs::read("/proc/self/exe").expect("this test");
        let loader = [LOADER.as_bytes(), b"\0"].concat();
        assert!(
            executable
                .windows(loader.len())
                .any(|bytes| bytes == loader)
        );
        assert!(can_start());
    }

    #[test]
    fn the_runtime_keeps_its_event_loop_and_pipes() {
        let open = [
            (0, "pipe:[1]", false),
            (1, "pipe:[2]", true),
            (3, "pipe:[2]", true),
            (4, "/tmp/file", false),
            (5, "anon_inode:[eventpoll]", true),
            (6, "pipe:[3]", false),
            (7, "pipe:[3]", true),
            (8, "pipe:[4]", false),
        ]
        .map(|(descriptor, target, is_written)| (descriptor, target.to_owned(), is_written));
        assert_eq!(find_own(&open), [5, 6, 7]);
    }

    #[test]
    fn a_process_with_another_loader_or_libgcc_keeps_the_addon() {
        let system = "/usr/lib/x86_64-linux-gnu/libgcc_s.so.1";
        assert!(is_shared(&["/usr/bin/node", LOADER_PATH, system]));
        assert!(is_shared(&[
            "[heap]",
            LOADER_PATH,
            "/usr/lib/libgcc_s.so.1"
        ]));
        assert!(!is_shared(&["/usr/bin/node", system]));
        assert!(!is_shared(&[
            "/nix/store/x-glibc/lib/ld-linux-x86-64.so.2",
            system
        ]));
        assert!(!is_shared(&[LOADER_PATH, "/opt/conda/lib/libgcc_s.so.1"]));
    }
}
