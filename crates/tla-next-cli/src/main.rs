mod allocator;
mod pages;

use tla_next_check::{Outcome, Output, RUN_STACK_BYTES, SystemHost, stream};

use std::io::Write as _;

#[global_allocator]
static ALLOCATOR: allocator::Allocator = allocator::Allocator;

fn main() {
    let args: Vec<String> = std::env::args_os()
        .skip(1)
        .map(|arg| arg.to_string_lossy().into_owned())
        .collect();
    let description = std::env::var(SystemHost::DESCRIPTION_VARIABLE).ok();
    if description.is_some() {
        // SAFETY: the process has one thread. The spec and what it runs read the environment, so
        // the variable goes.
        unsafe { std::env::remove_var(SystemHost::DESCRIPTION_VARIABLE) };
    }
    tla_next_check::flush_held_on_interrupt();
    let status = std::thread::Builder::new()
        .stack_size(RUN_STACK_BYTES)
        .spawn(move || {
            let (mut out, mut err) = (stream::stdout(), stream::stderr());
            let host = SystemHost::new(pages::LARGE_REGION_ADVICE);
            let host = match description {
                Some(description) => host.described(&description),
                None => host,
            };
            tla_next_check::run(
                &args,
                &mut Output {
                    out: &mut out,
                    err: &mut err,
                    host: &host,
                    outcome: Outcome::default(),
                },
            )
        })
        .expect("a thread for the run")
        .join();
    let _ = stream::stdout().flush();
    let _ = stream::stderr().flush();
    std::process::exit(status.unwrap_or_else(|panic| std::panic::resume_unwind(panic)));
}
