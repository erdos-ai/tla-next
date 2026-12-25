mod allocator;
mod pages;

use tla_next_check::{Outcome, Output, RUN_STACK_BYTES, SystemHost};

#[global_allocator]
static ALLOCATOR: allocator::Allocator = allocator::Allocator;

fn main() {
    let args: Vec<String> = std::env::args_os()
        .skip(1)
        .map(|arg| arg.to_string_lossy().into_owned())
        .collect();
    tla_next_check::flush_held_on_interrupt();
    let status = std::thread::Builder::new()
        .stack_size(RUN_STACK_BYTES)
        .spawn(move || {
            let (mut out, mut err) = (std::io::stdout(), std::io::stderr());
            tla_next_check::run(
                &args,
                &mut Output {
                    out: &mut out,
                    err: &mut err,
                    host: &SystemHost::new(pages::LARGE_REGION_ADVICE),
                    outcome: Outcome::default(),
                },
            )
        })
        .expect("a thread for the run")
        .join()
        .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
    std::process::exit(status);
}
