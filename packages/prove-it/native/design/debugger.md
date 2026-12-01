# The debugger (`-debugger`)

TLC's `-debugger [port=N][,nosuspend][,nohalt]` serves the Debug Adapter Protocol (DAP) on a TCP
socket, and the TLA+ extension of VS Code attaches to it to halt the check at breakpoints and
look at its state (`tlc2.debug.TLCDebugger`, `AttachingDebugger`, over lsp4j). The binary
still declines `-debugger` (`UNMODELLED` in `prove-it-check/src/args.rs`): the protocol is
native, the engine's frames are not yet.

## What `tla-dap` does

`crates/tla-dap` is the server, with no dependency on the engine:

- `wire`: the base protocol, a `Content-Length` header and a JSON body.
- `server`: listens on every address at the port, as `new ServerSocket(port)`, and prints
  `Debugger is listening on 0.0.0.0/0.0.0.0:<port>`, the line the extension waits for, each time
  it waits for a front end; it serves one front end at a time and listens again when it goes.
- `debugger`: the requests TLC answers, with what TLC answers. `initialize` reports
  `TLCDebugger.initialize`'s capabilities and exception filters (the multi-worker warning
  filter first under more than one worker, the violations filter only in a simulation, as
  `Mode.MC_DEBUG` drops it); `launch` sends `initialized`, what was printed before the front
  end came, the multi-worker warning and a `stopped` event with reason `""`;
  `setBreakpoints` keys breakpoints by the source's name without `.tla` and marks one verified
  where an expression of the module begins and ends on its line; `threads` is the one thread 0,
  `worker`; `stackTrace` is empty unless the checking thread is halted; `continue`, `next`,
  `stepIn` and `stepOut` resume it; `disconnect` clears the breakpoints and lets the check run
  on; `terminate` stops it.
- `parse_argument`: `-debugger`'s argument as `TLC.handleParameters` reads it.

The checking thread calls `push_frame` and `pop_frame` around what it evaluates, and
`push_violation` where an invariant fails or evaluation throws; a frame carries its location,
name, scopes and variables already rendered, so the server never reads a value.

Frame and variable ids are numbered from 1 at each halt; TLC draws them at random
(`TLCStackFrame`'s `rnd`), so no front end depends on them.

## The search's states

With `Settings::is_debugged`, the search hands each state it finds to `Reporter::debug_state`:
an initial state as it visits it, a successor before it checks it. The CLI's relay passes it to
`prove-it-check`'s `debug::Session`, which shows it as a frame named `Init` or `Next` at that
definition's location, its variables in `Context` and the state before it in `Trace`, so a
breakpoint on Init's or Next's line halts at each state. Under `PROVE_IT_DEBUGGER=1`, `-debugger`
sets both: it places Init and NEXT where the front end's description puts their bodies
(`initial_action`, `next_action`), and declines a SPECIFICATION's next-state relation, a
simulation, more than one worker, a host other than the file system and a port past 65535.
Without the variable it declines as before, until a Parity recording of TLC's output under
`-debugger` holds: the listening line can print before TLC's banner, and the binary doesn't
yet send its output to the front end.

## What is left

- The engine calls the hooks: the compiled engine has no expression tree at run time, so a frame
  per expression (`DebugTool`) needs the compiler to keep each step's SANY location, and an
  evaluation mode that reports them. Init and Next frames (`TLCInitStatesStackFrame`,
  `TLCNextStatesStackFrame`) and their `Context`, `Constants` and `Trace` scopes come first.
- Values as TLC's variables view shows them (`DebugTLCVariable`): names, `type` strings,
  nested children of records, functions, sequences and sets.
- `evaluate` in a frame (REPL, watch, hover over `tlaplus://` links), conditional and hit
  breakpoints, the Spec and Unsatisfied exception filters, `stepBack`, `reverseContinue` and
  `gotoState` in a simulation.
- stdin piped from the debug console, and TLC's output sent as `output` events once wired into
  the binary's printing.
- Accepting `-debugger` on the command line, which also implies `-workers 1`.
