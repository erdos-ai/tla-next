# The debugger (`-debugger`)

Run `prove-it -debugger Counter.tla` and attach a TLA+ debugger client to port 4712. TLC's
optional argument accepts `port=N`, `nosuspend` and `nohalt`, separated by commas. For
example, `prove-it -debugger port=5000,nosuspend Counter.tla` starts checking immediately.
By default the first evaluation waits for a client, and a violation or evaluation error halts
the checking thread. `nohalt` disables those exception stops by default. The listener
prints its actual port on stdout, including when given `port=0`.

## Evaluation and the protocol

The reference implementations are `tlc2.tool.impl.DebugTool`, `tlc2.debug.TLCDebugger` and
`tlc2.debug.AttachingDebugger` at the repository's pinned TLC revision.

- The engine compiler instruments a debugged expression with its IR node and the bindings
  visible there. The evaluator enters the frame before running the expression and leaves it
  after evaluation. The checker supplies the states on the path to a violation.
- `prove-it-check/src/debug.rs` connects those events to the adapter. Source positions come
  from the front end. The selected frame supplies the unprimed and primed state and local
  bindings for inspection and evaluation. Watch and REPL expressions can call operators
  declared by an enclosing `LET`. The Constants scope includes pure constant definitions
  even when the checked model never references them.
- `crates/tla-dap` serves Content-Length-framed DAP messages over TCP. Its checking thread
  waits at a stop while the client asks for stack frames, scopes, variables or expression
  values. `continue` resumes until another breakpoint or violation. `stepIn`, `next` and
  `stepOut` track the evaluation stack, including frames being exited.
- Each client replaces the breakpoints for one module with `setBreakpoints`. A source line
  is verified against the module's expression locations. A conditional breakpoint evaluates
  its predicate in that frame. A hit condition on a state frame compares its trace level.
  The adapter clears breakpoints and releases the checking thread when the client disconnects.
- `threads` reports thread 0, `worker`. Frame and variable references belong to a stop.
  Expand a nonzero `variablesReference` to inspect the members of a compound TLA+ value.
- The Spec exception filter stops after state generation. The Unsatisfied filter stops when
  an action predicate fails. The client can supply a TLA+ condition for each filter.
- `stepBack` evaluates the frame below the current one again, and `reverseContinue`
  evaluates the whole action or checked predicate again. The adapter declines reversing
  outside an action or a checked predicate, from a frame being exited, an unsatisfied action,
  a generated state, a violation or an evaluation error, where TLC loses track of its stack.
- In simulation, `tlaplus/gotoState` continues from a selected initial state or successor, or
  truncates the behavior at a selected trace state. Model checking declines it.
- The debug console evaluates `repl` expressions in the selected frame, like watch
  expressions. TLC does not forward the console to the checker's standard input.
- The CLI forwards checker output as DAP `output` events. A newly attached client receives
  the output buffered since the listener started.

The native CLI integration tests in `crates/prove-it-cli/tests` launch the executable and
exchange DAP messages over a TCP socket.

## Remaining upstream features

The TCP listener requires a file-system host.
