# CLI Reference

`tla-next` accepts the command-line interfaces of TLC, SANY, `tlapm`, PlusCal (`pcal.trans`), TLATeX (`tla2tex.TLA`), TLC's REPL, the DAP debugger, and distributed TLC. It prints the same output and exits with the same status codes as the upstream tools.

```shell
tla-next <Spec.tla|Spec.cfg|glob>... [TLC options]
tla-next tlapm [tlapm options] <Module.tla|glob>...
tla-next [<JVM option>]... tlc2.TLC <TLC option>... <Spec>
tla-next [<JVM option>]... tlc2.REPL [expression]
tla-next [<JVM option>]... tla2sany.SANY [SANY options] <Module.tla>...
tla-next [<JVM option>]... tla2sany.xml.XMLExporter [options] <Module.tla>
tla-next [<JVM option>]... pcal.trans [PlusCal options] <Module.tla>
tla-next [<JVM option>]... tla2tex.TLA <Module.tla>
tla-next [<JVM option>]... tlc2.tool.distributed.TLCServer <option>... <Spec>
tla-next [<JVM option>]... tlc2.tool.distributed.TLCWorker <host>
tla-next [<JVM option>]... tlc2.tool.distributed.fp.DistributedFPSet <host>
```

---

## Model Checking (`tlc2.TLC` / default mode)

Passing a `.tla` module, `.cfg` file, or glob runs TLC model checking directly:

```shell
tla-next Spec.tla
tla-next -config Custom.cfg -workers auto Spec.tla
tla-next -deadlock -continue -dumpTrace json trace.json Spec.tla
tla-next -simulate num=1000 -depth 50 Spec.tla
tla-next -dfid 10 Spec.tla
```

Commonly used TLC flags supported natively:

| Flag | Description |
| --- | --- |
| `-config <Spec.cfg>` | Configuration file (defaults to `<Spec>.cfg`) |
| `-workers <N\|auto>` | Number of worker threads (`auto` uses all logical cores) |
| `-deadlock` | Disable deadlock checking |
| `-continue` | Continue checking after finding an invariant/property violation |
| `-depth <N>` | Maximum trace depth for `-simulate` random simulation (ignored during BFS) |
| `-dfid <N>` | Run depth-first iterative deepening starting at initial depth `N` |
| `-simulate [options]` | Random behavior simulation (`num=`, `file=`, `stats=`) |
| `-lncheck <final\|default>` | Liveness checking schedule |
| `-fp <index>` | Fingerprint polynomial index |
| `-seed <num>` | Random seed |
| `-coverage <minutes>` | Print action/expression coverage statistics |
| `-dump [<format>] <file>` | Dump reachable state graph (`dot`, `tlc`, etc.) |
| `-dumpTrace <format> <file>` | Write counterexample trace (`json`, `tlc`, `tla`, `dot`) |
| `-loadTrace <format> <file>` | Replay a recorded trace file |
| `-checkpoint <minutes>` / `-recover <id>` | Checkpoint creation and recovery |
| `-metadir <dir>` | Metadata directory |
| `-generateSpecTE` / `-noGenerateSpecTE` | Control trace-exploration spec generation |
| `-tool` | Emit TLC Toolbox `@!@!@STARTMSG` protocol markers |
| `-terse` / `-nowarning` / `-cleanup` | Output and cleanup controls |
| `-difftrace` | Print only changed variables between trace states |
| `-gzip` | Compress trace/state dumps |
| `-debugger [options]` | Start the Debug Adapter Protocol (DAP) debugger (`nosuspend`, `nohalt`, `port=<N>`) |

### JVM-Style Launch Options

`tla-next` also understands Java invocation flags so existing scripts and IDE integrations work as drop-in replacements:

- `-cp <path>` / `-classpath <path>` / `--class-path <path>` — adds directories or `.jar` module archives (such as `CommunityModules.jar`) to module search.
- `-DTLA-Library=<paths>` — appends extra TLA+ library directories.
- `-Djava.io.tmpdir=<dir>` — overrides temporary directory location.
- `-Dtla-next.tlc=1.7.4` (also accepts `-Dtla-ts.tlc=1.7.4`) — selects TLC 1.7.4 compatibility mode where applicable.

---

## SANY (`tla2sany.SANY` & `XMLExporter`)

```shell
tla-next tla2sany.SANY Module.tla
tla-next tla2sany.SANY -error-codes -suppressMessages 4000 Module.tla
tla-next tla2sany.xml.XMLExporter -o Module.tla
```

- `-s`: syntax check only (skip semantic analysis and level checking)
- `-l`: skip level checking
- `-d [command]`: semantic graph explorer (`cst`, `dot`, `mt`, `mt*`)
- `-error-codes`: exit `2` on parse errors, `4` on semantic/level errors
- `-suppressMessages <codes>` / `-messagesAsErrors <codes>`: control diagnostic severity
- `XMLExporter`:
  - `-I <dir>`: add module search directory
  - `-o`: offline mode (skip XML schema validation)
  - `-t`: terse (omit tabs and newlines from XML output)
  - `-r`: restrict mode (include only declarations and definitions of the specified module, excluding extended or instantiated modules)
  - `-u`: uncomment (extract content from boxed and single-line `\*` pre-comments)

---

## TLC REPL (`tlc2.REPL`)

```shell
tla-next tlc2.REPL "1 + 2"
tla-next tlc2.REPL
```

Evaluates a single TLA+ expression passed as an argument or runs TLC's interactive expression REPL.

---

## Proof Checking (`tla-next tlapm`)

```shell
tla-next tlapm Module.tla
tla-next tlapm --threads 4 --summary Module.tla
tla-next tlapm --strict --cache-dir .tlacache Module.tla
```

All built-in provers (Zenon, Isabelle/TLA+, native SMT, and LS4 PTL) run in-process with zero external solver binaries. Key options:

| Flag | Description |
| --- | --- |
| `--threads <N>` | Parallel proof obligation workers |
| `--summary` | Print theorem summary without running backends |
| `--strict` | Exit non-zero on incomplete proofs, empty targets, or failed obligations |
| `-N` / `--noproving` | Generate obligations / report cached fingerprints without proving |
| `-C` | Check proofs with the built-in Isabelle/TLA+ kernel |
| `-k` | Keep going after backend failures |
| `-I <dir>` / `--module-jar <jar>` | Add module search paths or `.jar` archives |
| `--method <meth>` / `--solver <solver>` / `--smt-logic <logic>` | Override proof method or SMT settings |
| `--line <N>` / `--toolbox <start> <end>` | Prove obligations in a specific line range |
| `--cache-dir <dir>` / `--nofp` / `--cleanfp` / `--safefp` | Control `.tlacache` fingerprint persistence |

See [docs/prover.md](prover.md) for backend details.

---

## PlusCal (`pcal.trans`)

```shell
tla-next pcal.trans Algorithm.tla
tla-next pcal.trans -wf -termination -nocfg Algorithm.tla
```

Supports `-wf`, `-sf`, `-wfNext`, `-nof`, `-termination`, `-nocfg`, `-label`, `-reportLabels`, `-labelRoot <name>`, `-lineWidth <N>`, `-noold`, `-unixEOL`, and `-version <N>`. See [docs/design/pluscal-rules.md](design/pluscal-rules.md) for translation internals.

---

## TLATeX (`tla2tex.TLA`)

```shell
tla-next tla2tex.TLA Module.tla
```

Translates TLA+ modules and comments into LaTeX matching upstream `tla2tex.TLA`.

---

## Distributed Checking

`tla-next` implements TLC's distributed coordinator, worker, and distributed fingerprint set protocols:

```shell
tla-next tlc2.tool.distributed.TLCServer Spec.tla
tla-next tlc2.tool.distributed.TLCWorker <host>
tla-next tlc2.tool.distributed.fp.DistributedFPSet <host>
```

See [docs/design/distributed.md](design/distributed.md) for protocol and architecture details.

---

## Decline Contract & Environment Variables

When a specification relies on JVM-only behavior that cannot be faithfully reproduced without a JVM (such as custom Java `@TLAPlusOperator` bytecode, JVM stack-overflow depth, or wall-clock `TLCGet("duration")`), `tla-next` prints:

```text
tla-next: not native yet: <reason>
```

to stderr, restores any partial output files, and exits with status `1`.

### Runtime Environment Variables

| Variable | Purpose |
| --- | --- |
| `TLA_NEXT_ENGINE_ADDON` | Explicit path to `tla-next-engine.node` (overrides platform package resolution), which the npm CLI then checks with in-process instead of running the platform package's native binary |
| `TLA_NEXT_ENGINE_WASM` | Explicit path to `tla-next-engine.wasm` (forces WebAssembly engine) |
| `TLA_NEXT_WORKERS` | Override worker count for the native engine |
| `TLA_NEXT_SHARED_LEVEL` | Minimum BFS level width before work sharing across threads |
| `TLA_NEXT_SPILL_AT` | Distinct-state count threshold before spilling to disk |
| `TLAPM_CACHE_DIR` | Default directory for `tlapm` fingerprint caches (default `.tlacache`) |
