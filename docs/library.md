# JavaScript, TypeScript & WebAssembly API

The `tla-next` npm package exposes an async, typed API backed by the native Rust engine (N-API addon on Node/Bun, WebAssembly in the browser and fallback hosts) with zero runtime npm dependencies.

```shell
bun add tla-next
# or
npm install tla-next
```

---

## Exports

```ts
import {
  check,
  prove,
  parseModule,
  parseConfig,
  // Error classes
  TlaError,
  TlaSyntaxError,
  TlaConfigError,
  TlaEvaluationError,
  TlaUnsupportedError,
  EngineUnavailableError,
  WebAssemblyStackError,
} from "tla-next";
```

---

## `check(options: CheckOptions): Promise<CheckResult>`

Runs the native model checker in-process and returns structured results, traces, and search statistics.

```ts
import { check } from "tla-next";

const result = await check({
  source: `---- MODULE Counter ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Small == x < 3
====`,
  config: "INIT Init\nNEXT Next\nINVARIANT Small",
  workers: 4,
  onPrint: (line) => console.log("Print:", line),
  onProgress: (event) => {
    if (event.kind === "progress") {
      console.log("Distinct:", event.statistics.distinctStates);
    }
  },
});
```

### `CheckOptions`

| Option | Type | Description |
| --- | --- | --- |
| `source` | `string` | Root TLA+ module source |
| `config` | `string \| ModelConfig` | `.cfg` text or parsed `ModelConfig` object |
| `loadModule` | `(name: string) => string \| undefined` | Resolver for `EXTENDS` / `INSTANCE` modules |
| `loadClass` | `(name: string) => Uint8Array \| undefined` | Resolver for Java module override `.class` files |
| `readFile` / `writeFile` | callbacks | Virtual filesystem hooks for `IOUtils` / `Json` / dumps |
| `onPrint` | `(line: string) => void` | Receives spec `Print`/`PrintT` lines in order after the check completes |
| `onProgress` | `(progress: CheckProgress) => void` | Receives search phase, warning, and violation events |
| `workers` | `number` | Number of worker threads |
| `seed` | `bigint` | Random seed |
| `livenessCheck` | `"default" \| "final"` | Liveness checking mode |
| `dump` | `{ path: string; dot?: boolean }` | State dump destination |
| `systemProperties` | `ReadonlyMap<string, string>` | Emulated JVM `-D` properties |
| `isTool` / `isContinued` / `isTraceRecorded` / `isWarningEnabled` / `isSanyReported` | `boolean` | TLC mode flags |

> **Callback ordering note:** `onPrint` and `onProgress` receive events in TLC's order once the check ends rather than streaming mid-search. Prints emitted while TLC rebuilds a counterexample trace are excluded from `onPrint`.

### `CheckResult` & `PlainValue`

```ts
interface CheckResult {
  status:
    | "success"
    | "assumption-violation"
    | "invariant-violation"
    | "property-violation"
    | "liveness-violation"
    | "postcondition-violation"
    | "deadlock"
    | "error";
  violations: Violation[];
  generatedStates: number;
  distinctStates: number;
  queuedStates: number;
  depth: number;
}

interface Violation {
  code: number;       // TLC message code
  headline: string;   // TLC violation headline
  states: TraceStep[];
  loopStart?: number; // 1-based lasso loop index for liveness violations
}

interface TraceStep {
  label: string;
  variables: Record<string, { text: string; value: PlainValue | null }>;
}
```

Each trace variable provides both `text` (exact TLC formatting) and `value` (structured `PlainValue` data):

| TLA+ value | `PlainValue` representation |
| --- | --- |
| Boolean, integer, string | `boolean`, `number`, `string` |
| Tuple / sequence | `PlainValue[]` |
| Record | `{ [field: string]: PlainValue }` |
| Finite set | `{ "@set": PlainValue[] }` |
| General function | `{ "@function": [PlainValue, PlainValue][] }` |
| Model value | `{ "@model": string }` |
| Lazy set or function (e.g., `Nat`) | `{ "@lazy": string }` (exact single-line TLC text) |

When a value cannot be represented losslessly or exceeds 1,000,000 elements, `value` is `null` while `text` still holds TLC's exact formatted output.

---

## `prove(options: ProveOptions): Promise<ProveResult>`

Checks a module's TLAPS proofs in-process using the built-in Rust provers (Zenon, Isabelle/TLA+, native SMT, and LS4).

```ts
import { prove } from "tla-next";

const proof = await prove({
  source: `---- MODULE Identity ----
THEOREM \\A x : x = x
OBVIOUS
====`,
  workers: 4,
  onObligation: (ob) => console.log(ob.id, ob.status),
});

proof.obligations;       // ProofObligation[] ("proved" | "trivial" | "failed" | "unsupported")
proof.missingProofCount; // number of omitted/missing steps
proof.omittedProofCount; // number of explicit OMITTED proofs
```

### `ProveOptions`

| Option | Type | Description |
| --- | --- | --- |
| `source` | `string` | TLA+ module source containing theorems and proofs |
| `loadModule` | `(name: string) => string \| undefined` | Resolver for extended/instanced modules |
| `workers` | `number` | Number of parallel worker threads (defaults to `1`) |
| `signal` | `AbortSignal` | Cancels an in-flight proof run |
| `onObligation` | `(obligation: ProofObligation) => void` | Invoked as obligations resolve |

---

## `parseModule(source)` & `parseConfig(text)`

Synchronous helpers backed by the Rust SANY parser and TLC config parser:

```ts
import { parseConfig, parseModule } from "tla-next";

const mod = parseModule("---- MODULE M ----\nVARIABLE x\n====");
const cfg = parseConfig("INIT Init\nNEXT Next\nCONSTANT N = 3");
```

---

## Error Hierarchy

All structured errors inherit from `TlaError`:

- `TlaSyntaxError` — parse or SANY semantic/level error (carries `.failure` or `.sany` report with locations, errors, and warnings)
- `TlaConfigError` — invalid `.cfg` syntax or model configuration
- `TlaEvaluationError` — runtime TLA+ evaluation failure
- `TlaUnsupportedError` — clean decline (`not native yet: <reason>`) when a feature requires a JVM
- `EngineUnavailableError` — neither a native platform package nor the WebAssembly build could be loaded
- `WebAssemblyStackError` — recursion exceeded the WebAssembly call stack limit (the native addon handles deeper stacks)

---

## Native vs WebAssembly Loading

1. On Node.js and Bun, `tla-next` automatically installs the matching optional platform package (`@erdos-ai/tla-next-linux-x64-gnu`, `@erdos-ai/tla-next-linux-arm64-gnu`, `@erdos-ai/tla-next-linux-x64-musl`, `@erdos-ai/tla-next-linux-arm64-musl`, `@erdos-ai/tla-next-darwin-arm64`, `@erdos-ai/tla-next-darwin-x64`, or `@erdos-ai/tla-next-win32-x64-msvc`) and loads `tla-next-engine.node` via N-API.
2. In browsers or hosts without `process.dlopen`, `tla-next` automatically falls back to the bundled `dist/tla-next-engine.wasm`.
3. For custom builds or testing, set `TLA_NEXT_ENGINE_ADDON=/path/to/tla-next-engine.node` or `TLA_NEXT_ENGINE_WASM=/path/to/tla-next-engine.wasm`.
