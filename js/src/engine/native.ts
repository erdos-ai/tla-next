import type { CheckProgress, CheckStatus } from "../check-result.js";
import type { NativeParseConfig } from "../config.js";
import { EngineUnavailableError, type SanyError } from "../errors.js";
import type { NativeParseModule } from "../parser.js";
import type { ProofObligation } from "../prover/prove.js";
import type { TlapmResult } from "../prover/tlapm/tlapm.js";
import { getEngineAddon, getEngineWasm } from "./settings.js";
import { instantiateBrowserEngine, instantiateEngine } from "./wasm.js";

export type NativeFileOperation =
  | [kind: "mkdir", path: string]
  | [kind: "write", path: string, bytes: Uint8Array]
  | [kind: "remove", path: string]
  | [kind: "rename", from: string, to: string]
  | [kind: "copy", from: string, to: string];

export type NativeCheckSources =
  | {
      kind: "checked";
      exitCode: number;
      out: string;
      err: string;
      thrown: NativeThrown | undefined;
      outcome: NativeCheckOutcome | undefined;
      writes: { path: string; bytes: Uint8Array; isAppended: boolean }[];
      files: [operation: NativeFileOperation, failure: string][];
    }
  | { kind: "needed"; keys: string[] }
  | { kind: "declined"; reason: string; wasmStack: boolean };

export type NativeThrown = { prints: string[] } & (
  | {
      kind: "syntax";
      sany: {
        errors: SanyError[];
        warnings: SanyError[];
        isFatal: boolean;
        parseError: string | undefined;
      };
    }
  | { kind: "config"; message: string }
  | { kind: "evaluation"; message: string }
  | { kind: "stack-overflow" }
);

export interface NativeCheckOutcome {
  status: CheckStatus;
  generatedStates: number;
  distinctStates: number;
  queuedStates: number;
  depth: number;
  prints: string[];
  // SANY's warnings, which the library prints first.
  sanyWarnings: string[];
  progress: [
    printsBefore: number,
    event:
      | Exclude<CheckProgress, { kind: "violation" }>
      | { kind: "violation"; status: CheckStatus; index: number },
  ][];
  violations: {
    code: number;
    headline: string;
    loopStart: number | undefined;
    states: { label: string; variables: [name: string, text: string, data: string][] }[];
  }[];
}

type SourceValue = string | Uint8Array | undefined;
type ReadText = (path: string) => string | undefined;
type ReadBytes = (path: string) => Uint8Array | undefined;

// Each request from tla-next-host's SourcesHost has one response type. An omitted reader
// answers undefined, as for a host without a file system.
export type SourceReaders = {
  text?: ReadText;
  module?: ReadText;
  class?: ReadBytes;
  read?: ReadText;
  "class-space"?: () => "absent" | "unknown";
  "class-origin"?: (path: string) => "absent" | "present" | "unknown";
  bytes?: ReadBytes;
  realpath?: ReadText;
  stat?: (path: string) => "file" | "directory" | "other" | undefined;
  writable?: (path: string) => "file" | undefined;
  entries?: ReadText;
  variable?: ReadText;
  cwd?: () => string;
  tmpdir?: () => string;
  platform?: () => string;
};

// Every source request restarts the check from the beginning.
export const checkAllSources = (
  addon: Pick<NativeAddon, "checkSources">,
  args: string[],
  machine: NativeMachine,
  readers: SourceReaders,
  seeded: readonly string[] = [],
) => {
  const handlers = new Map<string, (path: string) => SourceValue>(Object.entries(readers));
  const known = new Map<string, SourceValue>();
  const answer = (key: string) => {
    const colon = key.indexOf(":");
    const kind = colon < 0 ? key : key.slice(0, colon);
    known.set(key, handlers.get(kind)?.(colon < 0 ? "" : key.slice(colon + 1)));
  };
  seeded.forEach(answer);
  for (;;) {
    const result = addon.checkSources(args, [...known], machine);
    if (result.kind !== "needed") return result;
    result.keys.forEach(answer);
  }
};

export type NativeMachine = [
  system: string,
  release: string,
  arch: string,
  cores: number,
  memoryMegabytes: number,
  pid: number,
  now: number,
  zone: string,
  variables: [string, string][],
  isLibrary: boolean,
];

export type Verdict = "unsat" | "sat" | "unknown";

export type NativeDecision =
  | { kind: "decided"; verdict: Verdict; statistics: Record<string, number | string> }
  | { kind: "error"; message: string }
  | { kind: "declined"; reason: string };

export interface NativeDecideRequest {
  key: string;
  prover: string;
  text: string;
  timeLimitMs: number;
  priority: number;
}

export type NativeProve =
  | {
      kind: "needed";
      keys: string[];
      requests: NativeDecideRequest[];
      reports: ProofObligation[];
    }
  | {
      kind: "proved";
      reports: ProofObligation[];
      missingProofCount: number;
      omittedProofCount: number;
    }
  | {
      kind: "error";
      name: string;
      message: string;
      failure?: string;
      exception?: string;
      reports?: ProofObligation[];
    };

export interface NativeObligationError {
  kind: "error";
  name: string;
  message: string;
  failure?: string;
  exception?: string;
}

export interface NativeMethod {
  prover: string;
  timeLimitMs: number;
}

export interface NativeObligation {
  id: number;
  location: string;
  kind: "Main" | "Support" | "Error" | "Omitted";
  text: string;
  methods: NativeMethod[] | NativeObligationError;
}

export type NativeObligations =
  | { kind: "needed"; keys: string[] }
  | {
      kind: "obligations";
      obligations: NativeObligation[];
      encodings: ({ kind: "text"; text: string } | NativeObligationError)[];
      missingProofCount: number;
      omittedProofCount: number;
    }
  | NativeObligationError;

export type NativeFingerprints =
  | { kind: "needed"; keys: string[] }
  | {
      kind: "fingerprints";
      fingerprints: { id: number; fingerprint: string | NativeObligationError }[];
    }
  | NativeObligationError;

interface NativeStoreHooks {
  storePerform: (name: string, args: unknown[]) => number | boolean | null | string;
  storeFingerprints: (
    states: Int32Array,
    width: number,
    order: Int32Array,
    parents: Int32Array | undefined,
    isReference: boolean,
    fingerprints: BigInt64Array,
  ) => void;
  storeResetFingerprints: () => void;
}

export interface NativeAddon extends NativeStoreHooks {
  abiVersion: () => number;
  parseModule: (source: string) => NativeParseModule;
  parseConfig: (source: string) => NativeParseConfig;
  formatConfig: (serialized: string) => string | undefined;
  decide: (
    prover: string,
    text: string,
    timeLimitMs: number,
    stepLimit: number | undefined,
    cancel: Int32Array | undefined,
  ) => NativeDecision;
  prove: (file: string, source: string, known: [string, string | undefined][]) => NativeProve;
  readToolbox: (text: string) => { results: [number, TlapmResult][]; pending: string };
  obligations: (
    file: string,
    source: string,
    known: [string, string | undefined][],
    encode: [number, string][],
  ) => NativeObligations;
  fingerprint: (
    file: string,
    source: string,
    known: [string, string | undefined][],
  ) => NativeFingerprints;
  checkSources: (
    args: string[],
    known: [string, SourceValue][],
    machine: NativeMachine,
  ) => NativeCheckSources;
  // Replaces the process, and returns where it can't. Neither Windows nor WebAssembly has it.
  exec?: (binary: string, args: string[], environment: string[]) => void;
}

const ABI_VERSION = 30;

export const ADDON_FILE = "tla-next-engine.node";
export const WASM_FILE = "tla-next-engine.wasm";

declare const TLA_NEXT_BINARY: boolean | undefined;
const isBinary = typeof TLA_NEXT_BINARY === "boolean" && TLA_NEXT_BINARY;

// The platform packages scripts/platform-packages.ts packs. Linux has one for glibc and one for
// musl, and a package manager installs only the one for the libc it runs on.
const getPackages = () =>
  (process.platform === "linux"
    ? ["-gnu", "-musl"]
    : process.platform === "win32"
      ? ["-msvc"]
      : [""]
  ).map((suffix) => `@erdos-ai/tla-next-${process.platform}-${process.arch}${suffix}`);

const resolveAddon = (name: string) => {
  try {
    return new URL(import.meta.resolve(`${name}/${ADDON_FILE}`));
  } catch {
    return undefined;
  }
};

const toPath = (url: URL) => {
  const path = decodeURIComponent(url.pathname);
  return process.platform === "win32" ? path.slice(1) : path;
};

// The addon TLA_NEXT_ENGINE_ADDON names, the one an executable embeds, or the one in the platform
// package installed. process.getBuiltinModule would take Bun a millisecond or two to load node:url,
// so a file URL becomes a path by hand; on Windows its path starts with a slash before the drive.
export const getAddonPath = () => {
  const override = getEngineAddon();
  if (override !== undefined) return override;
  const url = isBinary
    ? new URL(`./${ADDON_FILE}`, import.meta.url)
    : getPackages().reduce<URL | undefined>(
        (found, name) => found ?? resolveAddon(name),
        undefined,
      );
  return url && toPath(url);
};

const getChecked = (addon: NativeAddon, path: string) => {
  const version = addon.abiVersion();
  return version === ABI_VERSION ? addon : `${path} has ABI version ${version}, not ${ABI_VERSION}`;
};

const loadAddon = (): NativeAddon | string => {
  const addonPath = getAddonPath();
  if (addonPath === undefined) return `no ${getPackages().join(" or ")}`;
  const module = { exports: {} };
  try {
    process.dlopen(module, addonPath);
  } catch (error) {
    return `can't load ${addonPath}: ${error instanceof Error ? error.message : String(error)}`;
  }
  return getChecked(module.exports as NativeAddon, addonPath);
};

const loadWasm = (wasmPath: string): NativeAddon | string => {
  const fs = process.getBuiltinModule("node:fs");
  try {
    return getChecked(
      instantiateEngine(new WebAssembly.Module(fs.readFileSync(wasmPath))),
      wasmPath,
    );
  } catch (error) {
    return `can't load ${wasmPath}: ${error instanceof Error ? error.message : String(error)}`;
  }
};

interface EngineState {
  addon?: NativeAddon | string;
  browserWasm?: Promise<void>;
}

const loaded: EngineState = {};
const browserParser: EngineState = {};

const setBrowserLoad = (state: EngineState, ready: Promise<void>) =>
  (state.browserWasm = ready.finally(() => {
    state.browserWasm = undefined;
  }));

const isDlopen = () => typeof globalThis.process?.dlopen === "function";

const loadAddonOrWasm = () => {
  const addon = loadAddon();
  if (typeof addon !== "string" || getEngineAddon() !== undefined) return addon;
  const wasmPath = toPath(new URL(`./${WASM_FILE}`, import.meta.url));
  return process.getBuiltinModule("node:fs").existsSync(wasmPath) ? loadWasm(wasmPath) : addon;
};

export const getNativeAddon = () => {
  const wasmPath = getEngineWasm();
  loaded.addon ??=
    wasmPath !== undefined
      ? loadWasm(wasmPath)
      : isDlopen()
        ? loadAddonOrWasm()
        : "no process.dlopen";
  return loaded.addon;
};

let compiled: Promise<WebAssembly.Module> | undefined;

const loadBrowserWasm = async (state: EngineState) => {
  // Bundlers use this literal URL to copy the module beside the entry point.
  const url = new URL("./tla-next-engine.wasm", import.meta.url);
  const failed = (error: unknown) => {
    state.addon = `can't load ${url.href}: ${error instanceof Error ? error.message : String(error)}`;
  };
  try {
    compiled ??= WebAssembly.compileStreaming(fetch(url));
    const addon = await instantiateBrowserEngine(await compiled, (ready) => {
      setBrowserLoad(state, ready.catch(failed));
    });
    state.addon = getChecked(addon, url.href);
  } catch (error) {
    failed(error);
  }
};

const prepareEngine = (state: EngineState) => {
  if (state.browserWasm !== undefined) return state.browserWasm;
  if (state.addon !== undefined || isDlopen() || getEngineWasm() !== undefined) return;
  return setBrowserLoad(state, loadBrowserWasm(state));
};

// A checker trap replaces its instance asynchronously. Keep the synchronous parsers callable
// during recovery, sharing the compiled module with the checker.
export const prepareBrowserParser = () => prepareEngine(browserParser);

const requireAddon = (addon: NativeAddon | string) => {
  if (typeof addon === "string") throw new EngineUnavailableError(addon);
  return addon;
};

export const requireNativeAddon = () => requireAddon(getNativeAddon());
export const getParserAddon = () => requireAddon(browserParser.addon ?? getNativeAddon());

// A sibling can trap while this call waits for the initial load or a previous reset.
// Check for its replacement and enter the engine on the same turn.
export const withReadyEngine = async <T>(run: (addon: NativeAddon) => T): Promise<T> => {
  await prepareEngine(loaded);
  while (loaded.browserWasm !== undefined) await loaded.browserWasm;
  return run(requireNativeAddon());
};
