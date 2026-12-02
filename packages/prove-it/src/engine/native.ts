import type { CheckStatus } from "../check-result";
import type { SanyError } from "../errors";
import type { ProofObligation } from "../prover/prove";
import type { Statistics, Verdict } from "../prover/verdict";
import { getEngineAddon, getEngineWasm } from "./settings";
import { instantiateBrowserEngine, instantiateEngine } from "./wasm";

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
      files: NativeFileOperation[];
    }
  | { kind: "needed"; keys: string[] }
  | { kind: "declined"; reason: string };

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
  sanyWarnings: string[];
  messages: [
    code: number,
    level: number,
    text: string,
    printsBefore: number,
    counts: [number, number, number, number] | undefined,
  ][];
  violations: {
    code: number;
    headline: string;
    loopStart: number | undefined;
    states: { label: string; variables: [name: string, text: string, data: string][] }[];
  }[];
}

export const checkAllSources = (
  addon: NativeAddon,
  args: string[],
  machine: NativeMachine,
  read: (key: string) => string | Uint8Array | undefined,
  seeded: readonly string[] = [],
) => {
  const known = new Map<string, string | Uint8Array | undefined>(
    seeded.map((key) => [key, read(key)]),
  );
  const check = (): Exclude<NativeCheckSources, { kind: "needed" }> => {
    const result = addon.checkSources(args, [...known], machine);
    if (result.kind !== "needed") return result;
    result.keys.forEach((key) => known.set(key, read(key)));
    return check();
  };
  return check();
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

export type NativeDecision =
  | { kind: "decided"; verdict: Verdict; statistics: Statistics }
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
  decide: (
    prover: string,
    text: string,
    timeLimitMs: number,
    stepLimit: number | undefined,
    cancel: Int32Array | undefined,
  ) => NativeDecision;
  prove: (file: string, source: string, known: [string, string | undefined][]) => NativeProve;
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
    known: [string, string | Uint8Array | undefined][],
    machine: NativeMachine,
  ) => NativeCheckSources;
}

const ABI_VERSION = 27;

export const ADDON_FILE = "prove-it-engine.node";
export const WASM_FILE = "prove-it-engine.wasm";

declare const PROVE_IT_BINARY: boolean | undefined;
const isBinary = typeof PROVE_IT_BINARY === "boolean" && PROVE_IT_BINARY;

// The platform packages scripts/platform-packages.ts packs. Linux has one for glibc and one for
// musl, and a package manager installs only the one for the libc it runs on.
const getPackages = () =>
  (process.platform === "linux"
    ? ["-gnu", "-musl"]
    : process.platform === "win32"
      ? ["-msvc"]
      : [""]
  ).map((suffix) => `@atemp/prove-it-${process.platform}-${process.arch}${suffix}`);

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

// The addon PROVE_IT_ENGINE_ADDON names, the one an executable embeds, or the one in the platform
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

const loaded: { addon?: NativeAddon | string; browserWasm?: Promise<void> } = {};

const setBrowserLoad = (ready: Promise<void>) =>
  (loaded.browserWasm = ready.finally(() => {
    loaded.browserWasm = undefined;
  }));

export const withReadyEngine = async <T>(run: () => T): Promise<T> => {
  while (loaded.browserWasm !== undefined) await loaded.browserWasm;
  return run();
};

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

// Where there is no process.dlopen, as in a browser, fetches and compiles the engine as WebAssembly,
// which the package ships beside its modules, before getNativeAddon is first called: compiling it
// takes a promise there. The URL is a literal, as WASM_FILE names it, so that a bundler finds the
// file and copies it beside the module it bundles this into.
const loadBrowserWasm = async () => {
  const url = new URL("./prove-it-engine.wasm", import.meta.url);
  const failed = (error: unknown) => {
    loaded.addon = `can't load ${url.href}: ${error instanceof Error ? error.message : String(error)}`;
  };
  try {
    const module = await WebAssembly.compileStreaming(fetch(url));
    const addon = await instantiateBrowserEngine(module, (ready) => {
      setBrowserLoad(ready.catch(failed));
    });
    loaded.addon = getChecked(addon, url.href);
  } catch (error) {
    failed(error);
  }
};

export const loadWasmEngine = async () => {
  if (loaded.browserWasm !== undefined) return loaded.browserWasm;
  if (loaded.addon !== undefined || isDlopen() || getEngineWasm() !== undefined) return;
  return setBrowserLoad(loadBrowserWasm());
};
