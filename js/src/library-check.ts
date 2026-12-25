import { type CheckProgress, type CheckResult, fromNativeOutcome } from "./check-result.js";
import { formatConfig, type ModelConfig } from "./config.js";
import { checkAllSources, type NativeAddon, withReadyEngine } from "./engine/native.js";
import { getCheckLog, getEngineVariables, reportEngine } from "./engine/settings.js";
import {
  createSanyError,
  TlaConfigError,
  TlaEvaluationError,
  TlaStackOverflowError,
  TlaUnsupportedError,
  WebAssemblyStackError,
} from "./errors.js";

interface StateDump {
  path: string;
  dot?: boolean;
}

export interface CheckOptions {
  source: string;
  config: string | ModelConfig;
  loadModule?: (name: string) => string | undefined;
  loadClass?: (name: string) => Uint8Array | undefined;
  onPrint?: (line: string) => void;
  readFile?: (path: string) => string | undefined;
  writeFile?: (path: string, text: string) => void;
  systemProperties?: ReadonlyMap<string, string>;
  seed?: bigint;
  workers?: number;
  livenessCheck?: "default" | "final";
  dump?: StateDump;
  isTool?: boolean;
  isContinued?: boolean;
  isTraceRecorded?: boolean;
  isWarningEnabled?: boolean;
  isSanyReported?: boolean;
  onProgress?: (progress: CheckProgress) => void;
}

const logCheck = (options: CheckOptions): CheckOptions => {
  const append = getCheckLog();
  if (!append) return options;
  const id = crypto.randomUUID();
  append({
    id,
    source: options.source,
    config: typeof options.config === "string" ? options.config : formatConfig(options.config),
    seed: options.seed?.toString(),
    livenessCheck: options.livenessCheck,
    isTool: options.isTool === true,
    workers: options.workers,
    isContinued: options.isContinued === true,
    isWarningEnabled: options.isWarningEnabled !== false,
    caller: new Error().stack,
  });
  const loadModule = options.loadModule;
  const loadClass = options.loadClass;
  const readFile = options.readFile;
  return {
    ...options,
    loadModule:
      loadModule &&
      ((name) => {
        const text = loadModule(name);
        if (text !== undefined) append({ id, module: name, source: text });
        return text;
      }),
    loadClass:
      loadClass &&
      ((name) => {
        const bytes = loadClass(name);
        if (bytes !== undefined)
          append({
            id,
            class: name,
            bytes: btoa(Array.from(bytes, (byte) => String.fromCharCode(byte)).join("")),
          });
        return bytes;
      }),
    readFile:
      readFile &&
      ((path) => {
        const text = readFile(path);
        if (text !== undefined) append({ id, file: path, text });
        return text;
      }),
  };
};

export const check = async (options: CheckOptions): Promise<CheckResult> => {
  const logged = logCheck(options);
  const name = /^\s*-{4,}\s*MODULE\s+(\w+)\s*-{4,}/m.exec(logged.source)?.[1];
  if (name === undefined)
    throw new TlaUnsupportedError("not native yet: a spec without a module header");
  if (logged.dump?.dot) throw new TlaUnsupportedError("not native yet: -dump dot");
  return withReadyEngine((addon) => checkLoaded(logged, name, addon));
};

const checkLoaded = (logged: CheckOptions, name: string, addon: NativeAddon): CheckResult => {
  const config =
    typeof logged.config === "string" ? logged.config : formatConfig(logged.config, addon);
  if (config === undefined) {
    throw new TlaUnsupportedError("not native yet: a ModelConfig no configuration file holds");
  }
  // The system properties go in front of TLC's class as a Java launch's -D, as the binary reads
  // them.
  const launch = logged.systemProperties
    ? [
        ...[...logged.systemProperties].map((property) => `-D${property[0]}=${property[1]}`),
        "tlc2.TLC",
      ]
    : [];
  const args = [
    ...launch,
    ...(logged.isTraceRecorded ? [] : ["-noGenerateSpecTE"]),
    ...(logged.seed === undefined ? [] : ["-seed", String(logged.seed)]),
    ...(logged.workers === undefined ? [] : ["-workers", String(logged.workers)]),
    ...(logged.livenessCheck === "final" ? ["-lncheck", "final"] : []),
    ...(logged.isTool ? ["-tool"] : []),
    ...(logged.isWarningEnabled === false ? ["-nowarning"] : []),
    ...(logged.isContinued ? ["-continue"] : []),
    ...(logged.dump ? ["-dump", logged.dump.path] : []),
    `${name}.tla`,
  ];
  const texts = new Map([
    [`${name}.tla`, logged.source],
    [`${name}.cfg`, config],
  ]);
  const result = checkAllSources(
    addon,
    args,
    [
      "",
      "",
      "",
      globalThis.navigator?.hardwareConcurrency ?? 1,
      0,
      0,
      Date.now(),
      "UTC0",
      getEngineVariables(),
      true,
    ],
    {
      text: (path) => texts.get(path),
      module: (name) => logged.loadModule?.(name),
      class: (name) => logged.loadClass?.(name),
      read: (path) => logged.readFile?.(path),
      "class-space": () => (logged.loadClass === undefined ? "absent" : "unknown"),
    },
    [...texts.keys()].map((path) => `text:${path}`).concat("class-space"),
  );
  if (result.kind === "declined") {
    if (result.wasmStack) throw new WebAssemblyStackError();
    reportEngine(`native: check declined: ${result.reason}`);
    throw new TlaUnsupportedError(`not native yet: ${result.reason}`);
  }
  // The library writes each file the check wrote, with what each write appended, before what it
  // prints or throws, as the CLI does. The check names the -dump file as TLC does, with .dump
  // added, and the library writes it at the path the caller gave; other files, as a trace
  // exploration spec, keep their names.
  const writeFiles = () => {
    const written = new Map<string, string>();
    const decoder = new TextDecoder();
    for (const [operation] of result.files) {
      if (operation[0] !== "write" && operation[0] !== "append") continue;
      const [kind, path, bytes] = operation;
      const before = kind === "append" ? (written.get(path) ?? "") : "";
      written.set(path, before + decoder.decode(bytes));
    }
    const dumpPath = logged.dump?.path;
    written.forEach((text, path) =>
      logged.writeFile?.(
        dumpPath !== undefined && (path === dumpPath || path === `${dumpPath}.dump`)
          ? dumpPath
          : path,
        text,
      ),
    );
  };
  const { outcome, thrown } = result;
  if (outcome === undefined) {
    if (thrown === undefined)
      throw new TlaUnsupportedError(
        `not native yet: the engine stopped before it searched (exit ${result.exitCode})`,
      );
    // TLC warns of the invariants and properties before it reports an error of the constraints,
    // which onProgress would receive, and the error doesn't carry.
    if (logged.onProgress && /^Warning: /m.test(result.out)) {
      throw new TlaUnsupportedError("not native yet: warnings onProgress receives before an error");
    }
    writeFiles();
    thrown.prints.forEach((text) => (logged.onPrint ?? console.log)(text));
    throw thrown.kind === "syntax"
      ? createSanyError(
          thrown.sany.errors,
          thrown.sany.isFatal,
          thrown.sany.parseError,
          thrown.sany.warnings,
        )
      : thrown.kind === "config"
        ? new TlaConfigError(thrown.message)
        : thrown.kind === "evaluation"
          ? new TlaEvaluationError(thrown.message)
          : new TlaStackOverflowError();
  }
  writeFiles();
  const print = logged.onPrint ?? console.log;
  if (!logged.isSanyReported) outcome.sanyWarnings.forEach((text) => print(text));
  const prints = outcome.prints;
  const checked = fromNativeOutcome(outcome);
  const onProgress = logged.onProgress;
  let printed = 0;
  if (onProgress) {
    for (const [printsBefore, event] of outcome.progress) {
      prints.slice(printed, printsBefore).forEach((text) => print(text));
      printed = printsBefore;
      onProgress(
        event.kind === "violation"
          ? { kind: event.kind, status: event.status, violation: checked.violations[event.index] }
          : event,
      );
    }
  }
  prints.slice(printed).forEach((text) => print(text));
  return checked;
};
