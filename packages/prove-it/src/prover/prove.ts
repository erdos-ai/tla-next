import {
  getNativeAddon,
  loadWasmEngine,
  type NativeAddon,
  type NativeProve,
  withReadyEngine,
} from "../engine/native";
import {
  EngineInvariantError,
  EngineUnavailableError,
  TlapmBugError,
  TlaProofError,
  TlaProverError,
  TlaSyntaxError,
  TlaUnsupportedError,
} from "../errors";
import { isWorkerSupported } from "../worker";
import { createDecidePool, type DecidePool } from "./decide-pool";
import { decide } from "./deciders";
import type { TlapmResult } from "./tlapm/tlapm";
import type { Decision } from "./verdict";

interface ObligationBase {
  id: number;
  location: string;
  text: string;
}

export interface ProvedObligation extends ObligationBase {
  status: "proved";
  prover: string;
}

export interface TrivialObligation extends ObligationBase {
  status: "trivial";
}

export interface UnprovedObligation extends ObligationBase {
  status: "failed" | "unsupported";
  reason: string;
}

export type ProofObligation = ProvedObligation | TrivialObligation | UnprovedObligation;

export type ProofStatus = ProofObligation["status"];

export interface ProveResult {
  obligations: ProofObligation[];
  missingProofCount: number;
  omittedProofCount: number;
}

export interface ProveOptions {
  source: string;
  loadModule?: (name: string) => string | undefined;
  backend?: "tla-ts" | "tlapm";
  signal?: AbortSignal;
  onObligation?: (obligation: ProofObligation) => void;
  workers?: number;
}

const getModuleName = (source: string) => /-{4,}\s*MODULE\s+(\w+)/.exec(source)?.[1] ?? "Main";

const getProver = () => {
  const native = getNativeAddon();
  if (typeof native === "string") throw new EngineUnavailableError(native);
  return native;
};

const BUG_MESSAGE = new TlapmBugError().message;

const getDriverError = (result: Extract<NativeProve, { kind: "error" }>) => {
  if (result.name === "TlaProofError")
    return result.message === BUG_MESSAGE
      ? new TlapmBugError(result.exception)
      : new TlaProofError(
          result.message,
          result.failure === undefined
            ? { exception: result.exception }
            : { failure: result.failure },
        );
  if (result.name === "TlaSyntaxError") return new TlaSyntaxError(result.message);
  if (result.name === "TlaUnsupportedError") return new TlaUnsupportedError(result.message);
  return new TlaProverError(result.message);
};

const getAnswer = (decision: Promise<Decision>) =>
  decision.then(
    (answer) => {
      if (
        !["unsat", "sat", "unknown"].includes(answer.verdict) ||
        typeof answer.timeUsedMs !== "number"
      )
        throw new EngineInvariantError(`a backend answered ${JSON.stringify(answer)}`);
      return `${answer.verdict} ${answer.timeUsedMs}`;
    },
    (error: unknown) => {
      if (!(error instanceof TlaProverError || error instanceof TlaUnsupportedError)) throw error;
      if (!error.message.isWellFormed())
        throw new EngineInvariantError("a backend's message isn't well-formed UTF-16");
      return `${error instanceof TlaProverError ? "error" : "unsupported"}:${error.message}`;
    },
  );

const proveNatively = async (options: ProveOptions, name: string): Promise<ProveResult> => {
  const workerCount = options.workers ?? 1;
  const pool =
    workerCount > 1 && isWorkerSupported() ? await createDecidePool(workerCount) : undefined;
  const decideText: DecidePool["decide"] =
    pool?.decide ??
    ((prover, text, decideOptions) => withReadyEngine(() => decide(prover, text, decideOptions)));
  const onAbort = () => pool?.terminate(options.signal?.reason);
  options.signal?.addEventListener("abort", onAbort);
  const known = new Map<string, string | undefined>();
  const failures = new Map<string, unknown>();
  const inFlight = new Map<string, Promise<unknown>>();
  let reportedCount = 0;
  const report = async (reports: ProofObligation[]) => {
    if (options.onObligation === undefined && options.signal === undefined) return;
    for (const obligation of reports.slice(reportedCount)) {
      options.signal?.throwIfAborted();
      reportedCount++;
      options.onObligation?.(obligation);
      await new Promise((resolve) => setTimeout(resolve));
    }
  };
  try {
    for (;;) {
      const result = await withReadyEngine(() =>
        getProver().prove(`${name}.tla`, options.source, [...known]),
      );
      if (result.kind === "error") {
        if (result.reports !== undefined) {
          await report(result.reports);
          options.signal?.throwIfAborted();
        }
        throw getDriverError(result);
      }
      await report(result.reports);
      if (result.kind === "proved")
        return {
          obligations: result.reports,
          missingProofCount: result.missingProofCount,
          omittedProofCount: result.omittedProofCount,
        };
      const [key] = result.keys;
      if (key !== undefined) {
        const moduleName = key.slice("module:".length, key.lastIndexOf("#"));
        known.set(key, options.loadModule?.(moduleName));
        continue;
      }
      const failed = result.requests
        .filter((request) => failures.has(request.key))
        .toSorted((left, right) => left.priority - right.priority)[0];
      const requests = result.requests.filter(
        (request) => failed === undefined || request.priority < failed.priority,
      );
      if (failed !== undefined && requests.length === 0) {
        options.signal?.throwIfAborted();
        throw failures.get(failed.key);
      }
      if (requests.length > 0) options.signal?.throwIfAborted();
      for (const request of requests) {
        if (inFlight.has(request.key)) continue;
        const decided = getAnswer(
          Promise.resolve().then(() =>
            decideText(
              request.prover,
              request.text,
              { timeLimitMs: request.timeLimitMs, signal: options.signal },
              request.priority,
            ),
          ),
        ).then(
          (answer) => known.set(`decide:${request.key}`, answer),
          (error: unknown) => failures.set(request.key, error),
        );
        inFlight.set(
          request.key,
          decided.then(() => inFlight.delete(request.key)),
        );
      }
      if (inFlight.size > 0) await Promise.race(inFlight.values());
      await new Promise((resolve) => setTimeout(resolve));
    }
  } finally {
    options.signal?.removeEventListener("abort", onAbort);
    pool?.terminate(new TlaProverError("prove stopped"));
  }
};

const proveWithTlapm = async (
  options: ProveOptions,
  name: string,
  native: NativeAddon,
): Promise<ProveResult> => {
  if (typeof process === "undefined" || process.versions?.node === undefined)
    throw new TlaUnsupportedError("The tlapm backend runs only in Node and Bun.");
  const modules = new Map<string, string>();
  const known = new Map<string, string | undefined>();
  for (;;) {
    const result = native.obligations(`${name}.tla`, options.source, [...known], []);
    if (result.kind === "error") throw getDriverError(result);
    if (result.kind === "needed") {
      for (const key of result.keys) {
        if (!key.startsWith("module:")) {
          known.set(key, undefined);
          continue;
        }
        const moduleName = key.slice("module:".length, key.lastIndexOf("#"));
        const source = options.loadModule?.(moduleName);
        if (source !== undefined) modules.set(moduleName, source);
        known.set(key, source);
      }
      continue;
    }
    const getObligation = (
      obligation: (typeof result.obligations)[number],
      tlapmResult: TlapmResult | undefined,
    ): ProofObligation => ({
      id: obligation.id,
      location: obligation.location,
      text: obligation.text,
      ...(tlapmResult ?? { status: "unsupported", reason: "tlapm reported no result" }),
    });
    const byId = new Map(result.obligations.map((obligation) => [obligation.id, obligation]));
    const tlapm = await import("./tlapm/tlapm");
    const reported = await tlapm.proveWithTlapm(
      name,
      new Map([[name, options.source], ...modules]),
      {
        signal: options.signal,
        onResult: (id, tlapmResult) => {
          const obligation = byId.get(id);
          if (obligation) options.onObligation?.(getObligation(obligation, tlapmResult));
        },
      },
    );
    return {
      obligations: result.obligations.map((obligation) =>
        getObligation(obligation, reported.get(obligation.id)),
      ),
      missingProofCount: result.missingProofCount,
      omittedProofCount: result.omittedProofCount,
    };
  }
};

export const prove = async (options: ProveOptions): Promise<ProveResult> => {
  const name = getModuleName(options.source);
  await loadWasmEngine();
  const native = getProver();
  return options.backend === "tlapm"
    ? proveWithTlapm(options, name, native)
    : proveNatively(options, name);
};
