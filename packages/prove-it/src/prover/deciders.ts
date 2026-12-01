import { getNativeAddon } from "../engine/native";
import { EngineUnavailableError, TlaProverError } from "../errors";
import type { DecideOptions, Decision } from "./verdict";

const BACKENDS: readonly string[] = ["smt", "z3", "zenon", "isabelle", "ls4"];

export const isBackend = (prover: string) => BACKENDS.includes(prover);

export const decide = (
  prover: string,
  text: string,
  options: DecideOptions,
  stepLimit?: number,
): Decision => {
  const start = performance.now();
  if (options.signal?.aborted === true)
    return { verdict: "unknown", timeUsedMs: performance.now() - start, statistics: {} };
  const addon = getNativeAddon();
  if (typeof addon === "string") throw new EngineUnavailableError(addon);
  const decision = addon.decide(prover, text, options.timeLimitMs, stepLimit, options.cancel);
  if (decision.kind === "error") throw new TlaProverError(decision.message);
  if (decision.kind === "declined")
    throw new TlaProverError(`${prover} declined: ${decision.reason}`);
  return {
    verdict: decision.verdict,
    timeUsedMs: performance.now() - start,
    statistics: decision.statistics,
  };
};
