import type { NativeAddon, Verdict } from "../engine/native.js";
import { TlaProverError } from "../errors.js";

export interface Decision {
  verdict: Verdict;
  timeUsedMs: number;
}

export interface DecideOptions {
  timeLimitMs: number;
  signal?: AbortSignal;
  // The backend on another thread checks this cell for cancellation.
  cancel?: Int32Array;
}

export const decide = (
  addon: NativeAddon,
  prover: string,
  text: string,
  options: DecideOptions,
): Decision => {
  const start = performance.now();
  if (options.signal?.aborted === true)
    return { verdict: "unknown", timeUsedMs: performance.now() - start };
  const decision = addon.decide(prover, text, options.timeLimitMs, undefined, options.cancel);
  if (decision.kind === "error") throw new TlaProverError(decision.message);
  if (decision.kind === "declined")
    throw new TlaProverError(`${prover} declined: ${decision.reason}`);
  return {
    verdict: decision.verdict,
    timeUsedMs: performance.now() - start,
  };
};
