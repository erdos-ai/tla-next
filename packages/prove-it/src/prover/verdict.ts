// A backend's answer to an obligation. tlapm frames an obligation as unsat when the backend
// proves it.
export type Verdict = "unsat" | "sat" | "unknown";

export interface Statistics {
  [name: string]: number | string;
}

export interface Decision {
  verdict: Verdict;
  timeUsedMs: number;
  statistics: Statistics;
}

export interface DecideOptions {
  timeLimitMs: number;
  signal?: AbortSignal;
  cancel?: Int32Array;
}

export const getTextDigest = (text: string) => {
  const hash = Array.from({ length: text.length }, (_, index) => text.charCodeAt(index)).reduce(
    (state, unit) => Math.imul(state ^ unit, 0x01000193) >>> 0,
    0x811c9dc5,
  );
  return `${text.length}:${hash.toString(16).padStart(8, "0")}`;
};
