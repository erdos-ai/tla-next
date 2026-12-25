import type { NativeCheckOutcome } from "./engine/native.js";

export type CheckStatus =
  | "success"
  | "assumption-violation"
  | "invariant-violation"
  | "property-violation"
  | "liveness-violation"
  | "postcondition-violation"
  | "deadlock"
  | "error";

export type PlainValue =
  | boolean
  | number
  | string
  | PlainValue[]
  | PlainRecord
  | { "@function": [PlainValue, PlainValue][] }
  | { "@set": PlainValue[] }
  | { "@model": string }
  | { "@lazy": string };

interface PlainRecord {
  [field: string]: PlainValue;
}

export interface TraceVariable {
  text: string;
  value: PlainValue | null;
}

export interface TraceStep {
  label: string;
  variables: Record<string, TraceVariable>;
}

export interface Violation {
  code: number;
  headline: string;
  states: TraceStep[];
  loopStart?: number;
}

export interface CheckResult {
  status: CheckStatus;
  violations: Violation[];
  generatedStates: number;
  distinctStates: number;
  queuedStates: number;
  depth: number;
}

export const fromNativeOutcome = (outcome: NativeCheckOutcome): CheckResult => ({
  status: outcome.status,
  violations: outcome.violations.map((violation) => ({
    code: violation.code,
    headline: violation.headline,
    states: violation.states.map((state) => ({
      label: state.label,
      variables: Object.fromEntries(
        state.variables.map((variable) => [
          variable[0],
          { text: variable[1], value: JSON.parse(variable[2]) },
        ]),
      ),
    })),
    ...(violation.loopStart !== undefined && { loopStart: violation.loopStart }),
  })),
  generatedStates: outcome.generatedStates,
  distinctStates: outcome.distinctStates,
  queuedStates: outcome.queuedStates,
  depth: outcome.depth,
});

export interface SearchStatistics extends Pick<
  CheckResult,
  "generatedStates" | "distinctStates" | "queuedStates" | "depth"
> {}

export type CheckProgress =
  | { kind: "parsed" }
  | { kind: "constant-level-invariant"; name: string }
  | { kind: "state-level-property"; name: string }
  | { kind: "liveness-initializing"; isSymmetric: boolean; isConstrained: boolean }
  | { kind: "liveness-prepared"; branches: number }
  | { kind: "initial-states-started" }
  | { kind: "initial-states-progress"; count: number }
  | { kind: "initial-states-computed"; initialStates: { generated: number; distinct: number } }
  | { kind: "progress"; statistics: SearchStatistics }
  | {
      kind: "liveness-started";
      branches: number;
      isComplete: boolean;
      states: number;
      statistics: SearchStatistics;
    }
  | { kind: "liveness-finished" }
  | { kind: "warning"; code: number; text: string }
  | { kind: "violation"; status: CheckStatus; violation: Violation }
  | {
      kind: "java-override";
      module: string;
      operator: string;
      signature: string;
      isMatched: boolean;
    };
