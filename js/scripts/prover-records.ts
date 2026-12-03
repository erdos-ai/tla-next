import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";

import type { NativeDecision } from "../src/engine/native";
import { CONFORMANCE_DIRECTORY } from "./corpora";

type Decided = Extract<NativeDecision, { kind: "decided" }>;

export interface InputRecord {
  prover: string;
  stepLimit?: number;
  verdict: Decided["verdict"];
  statistics: Decided["statistics"];
  error?: string;
}

export const getRecordedAnswer = (record: InputRecord) =>
  record.error === undefined ? `${record.verdict} 0` : `error:${record.error}`;

export const PROVER_INPUTS_PATH = join(CONFORMANCE_DIRECTORY, "prover-inputs.json");

export const PROVER_INPUTS_DIRECTORY = join(CONFORMANCE_DIRECTORY, ".prover-inputs");

export const TIME_LIMITS_PATH = join(PROVER_INPUTS_DIRECTORY, "time-limits.json");

const EXTENSIONS: Record<string, string> = {
  smt: "smt",
  z3: "smt2",
  zenon: "znn",
  isabelle: "thy",
  ls4: "ls4",
};

export const getInputKey = (prover: string, digest: string) => `${prover}/${digest}`;

export const getInputPath = (key: string) => {
  const [prover, digest] = key.split("/");
  return join(PROVER_INPUTS_DIRECTORY, prover, `${digest}.${EXTENSIONS[prover]}`);
};

export const readInputRecords = (): Record<string, InputRecord> => {
  if (!existsSync(PROVER_INPUTS_PATH)) {
    console.error("Run prover-inputs --record first");
    process.exit(1);
  }
  return JSON.parse(readFileSync(PROVER_INPUTS_PATH, "utf8"));
};

export interface InputAnswer {
  verdict: Decided["verdict"];
  statistics: Decided["statistics"];
  error?: string;
}

export const getUpdatedRecords = (
  records: Record<string, InputRecord>,
  answers: ReadonlyMap<string, InputAnswer>,
) =>
  Object.fromEntries(
    Object.entries(records).map(([key, record]) => {
      const answer = answers.get(key);
      if (answer === undefined) return [key, record];
      const updated: InputRecord = {
        prover: record.prover,
        ...(record.stepLimit !== undefined && { stepLimit: record.stepLimit }),
        verdict: answer.verdict,
        statistics: answer.statistics,
        ...(answer.error !== undefined && { error: answer.error }),
      };
      return [key, updated];
    }),
  );

export const getMergedTimeLimits = (
  earlier: Record<string, (number | null)[]>,
  written: Record<string, (number | null)[]>,
): Record<string, (number | null)[]> => ({ ...earlier, ...written });

export const writeInputRecords = (records: Record<string, InputRecord>) =>
  writeFileSync(
    PROVER_INPUTS_PATH,
    `{\n${Object.keys(records)
      .sort()
      .map((key) => `${JSON.stringify(key)}: ${JSON.stringify(records[key])}`)
      .join(",\n")}\n}\n`,
  );
