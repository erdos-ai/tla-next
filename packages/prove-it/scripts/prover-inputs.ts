import { existsSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";

import { getNativeAddon, type NativeDecision } from "../src/engine/native";
import { EngineUnavailableError } from "../src/errors";
import { CORPORA_DIRECTORY, getOption } from "./corpora";
import { appendJournal, readJournal, repairJournal } from "./journal";
import { runModuleWorkers } from "./module-workers";
import { getObligationError, proveInRounds } from "./native-prover";
import {
  getObligationCount,
  type ModuleProofRecord,
  readModule,
  readProofRecords,
} from "./proof-records";
import {
  getInputKey,
  getInputPath,
  getMergedTimeLimits,
  getRecordedAnswer,
  type InputRecord,
  PROVER_INPUTS_DIRECTORY,
  PROVER_INPUTS_PATH,
  readInputRecords,
  TIME_LIMITS_PATH,
  writeInputRecords,
} from "./prover-records";
import { getDigest } from "./tlapm-digest";

const isRecording = process.argv.includes("--record");

const records: Record<string, InputRecord> =
  isRecording && (getOption("--filter") === undefined || !existsSync(PROVER_INPUTS_PATH))
    ? {}
    : readInputRecords();

const addon = getNativeAddon();
if (typeof addon === "string") throw new EngineUnavailableError(addon);

const getError = (prover: string, decision: Exclude<NativeDecision, { kind: "decided" }>) =>
  decision.kind === "error" ? decision.message : `${prover} declined: ${decision.reason}`;

const record = (prover: string, text: string, timeLimitMs: number): InputRecord => {
  const timed = addon.decide(prover, text, timeLimitMs, undefined, undefined);
  if (timed.kind !== "decided")
    return { prover, verdict: "unknown", statistics: {}, error: getError(prover, timed) };
  const steps = Number(timed.statistics.steps);
  const decision = addon.decide(prover, text, Infinity, steps, undefined);
  if (decision.kind !== "decided")
    return { prover, verdict: "unknown", statistics: {}, error: getError(prover, decision) };
  return { prover, stepLimit: steps, verdict: decision.verdict, statistics: decision.statistics };
};

const RECORDING_PATH = join(PROVER_INPUTS_DIRECTORY, "recording.jsonl");

interface ModuleInputs {
  inputs: Record<string, InputRecord>;
  timeLimits: Record<string, (number | null)[]>;
}

interface RecordedModule extends ModuleInputs {
  id: string;
}

const readRecording = () =>
  new Map(readJournal<RecordedModule>(RECORDING_PATH).map((recorded) => [recorded.id, recorded]));

if (isRecording && !process.argv.includes("--worker")) repairJournal(RECORDING_PATH);

const writeModuleInputs = async (module: ModuleProofRecord): Promise<ModuleInputs> => {
  const finished = isRecording ? readRecording().get(module.id) : undefined;
  if (finished !== undefined) return finished;
  const inputs: Record<string, InputRecord> = {};
  const sent: { key: string; seconds: number | null; priority: number }[] = [];
  const path = join(CORPORA_DIRECTORY, module.id);
  const result = proveInRounds(
    path,
    readFileSync(path, "utf8"),
    (name) => readModule(path, name)?.source,
    (request) => {
      const key = getInputKey(request.prover, getDigest(request.text));
      const inputPath = getInputPath(key);
      mkdirSync(join(inputPath, ".."), { recursive: true });
      writeFileSync(inputPath, request.text);
      const seconds = Number.isFinite(request.timeLimitMs) ? request.timeLimitMs / 1000 : null;
      sent.push({ key, seconds, priority: request.priority });
      const recorded = inputs[key] ?? (isRecording ? undefined : records[key]);
      if (!isRecording && recorded === undefined)
        throw new Error(`${module.id}: input ${key} isn't in prover-inputs.json`);
      inputs[key] = recorded ?? record(request.prover, request.text, request.timeLimitMs);
      return getRecordedAnswer(inputs[key]);
    },
  );
  if (result.kind === "error" && result.reports !== undefined) throw getObligationError(result);
  const timeLimits: Record<string, (number | null)[]> = {};
  sent
    .toSorted((left, right) => left.priority - right.priority)
    .forEach((input) => {
      timeLimits[input.key] = [...new Set([...(timeLimits[input.key] ?? []), input.seconds])];
    });
  if (isRecording) {
    mkdirSync(PROVER_INPUTS_DIRECTORY, { recursive: true });
    appendJournal(RECORDING_PATH, { id: module.id, inputs, timeLimits });
  }
  return { inputs, timeLimits };
};

const modules = readProofRecords();
const byModule = await runModuleWorkers(modules, getObligationCount, writeModuleInputs, 1);
const inputs: Record<string, InputRecord> = Object.assign(
  {},
  ...[...byModule.values()].map((module) => module.inputs),
);
const timeLimits: Record<string, (number | null)[]> = {};
for (const module of byModule.values())
  for (const [key, limits] of Object.entries(module.timeLimits))
    timeLimits[key] = [...new Set([...(timeLimits[key] ?? []), ...limits])];
mkdirSync(PROVER_INPUTS_DIRECTORY, { recursive: true });
const earlierTimeLimits = existsSync(TIME_LIMITS_PATH)
  ? JSON.parse(readFileSync(TIME_LIMITS_PATH, "utf8"))
  : {};
writeFileSync(
  TIME_LIMITS_PATH,
  `${JSON.stringify(getMergedTimeLimits(earlierTimeLimits, timeLimits))}\n`,
);
if (isRecording && byModule.size === modules.length) {
  writeInputRecords({ ...records, ...inputs });
  rmSync(RECORDING_PATH);
}
const count = Object.keys(inputs).length;
console.log(
  `${count} inputs from ${byModule.size} of ${modules.length} modules in ${PROVER_INPUTS_DIRECTORY}`,
);
if (byModule.size < modules.length) {
  console.error(`${modules.length - byModule.size} modules lost with their workers`);
  process.exitCode = 1;
}
