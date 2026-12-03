import { existsSync, readFileSync } from "node:fs";
import { dirname, join } from "node:path";

import type { NativeObligation } from "../src/engine/native";
import { CONFORMANCE_DIRECTORY, CORPORA_DIRECTORY, getLibraryModules, getOption } from "./corpora";
import { getObligationIndex, getObligations } from "./native-prover";
import { collapseWhitespace, getDigest } from "./tlapm-digest";

export type BackendVerdict = "unsat" | "sat" | "unknown";

interface BackendRecord<Verdict extends BackendVerdict = BackendVerdict> {
  input: string;
  verdict: Verdict;
}

interface TrivialObligationRecord {
  id: number;
  loc: string;
  status: "trivial";
}

// tlapm's default SMT method writes .smt inputs, and its Z3 method writes .smt2 inputs.
interface DecidedObligationRecord {
  id: number;
  loc: string;
  prover: string;
  timeUsed?: number;
  smt?: BackendRecord;
  z3?: BackendRecord;
  zenon?: BackendRecord<"unsat" | "unknown">;
  isabelle?: BackendRecord<"unsat" | "unknown">;
}

interface ProvedObligationRecord extends DecidedObligationRecord {
  status: "proved";
}

interface FailedObligationRecord extends DecidedObligationRecord {
  status: "failed";
  reason?: string;
}

interface UnfinishedObligationRecord {
  id: number;
  loc: string;
  status: "to be proved" | "being proved" | "interrupted";
}

export type ObligationRecord =
  | TrivialObligationRecord
  | ProvedObligationRecord
  | FailedObligationRecord
  | UnfinishedObligationRecord;

export type ObligationStatus = ObligationRecord["status"];

// LS4 inputs don't name their obligation, so they're kept per module, in the order of their digests.
export interface ModuleProofRecord {
  id: string;
  error?: string;
  obligations: ObligationRecord[];
  ls4: BackendRecord[];
}

export const getObligationCount = (record: ModuleProofRecord) => record.obligations.length;

export const PROOFS_PATH = join(CONFORMANCE_DIRECTORY, "proofs.json");

export const PROOF_INPUTS_DIRECTORY = join(CONFORMANCE_DIRECTORY, ".proofs");

// Comments carry tlapm's version and the module's path, which differ between machines.
const removeComments = (text: string) =>
  text
    .split("\n")
    .filter((line) => !line.startsWith(";"))
    .join("\n");

export const getInputDigest = (text: string) => getDigest(collapseWhitespace(removeComments(text)));

export const normalizeTheory = (text: string) =>
  collapseWhitespace(
    text.replace(/\(\*[\s\S]*?\*\)/g, "").replace(/\btlapm_[0-9a-f]+\b/g, "tlapm"),
  );

// Isabelle theories carry the module's path in comments and a hashed theory name.
export const getIsabelleDigest = (text: string) => getDigest(normalizeTheory(text));

// tlapm names each atom of a PTL formula with a hash, so atoms are renumbered by first appearance.
export const getLs4Digest = (text: string) => {
  const atoms = new Map<string, string>();
  return getDigest(
    collapseWhitespace(
      text.replace(/\bh[0-9a-f]+\b/g, (atom) => {
        if (!atoms.has(atom)) atoms.set(atom, `atom${atoms.size}`);
        return atoms.get(atom) ?? atom;
      }),
    ),
  );
};

export const getSmtVerdict = (output: string): BackendVerdict => {
  const answer = output.trim().split("\n")[0];
  return answer === "unsat" || answer === "sat" ? answer : "unknown";
};

export const getZenonVerdict = (output: string): "unsat" | "unknown" =>
  output.startsWith("(* PROOF-FOUND *)") ? "unsat" : "unknown";

export const getIsabelleVerdict = (output: string): "unsat" | "unknown" =>
  output.split("\n").some((line) => line.startsWith("((TLAPS SUCCESS))")) ? "unsat" : "unknown";

export const getLs4Verdict = (output: string): BackendVerdict => {
  const answer = output.split("\n").find((line) => /^(UNSAT|SAT)\b/.test(line));
  return answer === undefined ? "unknown" : answer.startsWith("UNSAT") ? "unsat" : "sat";
};

export const readProofRecords = (): ModuleProofRecord[] => {
  if (!existsSync(PROOFS_PATH)) {
    console.error("Run conformance:record-proofs first");
    process.exit(1);
  }
  const filter = getOption("--filter");
  const skip = getOption("--skip");
  const records: ModuleProofRecord[] = JSON.parse(readFileSync(PROOFS_PATH, "utf8"));
  return records.filter(
    (record) =>
      (filter === undefined || record.id.includes(filter)) &&
      (skip === undefined || !record.id.includes(skip)),
  );
};

const libraryModules = getLibraryModules();

export const readModule = (path: string, name: string) => {
  const file = [
    join(dirname(path), `${name}.tla`),
    libraryModules.get(name),
    join(CORPORA_DIRECTORY, "tlapm/library", `${name}.tla`),
  ].find((candidate) => candidate !== undefined && existsSync(candidate));
  return file === undefined ? undefined : { file, source: readFileSync(file, "utf8") };
};

export const getModuleLoader = (path: string) => (name: string) => readModule(path, name)?.source;

export const getModuleObligations = (path: string, encode: [number, string][] = []) =>
  getObligations(path, readFileSync(path, "utf8"), (name) => readModule(path, name), encode);

export const getModuleEncodings = (
  path: string,
  ids: number[],
  prover: string,
  isEncoded = (_obligation: NativeObligation) => true,
) => {
  const listed = getModuleObligations(path).obligations;
  const indexes = new Map(ids.map((id) => [id, getObligationIndex(listed, id)]));
  const encoded = ids.filter((id) => {
    const index = indexes.get(id) ?? -1;
    return index !== -1 && isEncoded(listed[index]);
  });
  const encodings = getModuleObligations(
    path,
    encoded.map((id): [number, string] => [indexes.get(id) ?? -1, prover]),
  ).encodings;
  return {
    obligations: new Map(listed.map((obligation) => [obligation.id, obligation])),
    encodings: new Map(encoded.map((id, index) => [id, encodings[index]])),
  };
};

export const printResults = <Result extends { verdict: string }>(
  results: Result[],
  verdicts: readonly Result["verdict"][],
  shown: Result["verdict"][],
  describe: (result: Result) => string,
) => {
  const counts = Map.groupBy(results, (result) => result.verdict);
  console.log(
    verdicts.map((verdict) => `${counts.get(verdict)?.length ?? 0} ${verdict}`).join(", "),
  );
  const listed = results.filter((result) => shown.includes(result.verdict));
  (process.argv.includes("--verbose") ? listed : listed.slice(0, 20)).forEach((result) =>
    console.log(describe(result)),
  );
};
