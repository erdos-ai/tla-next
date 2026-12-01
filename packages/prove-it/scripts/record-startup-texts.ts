import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

const jarPath = process.env.TLA2TOOLS_JAR;
if (!jarPath) {
  console.error("Set TLA2TOOLS_JAR to the path of tla2tools.jar");
  process.exit(1);
}

const OUTPUT_PATH = join(
  import.meta.dirname,
  "../native/crates/prove-it-cli/tests/startup-texts.txt",
);

const VARYING = [
  "TLC2 Version",
  "Running ",
  "Parsing file",
  "Semantic processing",
  "Linting of module",
  "Starting...",
  "Computing initial states",
  "Finished computing initial states",
  "Finished in",
  "Picked up JAVA_TOOL_OPTIONS",
];

interface Cell {
  name: string;
  spec: string;
  config: string;
}

interface Behavior {
  variables: string;
  definitions: string[];
  config: string[];
}

const RING = [
  "Range(f) == {f[x] : x \\in DOMAIN f}",
  "IsSimpleCycle(S, r) ==",
  "  LET F[i \\in 1..Cardinality(S)] ==",
  "        IF i = 1 THEN << CHOOSE s \\in S : TRUE >>",
  "        ELSE LET seq == F[i-1]",
  "                 head == Head(seq)",
  "             IN << r[head] >> \\o F[i-1]",
  "  IN Range(F[Cardinality(S)]) = S",
  "RingOfNodes == CHOOSE r \\in [Node -> Node] : IsSimpleCycle(Node, r)",
];

const BEFORE = 'Before == {"b" \\o "x", "a" \\o "x"}';
const AFTER = 'After == {"d" \\o "x", "c" \\o "x"}';

const KEPT: Behavior = {
  variables: "ring",
  definitions: ["Init == ring = RingOfNodes", "Next == ring' = ring"],
  config: [],
};

const COUNTED: Behavior = {
  variables: "count, ring",
  definitions: [
    "Init == count = 0 /\\ ring = RingOfNodes",
    "Next == count' = count + 1 /\\ ring' = ring",
    "Inv == count < 2",
  ],
  config: ["INVARIANT Inv"],
};

const PERMUTED = [
  "Picked == CHOOSE n \\in 1..9 : \\E p \\in Permutations(1..9) : p[1] = n /\\ p[9] = 1",
];

const PICKED: Behavior = {
  variables: "count, picked",
  definitions: [
    "Init == count = 0 /\\ picked = Picked",
    "Next == count' = count + 1 /\\ picked' = picked",
    "Inv == count < 2",
  ],
  config: ["INVARIANT Inv"],
};

const getCell = (name: string, definitions: string[], prints: string[], behavior = KEPT) => ({
  name,
  spec: [
    "---- MODULE M ----",
    "EXTENDS Naturals, Sequences, FiniteSets, TLC",
    "CONSTANT Node",
    `VARIABLE ${behavior.variables}`,
    ...definitions,
    ...prints.map((print) => `ASSUME PrintT(${print})`),
    ...behavior.definitions,
    "====",
  ].join("\n"),
  config: [
    "CONSTANT Node = {n1, n2, n3, n4, n5, n6}",
    "INIT Init",
    "NEXT Next",
    ...behavior.config,
  ].join("\n"),
});

const cells: Cell[] = [
  getCell("ring", RING, ["RingOfNodes"]),
  getCell("ring between strings", [BEFORE, ...RING, AFTER], ["RingOfNodes", "Before", "After"]),
  getCell("ring violation", RING, [], COUNTED),
  getCell("permutations violation", PERMUTED, [], PICKED),
];

const record = (cell: Cell, workers: number) => {
  const directory = mkdtempSync(join(tmpdir(), "prove-it-startup-"));
  writeFileSync(join(directory, "M.tla"), `${cell.spec}\n`);
  writeFileSync(join(directory, "M.cfg"), `${cell.config}\n`);
  const result = spawnSync(
    "java",
    [
      "-cp",
      jarPath,
      "tlc2.TLC",
      "-workers",
      String(workers),
      "-nowarning",
      "-fp",
      "0",
      "-lncheck",
      "final",
      "-noGenerateSpecTE",
      "-config",
      "M.cfg",
      "M.tla",
    ],
    { cwd: directory, encoding: "utf8" },
  );
  rmSync(directory, { recursive: true, force: true });
  const lines = `${result.stdout}${result.stderr}`
    .split("\n")
    .filter((line) => !VARYING.some((prefix) => line.startsWith(prefix)));
  return { exit: result.status, output: lines.join("\n").trimEnd() };
};

const blocks = cells.flatMap((cell) => [
  `### ${cell.name}`,
  "--- spec",
  cell.spec,
  "--- config",
  cell.config,
  ...[1, 4].flatMap((workers) => {
    const recorded = record(cell, workers);
    return [`--- workers ${workers} exit ${recorded.exit}`, recorded.output];
  }),
]);
writeFileSync(OUTPUT_PATH, `${blocks.join("\n")}\n### end\n`);
console.log(`Wrote ${OUTPUT_PATH}`);
