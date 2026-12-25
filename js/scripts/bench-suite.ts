import { spawnSync } from "node:child_process";
import {
  appendFileSync,
  existsSync,
  mkdirSync,
  mkdtempSync,
  readdirSync,
  readFileSync,
  rmSync,
  statSync,
  symlinkSync,
  writeFileSync,
} from "node:fs";
import { availableParallelism, cpus, loadavg, release, tmpdir, totalmem } from "node:os";
import { dirname, join } from "node:path";

import { EXPECTED_PATH, getOption, LIBRARY_PATH, linkLibraryModules, TLC_SEED } from "./corpora";

interface SuiteModel {
  id: string;
  directory: string;
  spec: string;
  config: string;
  style: string;
  isUsingLibrary?: boolean;
  // Runs TLC and TLA Next as a user does by default, without -nowarning.
  isWarningEnabled?: boolean;
  expected?: ExpectedResult;
}

interface Outcome {
  verdict: string;
  message?: string;
  generatedStates?: number;
  distinctStates?: number;
  depth?: number;
}

interface Checker {
  name: string;
  getCommand: (model: SuiteModel, metadataDirectory: string) => string[];
  getDirectory?: (model: SuiteModel) => string;
  parse: (stdout: string, stderr: string) => Outcome;
  // tla-rs counts transitions where TLC counts generated states, which differ by the initial states.
  isCountingGenerated: boolean;
  // TLC on several workers can report a depth past the search's, as its workers don't keep to levels.
  isDepthExact: boolean;
}

interface Measurement extends Outcome {
  wallMilliseconds: number;
  cpuMilliseconds: number;
  maxRssMegabytes: number;
  exitCode: number | null;
}

interface ExpectedResult {
  id: string;
  status?: string;
  generatedStates?: number;
  distinctStates?: number;
  depth?: number;
  tlcMilliseconds?: number;
}

type Verdict = "agrees" | "disagrees" | "unchecked" | "fails" | "times out";

const PACKAGE_DIRECTORY = join(import.meta.dirname, "..");
const REPO_ROOT = join(PACKAGE_DIRECTORY, "..");
const CLI_PATH = join(PACKAGE_DIRECTORY, "dist/cli.js");
const BINARY_PATH = join(PACKAGE_DIRECTORY, "dist/tla-next");
const AOT_BINARY_PATH = join(PACKAGE_DIRECTORY, "dist/tla-next-aot");
const NATIVE_PATH = process.env.TLA_NEXT_NATIVE ?? join(REPO_ROOT, "target/release/tla-next");
const MODELS: SuiteModel[] = JSON.parse(
  readFileSync(join(import.meta.dirname, getOption("--suite") ?? "bench-suite.json"), "utf8"),
);
const runs = Number(getOption("--runs") ?? 3);
const filter = getOption("--filter");
const timeoutOption = getOption("--timeout");
const timeoutSeconds = timeoutOption === undefined ? undefined : Number(timeoutOption);
const outPath = getOption("--out") ?? join(PACKAGE_DIRECTORY, ".bench-suite.json");
const markdownPath = getOption("--markdown");
const jarPath = process.env.TLA2TOOLS_JAR ?? "";
const tlcXmx = process.env.TLA_TLC_XMX ?? "4g";
const tlaTsPath = process.env.TLA_TS_CLI ?? "";
const tlaRsPath = process.env.TLA_RS_BIN ?? "";
const baseBinaryPath = process.env.TLA_NEXT_BASE_BINARY ?? "";
const baseAotBinaryPath = process.env.TLA_NEXT_BASE_AOT_BINARY ?? "";
const baseNativePath = process.env.TLA_NEXT_BASE_NATIVE ?? "";

if (
  !Number.isInteger(runs) ||
  runs < 1 ||
  (timeoutSeconds !== undefined && !(timeoutSeconds > 0))
) {
  console.error("--runs takes a whole number from 1, and --timeout a number of seconds above 0");
  process.exit(1);
}

if (!existsSync(CLI_PATH)) {
  console.error("Build the package first with bun run build");
  process.exit(1);
}

const LIBRARY_OPTION = `-DTLA-Library=${LIBRARY_PATH}`;

const getTlaTsArguments = (model: SuiteModel) =>
  model.isUsingLibrary
    ? [LIBRARY_OPTION, "tlc2.TLC", "-config", model.config, model.spec]
    : [model.spec, "-config", model.config];

const getFailureLines = (output: string) => {
  const lines = output
    .split("\n")
    .map((line) => line.trim())
    .filter((line) => line !== "" && !line.startsWith("Picked up"));
  const errors = lines.filter((line) => /error|exception|unsupported|not supported/i.test(line));
  return (errors.length > 0 ? errors : lines.slice(-3)).slice(0, 3).join(" | ").slice(0, 300);
};

const readNumber = (text: string | undefined) =>
  text === undefined ? undefined : Number(text.replaceAll(",", ""));

const parseTlcOutput = (stdout: string, stderr: string): Outcome => {
  const output = `${stdout}${stderr}`;
  const statistics = [
    ...output.matchAll(/([\d,]+) states? generated, ([\d,]+) distinct states? found/g),
  ].at(-1);
  const counts = {
    generatedStates: readNumber(statistics?.[1]),
    distinctStates: readNumber(statistics?.[2]),
    depth: readNumber(/The depth of the complete state graph search is (\d+)/.exec(output)?.[1]),
  };
  const violation =
    /Error: Invariant (\S+) is violated/.exec(output) ??
    /Error: Action property (\S+) is violated/.exec(output) ??
    /Error: Temporal properties were violated/.exec(output) ??
    /Error: Temporal property (\S+) was violated/.exec(output) ??
    /Error: Deadlock reached/.exec(output);
  if (output.includes("No error has been found")) return { verdict: "success", ...counts };
  if (violation === null) return { verdict: "error", message: getFailureLines(output) };
  const kind = violation[0].includes("Invariant")
    ? "invariant"
    : violation[0].includes("Action")
      ? "action property"
      : violation[0].includes("Temporal")
        ? "temporal"
        : "deadlock";
  return { verdict: violation[1] ? `${kind} ${violation[1]}` : kind, ...counts };
};

const parseTlaRsOutput = (stdout: string, stderr: string): Outcome => {
  const parse = (text: string): Record<string, unknown> | undefined => {
    try {
      return JSON.parse(text);
    } catch {
      return undefined;
    }
  };
  const start = stdout.search(/^\{/m);
  const report = start === -1 ? undefined : parse(stdout.slice(start));
  if (report === undefined)
    return { verdict: "error", message: getFailureLines(`${stdout}${stderr}`) };
  const statistics = (report.stats ?? {}) as Record<string, number | undefined>;
  const counts = {
    generatedStates: statistics.transitions,
    distinctStates: statistics.states_explored,
    depth: statistics.max_depth,
  };
  switch (report.status) {
    case "ok":
    case "success":
    case "passed":
    case "no_violation":
      return { verdict: "success", ...counts };
    case "invariant_violation":
      return { verdict: `invariant ${report.invariant_name}`, ...counts };
    case "deadlock":
      return { verdict: "deadlock", ...counts };
    case "liveness_violation":
      return { verdict: "temporal", ...counts };
    default:
      return { verdict: "error", message: `${report.status}: ${report.error ?? ""}`.slice(0, 300) };
  }
};

const getTlcOptions = (workers: string, model: SuiteModel, metadataDirectory: string) => [
  "-workers",
  workers,
  ...(model.isWarningEnabled ? [] : ["-nowarning"]),
  "-seed",
  String(TLC_SEED),
  "-fp",
  "0",
  "-lncheck",
  "final",
  "-noGenerateSpecTE",
  "-metadir",
  metadataDirectory,
  "-config",
  model.config,
  model.spec,
];

const getCliArguments = (model: SuiteModel, metadataDirectory: string, workers = "1") => [
  ...(model.isUsingLibrary ? [LIBRARY_OPTION, "tlc2.TLC"] : []),
  ...getTlcOptions(workers, model, metadataDirectory),
];

const getNativeCommand =
  (binaryPath: string, workers: string) => (model: SuiteModel, metadataDirectory: string) => [
    binaryPath,
    ...getCliArguments(model, metadataDirectory, workers),
  ];

const getTlcCommand = (workers: string) => (model: SuiteModel, metadataDirectory: string) => [
  "java",
  ...(model.isUsingLibrary ? [LIBRARY_OPTION] : []),
  "-XX:+UseParallelGC",
  `-Xmx${tlcXmx}`,
  "-cp",
  jarPath,
  "tlc2.TLC",
  ...getTlcOptions(workers, model, metadataDirectory),
];

// tla-ts's own benchmark runs both checkers under Node with this heap.
const getNodeCommand =
  (cliPath: string, getArguments: (model: SuiteModel, metadataDirectory: string) => string[]) =>
  (model: SuiteModel, metadataDirectory: string) => [
    "node",
    "--max-old-space-size=6144",
    cliPath,
    ...getArguments(model, metadataDirectory),
  ];

const getBunCommand = (model: SuiteModel, metadataDirectory: string) => [
  process.execPath,
  CLI_PATH,
  ...getCliArguments(model, metadataDirectory),
];

const TLA_RS_DIRECTORY = mkdtempSync(join(tmpdir(), "tla-next-bench-tla-rs-"));
const linkFiles = (source: string, target: string) =>
  readdirSync(source)
    .filter((name) => statSync(join(source, name)).isFile() && !existsSync(join(target, name)))
    .forEach((name) => symlinkSync(join(source, name), join(target, name)));
const getTlaRsDirectory = (model: SuiteModel) => {
  if (!model.isUsingLibrary) return model.directory;
  const directory = join(TLA_RS_DIRECTORY, model.id.replaceAll(/[^A-Za-z0-9_.-]/g, "_"));
  if (!existsSync(directory)) {
    mkdirSync(directory);
    linkFiles(model.directory, directory);
    linkFiles(LIBRARY_PATH, directory);
  }
  return directory;
};
const getTlaRsCommand = (model: SuiteModel) => [
  tlaRsPath,
  model.spec,
  "--config",
  model.config,
  "--json",
  "--max-states",
  "2000000000",
  "--max-depth",
  "100000000",
];

const TLC_STYLE = { parse: parseTlcOutput, isCountingGenerated: true, isDepthExact: true };
const ALL_CHECKERS: (Checker & { isAvailable: boolean })[] = [
  { name: "tlc", getCommand: getTlcCommand("1"), ...TLC_STYLE, isAvailable: existsSync(jarPath) },
  {
    name: "tlc-auto",
    getCommand: getTlcCommand("auto"),
    ...TLC_STYLE,
    isDepthExact: false,
    isAvailable: existsSync(jarPath),
  },
  {
    name: "tla-ts",
    getCommand: getNodeCommand(tlaTsPath, getTlaTsArguments),
    ...TLC_STYLE,
    isAvailable: existsSync(tlaTsPath),
  },
  {
    name: "tla-rs",
    getCommand: getTlaRsCommand,
    getDirectory: getTlaRsDirectory,
    parse: parseTlaRsOutput,
    isCountingGenerated: false,
    isDepthExact: true,
    isAvailable: existsSync(tlaRsPath),
  },
  {
    name: "tla-next",
    getCommand: (model, metadataDirectory) => [
      BINARY_PATH,
      ...getCliArguments(model, metadataDirectory),
    ],
    ...TLC_STYLE,
    isAvailable: existsSync(BINARY_PATH),
  },
  {
    name: "tla-next-aot",
    getCommand: (model, metadataDirectory) => [
      AOT_BINARY_PATH,
      ...getCliArguments(model, metadataDirectory),
    ],
    ...TLC_STYLE,
    isAvailable: existsSync(AOT_BINARY_PATH),
  },
  {
    name: "tla-next-base",
    getCommand: (model, metadataDirectory) => [
      baseBinaryPath,
      ...getCliArguments(model, metadataDirectory),
    ],
    ...TLC_STYLE,
    isAvailable: baseBinaryPath !== "" && existsSync(baseBinaryPath),
  },
  {
    name: "tla-next-base-aot",
    getCommand: (model, metadataDirectory) => [
      baseAotBinaryPath,
      ...getCliArguments(model, metadataDirectory),
    ],
    ...TLC_STYLE,
    isAvailable: baseAotBinaryPath !== "" && existsSync(baseAotBinaryPath),
  },
  {
    name: "native",
    getCommand: getNativeCommand(NATIVE_PATH, "1"),
    ...TLC_STYLE,
    isAvailable: existsSync(NATIVE_PATH),
  },
  {
    name: "native-auto",
    getCommand: getNativeCommand(NATIVE_PATH, "auto"),
    ...TLC_STYLE,
    isDepthExact: false,
    isAvailable: existsSync(NATIVE_PATH),
  },
  {
    name: "native-base",
    getCommand: getNativeCommand(baseNativePath, "1"),
    ...TLC_STYLE,
    isAvailable: baseNativePath !== "" && existsSync(baseNativePath),
  },
  {
    name: "native-base-auto",
    getCommand: getNativeCommand(baseNativePath, "auto"),
    ...TLC_STYLE,
    isDepthExact: false,
    isAvailable: baseNativePath !== "" && existsSync(baseNativePath),
  },
  { name: "tla-next-bun", getCommand: getBunCommand, ...TLC_STYLE, isAvailable: true },
  {
    name: "tla-next-node",
    getCommand: getNodeCommand(CLI_PATH, getCliArguments),
    ...TLC_STYLE,
    isAvailable: true,
  },
];
const resolveChecker = (name: string): (Checker & { isAvailable: boolean }) | undefined => {
  const existing = ALL_CHECKERS.find((checker) => checker.name === name);
  if (existing !== undefined) return existing;
  const scaled = /^(tlc|native):([1-9]\d*)$/.exec(name);
  if (scaled === null) return undefined;
  const [, kind, workers] = scaled;
  return kind === "tlc"
    ? {
        name,
        getCommand: getTlcCommand(workers),
        ...TLC_STYLE,
        isDepthExact: workers === "1",
        isAvailable: existsSync(jarPath),
      }
    : {
        name,
        getCommand: getNativeCommand(NATIVE_PATH, workers),
        ...TLC_STYLE,
        isDepthExact: workers === "1",
        isAvailable: existsSync(NATIVE_PATH),
      };
};

const requested = getOption("--checkers")?.split(",");
const resolved = requested?.map((name) => [name, resolveChecker(name)] as const);
const unknown = resolved?.filter(([, checker]) => checker === undefined).map(([name]) => name);
if (unknown !== undefined && unknown.length > 0) {
  console.error(`Unknown checkers: ${unknown.join(", ")}`);
  process.exit(1);
}
const candidates =
  resolved === undefined
    ? ALL_CHECKERS
    : resolved.map(([, checker]) => checker as Checker & { isAvailable: boolean });
const missing = candidates.filter((checker) => !checker.isAvailable);
missing.forEach((checker) =>
  console.warn(
    `Leaving out ${checker.name}: set TLA2TOOLS_JAR, TLA_TS_CLI, TLA_RS_BIN, TLA_NEXT_BASE_BINARY, TLA_NEXT_BASE_AOT_BINARY and TLA_NEXT_BASE_NATIVE, and build dist/tla-next and dist/tla-next-aot, and the native binary`,
  ),
);
if (requested !== undefined && missing.length > 0) process.exit(1);
const checkers = candidates.filter((checker) => checker.isAvailable);
const baseline = ["native", "native:1", "tla-next", "tla-next-bun", "tla-next-node"].find((name) =>
  checkers.some((checker) => checker.name === name),
);
const isTlaNext = (name: string) => name.startsWith("tla-next") || name.startsWith("native");

const environment = Object.fromEntries(
  Object.entries(process.env).filter((entry) => entry[0] !== "TLA_NEXT_ENGINE"),
);

const run = (command: string[], cwd: string, settings: Record<string, string> = {}) => {
  const result = Bun.spawnSync({
    cmd: command,
    cwd,
    env: { ...environment, ...settings },
    stdout: "pipe",
    stderr: "pipe",
    ...(timeoutSeconds === undefined
      ? {}
      : { timeout: timeoutSeconds * 1000, killSignal: "SIGKILL" }),
  });
  return {
    result,
    stdout: result.stdout.toString(),
    stderr: result.stderr.toString(),
    output: `${result.stdout.toString()}${result.stderr.toString()}`,
  };
};

const measure = (checker: Checker, model: SuiteModel): Measurement => {
  const metadataDirectory = mkdtempSync(join(tmpdir(), "tla-next-bench-"));
  const command = checker.getCommand(model, metadataDirectory);
  const directory = checker.getDirectory?.(model) ?? model.directory;
  const startedAt = performance.now();
  let execution: ReturnType<typeof run>;
  try {
    execution = run(command, directory);
  } catch (error) {
    rmSync(metadataDirectory, { recursive: true, force: true });
    return {
      verdict: "error",
      message: `could not start: ${error instanceof Error ? error.message : String(error)}`,
      wallMilliseconds: 0,
      cpuMilliseconds: 0,
      maxRssMegabytes: 0,
      exitCode: null,
    };
  }
  const wallMilliseconds = performance.now() - startedAt;
  rmSync(metadataDirectory, { recursive: true, force: true });
  const isTimedOut = execution.result.exitedDueToTimeout === true;
  const parsed: Outcome = isTimedOut
    ? { verdict: "timeout", message: `timed out after ${timeoutSeconds} s` }
    : checker.parse(execution.stdout, execution.stderr);
  // A process the kernel stopped, such as for running out of memory, reports no error of its own.
  const exitCode = execution.result.exitCode;
  const checked: Outcome =
    parsed.verdict === "success" && exitCode !== 0
      ? {
          verdict: "error",
          message: `reported success, then exited with ${exitCode ?? execution.result.signalCode}`,
        }
      : parsed;
  const outcome =
    checked.verdict === "error" && execution.result.signalCode
      ? {
          ...checked,
          message: `stopped by ${execution.result.signalCode} at ${Math.round(execution.result.resourceUsage.maxRSS / 1024 / 1024)} MB resident`,
        }
      : checked;
  return {
    ...outcome,
    wallMilliseconds,
    cpuMilliseconds: Number(execution.result.resourceUsage.cpuTime.total) / 1000,
    maxRssMegabytes: execution.result.resourceUsage.maxRSS / 1024 / 1024,
    exitCode,
  };
};

const getMedian = (values: number[]) => {
  const sorted = [...values].sort((left, right) => left - right);
  const middle = Math.floor(sorted.length / 2);
  return sorted.length % 2 === 1 ? sorted[middle] : (sorted[middle - 1] + sorted[middle]) / 2;
};

const getVersion = (command: string[]) => {
  const result = spawnSync(command[0], command.slice(1), { encoding: "utf8" });
  return `${result.stdout}${result.stderr}`
    .split("\n")
    .find((line) => line.trim() !== "" && !line.startsWith("Picked up"))
    ?.trim();
};

const getCommit = (path: string) => {
  const git = (args: string[]) =>
    spawnSync("git", ["-C", path, ...args], { encoding: "utf8" }).stdout.trim();
  const commit = git(["rev-parse", "--short", "HEAD"]);
  return git(["status", "--porcelain", "--untracked-files=no"]) === "" ? commit : `${commit}+local`;
};

const getPackageVersion = (cliPath: string) => {
  const manifest = join(dirname(cliPath), "..", "package.json");
  return existsSync(manifest) ? JSON.parse(readFileSync(manifest, "utf8")).version : undefined;
};

const expectedById = new Map(
  (JSON.parse(readFileSync(EXPECTED_PATH, "utf8")) as ExpectedResult[]).map((result) => [
    result.id,
    result,
  ]),
);

const machine = {
  date: new Date().toISOString(),
  cores: availableParallelism(),
  cpu: cpus()[0]?.model,
  memoryGigabytes: Math.round(totalmem() / 1024 ** 3),
  kernel: release(),
  bun: Bun.version,
  node: getVersion(["node", "--version"]),
  java: jarPath ? getVersion(["java", "-version"]) : undefined,
  tlc:
    jarPath &&
    /TLC2 Version [^\n]*/
      .exec(run(["java", "-cp", jarPath, "tlc2.TLC"], tmpdir()).output)?.[0]
      .replace(/\$\{git\.shortRevision\}/, process.env.TLC_COMMIT?.slice(0, 7) ?? "?"),
  tlcXmx: jarPath ? tlcXmx : undefined,
  tlaTs: tlaTsPath ? getPackageVersion(tlaTsPath) : undefined,
  tlaRs: tlaRsPath ? getVersion([tlaRsPath, "--version"]) : undefined,
  tlaNext: getCommit(PACKAGE_DIRECTORY),
  tlaNextBase: baseBinaryPath ? getCommit(dirname(baseBinaryPath)) : undefined,
  timeoutSeconds,
  loadAverageAtStart: loadavg(),
};
console.log(machine);

if (MODELS.some((model) => model.isUsingLibrary)) linkLibraryModules();

const models = MODELS.filter((model) => filter === undefined || model.id.includes(filter)).map(
  (model) => ({
    ...model,
    directory: join(REPO_ROOT, model.directory),
    config: model.config.includes("/") ? join(REPO_ROOT, model.config) : model.config,
  }),
);
const unfetched = models.filter((model) => !existsSync(model.directory));
if (unfetched.length > 0) {
  console.error(
    `Fetch the corpora of ${unfetched.map((model) => model.id).join(", ")} first with bun scripts/fetch-corpora.ts`,
  );
  process.exit(1);
}

const describeOutcome = (outcome: Outcome | undefined, isCountingGenerated = true) =>
  outcome === undefined
    ? "?"
    : `${outcome.verdict} ${isCountingGenerated ? (outcome.generatedStates ?? "?") : "-"}/${outcome.distinctStates ?? "?"} depth ${outcome.depth ?? "?"}`;

const VERDICT_KINDS = [
  "success",
  "deadlock",
  "temporal",
  "invariant",
  "action property",
  "assumption",
];

const splitVerdict = (verdict: string) => {
  const kind = VERDICT_KINDS.find((each) => verdict === each || verdict.startsWith(`${each} `));
  return { kind: kind ?? verdict, name: kind === undefined ? "" : verdict.slice(kind.length + 1) };
};

const isSameVerdict = (left: string, right: string) => {
  const [first, second] = [splitVerdict(left), splitVerdict(right)];
  return first.kind === second.kind && (!first.name || !second.name || first.name === second.name);
};

const isMatching = (outcome: Outcome, reference: Outcome | undefined, checker: Checker) =>
  reference !== undefined &&
  isSameVerdict(outcome.verdict, reference.verdict) &&
  outcome.distinctStates === reference.distinctStates &&
  (!checker.isDepthExact ||
    outcome.depth === undefined ||
    reference.depth === undefined ||
    outcome.depth === reference.depth) &&
  (!checker.isCountingGenerated || outcome.generatedStates === reference.generatedStates);

const RECORDED_VERDICTS: Record<string, string> = {
  success: "success",
  deadlock: "deadlock",
  "invariant-violation": "invariant",
  "liveness-violation": "temporal",
  "property-violation": "action property",
  "assumption-violation": "assumption",
};

const isSingleWorkerTlc = (name: string) => name === "tlc" || name === "tlc:1";
const isTlcRequested = checkers.some((checker) => isSingleWorkerTlc(checker.name));

const results = models.map((model, index) => {
  const expected = model.expected ?? expectedById.get(model.id);
  const recorded: Outcome | undefined =
    expected?.distinctStates === undefined
      ? undefined
      : {
          verdict: RECORDED_VERDICTS[expected.status ?? ""] ?? expected.status ?? "?",
          generatedStates: expected.generatedStates,
          distinctStates: expected.distinctStates,
          depth: expected.depth,
        };
  const measurementsByChecker = new Map<string, Measurement[]>(
    checkers.map((checker) => [checker.name, []]),
  );
  const stopped = new Set<string>();
  let reference = recorded;
  for (let round = 0; round < runs; round++) {
    checkers
      .filter((checker) => !stopped.has(checker.name))
      .forEach((checker) => {
        const measurement = measure(checker, model);
        measurementsByChecker.get(checker.name)?.push(measurement);
        if (isSingleWorkerTlc(checker.name) && round === 0 && measurement.verdict !== "error") {
          reference = measurement.verdict === "timeout" ? reference : measurement;
        }
        if (
          measurement.verdict === "error" ||
          measurement.verdict === "timeout" ||
          (!isSingleWorkerTlc(checker.name) &&
            reference !== undefined &&
            !isMatching(measurement, reference, checker))
        ) {
          stopped.add(checker.name);
        }
      });
  }
  const prober = checkers.find((checker) => checker.name === baseline);
  const engineLine =
    baseline === "native" || baseline?.startsWith("native:")
      ? undefined
      : run(
          prober?.getCommand(model, tmpdir()) ?? getBunCommand(model, tmpdir()),
          model.directory,
          { TLA_NEXT_ENGINE: "debug" },
        )
          .output.match(/^\[engine\] .*$/gm)
          ?.at(-1);
  const measurements = Object.fromEntries(
    checkers.map((checker) => {
      const all = measurementsByChecker.get(checker.name) ?? [];
      const failure = all.find(
        (measurement) => measurement.verdict === "error" || measurement.verdict === "timeout",
      );
      const verdict: Verdict =
        failure?.verdict === "timeout"
          ? "times out"
          : failure !== undefined
            ? "fails"
            : reference === undefined
              ? "unchecked"
              : all.every((measurement) => isMatching(measurement, reference, checker))
                ? "agrees"
                : "disagrees";
      const shown =
        all.find(
          (measurement) =>
            measurement.verdict !== "timeout" && !isMatching(measurement, reference, checker),
        ) ??
        all.find((measurement) => measurement.verdict !== "timeout") ??
        all[0];
      const walls = all.map((measurement) => measurement.wallMilliseconds);
      return [
        checker.name,
        {
          verdict,
          outcome: describeOutcome(shown, checker.isCountingGenerated),
          message: failure?.message,
          wallMilliseconds: Math.round(getMedian(walls)),
          minimumWallMilliseconds: Math.round(Math.min(...walls)),
          maximumWallMilliseconds: Math.round(Math.max(...walls)),
          cpuMilliseconds: Math.round(
            getMedian(all.map((measurement) => measurement.cpuMilliseconds)),
          ),
          maxRssMegabytes: Math.round(
            getMedian(all.map((measurement) => measurement.maxRssMegabytes)),
          ),
          runs: all,
        },
      ];
    }),
  );
  const problems = [
    ...(reference === undefined && isTlcRequested
      ? ["no run or recording of TLC to check against"]
      : []),
    ...checkers
      .filter(
        (checker) =>
          isTlaNext(checker.name) &&
          measurements[checker.name].verdict !== "agrees" &&
          measurements[checker.name].verdict !== "unchecked",
      )
      .map((checker) => `${checker.name} ${measurements[checker.name].verdict}`),
  ];
  console.log(
    `[${index + 1}/${models.length}] ${model.id}  reference ${describeOutcome(reference)}\n  ${checkers
      .map(
        (checker) =>
          `${checker.name} ${measurements[checker.name].wallMilliseconds}ms/${measurements[checker.name].cpuMilliseconds}ms cpu ${measurements[checker.name].verdict}${measurements[checker.name].verdict === "agrees" ? "" : ` (${measurements[checker.name].message ?? measurements[checker.name].outcome})`}`,
      )
      .join("\n  ")}\n  ${engineLine ?? "[engine] no report"}`,
  );
  if (problems.length > 0) console.error(`!!! ${model.id}: ${problems.join(", ")}`);
  return {
    id: model.id,
    style: model.style,
    expectedTlcMilliseconds: expected?.tlcMilliseconds,
    reference: reference && describeOutcome(reference),
    distinctStates: reference?.distinctStates,
    problems,
    engine: engineLine?.replace(/^\[engine\] /, ""),
    measurements,
  };
});

rmSync(TLA_RS_DIRECTORY, { recursive: true, force: true });
writeFileSync(
  outPath,
  `${JSON.stringify({ machine: { ...machine, loadAverageAtEnd: loadavg() }, runs, baseline, checkers: checkers.map((checker) => checker.name), results }, null, 2)}\n`,
);

type Result = (typeof results)[number];
const formatSeconds = (milliseconds: number | undefined) =>
  milliseconds === undefined ? "-" : (milliseconds / 1000).toFixed(2);
const getRatio = (
  result: Result,
  numerator: string,
  metric: "wallMilliseconds" | "cpuMilliseconds",
) => {
  const top = result.measurements[numerator];
  const bottom = baseline === undefined ? undefined : result.measurements[baseline];
  const isComparable =
    top !== undefined &&
    bottom !== undefined &&
    (top.verdict === "agrees" || top.verdict === "unchecked") &&
    top.verdict === bottom.verdict;
  return isComparable ? top[metric] / bottom[metric] : undefined;
};
const formatRatio = (ratio: number | undefined) =>
  ratio === undefined ? "-" : `${ratio.toFixed(2)}x`;
const getGeometricMean = (ratios: (number | undefined)[]) => {
  const defined = ratios.filter((ratio) => ratio !== undefined);
  return defined.length === 0
    ? undefined
    : Math.exp(defined.reduce((sum, ratio) => sum + Math.log(ratio), 0) / defined.length);
};
const getEngineLabel = (engine: string | undefined) =>
  engine === undefined
    ? "?"
    : engine.startsWith("checked")
      ? "ran"
      : engine.startsWith("found")
        ? "searched"
        : engine.replace(/ after \d+ ms/, "").split(":")[0];
const formatCell = (result: Result, name: string) => {
  const measurement = result.measurements[name];
  const time = `${formatSeconds(measurement.wallMilliseconds)} (${formatSeconds(measurement.cpuMilliseconds)})`;
  return measurement.verdict === "agrees"
    ? time
    : measurement.verdict === "unchecked"
      ? `${time} unchecked`
      : measurement.verdict;
};
const competitors = checkers.filter((checker) => checker.name !== baseline);

console.log(
  `\nMedian of ${runs} runs; wall seconds (CPU seconds); speedups over ${baseline ?? "nothing"}`,
);
console.table(
  results.map((result) => ({
    model: result.id.length > 40 ? `…${result.id.slice(-39)}` : result.id,
    distinct: result.distinctStates,
    ...Object.fromEntries(
      checkers.map((checker) => [checker.name, formatCell(result, checker.name)]),
    ),
    engine: getEngineLabel(result.engine),
  })),
);
const summary = competitors.map((checker) => ({
  name: checker.name,
  wall: getGeometricMean(
    results.map((result) => getRatio(result, checker.name, "wallMilliseconds")),
  ),
  cpu: getGeometricMean(results.map((result) => getRatio(result, checker.name, "cpuMilliseconds"))),
  agreeing: results.filter((result) => result.measurements[checker.name].verdict === "agrees")
    .length,
}));
console.log(`Geometric mean speedup of ${baseline} (wall, CPU) on the models both finish:`);
summary.forEach((row) =>
  console.log(
    `  over ${row.name.padEnd(13)} ${formatRatio(row.wall)}, ${formatRatio(row.cpu)} (${row.agreeing}/${results.length} models)`,
  ),
);
console.log(
  `Load average at start ${machine.loadAverageAtStart.map((load) => load.toFixed(2)).join(" ")}, at end ${loadavg()
    .map((load) => load.toFixed(2))
    .join(" ")}`,
);
console.log(`Wrote ${outPath}`);

if (markdownPath !== undefined) {
  const row = (cells: (string | number | undefined)[]) =>
    `| ${cells.map((cell) => String(cell ?? "-").replaceAll("|", "\\|")).join(" | ")} |`;
  const spread = (result: Result, name: string) => {
    const measurement = result.measurements[name];
    const wall =
      measurement.runs.length > 1
        ? ` ${formatSeconds(measurement.minimumWallMilliseconds)}–${formatSeconds(measurement.maximumWallMilliseconds)}`
        : "";
    return measurement.verdict === "agrees" ? `${wall}, ${measurement.maxRssMegabytes} MB` : "";
  };
  const lines = [
    "## Checker benchmark",
    "",
    `Median wall seconds of ${runs} interleaved runs (CPU seconds; min–max wall, median peak resident memory), startup included, on ${machine.cores} cores (${machine.cpu}, ${machine.memoryGigabytes} GB). Speedups are over \`${baseline}\` at ${machine.tlaNext}, on the models where both agree with TLC on one worker. A checker that fails${timeoutSeconds === undefined ? "" : `, times out (${timeoutSeconds} s)`} or disagrees with TLC on a model says so instead of a time and takes no more runs there.`,
    "",
    row(["Checker", "Version", `${baseline} is faster (wall)`, "(CPU)", "Models agreeing"]),
    row(["---", "---", "---:", "---:", "---:"]),
    row([
      baseline,
      machine.tlaNext,
      "",
      "",
      `${results.filter((result) => baseline !== undefined && result.measurements[baseline].verdict === "agrees").length}/${results.length}`,
    ]),
    ...summary.map((entry) =>
      row([
        entry.name,
        entry.name.startsWith("tlc")
          ? machine.tlc
          : entry.name === "tla-ts"
            ? machine.tlaTs
            : entry.name === "tla-rs"
              ? machine.tlaRs
              : entry.name.startsWith("tla-next-base")
                ? machine.tlaNextBase
                : machine.tlaNext,
        formatRatio(entry.wall),
        formatRatio(entry.cpu),
        `${entry.agreeing}/${results.length}`,
      ]),
    ),
    "",
    row(["Model", "Distinct states", ...checkers.map((checker) => checker.name), "Engine"]),
    row(["---", "---:", ...checkers.map(() => "---:"), "---"]),
    ...results.map((result) =>
      row([
        result.id,
        result.distinctStates?.toLocaleString("en-US"),
        ...checkers.map(
          (checker) => `${formatCell(result, checker.name)}${spread(result, checker.name)}`,
        ),
        getEngineLabel(result.engine),
      ]),
    ),
    "",
    ...results.flatMap((result) =>
      checkers
        .filter((checker) => result.measurements[checker.name].verdict !== "agrees")
        .map(
          (checker) =>
            `- ${result.id}, ${checker.name} ${result.measurements[checker.name].verdict}: ${result.measurements[checker.name].message ?? (result.reference === undefined ? `${result.measurements[checker.name].outcome}, with no TLC result to check against` : `${result.measurements[checker.name].outcome}, where TLC gives ${result.reference}`)}`,
        ),
    ),
    "",
    `Machine: ${machine.kernel}, Bun ${machine.bun}, Node ${machine.node}, ${machine.java ?? "no Java"}; load average ${machine.loadAverageAtStart.map((load) => load.toFixed(2)).join(" ")} at start, ${loadavg()
      .map((load) => load.toFixed(2))
      .join(" ")} at end.`,
    "",
  ];
  appendFileSync(markdownPath, lines.join("\n"));
}

const failing = results.filter((result) => result.problems.length > 0);
if (failing.length > 0) {
  console.error(
    `!!! TLA Next failed or disagreed, or nothing checked it, on ${failing.map((result) => result.id).join(", ")}`,
  );
}
process.exit(failing.length > 0 ? 1 : 0);
