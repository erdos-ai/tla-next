// checkSources runs the native binary's check in-process, reading the spec's files from what it is
// given: driven through the engine with the CLI's loader, it prints what the binary prints for the
// same files.

import { describe, expect, it } from "bun:test";
import { spawnSync } from "node:child_process";
import {
  cpSync,
  existsSync,
  mkdirSync,
  mkdtempSync,
  readdirSync,
  readFileSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { cpus, release, tmpdir, totalmem, type } from "node:os";
import { dirname, join, resolve } from "node:path";

import { getTranscript } from "../../scripts/normalize-output";
import { getBuiltAddon } from "../../scripts/platform-packages";
import { fileReaders, getMachine } from "../../src/cli/shared";
import {
  checkAllSources,
  type NativeAddon,
  requireNativeAddon,
  type SourceReaders,
} from "../../src/engine/native";

const FIXTURES = join(import.meta.dirname, "../../..", "tests", "fixtures");

// A key the caller answers before the check asks is known on the first round, so a check that
// needs only those runs once; one it asks for later still comes back as needed.
describe("checkAllSources", () => {
  it("answers the seeded keys before the first round", () => {
    const rounds: string[][] = [];
    const addon: Pick<NativeAddon, "checkSources"> = {
      checkSources: (_args, known) => {
        rounds.push(known.map(([key]) => key));
        return known.some(([key]) => key === "text:M.cfg")
          ? {
              kind: "checked",
              exitCode: 0,
              out: "",
              err: "",
              files: [],
              outcome: undefined,
              thrown: undefined,
            }
          : { kind: "needed", keys: ["text:M.cfg"] };
      },
    };
    const readers = { text: (path: string) => `answer to ${path}`, cwd: () => "." };
    const machine = getMachine();
    expect(checkAllSources(addon, [], machine, readers, ["text:M.tla", "cwd"]).kind).toBe(
      "checked",
    );
    expect(rounds).toEqual([
      ["text:M.tla", "cwd"],
      ["text:M.tla", "cwd", "text:M.cfg"],
    ]);
    checkAllSources(addon, [], machine, readers, ["text:M.cfg"]);
    expect(rounds.at(-1)).toEqual(["text:M.cfg"]);
  });
  it("delivers paths with colons intact and preserves byte and missing responses", () => {
    const bytes = Uint8Array.of(1, 2, 3);
    const keys = ["read:C:/a:b", "bytes:empty", "class:missing", "class-space"];
    const addon: Pick<NativeAddon, "checkSources"> = {
      checkSources: (_args, known) => {
        if (!known.length) return { kind: "needed", keys };
        expect(known).toEqual([
          [keys[0], "C:/a:b"],
          [keys[1], bytes],
          [keys[2], undefined],
          [keys[3], "absent"],
        ]);
        return { kind: "declined", reason: "done", wasmStack: false };
      },
    };
    checkAllSources(addon, [], getMachine(), {
      read: (path) => path,
      bytes: () => bytes,
      "class-space": () => "absent",
    });
  });
});
const BINARY = join(dirname(getBuiltAddon() ?? ""), "bin", "tla-next");
const JARS = join(import.meta.dirname, "../../../crates/tla-next-check/fixtures");

interface Case {
  name: string;
  fixture: string;
  files?: Record<string, string>;
  removed?: string[];
  // The Java launch in front of TLC's options, such as the tla2tools.jar on the class path.
  java?: string[];
  args: string[];
}

const CASES: Case[] = [
  { name: "a spec that holds", fixture: "counter", args: ["-deadlock", "Counter.tla"] },
  {
    name: "an invariant of a spec that extends a module beside it, violated with its trace",
    fixture: "counter",
    files: {
      "Bounded.tla": "---- MODULE Bounded ----\nEXTENDS Counter\nBelow == count < 2\n====\n",
      "Bounded.cfg": "INIT Init\nNEXT Next\nCONSTANT Limit = 3\nINVARIANT Below\n",
    },
    args: ["Bounded.tla"],
  },
  {
    name: "a liveness violation",
    fixture: "liveness",
    args: ["-config", "Unfair-ReachesLimit.cfg", "Liveness.tla"],
  },
  {
    name: "a missing configuration",
    fixture: "counter",
    removed: ["Counter.cfg"],
    args: ["Counter.tla"],
  },
  {
    name: "a spec that instantiates a module beside it",
    fixture: "modules",
    args: ["Counters.tla"],
  },
  {
    name: "a Java override, which both decline",
    fixture: "overrides",
    files: { "Overrides.cfg": "" },
    args: ["Overrides.tla"],
  },
  {
    name: "a Java launch with a tla2tools.jar on the class path",
    fixture: "counter",
    java: ["-cp", join(JARS, "tla2tools.jar"), "tlc2.TLC"],
    args: ["-deadlock", "Counter.tla"],
  },
  {
    name: "a Java launch with TLC 1.7.4's jar, which both decline",
    fixture: "counter",
    java: ["-cp", join(JARS, "tla2tools-1.7.4.jar"), "tlc2.TLC"],
    args: ["-deadlock", "Counter.tla"],
  },
];

// The fixture copied into a directory of its own, with the case's files written and removed.
const getDirectory = (test: Case) => {
  const directory = mkdtempSync(join(tmpdir(), "tla-next-check-sources-"));
  cpSync(join(FIXTURES, test.fixture), directory, { recursive: true });
  Object.entries(test.files ?? {}).forEach(([name, text]) =>
    writeFileSync(join(directory, name), text),
  );
  test.removed?.forEach((name) => rmSync(join(directory, name)));
  return directory;
};

const getSpecPath = (directory: string, args: string[]) => resolve(directory, args.at(-1) ?? "");

const getFileReaders = (directory: string): SourceReaders => ({
  ...fileReaders,
  cwd: () => directory,
  bytes: (path) => fileReaders.bytes(resolve(directory, path)),
  stat: (path) => fileReaders.stat(resolve(directory, path)),
  realpath: (path) => fileReaders.realpath(resolve(directory, path)),
  writable: (path) => fileReaders.writable(resolve(directory, path)),
  entries: (path) => fileReaders.entries(resolve(directory, path)),
  "class-origin": (path) => fileReaders["class-origin"](resolve(directory, path)),
});

// What the library answers: the spec's text, and a module beside it by its name.
const getLibraryReaders = (directory: string): SourceReaders => {
  const text = (path: string) => {
    const file = resolve(directory, path);
    return existsSync(file) ? readFileSync(file, "utf8") : undefined;
  };
  return { text, module: (name) => text(`${name}.tla`) };
};

const checkInProcess = (directory: string, args: string[]) => {
  const result = checkAllSources(
    requireNativeAddon(),
    args.map((arg) => (arg.endsWith(".tla") ? getSpecPath(directory, [arg]) : arg)),
    [
      type(),
      release(),
      process.arch,
      cpus().length,
      Math.floor(totalmem() / 1024 / 1024),
      process.pid,
      Date.now(),
      "UTC0",
      [],
      false,
    ],
    getFileReaders(directory),
  );
  return result.kind === "declined"
    ? `declined: ${result.reason}`
    : getTranscript(String(result.exitCode), result.out, result.err);
};

const checkWithBinary = (directory: string, args: string[]) => {
  const run = spawnSync(
    BINARY,
    args.map((arg) => (arg.endsWith(".tla") ? getSpecPath(directory, [arg]) : arg)),
    { cwd: directory, encoding: "utf8", env: { ...process.env, TZ: "UTC" } },
  );
  const declined = /^tla-next: not native yet: (.*)$/m.exec(run.stderr);
  return declined
    ? `declined: ${declined[1]}`
    : getTranscript(String(run.status), run.stdout, run.stderr);
};

describe("checkSources", () => {
  it.each(CASES)("prints what the binary prints, or declines as it does, for $name", (test) => {
    const directory = getDirectory(test);
    const args = [...(test.java ?? []), "-noGenerateSpecTE", ...test.args];
    expect(checkInProcess(directory, args)).toBe(checkWithBinary(directory, args));
    rmSync(directory, { recursive: true, force: true });
  });

  it("returns what it found beside what it prints, where it searched", () => {
    const getOutcome = (test: Case) => {
      const directory = getDirectory(test);
      const result = checkAllSources(
        requireNativeAddon(),
        ["-noGenerateSpecTE", getSpecPath(directory, test.args)],
        ["", "", "", 1, 0, 0, 0, "UTC0", [], true],
        getLibraryReaders(directory),
      );
      rmSync(directory, { recursive: true, force: true });
      if (result.kind === "declined") throw new Error(result.reason);
      return result.outcome;
    };
    const outcome = getOutcome(CASES[1]);
    expect([outcome?.status, outcome?.violations.map((violation) => violation.headline)]).toEqual([
      "invariant-violation",
      ["Invariant Below is violated."],
    ]);
    expect(outcome?.violations[0].states.map((state) => [state.label, state.variables])).toEqual([
      ["Initial predicate", [["count", "0", "0"]]],
      [expect.stringMatching(/^Increment line /), [["count", "1", "1"]]],
      [expect.stringMatching(/^Increment line /), [["count", "2", "2"]]],
    ]);
    expect(getOutcome(CASES[3])).toBeUndefined();
  });

  // The CLI says before the search whether it can write each file the check writes after it, so
  // writing a counterexample's files asks for nothing that would search again.
  it.each([[[]], [["-dumpTrace", "json", "x.json"]], [["-dumpTrace", "tlc", "out/x.bin"]]])(
    "asks for every key before it searches, with %j",
    (options) => {
      const directory = getDirectory({ name: "", fixture: "water-jugs", args: [] });
      mkdirSync(join(directory, "out"));
      const getRounds = (args: string[]) => {
        const addon = requireNativeAddon();
        const files = readdirSync(directory).sort();
        const rounds: string[] = [];
        const result = checkAllSources(
          {
            ...addon,
            checkSources: (...inputs) => {
              const round = addon.checkSources(...inputs);
              rounds.push(round.kind);
              return round;
            },
          },
          [...args, getSpecPath(directory, ["WaterJugs.tla"])],
          [type(), release(), process.arch, 1, 1024, process.pid, Date.now(), "UTC0", [], false],
          getFileReaders(directory),
        );
        expect(result.kind).toBe("checked");
        expect(readdirSync(directory).sort()).toEqual(files);
        return rounds.length;
      };
      expect(getRounds(options)).toBe(getRounds(["-noGenerateSpecTE"]));
      rmSync(directory, { recursive: true, force: true });
    },
  );

  // The library answers for files itself: the files the check writes come back in order, and the
  // binary writes the same bytes to the machine's.
  it("returns the files the library's check writes, as the binary writes them", () => {
    const test = CASES[0];
    const directory = getDirectory(test);
    const dumped = join(directory, "states.dump");
    const result = checkAllSources(
      requireNativeAddon(),
      ["-noGenerateSpecTE", "-deadlock", "-dump", dumped, getSpecPath(directory, test.args)],
      ["", "", "", 1, 0, 0, 0, "UTC0", [], true],
      getLibraryReaders(directory),
    );
    if (result.kind !== "checked") throw new Error(JSON.stringify(result));
    const written = new Map<string, string>();
    for (const [[kind, path, bytes]] of result.files) {
      expect(["write", "append"]).toContain(kind);
      const before = kind === "append" ? (written.get(path) ?? "") : "";
      written.set(path, before + new TextDecoder().decode(bytes as Uint8Array));
    }
    expect([...written.keys()]).toEqual([dumped]);
    spawnSync(BINARY, ["-noGenerateSpecTE", "-deadlock", "-dump", dumped, "Counter.tla"], {
      cwd: directory,
    });
    expect(written.get(dumped)).toBe(readFileSync(dumped, "utf8"));
    rmSync(directory, { recursive: true, force: true });
  });

  // WebAssembly's frames are on the host's stack, so its engine stops recursing sooner.
  it.if(process.env.TLA_NEXT_ENGINE_WASM !== undefined)(
    "declines recursion deeper than WebAssembly's stack holds, where the addon recurses",
    () => {
      const directory = mkdtempSync(join(tmpdir(), "tla-next-check-sources-"));
      writeFileSync(
        join(directory, "Deep.tla"),
        "---- MODULE Deep ----\nEXTENDS Naturals\nRECURSIVE F(_)\nF(n) == IF n = 0 THEN 0 ELSE 1 + F(n - 1)\nVARIABLE x\nInit == x = 0\nNext == x < 1 /\\ x' = F(5000) - 4999\n====\n",
      );
      writeFileSync(join(directory, "Deep.cfg"), "INIT Init\nNEXT Next\n");
      expect(checkInProcess(directory, ["-noGenerateSpecTE", "-deadlock", "Deep.tla"])).toBe(
        "declined: the engine stopped: recursion deeper than WebAssembly's stack holds",
      );
      rmSync(directory, { recursive: true, force: true });
    },
  );
});
