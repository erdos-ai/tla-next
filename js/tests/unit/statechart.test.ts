import { afterAll, describe, expect, it } from "bun:test";
import { execFile } from "node:child_process";
import { readFileSync, rmSync } from "node:fs";
import { join } from "node:path";

import {
  getDumpPath,
  getStatechartSpecs,
  prepareStatechart,
  readExpected,
  readStatechartCalls,
} from "../../scripts/statechart-calls";

const CLI = join(import.meta.dirname, "../../dist/cli.js");

const runCli = (args: string[], cwd: string) =>
  new Promise<{ output: string; status: number }>((resolve) => {
    execFile("node", [CLI, ...args], { cwd, maxBuffer: 1 << 30 }, (error, stdout, stderr) =>
      resolve({
        output: stdout + stderr,
        status: error ? Number(error.code) : 0,
      }),
    );
  });

const TRACE_DECLINED = "rebuilding a trace: TLCGet";
const REPLAY_DECLINED = "-dump dot of states TLC finds as it replays a step";
const PARAMETERS_DECLINED = "-dump dot,actionlabels of an action with parameters";

// The calls that the native check declines, by spec and index.
const DECLINED: Record<string, string> = {
  "CounterAction 2": TRACE_DECLINED,
  "CounterDeadlock 2": TRACE_DECLINED,
  "CounterGuard 3": REPLAY_DECLINED,
  "CounterRules 5": PARAMETERS_DECLINED,
  "TwoPhase 3": PARAMETERS_DECLINED,
  "TwoPhaseFixed 2": PARAMETERS_DECLINED,
  "TypeGuard 3": REPLAY_DECLINED,
  "CounterGuard 2":
    "the engine stopped: applied a function outside its domain: rebuilding a trace: applied a function outside its domain",
  "CounterOrder 2": TRACE_DECLINED,
  "CounterTie 2": TRACE_DECLINED,
  "CounterView 2": TRACE_DECLINED,
  "FirstRule 2": TRACE_DECLINED,
  "FirstRule 3": TRACE_DECLINED,
  "FirstRule 4": TRACE_DECLINED,
  "SpacedNames 2": TRACE_DECLINED,
  "TypeGuard 2": `the engine stopped: applied a function outside its domain: ${TRACE_DECLINED}`,
  "UserNoDeadlock 2": TRACE_DECLINED,
};

// The corpus of pstack's statechart skill (https://github.com/michael-denyer/pstack-claude, under the
// MIT license in tests/fixtures/statechart/LICENSE),
// with each call the skill makes to TLC and SANY and what Java's TLC nightly prints for it.
describe("the CLI answers pstack's statechart skill like TLC", () => {
  const prepared = new Map(
    getStatechartSpecs().map((spec) => [spec, prepareStatechart(spec, "/lib/tla2tools.jar")]),
  );
  afterAll(() => {
    for (const { root } of prepared.values()) {
      rmSync(root, { recursive: true, force: true });
    }
  });

  const cases = getStatechartSpecs().flatMap((spec) =>
    readStatechartCalls(spec).map((call, index) => [spec, index, call] as const),
  );

  it.concurrent.each(cases)("for %s call %i", async (spec, index, call) => {
    const { work, getArgs, normalize } = prepared.get(spec)!;
    const args = getArgs(call);
    const result = await runCli(args, work);
    const declined = DECLINED[`${spec} ${index}`];
    if (declined !== undefined) {
      expect(/^tla-next: not native yet: (.*)$/m.exec(result.output)?.[1]).toBe(declined);
      expect(result.status).toBe(1);
      return;
    }
    expect(normalize(result.output)).toBe<string | undefined>(
      readExpected(spec, call, index, "out"),
    );
    expect(result.status).toBe(call.status);
    const dump = getDumpPath(args);
    if (dump !== undefined) {
      expect(readFileSync(dump, "utf8")).toBe<string | undefined>(
        readExpected(spec, call, index, "dot"),
      );
    }
  });
});
