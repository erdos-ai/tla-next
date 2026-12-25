import { describe, expect, it } from "bun:test";
import { spawnSync } from "node:child_process";
import { join } from "node:path";

const SCRIPTS = join(import.meta.dirname, "../../scripts");

const FIXTURE = join(import.meta.dirname, "../../../tests/fixtures/cli-output");

describe("the engine in the conformance scripts", () => {
  it("checks a model with the engine", () => {
    const result = spawnSync(
      "bun",
      [join(SCRIPTS, "check-model.ts"), join(FIXTURE, "Success.tla"), join(FIXTURE, "Success.cfg")],
      { encoding: "utf8" },
    );
    expect(JSON.parse(result.stdout)).toMatchObject({
      status: "success",
      generatedStates: 10,
      distinctStates: 6,
    });
  });
});
