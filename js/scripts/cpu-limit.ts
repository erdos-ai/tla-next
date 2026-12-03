import { once } from "node:events";
import { join } from "node:path";
import { scheduler } from "node:timers/promises";
import { Worker } from "node:worker_threads";

import { DIST_DIRECTORY } from "./dist";
import type { BackendVerdict } from "./proof-records";

type DecideResponse = { verdict: BackendVerdict } | { error: string };

interface CpuLimitedRun {
  verdict: BackendVerdict;
  wallMilliseconds: number;
  cpuMilliseconds: number;
}

const POLL_MS = 100;

const getVerdict = (response: DecideResponse) =>
  "verdict" in response ? response.verdict : "unknown";

const state: { warm: Worker | undefined } = { warm: undefined };

const startWorker = async () => {
  // Node keeps 192 KB of a worker's stack in reserve, so this gives the backend the stack it has on
  // the main thread.
  const worker = new Worker(join(DIST_DIRECTORY, "prove-worker.js"), {
    resourceLimits: { stackSizeMb: 1.15 },
  });
  await once(worker, "message");
  return worker;
};

export const runWithCpuLimit = async (
  limitMs: number,
  prover: string,
  text: string,
): Promise<CpuLimitedRun> => {
  const worker = state.warm ?? (await startWorker());
  state.warm = undefined;
  worker.ref();
  const cancel = new Int32Array(new SharedArrayBuffer(4));
  const started = performance.now();
  const startedCpu = process.cpuUsage();
  const getCpuMilliseconds = () => {
    const cpu = process.cpuUsage(startedCpu);
    return Math.round((cpu.user + cpu.system) / 1000);
  };
  const decided = once(worker, "message").then((message: DecideResponse[]) =>
    getVerdict(message[0]),
  );
  worker.postMessage({ prover, text, timeLimitMs: Number.POSITIVE_INFINITY, cancel });
  const getRun = async () => {
    for (;;) {
      const verdict = await Promise.race([decided, scheduler.wait(POLL_MS)]);
      const wallMilliseconds = Math.round(performance.now() - started);
      const cpuMilliseconds = getCpuMilliseconds();
      if (verdict !== undefined) return { verdict, wallMilliseconds, cpuMilliseconds };
      if (wallMilliseconds > limitMs && cpuMilliseconds > limitMs) {
        Atomics.store(cancel, 0, 1);
        await decided;
        return { verdict: "unknown" as const, wallMilliseconds, cpuMilliseconds };
      }
    }
  };
  const run = await getRun();
  worker.unref();
  state.warm = worker;
  return run;
};
