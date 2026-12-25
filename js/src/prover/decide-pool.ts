import { TlaProverError } from "../errors.js";
import { spawnWorker, type WorkerHandle } from "../worker.js";
import type { DecideOptions, Decision } from "./deciders.js";

// cancel is the worker's cell, which the pool sets when it stops: a native backend can't be
// stopped by terminating its worker, but reads the cell as it runs.
export interface DecideRequest {
  prover: string;
  text: string;
  timeLimitMs: number;
  cancel?: Int32Array;
}

export type DecideResponse = Decision | { error: string };

export const WORKER_READY = "ready";

interface PendingDecision {
  request: DecideRequest;
  priority: number;
  resolve: (decision: Decision) => void;
  reject: (error: unknown) => void;
}

export interface DecidePool {
  decide: (
    prover: string,
    text: string,
    options: DecideOptions,
    priority: number,
  ) => Promise<Decision>;
  terminate: (reason: unknown) => void;
}

// Starts a worker when a decision finds none idle or starting to take it, up to workerCount.
export const createDecidePool = (workerCount: number): DecidePool => {
  const workers: WorkerHandle[] = [];
  const queue: PendingDecision[] = [];
  const running = new Map<number, PendingDecision>();
  const idle: number[] = [];
  let startedCount = 0;
  let startingCount = 0;
  const cells: (Int32Array | undefined)[] = [];
  const state: { failure: { reason: unknown } | undefined } = { failure: undefined };
  const dispatch = () => {
    while (idle.length > 0 && queue.length > 0) {
      const earliest = queue.reduce(
        (best, decision, position) => (decision.priority < queue[best].priority ? position : best),
        0,
      );
      const [decision] = queue.splice(earliest, 1);
      const index = idle.pop() ?? 0;
      running.set(index, decision);
      workers[index].postMessage({ ...decision.request, cancel: cells[index] });
    }
  };
  const onResponse = (index: number, message: unknown) => {
    if (message === WORKER_READY) {
      startingCount--;
      idle.push(index);
      return dispatch();
    }
    const response = message as DecideResponse;
    const decision = running.get(index);
    running.delete(index);
    idle.push(index);
    if ("verdict" in response) decision?.resolve(response);
    if ("error" in response) decision?.reject(new TlaProverError(response.error));
    dispatch();
  };
  const terminate = (reason: unknown) => {
    if (state.failure) return;
    state.failure = { reason };
    [...queue.splice(0), ...running.values()].forEach((decision) => decision.reject(reason));
    running.clear();
    cells.forEach((cell) => cell && Atomics.store(cell, 0, 1));
    workers.forEach((worker) => worker.terminate());
  };
  const start = async () => {
    const index = startedCount++;
    startingCount++;
    try {
      const worker = await spawnWorker(
        new URL("./prove-worker.js", import.meta.url),
        (message) => onResponse(index, message),
        terminate,
      );
      if (state.failure) return worker.terminate();
      workers[index] = worker;
      if (typeof SharedArrayBuffer !== "undefined")
        cells[index] = new Int32Array(new SharedArrayBuffer(Int32Array.BYTES_PER_ELEMENT));
    } catch (error) {
      terminate(error);
    }
  };
  return {
    decide: (prover, text, options, priority) =>
      new Promise((resolve, reject) => {
        if (state.failure) return reject(state.failure.reason);
        queue.push({
          request: { prover, text, timeLimitMs: options.timeLimitMs },
          priority,
          resolve,
          reject,
        });
        dispatch();
        if (startedCount < workerCount && startingCount < queue.length) void start();
      }),
    terminate,
  };
};
