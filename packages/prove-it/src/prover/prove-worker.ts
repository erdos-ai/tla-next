import { loadWasmEngine } from "../engine/native";
import { TlaProverError } from "../errors";
import { getParentPort } from "../worker";
import { type DecideRequest, type DecideResponse, WORKER_READY } from "./decide-pool";
import { decide } from "./deciders";

const getResponse = (request: DecideRequest): DecideResponse => {
  try {
    return decide(request.prover, request.text, {
      timeLimitMs: request.timeLimitMs,
      cancel: request.cancel,
    });
  } catch (error) {
    if (error instanceof TlaProverError) return { error: error.message };
    throw error;
  }
};

void Promise.all([getParentPort(), loadWasmEngine()]).then(([parent]) => {
  parent.addEventListener("message", (event) =>
    parent.postMessage(getResponse(event.data as DecideRequest)),
  );
  parent.start?.();
  parent.postMessage(WORKER_READY);
});
