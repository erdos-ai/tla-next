import { type NativeAddon, withReadyEngine } from "../engine/native.js";
import { TlaProverError } from "../errors.js";
import { getParentPort } from "../worker.js";
import { type DecideRequest, type DecideResponse, WORKER_READY } from "./decide-pool.js";
import { decide } from "./deciders.js";

const getResponse = (addon: NativeAddon, request: DecideRequest): DecideResponse => {
  try {
    return decide(addon, request.prover, request.text, {
      timeLimitMs: request.timeLimitMs,
      cancel: request.cancel,
    });
  } catch (error) {
    if (error instanceof TlaProverError) return { error: error.message };
    throw error;
  }
};

void getParentPort().then((parent) =>
  withReadyEngine((addon) => {
    parent.addEventListener("message", (event) =>
      parent.postMessage(getResponse(addon, event.data as DecideRequest)),
    );
    parent.start?.();
    parent.postMessage(WORKER_READY);
  }),
);
