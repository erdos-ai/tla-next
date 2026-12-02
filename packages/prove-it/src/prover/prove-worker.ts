import { type NativeAddon, withReadyEngine } from "../engine/native";
import { TlaProverError } from "../errors";
import { getParentPort } from "../worker";
import { type DecideRequest, type DecideResponse, WORKER_READY } from "./decide-pool";
import { decide } from "./deciders";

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
