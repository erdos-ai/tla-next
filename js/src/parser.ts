import type { Module } from "./ast";
import { type NodeValue, readGraph } from "./engine/graph";
import { getParserAddon } from "./engine/native";
import { TlaSyntaxError } from "./errors";

export type NativeParseModule =
  | NodeValue[]
  | { error: string; failure?: TlaSyntaxError["failure"]; sany?: TlaSyntaxError["sany"] };

export const parseModule = (source: string): Module => {
  const result = getParserAddon().parseModule(source);
  if (!Array.isArray(result)) {
    throw new TlaSyntaxError(result.error, undefined, result.failure, result.sany);
  }

  return readGraph<Module>(result);
};
