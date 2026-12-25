import { type NodeValue, readGraph } from "./engine/graph.js";
import { getParserAddon } from "./engine/native.js";
import { TlaConfigError } from "./errors.js";

export type ConfigValue =
  | { kind: "Number"; value: number }
  | { kind: "String"; value: string }
  | { kind: "Boolean"; value: boolean }
  | { kind: "ModelValue"; name: string }
  | { kind: "Set"; elements: ConfigValue[] };

export interface ConstantAssignment {
  name: string;
  value: ConfigValue;
  args?: ConfigValue[];
  module?: string;
}

export interface Substitution {
  name: string;
  target: string;
  module?: string;
}

export interface ModelConfig {
  init: string | undefined;
  next: string | undefined;
  specification: string | undefined;
  invariants: string[];
  properties: string[];
  constraints: string[];
  actionConstraints: string[];
  constants: ConstantAssignment[];
  substitutions: Substitution[];
  checkDeadlock: boolean;
  symmetry: string | undefined;
  view: string | undefined;
  alias: string | undefined;
  postconditions: string[];
  possible: string[];
  periodic: string | undefined;
  rlReward: string | undefined;
}

export type NativeParseConfig = NodeValue[] | { error: string };

export const parseConfig = (source: string): ModelConfig => {
  const result = getParserAddon().parseConfig(source);
  if (!Array.isArray(result)) throw new TlaConfigError(result.error);
  return readGraph<ModelConfig>(result);
};

export const formatConfig = (config: ModelConfig, addon = getParserAddon()): string | undefined => {
  let serialized: string | undefined;
  try {
    serialized = JSON.stringify(config);
  } catch {
    return undefined;
  }
  return serialized === undefined ? undefined : addon.formatConfig(serialized);
};
