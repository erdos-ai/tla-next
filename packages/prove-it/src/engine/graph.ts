export type NodeValue =
  undefined | string | number | boolean | NodeValue[] | { [field: string]: NodeValue };

// The bindings send nodes in graph order, children before parents.
export const readGraph = <T>(result: NodeValue[]): T => {
  const resolve = (value: NodeValue): NodeValue => {
    if (typeof value !== "object") return value;
    if (Array.isArray(value)) return value.map(resolve);
    if (typeof value.$ref === "number") return result[value.$ref];
    for (const key of Object.keys(value)) value[key] = resolve(value[key]);
    return value;
  };
  result.forEach((value, index) => {
    result[index] = resolve(value);
  });
  return result[result.length - 1] as T;
};
