export const STARTUP_LINE =
  /^(TLC2 Version |Running breadth-first search |Running Random Simulation |Parsing file |Semantic processing of module |Linting of module )/;

const TIMED_LINE =
  /^(Starting\.\.\. |Finished |Progress\(|Checking (\d+ branches of )?temporal properties )/;

// TLC prints a duration as 12ms with -tool, and otherwise as 05s, 02min 05s, 01h 02min or 1d 01h.
const replaceTimes = (output: string) =>
  output
    .split("\n")
    .map((line) =>
      TIMED_LINE.test(line)
        ? line
            .replace(/\d{4}-\d\d-\d\d \d\d:\d\d:\d\d/g, "_")
            .replace(/ in (?:\d+ms|\d+s|\d+min \d+s|\d+h \d+min|\d+d \d+h) at /g, " in _ at ")
        : // The trace exploration spec is named by the second the run started.
          line.replace(/^(Trace exploration spec path: .*_TTrace_)\d+(\.tla)$/, "$1_$2"),
    )
    .join("\n");

export const getSteadyLines = (output: string) =>
  replaceTimes(output)
    .split("\n")
    .filter((line) => !STARTUP_LINE.test(line));

export const normalizeOutput = (output: string) =>
  replaceTimes(output)
    .split("\n")
    .filter(
      (line) =>
        !line.startsWith("Progress(") &&
        !line.startsWith("@!@!@STARTMSG 2200:") &&
        line !== "@!@!@ENDMSG 2200 @!@!@",
    )
    .map((line) =>
      line
        .replace(/^TLC2 Version .*$/, "TLC2 Version _")
        .replace(
          /^(Running (?:breadth-first search|Random Simulation) .* on )\d+ cores? with \d+MB heap and \d+MB offheap memory \[pid: \d+\] \(.*\)\.$/,
          "$1_ cores with _MB heap and _MB offheap memory [pid: _] (_).",
        )
        .replace(
          /^(Trace exploration spec path: )\S*\/(\S+)_TTrace_(?:\d+|_)\.tla$/,
          "$1$2_TTrace__.tla",
        )
        .replace(/^(Parsing file \S+) \((?!file:)\S+\)$/, "$1")
        .replace(/^(Parsing file \S+) \(file:\S*\/(\S+)\)$/, "$1 (file:_/$2)")
        .replace(/^(Parsing file )\S*\/tlc-\d+\//, "$1/tmp/tlc-_/")
        .replace(/^(Parsing file )(?!\/tmp\/tlc-_\/)\S*\/(\S+)( \(file:_\/\S+\))?$/, "$1$2$3")
        .replace(
          /^((?:Loading|Failed to match) \S+ operator override from file:)\S*\/(\S+\.class )/,
          "$1$2",
        )
        .replace(
          /(?:file:\/\/)?[^\s(]*\/dist\/([\w.]+?)(-[a-z0-9]{8})?\.js(?::\d+)*/g,
          (_, name: string, hash: string | undefined) => `dist/${name}${hash ? "-_" : ""}.js:_`,
        ),
    )
    .join("\n");

const normalizeTraceText = (text: string) =>
  text
    .replace(/_TTrace_\d+/g, "_TTrace__")
    .replace(/^\\\* Generated on .*$/m, "\\* Generated on _");

export const getTranscript = (
  exitCode: string,
  stdout: string,
  stderr: string,
  files: Record<string, string> = {},
) => {
  const errorOutput = stderr.replace(/^\[engine\] .*\n/gm, "");
  return [
    `exit ${exitCode}`,
    normalizeOutput(stdout),
    ...(errorOutput === "" ? [] : ["--- stderr", normalizeOutput(errorOutput)]),
    ...Object.entries(files).flatMap(([name, text]) => [
      `--- ${normalizeTraceText(name)}`,
      normalizeTraceText(text),
    ]),
  ].join("\n");
};
