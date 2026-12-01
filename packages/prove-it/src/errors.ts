import type { SourceRange } from "./ast";
import { EXIT_STATUS } from "./exit-codes";
import type { PcalNode } from "./pcal/ast";

export const getUnexpectedException = (exceptionClass: string) =>
  `TLC threw an unexpected exception.\nThis was probably caused by an error in the spec or model.\nSee the User Output or TLC Console for clues to what happened.\nThe exception was a ${exceptionClass}\n: `;

export const UNEXPECTED_EXCEPTION = getUnexpectedException("java.lang.RuntimeException");

export const UNEXPECTED_EVAL_EXCEPTION = getUnexpectedException("tlc2.tool.EvalException");

// The RangeError for a stack overflow, which TLC raises as a Java StackOverflowError. V8 and
// JavaScriptCore word it the same, but JavaScriptCore ends it with a period.
export const isStackOverflow = (error: unknown) =>
  error instanceof RangeError && /^Maximum call stack size exceeded\.?$/.test(error.message);

export class TlaError extends Error {
  constructor(message: string, cause?: unknown) {
    super(message, { cause });
    this.name = "TlaError";
  }
}

export interface SyntaxFailure {
  reason: string;
  line: number;
  column: number;
  isEnd: boolean;
}

export interface SanyError {
  location: string;
  message: string;
}

interface SanyReport {
  errors: SanyError[];
  warnings: SanyError[];
  isFatal: boolean;
  parseError?: string;
}

export class TlaSyntaxError extends TlaError {
  failure: SyntaxFailure | undefined;
  sany: SanyReport | undefined;

  constructor(message: string, cause?: unknown, failure?: SyntaxFailure, sany?: SanyReport) {
    super(message, cause);
    this.name = "TlaSyntaxError";
    this.failure = failure;
    this.sany = sany;
  }
}

export class TlaSanyFatalError extends TlaSyntaxError {
  location: string | undefined;
  parseError: string | undefined;

  constructor(message: string, location: string | undefined, parseError?: string) {
    super(message);
    this.location = location;
    this.parseError = parseError;
  }
}

export class TlaMissingModuleError extends TlaSanyFatalError {
  constructor(name: string, importer: string | undefined, isLocated = true) {
    super(
      `Cannot find source file for module ${name} imported in module ${importer}.`,
      isLocated ? importer : undefined,
    );
  }
}

export const createSanyError = (
  errors: SanyError[],
  isFatal = false,
  parseError?: string,
  warnings: SanyError[] = [],
) =>
  new TlaSyntaxError(
    errors.map((error) => `${error.location}\n\n${error.message}`).join("\n\n"),
    undefined,
    undefined,
    { errors, warnings, isFatal, parseError },
  );

export const createMissingModuleError = (name: string, importer: string | undefined) =>
  createSanyError(
    [
      {
        location: `In module ${importer}`,
        message: `Cannot find source file for module ${name} imported in module ${importer}.`,
      },
    ],
    true,
  );

export const formatSanyWarnings = (warnings: SanyError[]) =>
  `*** Warnings: ${warnings.length}\n\n${warnings.map((warning) => `${warning.location}\n\n${warning.message}\n\n\n`).join("\n")}`;

export const formatRange = (range: SourceRange) =>
  `line ${range.start.line}, col ${range.start.column} to line ${range.end.line}, col ${range.end.column} of module ${range.module}`;

export const createSemanticError = (message: string, range: SourceRange) =>
  createSanyError([{ location: formatRange(range), message }]);

export class TlaConfigError extends TlaError {
  constructor(message: string, cause?: unknown) {
    super(message, cause);
    this.name = "TlaConfigError";
  }
}

export class TlaEvaluationError extends TlaError {
  constructor(message: string, cause?: unknown) {
    super(message, cause);
    this.name = "TlaEvaluationError";
  }
}

export const STACK_OVERFLOW_MESSAGE =
  "This was a Java StackOverflowError. It was probably the result\nof an incorrect recursive function definition that caused TLC to enter\nan infinite loop when trying to compute the function or its application\nto an element in its putative domain.";

// A Java StackOverflowError, which TLC catches only at the top, unlike the exceptions of evaluation.
export class TlaStackOverflowError extends TlaEvaluationError {
  constructor() {
    super(STACK_OVERFLOW_MESSAGE);
  }
}

export class TlaModuleError extends TlaEvaluationError {
  exitCode: number;

  constructor(message: string, exitCode: number = EXIT_STATUS.error) {
    super(message);
    this.name = "TlaEvaluationError";
    this.exitCode = exitCode;
  }
}

interface TlapmReport {
  failure?: string;
  exception?: string;
}

export class TlaProofError extends TlaError {
  failure: string | undefined;
  exception: string;

  constructor(message: string, report: TlapmReport = {}) {
    super(message);
    this.name = "TlaProofError";
    this.failure = report.exception === undefined ? (report.failure ?? message) : undefined;
    this.exception = report.exception ?? `Failure(${JSON.stringify(this.failure)})`;
  }
}

export class TlapmBugError extends TlaProofError {
  constructor(exception = "Assert_failure") {
    super("Oops, this seems to be a bug in TLAPM.", { exception });
    this.name = "TlaProofError";
  }
}

export class TlaProverError extends TlaError {
  constructor(message: string, cause?: unknown) {
    super(message, cause);
    this.name = "TlaProverError";
  }
}

export class TlaUnsupportedError extends TlaError {
  constructor(message: string, cause?: unknown) {
    super(message, cause);
    this.name = "TlaUnsupportedError";
  }
}

export class EngineInvariantError extends TlaError {
  constructor(message: string) {
    super(message);
    this.name = "EngineInvariantError";
  }
}

export class EngineUnavailableError extends Error {
  constructor(reason: string) {
    super(
      `The native engine is unavailable: ${reason}. Install @atemp/prove-it with its optional dependencies on a supported platform.`,
    );
    this.name = "EngineUnavailableError";
  }
}

export class WebAssemblyStackError extends Error {
  constructor() {
    super(
      "The WebAssembly engine ran out of stack: the spec recurses or nests deeper than the host's stack holds there, about 1,000 calls of a recursive operator. Check it with the native addon or the prove-it binary, which recurse to 20,000 calls.",
    );
    this.name = "WebAssemblyStackError";
  }
}

export class MissingBuildFileError extends TlaError {
  constructor(url: URL) {
    super(`Cannot find ${url.href}, which the build puts beside the bundle.`);
    this.name = "MissingBuildFileError";
  }
}

export const getErrorExitCode = (error: TlaError) =>
  error instanceof TlaSyntaxError
    ? EXIT_STATUS.specParseError
    : error instanceof TlaConfigError
      ? EXIT_STATUS.configParseError
      : error instanceof TlaEvaluationError
        ? EXIT_STATUS.specEvaluationFailure
        : EXIT_STATUS.error;

export class PcalError extends TlaError {
  node: PcalNode | undefined;

  constructor(message: string, node?: PcalNode) {
    super(message);
    this.name = "PcalError";
    this.node = node;
  }
}

export class PcalRuntimeError extends TlaError {
  constructor(message: string) {
    super(message);
    this.name = "PcalRuntimeError";
  }
}

export class PcalBugError extends TlaError {
  constructor(message: string) {
    super(
      `You have discovered a bug in pcal.trans.\nSend the following information and the\ninput file to the current maintainer(s).\n\n -- ${message}.`,
    );
    this.name = "PcalBugError";
  }
}
