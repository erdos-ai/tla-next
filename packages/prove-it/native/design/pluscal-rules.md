# PlusCal beyond the uniprocess P-syntax

The native PlusCal translator handles P-syntax and C-syntax, processes and process sets,
procedures, macros, `either` and `with`, and fairness. Each rule names the recordings of
`pcal.trans` in `native/fixtures/pluscal` that establish its expected output.

The oracle's source is `tlatools/org.lamport.tlatools/src/pcal` at `TLC_COMMIT`: `ParseAlgorithm`
parses both syntaxes into one AST, expands macros and adds labels; `PcalFixIDs` and `PcalSymTab`
rename; `PcalTranslate` explodes the AST into one action per label; `PcalTLAGen` prints TLA+;
`trans` reads options and rewrites the file. Rules below marked *(source)* were read there, the
rest are what the fixtures show.

## What is recorded

The whole module after translation, the `.cfg`, standard output and the exit status. The first
line of the block is

```
\* BEGIN TRANSLATION (chksum(pcal) = "ff555673" /\ chksum(tla) = "5ee054b3")
```

`chksum(tla)` hashes the lines of the translation. `chksum(pcal)` hashes `ast.toString()`, the
printed form of the algorithm's AST *(source: `trans.java`, `Validator.checksum`)*. Byte identity
therefore needs the AST's printed form for every statement kind below, not only the TLA+ it
becomes. That is the largest hidden cost of this work: every fixture checks it through this one
line, and none isolates it.

A `--fair algorithm` is the exception. The source writes `foundFairBegin ? Validator.FAIR : "" +
ast.toString()`, which Java reads as `foundFairBegin ? Validator.FAIR : ("" + ast.toString())`,
so every fair algorithm hashes the same constant and has `chksum(pcal) = "7c28162a"`
(`FairAlgorithmUniprocess`, `FairAlgorithmMultiprocess`, `FairAlgorithmProcedure`,
`FairAlgorithmFairProcess`, `OmitPcMultiprocess`).

The last line is `\* END TRANSLATION ` with a trailing space.

`-writeAST` and the `-spec` family also write `AST.tla`, recorded as `expected/AST.tla`.

## C-syntax

C-syntax and P-syntax parse to the same AST, so they share every later rule. The parser decides
which it is reading from the token after the algorithm's name (`{` is C-syntax). What differs is
surface only: braces for `begin`/`end`, parenthesised tests, `else if` for `elsif`, parenthesised
process and `with` headers, and semicolons that separate rather than terminate.

- `CSyntaxBasics`: `while`, `if`/`else if`/`else`, `skip`, `assert`, `print`, `await`, `goto`.
  `skip` and an absent `else` both become `TRUE`. `assert` becomes `Assert(e, "Failure of
  assertion at line L, column C.")` with the position of the statement in the file.
- `CSyntaxAssign`: `x := a || y := b` becomes a nested conjunction; several assignments to parts
  of one variable in one `||` merge into one `EXCEPT` with one clause per line. A later
  statement of the same step reads the primed variable (`x' = r'.a`).
- `CSyntaxWhileNested`: a `while` is an `IF` whose `ELSE` carries the statements up to the next
  label.

## The step, UNCHANGED and pc

A step is the statements from one label to the next; it becomes one action named after the label.

- Variables a step never assigns go in a final `/\ UNCHANGED << ... >>`, in declaration order;
  one such variable is written `v' = v`, and none drops the conjunct (`MacroP`).
- Inside `IF` and `either`, each branch leaves unchanged what another branch assigns, by the
  same one-or-many rule (`EitherP`, `EitherWithNested`).
- `pc' = ...` comes where control leaves the step, so inside the branches when they go to
  different labels and after them otherwise (`EitherP` steps `e1` and `e2`).

`pc` is omitted, with every `pc` conjunct, when every process body (or the uniprocess body) is a
single labelled `while (TRUE)` with no label inside, and the algorithm has no `goto` and no call
*(source: `ParseAlgorithm.checkBody`)*: `OmitPcUniprocess`, `OmitPcMultiprocess`, `EitherC`.
The action is then named after the process, or is `Next` itself in a uniprocess algorithm.

`Terminating`, its disjunct of `Next` and `Termination` are omitted when the uniprocess body, or
the body of at least one process, is a single `while (TRUE)` and there is no `goto Done`
*(source: the same method and its caller; the source's comment calls the multiprocess case a
known inaccuracy kept on purpose)*: `OmitStutteringOnly`, `ProcessSetC`, against `GotoDone`.
`-noDoneDisjunct` omits `Terminating` and its disjunct but keeps `Termination`
(`OptionNoDoneDisjunct`).

## Processes and process sets

A process set is `process (P \in S)`, one process per element of `S`, each with its own copy of
the locals and its own `pc`. A single process is `process (P = id)`.

- `ProcSet` is the union of the sets and the singletons in declaration order, each set
  parenthesised: `({"p1", "p2"}) \cup {"c"}` (`ProcessSetC`, `ProcessLocalShadow`).
- `pc` is a function on `ProcSet`. With one process declaration its initial value is the first
  label; with several it is a `CASE` on `self \in S` and `self = id` (`ProcessSetP` against
  `ProcessSetC`).
- A local of a process set is a function on the set: `v = e` becomes `v = [self \in S |-> e]`
  and `v \in T` becomes `v \in [S -> T]` (`ProcessSetP`). A local of a single process stays a
  plain variable (`ProcessSetC`'s `got`). Reads become `v[self]`, writes `[v EXCEPT ![self] =
  ...]`.
- An action of a process set takes `self`; an action of a single process takes nothing and
  writes the identifier where `self` would be, as an expression: `pc[3]`, `pc["c"]`,
  `pc[N + 1]` (`ProcessSingletons`, `FairMinusLabelsMany`).
- After a process's actions comes `P(self) == l1(self) \/ l2(self)` or `P == l1 \/ l2`.
- `Next` lists the single processes first, then the procedures as `(\E self \in ProcSet: A(self)
  \/ B(self))`, then the process sets as `(\E self \in S: P(self))`, then `Terminating`
  (`FairProcedureTransitive`, `ProcedureMixedProcesses`).
- `Terminating` and `Termination` quantify `pc[self] = "Done"` over `ProcSet`.
- Two declarations of one name are renamed apart by appending `_`, the earlier one changing, with
  a comment line after `BEGIN TRANSLATION` and `Warning: symbols were renamed.` on standard
  output (`ProcessLocalShadow`, `PcAndStackNames`).
- A `define` block splits the declarations: `pc`, the globals and `stack` come first, then
  `(* define statement *)` and the definitions, then the procedures' and processes' variables in
  a second `VARIABLES`, or `VARIABLE` for one *(source: `PcalTLAGen.GenVarsAndDefs`)*. A
  definition may therefore read `pc` and `stack` but no procedure or process variable
  (`DefineBlock`, `DefineProcedure`, `DefineProcedureProcesses`, `DefineProcedureStack`).
- An uninitialised variable is initialised to `defaultInitValue`, which adds `CONSTANT
  defaultInitValue` as the block's first declaration (`ProcessTwoSets`).

## Procedures

A procedure's parameters and locals are variables of the algorithm, and `stack` holds the saved
frames: a sequence in a uniprocess algorithm, a function from `ProcSet` to sequences otherwise.

- `VARIABLES` lists `pc`, the globals, `stack`, then each procedure's parameters and locals,
  then the processes' locals (`ProcedureMultiprocess`). In a multiprocess algorithm every
  procedure variable is a function on `ProcSet`, including for single processes
  (`ProcedureMixedProcesses`).
- A parameter without a default starts as `defaultInitValue` (`ProcedureUniprocess`: `a` against
  `b = 1`). A local's initial value may read a parameter (`PcAndStackNames`).
- `call P(e1, e2)` assigns the parameters and pushes a record `[procedure |-> "P", pc |-> <label
  after the call>, <locals>, <parameters>]` holding the old values, in one nested conjunction;
  it then assigns each local its initial value and sets `pc` to the procedure's first label. The
  record's field names are padded to one width (`ProcedureUniprocess`, `PcAndStackNames`).
- `return` sets `pc` to `Head(stack).pc`, restores locals then parameters from the head, and
  pops (`ProcedureUniprocess` step `add2`).
- `call` directly followed by `return` is a tail call. A recursive tail call reuses its frame
  (`ProcedureRecursive` step `f1`). A tail call to a different procedure restores the caller's
  locals and replaces the top frame, preserving its return label (`ProcedureTailCall`).
- `call` followed by `goto L` pushes `L` as the return label (`ProcedureRecursive` step `after`).
- A call inside `with` is accepted (`CallInsideWith`).
- After a procedure's actions comes `P(self) == l1(self) \/ ...`, before any process.

## Macros

A macro is expanded where it is called, before labels are added and before anything is
translated, so the translation never mentions it.

- Each argument replaces its parameter as an expression and is parenthesised when it has more
  than one token: `Record(a + b)` gives `Append(hist, (a + b))` (`MacroP`).
- An argument used as an assignment target is substituted as the target (`MacroP`'s `Swap`,
  `MacroC`'s `P(sem)`).
- Nothing is simplified: `Mark(self, TRUE)` leaves `IF TRUE` (`MacroC`).
- A `with` in a macro body is expanded like any other statement (`MacroWith`).
- Of a macro's errors the fixtures cover only the wrong number of arguments
  (`ErrorMacroArity`); what a macro body may hold, and whether a macro may call another, are
  still to be read from `ParseAlgorithm.ExpandMacrosInStmtSeq` and recorded.
- `assert` inside a macro reports a position; which one (the call's or the body's) is not yet
  recorded.

## either and with

- `either A or B` is a disjunction of the branches, each a conjunction (`EitherP`, `EitherC`).
  A branch that holds a label ends the step there, and the disjunct sets `pc` (`EitherP` step
  `e2`).
- `with (v \in S)` is `\E v \in S:` and `with (v = e)` is `LET v == e IN`, the body indented two
  columns under it; several bindings in one `with` nest in order (`WithP`, `WithC`).
- A label inside `with` is an error (`ErrorLabelInWith`).

## Fairness

Weak fairness of an action, `WF_vars(A)`, says `A` cannot stay enabled forever without
happening; strong fairness, `SF_vars(A)`, says it cannot be enabled again and again without
happening. All of the following is `PcalTLAGen.GenSpec` *(source)*.

With no fairness, `Spec == Init /\ [][Next]_vars` is one line. Otherwise `Spec == /\ Init /\
[][Next]_vars` is followed by one conjunct per line.

The fairness option is `-wf`, `-sf`, `-wfNext` or `-nof`, on the command line or in a `PlusCal
options (...)` comment in the file (`OptionsInFile`). `-termination` adds `PROPERTY Termination`
to the `.cfg` and makes `-wf` the default (`OptionTermination`, `OptionTerminationNof`).

- A uniprocess algorithm gets `/\ WF_vars(Next)` under `-wf`, `-sf`, `-wfNext` or `--fair
  algorithm`, and label modifiers change nothing (`OptionUniWf`, `OptionUniSf`,
  `FairAlgorithmUniprocess`, `FairAlgorithmProcedure`).
- A multiprocess algorithm gets `/\ WF_vars(Next)` under `-wfNext` or `--fair algorithm`, and
  then one conjunct per fair process as well (`OptionWfNext`, `FairAlgorithmFairProcess`).
- `fair process` is weakly fair and `fair+ process` strongly fair. `-wf` and `-sf` make the
  processes declared without `fair` weakly or strongly fair and leave the others as declared
  (`OptionWf`, `OptionSf`, `FairProcessWithOptionSf`).
- A fair process set's conjunct is `\A self \in S : XF_vars(P(self))`; a single process's is
  `XF_vars(P)` (`FairProcess`). For a multiline singleton identifier the conjunct binds it
  with `LET self == ... IN` (`FairMultilineId`).
- A label written `l:-` is exempt: the action becomes `(pc[self] # "l") /\ P(self)`, or `(pc[self]
  \notin {"l", "m"}) /\ P(self)` for several, with the identifier in place of `self` for a single
  process (`FairLabelModifiers`, `FairMinusLabelsMany`).
- A label written `l:+` in a weakly fair process adds `SF_vars(l(self))`; in a strongly fair
  process it adds nothing (`FairLabelModifiers`). On an unfair process both modifiers are
  accepted and ignored (`LabelModifierOnUnfairProcess`).
- A fair process also asserts its own kind of fairness of each procedure it can reach through
  calls, in the order first reached, as `XF_vars(Q(self))` or `XF_vars(Q(3))`, with the
  procedure's own `-` and `+` labels applied the same way (`FairProcedure`,
  `FairProcedureTransitive`). A procedure no fair process reaches gets none.
- A process's conjuncts go on one line when they fit the line width or when there is only the
  one; otherwise they stack under `\A self \in S : /\`. The stacked form of `FairProcedure` ends
  with two conjuncts on one line separated by thirty spaces. That is the oracle's output, so the
  translator reproduces it: read `ProcessFairness.format` rather than guess.

## Labels

A multiprocess algorithm with a missing label is an error unless `-label` is given; a uniprocess
algorithm with no label at all gets them by default (`ErrorMissingLabel`, `AutoLabelUniprocess`,
`AutoLabelMultiprocess`). Added labels are `Lbl_1`, `Lbl_2`, ..., or `<root>1`, ... under
`-labelRoot`; `-reportLabels` lists them on standard output (`AutoLabelRoot`). A uniprocess
algorithm numbers its procedures' labels before its body's (`AutoLabelUniprocess`); a
multiprocess algorithm labels its processes before its procedures *(source:
`ParseAlgorithm.getAlgorithm`)* (`AutoLabelProcedures`).

## Errors

An error prints a blank line, `Unrecoverable error:`, ` -- <message>` and a blank line, exits
with status 255 and leaves the file untouched. Whether `Parsing completed.` comes first depends
on the phase that finds it (`ErrorUnknownProcedure` against `ErrorMissingLabel`). The five
`Error*` fixtures are a sample; `ParseAlgorithm` and `PcalTranslate` hold the rest.

## Line wrapping

`-lineWidth` (78 by default) is where `PcalTLAGen` starts a new line: in a step's conjunctions,
`UNCHANGED` lists, `Assert`, the disjunctions that define a process or procedure and `Next`, and
the fairness conjuncts. Each place has its own measure, some with offsets the source calls
empirical, and a wrapped `Next` can hold an empty disjunct (`WrapManyActions`). `CliLineWidth`,
`ProcessSetWrapping`, `WrapLong`, `WrapProcesses`, `WrapManyActions` and the fairness fixtures
pin it down.

## Versions

`-version` (or `version` in an options statement) takes the PlusCal version an algorithm was
written for. A malformed version, or one later than the translator's own such as 2.0, is a
command-line error (`CliVersionIllegal`, `CliVersionLater`).

- Before 1.5, `pc` and `Terminating` are never omitted (`VersionOmitPc`), and procedures and
  processes print in their old form in the AST, so `chksum(pcal)` differs while the translation
  does not (`VersionOldAst`) *(source: `ParseAlgorithm.getAlgorithm`, `AST.Procedure.toString`,
  `AST.Process.toString`)*.
- Exactly 1.5 accepts `fair` before a uniprocess body's `begin`, which then is weakly fair
  (`VersionFairUniprocess`); other versions report it (`ErrorFairBeforeVersion15`).

## AST.tla and the -spec family

`-writeAST` writes `AST.tla`, which defines `fairness` as the fairness option and `ast` as the
algorithm's AST as parsed, before names are made unique, prints `Wrote file AST.tla.` and stops
with status 255, leaving the module alone (`CliWriteAst`, `CliWriteAstOldVersion`).

`-spec`, `-myspec`, `-spec2` and `-myspec2` translate by writing `AST.tla`, this time after
names are made unique, and running TLC on a spec. At most one of them and `-writeAST` may be
given; an options statement that adds one is reported and translation goes on
(`CliSpecConflict`, `OptionsInFileSpec`, `CliSpecName`). `-spec` and `-spec2` first copy the
spec from the jar's `pcal` resources, which the tla2tools.jar build leaves out, so they report
the missing resource file after writing `AST.tla` (`CliSpecResource`). The translator declines a
name starting with `/` or holding `..`, which can reach the jar's other resources, and `-myspec`
and `-myspec2`, which run `java tlc2.TLC` as a separate process whose output depends on the
host.
