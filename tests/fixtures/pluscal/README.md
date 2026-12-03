# PlusCal fixtures

Each directory is one run of `pcal.trans`:

- `input/<Case>.tla` is the module before translation;
- `args` holds the options, one per line, when there are any;
- `expected/<Case>.tla` is the module after translation, absent when the translator stops with an
  error and leaves the file alone;
- `expected/<Case>.cfg` is the configuration file it writes;
- `expected/AST.tla` is the module `-writeAST` and `-spec` write;
- `expected/stdout` is what it prints, and `expected/status` its exit status.

`pcal.trans` also copies the input to `<Case>.old`, which is not recorded.

`design/pluscal-rules.md` says which rule each case pins down.

## Recording

```sh
TLA2TOOLS_JAR=/path/to/tla2tools.jar bun scripts/record-pluscal.ts [<Case> ...]
```

Run from `packages/prove-it` with the jar built from `TLC_COMMIT` in
`.depot/workflows/benchmark.yml`. These recordings were verified against tlaplus
`d8fb231de4e4b5d02c1b2ed1ac759c086f694021` (pcal.trans Version 1.12 of 01 July 2024).
