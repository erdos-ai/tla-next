# PlusCal fixtures

Each directory is one run of `pcal.trans`:

- `input/<Case>.tla` is the module before translation;
- `args` holds the options, one per line, when there are any;
- `expected/<Case>.tla` is the module after translation, absent when the translator stops with an
  error and leaves the file alone;
- `expected/<Case>.cfg` is the configuration file it writes;
- `expected/stdout` is what it prints, and `expected/status` its exit status.

`pcal.trans` also copies the input to `<Case>.old`, which is not recorded.

`design/pluscal-rules.md` says which rule each case pins down.

## Recording

```sh
TLA2TOOLS_JAR=/path/to/tla2tools.jar bun scripts/record-pluscal.ts [<Case> ...]
```

run from `packages/prove-it`. The outputs here come from the `tla2tools.jar` of the rolling
`v1.8.0` release built from tlaplus `40a7882d69f4d99c29b431d53345417a17812625` (pcal.trans
Version 1.12 of 01 July 2024), not from a build of `TLC_COMMIT`; record them again from that
build before the translator's tests rely on them.
