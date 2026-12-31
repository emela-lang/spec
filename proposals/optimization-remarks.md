---
title: Machine-readable optimization remarks in emela compiler emit
authors: [Nyanziba]
status: draft
issue:
touches: [cmd.compiler]
requires: [compiler-command]
related: [profile, lint-command, doctor-command]
---

# Machine-readable optimization remarks in emela compiler emit

## Summary

Add `--remarks` to `emela compiler emit` so tools and assistants can request a structured JSON list of compiler optimization remarks in the `remarks` key of the existing answer (`[cmd.compiler]`). Only the flag, non-interference, determinism, and JSON envelope are normative; which optimizations fire or miss and the remark categories themselves remain implementation-defined (`[target.unspecified]`).

## Motivation

Emela keeps everyday code free of low-level representation annotations (`[intro.layers]`), relying on the compiler for automatic optimizations while letting authors and tools pick explicit data types and APIs when performance matters. Today, `emela run --profile` (`[cmd.profile]`) shows where execution time is spent at run time, but nothing reports *why* the compiler copied an array, missed an optimization, or detected a pattern where a different data type or API could run faster:

- an `Array.set` or record update forced to copy because another reference stays live
- a loop reading only a subset of fields from a large record (a candidate for a structure-of-arrays layout)
- repeated `String.length` calls in a loop
- nested `Array[Array[T]]` indexing
- a `State` handler that could not be promoted to a direct update

Without a structured compiler output, tools and AI assistants either guess from source code or inspect generated C or JavaScript, whose shape is unspecified (`[target.unspecified]`). Adding an opt-in JSON key to `emela compiler emit` exposes these hints through the existing machine-readable command interface without turning compiler heuristics into language diagnostics.

## Proposal

### Syntax

```sh
emela compiler emit --remarks [--require-main] [--experimental-<name>] [--target <js|native|wasm>] [--out-dir <dir>] [path]
emela compiler emit --remarks --tests [--filter <text>] [--experimental-<name>] [--target <js|native|wasm>] [--out-dir <dir>] [path]
```

`--remarks` inherits all existing `emit` option rules (`--filter` requires `--tests`; `--require-main` cannot be combined with `--tests`). Passing `--remarks` to `emela compiler check`, `emela check`, `emela lint`, `emela build`, `emela run`, or `emela test` is an error in the command-line arguments.

### Meaning

`--remarks` is an ordinary flag, not an experimental feature (`[intro.experimental]`), and is not read from `Pome.toml`: it does not change the language or the meaning of any program. Passing `--remarks` MUST NOT change the emitted files, `emela`, `api`, `ok`, `diagnostics`, `rendered`, `project`, `inputs`, `output`, the exit code, or the observable behavior of the compiled program.

When `--remarks` is passed and `emit` produces output, the top-level `remarks` key holds a list of remark objects (`[]` when zero remarks are recorded). `--remarks` is accepted for every build target (`js`, `native`, `wasm`), and an implementation MAY emit `[]` on a target that records no remarks. Command-line argument errors produce no JSON answer; whenever an answer is produced and either `--remarks` is omitted, the subcommand is `check`, an error prevents emitting output (including unsupported host/target combinations such as `native` on Windows or `--require-main` E2009), or the project is library-only without `--tests`, `remarks` is `null`.

Given `/abs/path/src/main.emel`:

```emel
import Std.Array.{Array}

fn step(values: Array[Int], i: Int, x: Int) -> (Array[Int], String) {
  next = Array.set(values, i, x)
  tag = "😀:#{Array.size(values)}"
  (next, tag)
}
```

an illustrative remark object is:

```json
{
  "kind": "missed",
  "topic": "array-copy",
  "pass": "lir.rc",
  "function": "Main.step",
  "location": {
    "path": "/abs/path/src/main.emel",
    "start": { "line": 4, "column": 10 },
    "end": { "line": 4, "column": 33 }
  },
  "message": "Array.set copies `values` because another reference remains live",
  "suggestion": "Read Array.size(values) before calling Array.set so values is no longer live after the update",
  "related": [
    {
      "message": "`values` is still read here",
      "location": {
        "path": "/abs/path/src/main.emel",
        "start": { "line": 5, "column": 25 },
        "end": { "line": 5, "column": 31 }
      }
    }
  ]
}
```

(The `topic`, `pass`, `message`, and `suggestion` values above are illustrative; they are not fixed by the specification. Columns are 1-based Unicode scalar value counts, so `values` on line 5 starts at column 25 and ends at column 31.)

The normative contract of `remarks` is:

- `kind` is one of `"applied"` (the compiler performed an optimization at this site), `"missed"` (the compiler considered or attempted an optimization at this site and could not apply it), or `"advice"` (the compiler observed a source pattern where an explicit data type, algorithm, or API change may improve performance, without a specific optimization pass failing). When `kind` is `"advice"`, `suggestion` MUST NOT be `null`. Adding or removing a `kind` value, or removing or changing the meaning of any key in `remarks` or `related` objects, increments `api` in `[cmd.compiler]`.
- `topic` (lower-case ASCII letters and digits joined by `-`, matching `[a-z0-9]+(-[a-z0-9]+)*`), `pass`, `message`, and `suggestion` are implementation-defined and MAY change in any release without changing `api`.
- `function` starts with the Emela path of the enclosing function or module item (matching `[cmd.profile]`), or is `null` when the remark does not belong to a function. Any suffix distinguishing monomorphizations, local `fn`s, anonymous functions, trait `impl` methods, handler operations, `init`, `release`, or `const` initializers is unspecified.
- `location` reuses the `{ "path", "start", "end" }` location format of `[cmd.compiler]` (absolute paths, 1-based lines, Unicode scalar value columns; `start` and `end` are both `null` for a whole-file remark), or `null` when no source file applies (such as a whole-program pass). `related` entries use the same `{ "message", "location" }` form as diagnostic `labels` (with non-null `location`; `start` and `end` are both `null` for a whole-file secondary location), ordered by `(location.path, location.start.line, location.start.column, location.end.line, location.end.column, message)` (with `start: null` before numbered lines).
- Under the `inputs` invariance condition of `[cmd.compiler]`, `remarks` MUST be identical and deterministically ordered by primary `location.path` (`location: null` last), `location.start.line`, `location.start.column` (`start: null` before numbered lines), `location.end.line`, `location.end.column`, `topic`, `kind`, `pass`, `function` (`null` last), `message`, `suggestion` (`null` last), and `related` (compared lexicographically over `(location.path, location.start.line, location.start.column, location.end.line, location.end.column, message)`, with `start: null` before numbered lines). String fields compare in Unicode scalar value order. Remarks from separate monomorphizations MAY be kept distinct or deduplicated deterministically.
- Remarks are reported for the project's modules (and the test root with `--tests`, covering the build selected by `--filter` when given). Whether dependency Pomes (using their absolute paths in the Pome cache or `[replace]` directory) are included is implementation-defined. Bundled core and std modules MUST NOT appear in `location` or `related` unless `EMELA_LIB_DIR` is set and not empty (`[cmd.lib-dir]`), in which case their locations use their absolute paths under `EMELA_LIB_DIR`.
- Remarks are not diagnostics (`[diag]`): they carry no diagnostic code, do not change `ok` or the exit code, and are not emitted by `emela check`, `emela lint`, `emela build`, `emela run`, or `emela test`.

### Typing rules

None.

## Diagnostics

- None. Remarks are not diagnostics and add no `E` or `W` codes.

## Compatibility

- Adding the `--remarks` flag and the `remarks` key (`null` unless `--remarks` is passed) is backwards-compatible under `[cmd.compiler]`, so `api` remains 1.
- Existing commands, builds, diagnostics, and program semantics are unchanged.

## Implementation

- `emela-cli`: accept `--remarks` on `emela compiler emit` and reject it on `emela compiler check`, `emela check`, `emela lint`, `emela build`, `emela run`, and `emela test`.
- `emela-driver`: thread an optional remark collector through `command/compiler.rs` into the Core IR, LIR, and target backend pipelines when `--remarks` is set (zero allocation when disabled), depend only on inputs covered by the `inputs` invariance condition (never host CPU features, thread completion order, or unlisted environment variables), omit bundled core/std locations unless `EMELA_LIB_DIR` is set and not empty, sort remarks deterministically by the canonical key before serializing, and emit `"remarks": null` when disabled or when no output is emitted.
- Optimization passes: emit illustrative remarks where analyses already hold the answer, such as `lir.rc` array copies forced by a live reference, loop record-field subset reads, `String.length` inside loops, unpromoted `State` handlers, and JS linear-array ownership misses. As Core IR and LIR retain more source spans (matching the follow-up noted in `profile`), `location` and `related` populate more precisely without changing the specification.
- Language server integration is intentionally left to a separate proposal because `[lsp.project]` runs without choosing a build target, whereas copy, layout, and lowering remarks depend on the target.

## Alternatives

- **Emit remarks as `Wxxxx` warnings in `emela check` or `emela lint`.** Warnings and lints carry stable diagnostic codes (`[diag]`) and cause `emela lint` to exit with 1. Mixing implementation-defined optimization remarks into diagnostics would turn compiler heuristics into normative contracts and disrupt everyday development.
- **Add `--remarks` to `emela build` or `emela run` in the same proposal.** Human-readable text layout is a separate design choice from the machine-readable JSON contract. `emela compiler` is already the JSON interface for tools, and a human-oriented flag can be added separately if needed.
- **Include LSP integration in the same proposal.** `emela lsp` currently checks without a target (`[lsp.project]`), while many remarks are target-specific. Defining target selection and an opt-in LSP request belongs in its own proposal.
- **Standardize a closed list of `topic` names and firing conditions.** Keeping remark categories and trigger conditions implementation-defined is a design choice aligned with `[target.unspecified]` so compiler optimization passes can evolve freely without breaking the JSON contract.
- **Use `"suggestion"` as a value of `kind`.** Sharing the same name between a `kind` value and the `suggestion` string field invites ambiguity (such as `kind: "suggestion"` with `suggestion: null`). Naming the third `kind` value `"advice"` and requiring `suggestion` to be non-null when `kind` is `"advice"` keeps the schema clear.
- **Make `--remarks` an experimental feature (`[intro.experimental]`).** Like `--profile` (`[cmd.profile]`), `--remarks` changes neither the language nor program behavior and has no meaning in `Pome.toml`.

## Prior art

- Structured compiler optimization records kept separate from language diagnostics: compiler optimization remark files in YAML/JSON (LLVM `-fsave-optimization-record`), pass optimization reports (GCC `-fopt-info`), and compiler escape/inlining reports (Go `-gcflags=-m`).

## Open questions

## Decision
