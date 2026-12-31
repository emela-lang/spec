---
title: Opt-in optimization remarks request in the language server
authors: [Nyanziba]
status: draft
issue:
touches: [module.name, module.pome, ext.decl, test.attr, diag.list, cmd.lsp, lsp.capabilities, lsp.project, lsp.optimization-remarks (new)]
requires: [] # Aligns with the separate draft proposal optimization-remarks.
related: [compiler-command, profile, lint-command]
---

# Opt-in optimization remarks request in the language server

## Summary

Add an opt-in custom JSON-RPC request `emela/optimizationRemarks` to `emela lsp`, advertised through `capabilities.experimental.emelaOptimizationRemarks: true` (`[lsp.capabilities]`, `[lsp.project]`, `[lsp.optimization-remarks]`). It accepts a document URI and an optional build target (`"js"`, `"native"`, or `"wasm"`), compiles in memory without writing build output, returns optimization remarks with LSP 0-based UTF-16 ranges (or target-specific error diagnostics in the response object without leaking them to `textDocument/publishDiagnostics`), and keeps the standard LSP checking loop completely unchanged.

## Motivation

`emela lsp` keeps everyday editing clean by running only the target-neutral checks and lints of `emela lint` (`[lsp.project]`, `[intro.layers]`). However, many performance-relevant compiler decisions — such as whether an `Array.set` updates in place, whether a record update copies, or whether a `State` handler is promoted — depend on the chosen build target (`js`, `native`, or `wasm`).

Editor plugins and AI coding assistants connected to `emela lsp` already maintain open unsaved document buffers and LSP coordinates. Without an opt-in request on the language server, a tool must save files to disk, invoke a separate CLI command that writes build artifacts, and convert 1-based Unicode scalar value columns into 0-based UTF-16 LSP ranges.

Exposing an opt-in custom request keeps `textDocument/publishDiagnostics` free of both target-dependent compiler heuristics and target-specific build errors while giving editors and assistants low-latency, structured optimization feedback on unsaved code.

## Proposal

### Syntax

JSON-RPC request method: `emela/optimizationRemarks`.

Server capability in `initialize` result:

```json
{
  "capabilities": {
    "experimental": {
      "emelaOptimizationRemarks": true
    }
  }
}
```

Request parameters:

```json
{
  "textDocument": {
    "uri": "file:///abs/path/src/main.emel"
  },
  "target": "native"
}
```

(`target` is optional; when present, it MUST be one of the strings `"js"`, `"native"`, or `"wasm"`.)

Given `/abs/path/src/main.emel` at document version `3`:

```emel
import Std.Array.{Array}

fn step(values: Array[Int], i: Int, x: Int) -> (Array[Int], String) {
  next = Array.set(values, i, x)
  tag = "😀:#{Array.size(values)}"
  (next, tag)
}
```

an illustrative success response is:

```json
{
  "target": "native",
  "version": 3,
  "remarks": [
    {
      "kind": "missed",
      "topic": "array-copy",
      "pass": "lir.rc",
      "function": "Main.step",
      "range": {
        "start": { "line": 3, "character": 9 },
        "end": { "line": 3, "character": 32 }
      },
      "message": "Array.set copies `values` because another reference remains live",
      "suggestion": "Read Array.size(values) before calling Array.set so values is no longer live after the update",
      "related": [
        {
          "message": "`values` is still read here",
          "location": {
            "uri": "file:///abs/path/src/main.emel",
            "range": {
              "start": { "line": 4, "character": 25 },
              "end": { "line": 4, "character": 31 }
            }
          }
        }
      ]
    }
  ],
  "diagnostics": []
}
```

(The `topic`, `pass`, `message`, and `suggestion` values above are illustrative; they are not fixed by the specification. On line 5 of the source, `values` is at 1-based Unicode scalar columns `25..31`; because `😀` occupies two UTF-16 code units, the 0-based UTF-16 LSP range on line `4` is `25..31`, not `24..30`.)

When compilation fails with a target-dependent error (for example E5203 for `@entry(Http.serve)` on `native`), the response reports the reason without publishing it to `textDocument/publishDiagnostics`:

```json
{
  "target": "native",
  "version": 3,
  "remarks": null,
  "diagnostics": [
    {
      "uri": "file:///abs/path/src/main.emel",
      "diagnostic": {
        "range": {
          "start": { "line": 0, "character": 0 },
          "end": { "line": 0, "character": 18 }
        },
        "severity": 1,
        "code": "E5203",
        "source": "emela",
        "message": "HTTP services are not supported on target `native` yet"
      }
    }
  ]
}
```

### Meaning

- If `target` is present and is not one of `"js"`, `"native"`, or `"wasm"` (including `null`, non-strings, or unknown strings), the server responds with JSON-RPC error `InvalidParams` (`-32602`). Parameter validation (`-32602`) is checked before the cases that return `null` below.
- If `target` is omitted: in single-file mode it defaults to `"js"`; in a project it uses `[build].target` from `Pome.toml` (`"js"` if absent or not a string per `[module.pome]`; an unknown string fails target resolution with E2302). An explicit valid `target` overrides `[build].target`, even when `[build].target` is invalid.
- The server returns `null` for unhandled or non-buildable requests: non-`file:` or Windows UNC URIs (`[lsp.capabilities]`), unreadable closed files (open documents always use unsaved text), URIs under `~/.emela/bundled/` (any version) or bundled module paths under `EMELA_LIB_DIR` (`[lsp.bundled-source]`), project files outside both the source root and the test root (such as `scripts/`), source-root files of projects with neither an entry nor a library root as resolved by `[module.name]` (including `main.emelx` and `lib.emelx` when experimental `markup` is enabled), and source-root files of library-only projects.
- For all other requests, the server compiles in memory using the workspace state of `[lsp.project]` (unsaved buffers, `[experimental]` from each Pome's `Pome.toml`, no CLI flags), writes no build output to disk, never writes `~/.emela/bundled/`, and does not access the network (dependencies are read only from the cache and missing dependencies are reported as E2306, `[cmd.lsp]`, `[module.pome]`).
  - Single-file mode compiles the requested file as entry (`[cmd.compiler]`).
  - A file under `src/` compiles with the inputs and target-dependent checks of `emela compiler emit --target <target>` (entry resolved by `[module.name]`, without `--require-main`; `test/` and `[dev-dependencies]` are not read, so broken tests do not block `src/` remarks).
  - A file under `test/` compiles with the inputs and target-dependent checks of `emela compiler emit --tests --target <target>` (including library-only projects).
  - An unreachable module under `src/` returns an empty `remarks` list on success.
- On compilation failure (including E2306, E2307, E5001, E5201–E5204, unsupported host/target combinations, or unknown `[build].target` E2302 when `target` was omitted), `diagnostics` carries the error diagnostics in `[diag]` order formatted as in `[lsp.diagnostics]` (`Diagnostic.code` omitted when a diagnostic has no code, fallback positions from `[lsp.diagnostics]` when positionless), without sending them through `textDocument/publishDiagnostics`.
- This specification is self-contained inside `[lsp.optimization-remarks]` and updates the existing LSP target/test-root notes in `[module.name]`, `[module.pome]`, `[ext.decl]`, `[test.attr]`, `[diag.list]`, and `[cmd.lsp]` to document this exception. It shares its field design with the separate draft proposal `optimization-remarks`: `kind` is `"applied"`, `"missed"`, or `"advice"` (requiring non-null `suggestion`); `topic` matches `[a-z0-9]+(-[a-z0-9]+)*`; `pass` and `message` are non-null strings; `function` starts with the enclosing Emela path (`[cmd.profile]`) or is `null`; `range` and `related[].location.range` are non-null LSP `Range` values (whole-file locations map to `0:0..0:0`, matching `[lsp.diagnostics]`); primary document matching checks exact requested URI first and otherwise resolves symlinks (the full file path when it exists on disk, or up to the longest existing ancestor directory for unsaved new files); remarks without a primary source location are excluded; `related` is ordered by `(location.uri, location.range.start, location.range.end, message)`.
- `related[].location.uri` and `diagnostics[].uri` follow `[lsp.diagnostics]` and `[lsp.capabilities]` (editor URI for open documents, workspace-joined URI without resolving symlinks for closed workspace files, `%`-encoded `file:` URI for dependency cache / `[replace]` / `EMELA_LIB_DIR` files). Bundled core and std files MUST NOT appear in `related[].location` unless `EMELA_LIB_DIR` is set and not empty (`[cmd.lib-dir]`, `[lsp.bundled-source]`).
- Neither remarks nor target-dependent diagnostics from this request are sent through `textDocument/publishDiagnostics`, and no other LSP request changes behavior.
- Checking, target lowering/optimization, and UTF-16 conversion use one snapshot, applying `[lsp.project]`'s re-check rule on concurrent edits (or `-32800` `RequestCancelled` on `$/cancelRequest`).
- Which remarks are emitted, their `topic`, `pass`, `message`, and `suggestion`, and their trigger conditions are implementation-defined (`[target.unspecified]`) and MAY change in any release. An implementation MAY return an empty `remarks` list in the result object on a target that records no remarks.
- For an identical requested document URI, workspace snapshot, dependency-cache contents, and resolved target, a non-cancelled response MUST be identical and `remarks` MUST be deterministically ordered by `range.start`, `range.end`, `topic`, `kind`, `pass`, `function` (`null` last), `message`, `suggestion` (`null` last), and `related` (compared lexicographically over `(location.uri, location.range.start, location.range.end, message)`). String fields compare in Unicode scalar value order.

### Typing rules

None.

## Diagnostics

- None. Remarks are not diagnostics, and neither remarks nor target-dependent error diagnostics returned in the response object are ever sent through `textDocument/publishDiagnostics`.

## Compatibility

- Existing LSP clients ignore unknown `capabilities.experimental` entries and never send `emela/optimizationRemarks`.
- All existing LSP requests, notifications, and diagnostics are unchanged.

## Implementation

- `emela-lsp`: advertise `capabilities.experimental.emelaOptimizationRemarks: true` during `initialize`, validate optional `target` (rejecting `null`, non-strings, and unknown strings with `-32602`), apply `[lsp.bundled-source]` and build-root filtering, run target-dependent checking/compilation on a single workspace snapshot without touching `publishDiagnostics`, respect `$/cancelRequest`, and return `version` alongside `remarks` or `diagnostics`.
- `emela-driver`: expose an in-memory lowering/optimization entry point that skips writing build artifacts to disk and shares its remark collector with CLI optimization remarks if adopted. Convert source spans from 1-based Unicode scalar values to LSP 0-based UTF-16 ranges against the snapshot text, exclude remarks without a primary location, omit bundled core/std unless `EMELA_LIB_DIR` is set and not empty, and filter by exact requested URI first, then by symlink-resolved document path.
- Keep compilation separate from standard `publishDiagnostics` re-checks so editors that do not invoke `emela/optimizationRemarks` pay zero overhead.

## Alternatives

- **Publish optimization remarks through `textDocument/publishDiagnostics` as `Hint` or `Information`.** `[lsp.project]` checks without choosing a build target, and publishing compiler optimization heuristics alongside errors and lints would clutter everyday editing (`[intro.layers]`) and conflate implementation-defined remarks with normative diagnostics.
- **Return bare `null` on target-dependent compile errors.** Because `publishDiagnostics` does not run target-dependent checks (`[lsp.project]`), returning `null` for E5001 or E5203 would leave users with zero diagnostics and no clue why no remarks appeared. Returning `{ "target", "version", "remarks": null, "diagnostics": [...] }` reports the exact failure without polluting `publishDiagnostics`.
- **Require clients to shell out to the CLI.** That forces editors to save unsaved buffers to disk, write temporary build output directories, and re-implement UTF-16 range conversion.
- **Use LSP `workspace/executeCommand`.** A dedicated custom request with typed parameters and structured return shape matches existing LSP extensions cleanly and avoids stringly typed command arguments.
- **Bundle this request into the `optimization-remarks` CLI proposal.** Keeping the CLI JSON contract and LSP protocol extension separate allows each to be reviewed and adopted independently.

## Prior art

- Language server protocol extensions providing opt-in compiler analysis views (such as macro expansion, memory layout, and optimization-hint panels) advertised via `capabilities.experimental` and returned on demand without polluting `textDocument/publishDiagnostics`.

## Open questions

## Decision
