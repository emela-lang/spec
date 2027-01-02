---
title: SystemFileSystem on WASM
authors: [Nyanziba]
status: draft
issue:
touches: [target.wasm.output, target.wasm.run, target.wasm.external, api.std.file-system]
requires: []
related: [std-process, host-kinds, tcp, http-service]
---

# SystemFileSystem on WASM

## Summary

Specify which files a WASM component can access through `SystemFileSystem`. The host chooses a directory before the program runs. The component uses the first such directory and treats it as the root for relative paths. Record when the Emela commands make the working directory available.

## Motivation

The following program already works with `emela run --target wasm`. It writes `123` to `sample.txt` in the working directory and prints `"123"` on standard error.

```emel
import Std.FileSystem.{FileSystem, SystemFileSystem}

fn main() {
  with SystemFileSystem {
    fs <- FileSystem
    fs.write_text("sample.txt", "12")
    fs.append_text("sample.txt", "3")
    _ = dbg(fs.read_text("sample.txt"))
  }
}
```

Build the same program with `emela build --target wasm` and run the component directly. Start in the project directory with no `sample.txt`.

| Command | Result |
|---|---|
| `wasmtime run -S p3=y target/emela/wasm/main.wasm` | The first write fails with `FileSystemFailure` |
| `wasmtime run -S p3=y --dir . target/emela/wasm/main.wasm` | The write, append and read succeed |

The specification still lists `Std.FileSystem` as unavailable on WASM. It does not say which directory the handler uses, how to supply it, or why a missing preopen and a denied path give different errors. These choices matter both to a user of the commands and to someone embedding the component.

## Proposal

### Syntax

Use the existing handler and operations of `Std.FileSystem` (`[api.std.file-system]`). There is no new syntax or Emela command option.

### Meaning

The table in `[target.wasm.external]` identifies the interfaces for each supported operation. An entry that reaches any operation of `SystemFileSystem` imports `wasi:filesystem/preopens@0.3.0` and `wasi:filesystem/types@0.3.0`. `[target.wasm.output]` distinguishes imports for calls from imports needed by their signatures. For example, the descriptor types refer to a clock type even in a program that never reads the clock. Opening `Process` alone does not add file system imports. A program that only uses `TestFileSystem` can also run without them.

When running a command or a test, Emela supplies the working directory with `--dir` on every `wasmtime run` invocation, including one for a component without file system imports. For an HTTP service the user can pass `--dir` after `--` to `emela run`. By default `wasmtime serve` gets no directory from Emela (`[target.wasm.run]`).

On the first operation requiring a base directory, use the first entry returned by `get-directories`. Keep it for the lifetime of that component instance, across uses of the handler. Other entries do not provide a fallback if the path is absent under the first. If there is no entry, a later operation can try again.

| Condition | `exists` and `is_directory` | Other operations |
|---|---|---|
| No directory was preopened | `False` | `FileSystemFailure` |
| WASI denies a path outside the root or an absolute path | `False` | `FileAccessDenied` |
| The path is inside the root | Inspect the target | Apply the rules for the operation in `[api.std.file-system]` |

A step such as `sub/../name` can stay inside the root. A step out of the root fails even if a further step would return to it. Removing a symbolic link acts on the link, so it does not require permission to follow it.

WASI reports an error code. Programs can use the Emela error kind without depending on a diagnostic string. `FileSystemFailure.message` can be empty, including when no directory was preopened. A suspended caller does not imply that other tasks advance during the operation.

### Typing rules

`SystemFileSystem` still requires `ProcessHost` (`[effect.host-kind]`). The handler, error sets and `TestFileSystem` are unchanged. A host that provides no directory can run a component with file operations. The result is determined when an operation runs.

## Diagnostics

No new diagnostic. The command reports a missing or incompatible wasmtime under `[target.wasm.run]`. The errors in the table above are ordinary errors of file operations.

## Compatibility

The proposal preserves the behavior of the released WASM target. It makes no change to JS or native. It covers the existing operations of the file system. The separate [binary files proposal](https://github.com/emela-lang/spec/pull/69) covers those operations, including path errors it can detect before calling WASI.

## Implementation

The [implementation of WASM file operations](https://github.com/emela-lang/emela/pull/407) predates this proposal. In `emela-driver`, `wasmtime_run_command` passes `--dir` for commands and tests. `wasmtime_serve_command` forwards the user's arguments. The WASM runtime stores the descriptor only after a successful lookup.

With Emela 0.29.2 and wasmtime 49.0.3 and 52.0.0, running a component without a preopen and running it with a path outside a preopen gave the two error cases above for all eight operations. An HTTP service observed a file only when started with the directory. With two preopens, a file present only in the second was invisible. A link leading outside the first directory could be removed without deleting its target.

After adoption, add the [deferred import checks](https://github.com/emela-lang/emela/pull/442) for `SystemFileSystem` in `crates/emela-codegen-wasm/tests/wasi/hosts.rs`. Check the top-level imports for a reachable file operation, an unused handler and a test handler. A host test should vary the list returned by `get-directories` to cover retry after an empty list and reuse after a successful lookup. Keep tests of the command and service arguments in the driver.

## Alternatives

- Pass `--dir` only for a command that imports `wasi:filesystem/preopens@0.3.0`. This gives the launcher the same selection rule as the network option and avoids opening an unused directory. It changes the invocation shown by `emela run` and requires checking the imports for tests too.
- Expose every preopen by its guest name. That needs rules for overlapping names, choice of root and absolute paths. The existing effect accepts just a path, and existing programs use the first root.
- Treat a missing preopen as `FileAccessDenied`. This hides the difference between a host that supplied no directory and a host that rejected a particular path.
- Require `FileSystemFailure.message` to be empty. The current implementation returns an empty string. Leaving the text open lets a future implementation give the WASI error code or a message for an error detected before the host call.

## Prior art

[WASI filesystem path resolution](https://github.com/WebAssembly/wasi-filesystem/blob/main/path-resolution.md) defines how a path is resolved relative to a directory handle. The choice of handle and the options passed by Emela belong to this proposal. `[target.wasm.run]` already specifies how the launcher supplies network access.

## Open questions

- Should `emela run` and `emela test` pass `--dir` only when the component imports the preopens interface?
- Should a host with several preopens be able to select a root by name?
- Should the first successful lookup remain valid for the entire component instance, including later HTTP requests?
