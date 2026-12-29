---
title: Direct machine-code and assembly build target
authors: [Nyanziba]
status: draft
issue:
touches: [target, target.impl-hint, target.wasm.output, target.wasm.run, target.asm (new), target.asm.output (new), target.asm.run (new), target.asm.external (new), target.asm.unsupported (new), target.runtime (new), target.runtime.layers (new), target.runtime.checks (new), target.runtime.select (new), module.name, module.pome, ext.decl, pome.manifest, cmd.build, cmd.doctor, cmd.compiler, cmd.test.target, cmd.test.out-dir, open.list, diag.list]
requires: []
related: [native-target]
---

# Direct machine-code and assembly build target

## Summary

Add a build target `asm` that compiles Emela directly to machine code and emits a standalone native executable for Linux x86_64, Linux aarch64, macOS arm64, and Windows x86_64, without invoking a C compiler or an external assembler. Alongside `asm`, add selectable four-layer runtime profiles (`[target.runtime]`: `embedded`, `standard`, and `server`, plus `[build.runtime_options]`) shared by `asm` and `wasm` so builds can bound memory, disable suspension or fibers, forbid host capabilities, and strip unused runtime code. The existing C-based `native` target remains unchanged while the direct machine-code backend matures.

## Motivation

The existing `native` target (`[target.native]`) emits C11 and invokes an external C compiler (`cc`) and the headers and C library of the build machine (`[target.native.cc]`). That design has three costs:

- Building a native executable requires installing and configuring a host C11 toolchain (`cc`, system C headers, `EMELA_CC`, `EMELA_CC_ARGS`).
- Compile times and code-generation predictability depend on an external C compiler, and flags passed through `EMELA_CC_ARGS` can break target parity (`[target]`).
- Developing and validating a low-level backend that emits machine code directly (or generates assembly and assembles it without C)—including microcontroller targets such as ARMv7E-M Thumb-2 and a compiler backend written in pure Emela—has no target entry point or selectable runtime footprint policy in the specification, CLI, `Pome.toml`, or `emela compiler emit`.

When `c` was renamed to `native` (`native-target`), C emission was intentionally kept as an implementation detail so that machine-code generation without C could arrive later. Adding a dedicated build target `asm` and a four-layer runtime profile mechanism (`[target.runtime]`) lets direct machine-code generation, bounded reference-counted runtimes, and zero-heap bare-metal builds be specified and tested against the conformance suite alongside `js`, `wasm`, and `native` without disrupting users who rely on `native` and `@external(c, "./file.c", ...)`.

## Proposal

### Syntax

No language syntax changes.

`Pome.toml` accepts `"asm"` in `[build].target` and `[pome].targets`, and accepts `[build].runtime` (`"embedded"`, `"standard"`, or `"server"`) and `[build.runtime_options]` (`allocator`, `pool_bytes`, `scheduler`). The CLI accepts `--target asm` on `emela build`, `emela run`, `emela test`, `emela doctor`, and `emela compiler emit`, and accepts `--runtime <embedded|standard|server>` on `emela build`, `emela run`, `emela test`, and `emela compiler emit`.

### Meaning

#### Target overview (`[target]`, `[target.asm]`)

- `asm` is added as a fourth build target alongside `js`, `wasm`, and `native`. Like `native`, it is a Tier 2 target: it MUST satisfy every rule in Chapter 16 (`[target.number]`, `[target.string]`, `[target.tail-call]`) and Chapter 14 (`[dyn]`), and pass the conformance test suite for supported constructs, while new features MAY arrive later than on Tier 1.
- The `asm` target makes a standalone native executable directly by encoding machine code and emitting the platform executable format (ELF on Linux x86_64 and Linux aarch64, PE on Windows x86_64, Mach-O with embedded ad-hoc `LC_CODE_SIGNATURE` on macOS arm64), without emitting C and without invoking a C compiler, an external assembler, an external linker, or an external code signer.
- Platform coverage of `asm` is separate from `[open.list]` #39, which tracks additional platforms for the C-based `native` target.
- `EMELA_CC` and `EMELA_CC_ARGS` are not read by the `asm` target.
- Supported hosted platforms for `asm` are:
  - Linux on x86_64
  - Linux on aarch64 (including 64-bit ARM single-board computers such as Raspberry Pi 4, Raspberry Pi 5, and Orange Pi)
  - macOS on arm64
  - Windows on x86_64
- Bare-metal ARMv7E-M Thumb-2 microcontroller emission (for example, Cortex-M4, STM32F4, and STM32G4) is under development with `--runtime embedded` (`[target.runtime]`), emitting `ELF32` `main.elf` or relocatable `main.o` for linking with C firmware. CLI target selection and full language subset parity remain open.
- The observable executable file on hosted platforms is `main` on Linux and macOS, and `main.exe` on Windows.
- Emela source remains platform-independent; the same program MUST produce the same observable results across all supported platforms.
- Arithmetic, overflow, division by zero, `INT_MIN / -1`, shift-count bounds, Float conversions and formatting, string grapheme/code-point semantics, `Std.Bytes`, strict left-to-right evaluation, self tail-call optimization, `with`/`init`/`release` unwinding and release defect notes (14.4), lazy `const` memoization with cycle detection, suspension, cooperative multi-fiber concurrency (`[task]`: `Tasks`, `Background`, `Queue`, `Exit.attempt`), and defect propagation MUST match `[target]` and `[dyn]`.
- Memory representation, register allocation, instruction selection, calling conventions, executable container layout (ELF, Mach-O, PE), and any internal assembly representation or diagnostic files are implementation-defined (`[target.unspecified]`).

#### Selectable four-layer runtime profiles (`[target.runtime]`, `[target.runtime.layers]`, `[target.runtime.checks]`, `[target.runtime.select]`, `[target.wasm.output]`, `[target.wasm.run]`, `[module.pome]`, `[pome.manifest]`)

- Targets `asm` and `wasm` share four orthogonal runtime layers:
  1. Platform substrate (`minimal`, `standard_host`, `service_host`).
  2. Core runtime engine: `allocator` (`"none"`, `"fixed_pool_rc"` with `pool_bytes` `>= 65536` and default `262144`, or `"perceus_rc"`) and `scheduler` (`"none"`, `"direct_suspend"`, or `"async_reactor"`).
  3. Host capability layer (`process_args`, `process_stdio`, `env`, `filesystem`, `clock`, `random`, `network_tcp`, `http_service`).
  4. Demand layer (strips unused runtime routines and, under `embedded`, prunes unreachable functions).
- Three named presets are provided:
  - `embedded`: `minimal`, `fixed_pool_rc` (`262144` bytes), `scheduler = "none"`, no host capabilities, dead-function pruning enabled.
  - `standard` (default): `standard_host`, `perceus_rc`, `scheduler = "async_reactor"`, all target-supported host capabilities, dead-function pruning disabled.
  - `server`: `service_host`, `perceus_rc`, `scheduler = "async_reactor"`, all target-supported host capabilities, dead-function pruning disabled.
- `[build.runtime_options]` overrides Layer 2 (`allocator`, `pool_bytes`, `scheduler`) on top of the selected preset. `pool_bytes` is valid only with `allocator = "fixed_pool_rc"`.
- Compile-time checks apply only to functions reachable from the entry point:
  - `allocator = "none"` rejects reachable heap allocation (constructors with fields, non-empty tuples or lists, arrays, `Bytes` allocations, allocating runtime operations or builtins, handlers, non-empty evidence tables, fibers, capturing closures, and on `asm` zero-capture closures; value-held scalar records and tuples on `wasm` are allowed). Under `allocator = "none"`, `asm` emits no OS heap allocation calls and `wasm` caps linear memory `maximum` equal to `minimum` with no `memory.grow`.
  - `allocator = "fixed_pool_rc"` recycles reference-counted allocations inside the `pool_bytes` budget; exhausting the pool takes the implementation-defined result of `[dyn.memory]` and `[target.unspecified]`.
  - `scheduler = "none"` rejects suspending code and multi-fiber concurrency (`[task]`, `Exit.attempt`).
  - `scheduler = "direct_suspend"` allows single-strand `suspend fn` handlers and rejects multi-fiber concurrency (`[task]`, `Exit.attempt`).
  - `embedded` rejects all host capabilities (including `@entry(Http.serve)`), while allowing pure in-process `TestClock` (`Std.Clock.when_stalled`).
- `[build].runtime` and `[build.runtime_options]` take effect only when building that Pome and are ignored when depended on. `--runtime` overrides `[build].runtime` in selecting the profile; the checks still apply to the values written in `Pome.toml`. Invalid settings, unknown keys, or non-`standard` runtime / non-empty `[build.runtime_options]` on `js` or `native` are compile errors (`E2309`).
- `[build].runtime = "embedded"` and `--runtime embedded` are unrelated to the retired `[embedded]` table and the retired `c-embedded`, `--board`, `--embedded-config`, and `flash` CLI options.

#### Output and running (`[target.asm.output]`, `[target.asm.run]`)

- The default output directory is `target/emela/asm` for `emela build` and `emela run`, and `target/emela/test-asm` for `emela test`. `--out-dir` overrides it.
- The observable output file in the output directory on hosted platforms is the executable `main` (`main.exe` on Windows). Any intermediate assembly or object files written beside it are implementation-defined.
- Under `[target.runtime]` with `allocator = "none"`, the emitted executable contains no OS heap allocation calls.
- If the entry point has no `main`, `emela build --target asm` produces an executable that does nothing and exits with code 0.
- `emela run --target asm` runs the executable with the arguments after `--` (`Args.list` returns the program arguments after the executable name), inherits standard input, handles writes to a closed standard output by unwinding and exiting with exit code 141 without writing to standard error (ignoring `SIGPIPE` on POSIX platforms and handling broken-pipe errors on Windows), discards writes to a closed standard error, flushes standard output and standard error before exiting with `ExitCode`, and prints `error: <value>` (exit 1), `defect: <message>` (exit 101), or `interrupted` (exit 130, including global exhaustion under `[dyn.suspend]`) to standard error.
- On hosted platforms under `scheduler = "async_reactor"` (the default), the executable runs suspension, cooperative multi-fiber concurrency (`[task]`: `Tasks`, `Background`, `Queue`, `Exit.attempt`), fairness preemption, structured cancellation, `with`/`init`/`release` unwinding and release defect notes (14.4), and lazy `const` memoization with cycle detection (`while evaluating const <name>: ...`).
- A program that cannot obtain the memory it needs (including exhausting `fixed_pool_rc`) takes the implementation-defined result of `[dyn.memory]` and `[target.unspecified]`.
- `emela test --target asm` runs the selected test functions in order in one process, with the same reporter formats and exit codes as `[cmd.test]`.
- Runtime `EMELA_LEAK_CHECK` environment variable checking is not supported on `asm` yet; reference-count leak verification is currently an internal compiler test option rather than a runtime environment variable.

#### External functions, exports, and unsupported constructs (`[target.asm.external]`, `[target.asm.unsupported]`, `[ext.decl]`)

- Only constructs reachable from the entry point are checked; unreachable unsupported constructs are not compile errors.
- Because `asm` does not invoke a C compiler, it has no user `@external` language yet: only the bundled external functions of `Std` bound by the `asm` runtime are host calls. Any user-declared `@external` function reachable from the entry point, including any attempt to name internal runtime symbols, is a compile error (`E5001`).
- Bound standard-library handlers and hooks on `asm` are:
  - `SystemConsole` (`print_line`, `print_error_line`),
  - `SystemStdout` (`print`, `print_line`) and `SystemStderr` (`print`, `print_line`),
  - `SystemArgs` (`get`, `list`),
  - `ExitCode` (`Std.Process.set_exit_code`), and
  - `Std.Tcp` registry lifecycle hooks (`host_open_registry`, `host_release_registry`) as no-op hooks so `with Process { ... }` compiles when TCP network operations are not reached.
- `SystemStdin`, `SystemEnv`, `SystemClock`, `SystemRandom`, `SystemFileSystem`, `SystemTcp` network operations, `SystemHttp`, and `Std.Command` are not available on `asm` yet and report `E5001` when reachable. Pure in-process `TestClock` (`Std.Clock.when_stalled`) works without host bindings.
- `@entry(Http.serve)` is a compile error on `asm` (`E5203`).
- `asm` is not a language name of `@export` (`[ext.export]`), so an `@export(asm, ...)` written by a user is E1303.
- `--profile` remains restricted to `--target native` for now (`[cmd.profile]`).
- Bare-metal ARMv7E-M Thumb-2 builds currently reject `Float`, `String` equality (`==`), `StringJoin`, typed `fails`, and dynamic effects at compile time.

#### Tooling (`[cmd.build]`, `[cmd.doctor]`, `[cmd.compiler]`, `[cmd.test.target]`, `[cmd.test.out-dir]`)

- `emela doctor` lists `asm` after `wasm`. When the target emits machine code directly with no external toolchain, `programs` is empty and the target passes without external dependencies.
- `emela compiler emit --target asm` accepts `--runtime <embedded|standard|server>` and writes the output to `output.dir` with `target: "asm"`, `entry: "main"` (`"main.exe"` on Windows), `cc: null`, `wasmtime: null`, and `packages: null`.

### Typing rules

No changes to the type and effect system. Reachability checking for `@external` (`E5001`), runtime profile validation (`E2309`), and `[pome].targets` checking (`E2307`) apply as specified above.

## Diagnostics

- [ ] E2302 (`[diag.list]`): update the expected target list in the note to `` `js`, `native`, `wasm`, `asm` ``.
- [ ] E2309 (`[diag.list]`): invalid `[build].runtime` or `[build.runtime_options]` in `Pome.toml`, or a non-`standard` runtime profile or non-empty `[build.runtime_options]` on a target other than `asm` and `wasm`. Reported by `check`, `build`, `run`, `test`, and `compiler`. (`E2308` is already assigned to a Pome appearing in both `[dependencies]` and `[dev-dependencies]`.)
- [ ] E5203 (`[diag.list]`): apply to target `asm` as well as `native` for `@entry(Http.serve)`.
- [ ] E1303 (`[diag.list]`): no change; `@export(asm, ...)` is E1303 because `asm` is not a language name.
- [ ] Whether unsupported `@export`, runtime policy violations under `[target.runtime.checks]`, or assembly-stage failures should get dedicated diagnostic codes is tracked in `[open.list]` #58.

## Compatibility

Additive change. Existing programs, `Pome.toml` manifests, and builds targeting `js`, `native`, or `wasm` with the default `standard` runtime profile are unaffected.

- `emela doctor --format json` adds an entry for `asm` to `targets`, which is compatible with existing consumers that match by `target`.
- Pomes that omit `[pome].targets` continue to cover all targets; Pomes that explicitly list `targets = ["js", "native", "wasm"]` do not include `asm` unless updated.
- The former `[embedded]` table of `Pome.toml` and the retired `c-embedded`, `--board`, `--embedded-config`, and `flash` CLI options remain inactive/rejected and are distinct from `[build].runtime = "embedded"` and `--runtime embedded`.

## Implementation

- CLI argument parsing (`emela-cli`) and manifest parsing (`emela-driver`): accept `asm` in `--target`, `[build].target`, and `[pome].targets`; accept `--runtime`, `[build].runtime`, and `[build.runtime_options]` with `E2309` validation; configure `target/emela/asm` and `target/emela/test-asm`.
- Shared 4-layer runtime configuration and policy validation (`emela-lir::runtime`): validate host capabilities, scheduler policies (`none`, `direct_suspend`, `async_reactor`), and `allocator = "none"` heap-allocation rules on reachable IR for both `asm` and `wasm`.
- `emela-driver`: wire reachability checks (`E5001`, `E5203`), `@export(asm, ...)` rejection, `emela doctor`, and `emela compiler emit` for `asm` and `--runtime`.
- Code generation backends:
  - `emela-codegen-asm`: lower the low-level IR directly to machine code for Linux x86_64 (ELF), Linux aarch64 (ELF, including 64-bit ARM devices such as Raspberry Pi 4/5 and Orange Pi), macOS arm64 (Mach-O with embedded ad-hoc `LC_CODE_SIGNATURE`), Windows x86_64 (PE), and bare-metal ARMv7E-M Thumb-2 (`ELF32` `main.elf` and relocatable `main.o`), with Perceus-style reference counting, bounded `fixed_pool_rc`, or zero-heap execution, and cooperative multi-fiber scheduling on hosted platforms.
  - `emela-codegen-wasm`: consume the shared 4-layer runtime config to cap linear memory under `allocator = "none"` and, under `allocator = "fixed_pool_rc"`, bound the pool to `pool_bytes` and set linear memory `maximum` to the pages that hold the reserved memory below the pool together with the pool, while keeping the default `standard` profile unchanged.
  - An experimental backend prototype written in pure Emela is also maintained separately to validate encoding, runtime ABI, and parity tests.
- Parity tests: run conformance, bytes, numeric, host/const, effect, fiber (`[task]`), runtime-layer, and Thumb-2/STM32 tests (including QEMU) across `asm`, `wasm`, and `js`.

## Alternatives

- **Replace C emission inside `--target native` immediately.** Rejected for now because `native` promises C11 compilation of user `@external(c, "./file.c", ...)` sources, `emela.h`, `EMELA_CC`, `EMELA_CC_ARGS`, and `--profile`. Switching `native` directly would either break C host sources or require embedding a C compiler. Introducing `asm` first lets the direct backend prove parity before deciding whether `native` should later adopt direct code generation when no C sources are present.
- **Emit assembly text only and require an external C compiler (`cc`) to assemble and link.** Rejected as the target definition because requiring `cc` keeps the external C toolchain dependency that motivates a direct backend. Optional assembly inspection and future toolchain extensions are tracked in `[open.list]` #58.
- **Compile through WebAssembly and an AOT Wasm compiler.** Rejected because the goal is direct native machine-code and assembly generation with a native runtime and without a WASI sandbox layer.
- **Keep a single monolithic runtime per target.** Rejected because microcontroller targets and zero-heap programs need compile-time enforcement of heap, scheduler, and host-capability limits without pulling in unused runtime tables or OS allocation calls.

## Prior art

- **Direct machine-code generation without an external C compiler**: Go's compiler (`gc`) emits architecture-specific machine code and object files directly and links them with its own linker, avoiding a C compiler unless C FFI (`cgo`) is used.
- **Self-contained native backends alongside a C backend**: Zig provides direct machine-code backends alongside LLVM and C emission so that builds can run without an external C compiler while keeping a fallback backend during bring-up.
- **Tiered target stability**: Rust classifies targets by tier so that new backends can meet the same language semantics while maturing their platform coverage and tooling independently of Tier 1 targets.

## Open questions

## Decision
