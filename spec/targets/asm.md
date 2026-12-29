# 16.9 The direct native target `[target.asm]`

The `asm` target makes a native executable directly by emitting machine code into the platform executable format without emitting C and without invoking a C compiler or an external assembler. Passing `--target asm` to `emela build`, `emela run` or `emela test` builds for this target. It also accepts `--runtime <embedded|standard|server>` and `[build].runtime` / `[build.runtime_options]` to select a runtime profile (`[target.runtime]`); the default is `standard`.

- The meaning of numbers, strings, tail calls and dynamic semantics follows `[target.number]`, `[target.string]`, `[target.tail-call]` and `[dyn]`. `+`, `-`, `*` and unary minus on Int and Int64 wrap around in two's complement, `+`, `-` and `*` on UInt8, UInt and UInt64 wrap around modulo 2^n, division by zero is a defect, `-2147483648 / -1` wraps around (the remainder is 0), and a negative shift amount is a defect.
- The supported hosted platforms are Linux on x86_64, Linux on aarch64, macOS on arm64 and Windows on x86_64.
- Bare-metal ARMv7E-M Thumb-2 microcontroller emission (for example, Cortex-M4, STM32F4, and STM32G4) is under development with `--runtime embedded` (`[target.runtime]`), emitting `ELF32` `main.elf` or relocatable `main.o` for linking with C firmware. Target selection options on the CLI and full language subset parity for bare-metal Thumb-2 remain open (`[target.asm.unsupported]`).
- The `asm` target makes a standalone executable directly without invoking a C compiler, an external assembler, an external linker, or an external code signer (on macOS on arm64, it emits the Mach-O executable and embedded ad-hoc `LC_CODE_SIGNATURE` directly).
- `EMELA_CC` and `EMELA_CC_ARGS` are not read by the `asm` target.
- Emela source has no construct that depends on the OS or CPU, and a program has the same meaning on every supported platform.
- Instruction selection, register allocation, calling conventions, memory layout and executable container layout (ELF, Mach-O, PE) are implementation-defined (`[target.unspecified]`).

## 16.9.1 Output `[target.asm.output]`

- The output directory is `target/emela/asm` for `emela build` and `emela run`, and `target/emela/test-asm` for `emela test` (both under the directory of the project or of the single file, `[module.name]`). The test output does not overwrite the output of a normal build.
- The output directory contains the following file on the hosted platforms.

  | File | Contents |
  |---|---|
  | `main` (`main.exe` on Windows) | The executable |

- The output directory MAY also contain implementation-defined intermediate files, such as generated assembly or object files. Their names and contents are not specified.
- Under `[target.runtime]` with `allocator = "none"`, the emitted executable contains no OS heap allocation calls.
- If the entry point has no main, the executable does nothing and exits with exit code 0.

## 16.9.2 Running `[target.asm.run]`

- `emela run --target asm` starts the executable (`main`, or `main.exe` on Windows) in the output directory. It passes the arguments after `--`, and the program inherits standard input. `Args.list` of SystemArgs returns the arguments passed after the program name (`[api.std.process]`). The exit code is as in `[cmd.build]`.
- On the hosted platforms under `scheduler = "async_reactor"` (the default, `[target.runtime]`), the executable runs suspension (`suspend fn`), cooperative multi-fiber concurrency (`[task]`: `Tasks`, `Background`, `Queue`, `Exit.attempt`), fairness preemption, structured cancellation, `with`/`init`/`release` unwinding and notes for release defects (14.4), and lazy `const` memoization with cycle detection (`while evaluating const <name>: ...`).
- Global exhaustion (`[dyn.suspend]`) prints `interrupted` to standard error and exits with exit code 130.
- An error, a defect or an interruption that reaches the entry point is printed to standard error as one line, `error: <value>`, `defect: <message>` or `interrupted` respectively, and the program exits with exit code 1, 101 or 130 (`[dyn.error]`, `[error.defect]`, `[dyn.suspend]`).
- On POSIX platforms, the executable ignores SIGPIPE. On all supported platforms, a write to a closed standard output or standard error is handled as in `[api.std.process]`: for standard output, the program unwinds and exits with exit code 141, writing nothing to standard error; for standard error, the write is discarded and the program continues.
- When `main` returns an `ExitCode` (`[dyn.error]`), the executable exits with its exit code, after standard output and standard error are flushed.
- `emela test --target asm` runs the selected test functions in order, in one process of one executable. State (the values of evaluated consts, for example) carries over between tests. The output of results and the exit code are as in `[test.command]`, and the result of each test is one of success, error or defect.
- A program that cannot obtain the memory it needs (including exhausting the pool of `fixed_pool_rc` under `[target.runtime]`) takes the implementation-defined result of `[dyn.memory]` and `[target.unspecified]`.

## 16.9.3 External functions and exports `[target.asm.external]`

- The `asm` target does not invoke a C compiler and has no user `@external` language yet (`[ext.decl]`). Only the bundled external functions of `Std` bound by the `asm` runtime are host calls. Any user-declared `@external` function reachable from the entry point, including any attempt to name internal runtime symbols, is a compile error (E5001).
- These bundled standard-library handlers and hooks are bound on the `asm` target:

  | Handler / hook | Behavior on `asm` |
  |---|---|
  | `SystemConsole` (`print_line`, `print_error_line`) | Writes UTF-8 text followed by a newline to standard output or standard error |
  | `SystemStdout` (`print`, `print_line`), `SystemStderr` (`print`, `print_line`) | Writes UTF-8 text (with a trailing newline for `print_line`) to standard output or standard error |
  | `SystemArgs` (`get`, `list`) | Returns the program arguments passed after the executable name (`[api.std.process]`) |
  | `ExitCode` (`Std.Process.set_exit_code`) | Records the exit status returned when `main` finishes normally |
  | `Std.Tcp` registry lifecycle (`host_open_registry`, `host_release_registry`) | No-op lifecycle hooks so `with Process { ... }` compiles when TCP network operations are not reached |

- `SystemStdin`, `SystemEnv`, `SystemClock`, `SystemRandom`, `SystemFileSystem`, `SystemTcp` network operations, `SystemHttp`, and `Std.Command` are not available on the `asm` target yet and report E5001 when reachable from the entry point. Pure in-process `TestClock` (`Std.Clock.when_stalled`) does not require host bindings and works without them.
- `asm` is not a language name of `@export` (`[ext.export]`), so an `@export(asm, ...)` written by a user is E1303.

## 16.9.4 Constructs not supported yet `[target.asm.unsupported]`

Only the functions reachable from the entry point are checked. Unreachable ones are not a compile error even if they contain unsupported constructs.

On the four hosted platforms, every core language construct — including suspension, cooperative fibers (`[task]`, `Exit.attempt`), `Float` operations and conversions, Unicode grapheme-cluster `String` operations, `Std.Bytes`, lazy `const` evaluation and cycle detection, and notes for release defects (14.4) — is supported on the `asm` target. The remaining unsupported items are:

- Any reachable external function without a binding provided by the `asm` runtime is E5001 (`[target.asm.external]`).
- HTTP services (`[lib.http-service]`). `@entry(Http.serve)` is a compile error when the target is `asm` (E5203).
- `@export(asm, ...)` (`[target.asm.external]`).
- Profiling builds (`--profile`) are not supported on the `asm` target yet (`[cmd.profile]`).
- Runtime checking through the `EMELA_LEAK_CHECK` environment variable is not supported on the `asm` target yet (reference-count leak verification is currently an internal compiler test option rather than a runtime environment variable).
- Bare-metal ARMv7E-M Thumb-2 builds currently reject `Float`, `String` equality (`==`), `StringJoin`, typed `fails`, and dynamic effects at compile time.
