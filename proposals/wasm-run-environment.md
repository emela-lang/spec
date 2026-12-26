---
title: The environment variables of a program that emela runs on WASM
authors: [Nyanziba]
status: draft
issue: emela-lang/spec#66
touches: [target.wasm.run, cmd.test.out-dir]
requires: []
related: [tcp]
---

# The environment variables of a program that emela runs on WASM

## Summary

A program started by `emela run --target wasm` or `emela test --target wasm` has the environment variables of the command. The two commands start wasmtime with `inherit-env=y`. `main.wasm` does not change.

## Motivation

`SystemEnv` works on WASM: `get` asks `get-environment` of `wasi:cli/environment@0.3.0` (`[target.wasm.external]`). What the host answers depends on how it was started. wasmtime gives a component no environment variables unless an option asks for it, and `emela run` starts it with `-S p3=y` only (`[target.wasm.run]`). So `get` gives `None` for every name in every program that `emela run` or `emela test` starts on this target.

```emel
import Std.Env.{Env}
import Std.Process.{Process, Stdout}

fn main() {
  with Process {
    env <- Env
    stdout <- Stdout
    stdout.print_line(env.get("GREETING").or("unset"))
  }
}
```

| Command | Output (emela 0.29.2, wasmtime 49.0.3 and 52.0.0) |
|---|---|
| `GREETING=hi emela run --target js` | `hi` |
| `GREETING=hi emela run --target native` | `hi` |
| `GREETING=hi emela run --target wasm` | `unset` |

Nothing reports the difference. `None` is the ordinary answer for a variable that is not set, so a program that reads its settings from variables runs with its defaults on WASM.

A user cannot pass the variables through `emela run`: the arguments after `--` go to the program and not to wasmtime. What remains is to start `main.wasm` by hand, with `wasmtime run -S p3=y,inherit-env=y`. For `emela test`, whose component is started and read by the command itself, there is no way. Only for an HTTP service do the arguments after `--` go to wasmtime.

The commands already pass on what else a program takes from its process: the arguments and standard input (`[target.wasm.run]`).

## Proposal

### Syntax

No change.

### Meaning

- `emela run` starts wasmtime with `wasmtime run -S p3=y,inherit-env=y main.wasm <args...>`. The program inherits standard input and the environment variables of the command.
- When the program is an HTTP service, `emela run` starts wasmtime with `wasmtime serve -S p3=y,cli=y,inherit-env=y main.wasm`.
- `emela test` starts wasmtime with `wasmtime run -S p3=y,inherit-env=y main.wasm`.

`main.wasm` is the same as before. Which variables it sees under another host, or under wasmtime started by hand, is still decided there.

### Typing rules

No change. A program that reads a variable has Env in its R on every target.

## Diagnostics

None.

## Compatibility

No program stops compiling. A program run by `emela run` or `emela test` on WASM that reads a variable set in the environment of the command gets its value instead of `None`, as it does on the other two targets. A program whose result on WASM relied on the environment being empty changes its result; `env -i emela run --target wasm` gives it an empty one.

## Implementation

emela-driver: the option of the two commands in `run.rs` (`wasmtime_run_command`, which `emela test` uses too, and `wasmtime_serve_command`). wasmtime 49.0.3 and 52.0.0 accept `inherit-env` for `run` and for `serve`.

The prototype is emela-lang/emela#1226. Its test runs one program with a variable that is set, one that is empty and one that is not set, on the three targets, with `emela run` and with `emela test`. An HTTP service that answers with a variable gave `None` before and the value after, under wasmtime 49.0.3.

## Alternatives

- Pass the option only when `main.wasm` imports `wasi:cli/environment@0.3.0`, as the network options are passed only when it imports `wasi:sockets/types@0.3.0`. No program behaves differently: a component without the import cannot ask for a variable. The condition would need the imports of the component at the time it is started, and it would not separate the programs that read variables from the others, because the arguments of the program come through the same interface.
- An option of `emela run` that names the variables to pass (`--env NAME`). It would mean something on one target only, and a program that forgets it still runs with its defaults without a message.
- Leave the environment empty and say so in `[target.wasm.run]`. A host that gives a component nothing by default protects its user from components they do not trust. The program that `emela run` starts is the user's own, runs with the user's environment on the other two targets, and shows in its R that it reads variables.

## Prior art

- `wasmtime run` passes no variable by default. `--env NAME` and `--env NAME=VALUE` pass one, `-S inherit-env=y` passes all of them.
- `go_wasip1_wasm_exec`, the script with which `go run` and `go test` start a WASI program, passes `PWD` and `PATH` under wasmtime (`--env`), and the whole environment under wazero (`-env-inherit`).
- `cargo run` starts the runner that the user configures for the target, with the options that the user wrote.

## Open questions

None.
