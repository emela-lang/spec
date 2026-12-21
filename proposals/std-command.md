---
title: Std.Command, running other programs
authors: [Alliana]
status: draft
issue:
touches: [lib.layers, api.std.command (new), api.std.process, target.wasm.external]
requires: []
related: [std-process, tcp]
---

# Std.Command, running other programs

## Summary

Adds `Std.Command` to the platform layer of std. Its effect `Command` has one operation, `run`, which starts another program, waits until it ends, and returns how it ended and what it wrote.

```emel
import Std.Bytes
import Std.Command.{Command, CommandFailure, OutputTooLarge, ProgramNotFound}

pub error GitFailed(message: String) derive Show

## The name of the current branch.
pub fn branch() -> String
  fails GitFailed | ProgramNotFound | OutputTooLarge | CommandFailure
  uses { Command } {
  cmd <- Command
  output = cmd.run(Command.new("git", ["branch", "--show-current"]))
  if !Command.success(output) {
    fail GitFailed(message: output.stderr |> Bytes.decode_utf8 |> Option.or(""))
  }
  output.stdout |> Bytes.decode_utf8 |> Option.or("") |> String.trim
}
```

- No shell is involved. The arguments reach the program as they are.
- An exit code other than 0 is not a failure. It is in `status`.
- Neither an interruption of the waiting fiber nor Ctrl-C leaves the program, or what it has started, behind.
- `SystemCommand` runs on JS and native. Using it on WASM is a compile error (E5001).

## Motivation

- An Emela program cannot start another program today. Build tools, scripts that use git, code generators and development tasks cannot be written.
- std has the rest of what a command line tool needs: arguments, the standard streams, the exit code, environment variables and files (std-process, stdout-stderr, exit-code). This is the part that is missing.
- There is a program that needs it. Cidery, a build tool written in Emela, runs on the prototype of this proposal. It starts `emela`, `cc`, `rolldown`, `moon` and `buf`, and builds and tests itself.
- The workaround is a Pome that calls `node:child_process` through `@external`. Three things about it are hard:
  - It runs only on JS. On native its author writes `posix_spawn`, the reading and writing of three pipes, and the wait for the end in C.
  - Every user of the Pome has to allow it in `[external]` (`[module.pome]`).
  - Each such Pome handles interruption by itself. When it does not, a program that `Task.timeout` has given up on goes on running.
- `[ext.decl]` says that host features that most programs use are added to std as platform effects.

## Proposal

### Meaning

The declarations and the rules are in `[api.std.command]`. This section gives the reasons for the ones that are a choice.

#### Starting a program

- An argument is never split or expanded, so a value with a space, a quote or `*` is safe to pass. A program that wants a shell says so: `Command.new("sh", ["-c", script])`.
- `program` is looked up in the PATH that the program is given, not in the one of this process, so that `with_env("PATH", ...)` chooses the program as well as what the program finds. Every target looks it up by the same rules.
- What no host can start (U+0000 in a string, `=` in the name of a variable) is CommandFailure with the same message on every target.

#### The end of a program

- `run` returns when the program has ended and its output is closed, so `stdout` and `stderr` are whole.
- `max_output` bounds the memory that a program which does not stop writing can take. Its default is 64 MiB.

#### Leaving nothing behind

- The program has a process group of its own. This is what makes it possible to stop the programs that it has started as well.
- When the waiting fiber is interrupted, the interruption goes on only after the group has ended. After `Task.timeout(1000, || cmd.run(request))` returns `None`, nothing of the program runs.
- Since the group is its own, the SIGINT that a terminal sends for Ctrl-C does not reach the program. `SystemCommand` therefore stops the programs it runs before SIGINT, SIGTERM or SIGHUP ends this process. The process then ends by that signal, so its parent sees the same as without `Command`.
- No fiber runs while that happens. Otherwise a fiber would receive the result of a program that was stopped, and could start the next one.
- A process that ends by SIGKILL cannot stop anything.

#### Request

`Request` is not opaque: a handler of `Command` reads it. Cidery shows `program` and `args` in the plan of a build, and runs the same request with other arguments to ask a tool for its version. A later version will want more fields (see Alternatives), so the specification says that they may be added in a minor release, and that a program makes a Request with `new` and writes `..` in patterns of it.

#### Tests

`TestCommand` answers from a list and keeps the requests it received. A request without an answer is a defect and not ProgramNotFound: otherwise a test could not tell a forgotten answer from the case of a missing program. A test of a failure uses a handler that fails.

## Diagnostics

None are added. Reaching `run` of `SystemCommand` on WASM is E5001 (`[ext.decl]`). `with Process { ... }` alone is not, since operations that are not called are not checked.

## Compatibility

Only additions. No program changes its meaning. The module is under `Std`, so it does not collide with a module of a user.

## Implementation

There is a prototype for emela 0.29.2 on JS and native.

- JS uses `node:child_process`. Native uses `posix_spawn` and the event loop (`[ext.c-host]`), and a thread for each program that waits for its end.
- Its tests cover the rules of `[api.std.command]` on both targets, except for a JS host without `node:child_process`. The rule about signals was checked with native, Node.js, Bun and Deno and each of the three signals, including a program that ignores SIGTERM and one that the program has started.
- It has run on macOS only. It has not been tried on Linux. On JS, telling a process that has ended but was not collected from one that runs uses `/proc` there, and that code has not run yet.
- When a caller is interrupted, the releases of the implementation of the operation it called end before the caller goes on (`[task.interrupt]`). The runtimes did not wait for them. That was fixed on its own in emela-lang/emela#1158.

## Alternatives

- Make an exit code other than 0 a failure. `grep` and `diff` answer with 1 in normal use, so the caller decides. `Command.success` makes the check one line.
- Take a command line for a shell. A value with a space or a quote in it then runs something else than was meant. A shell can still be asked for by name.
- Return the output as a String. Output that is not UTF-8 (images, archives) could not be read. `Bytes.decode_utf8` is one more step.
- Put it in `Std.Process`. That module is for what the process has exactly one of (std-process). A program can start any number of others.
- Return a value for the running program, with operations to read its output and to wait for it. Development servers and reading output as it comes need this. How long such a value lives has to be decided first, and it would be opened with a `with`. `run` can be written on top of it, so `run` is not lost when it comes.
- Let the program inherit the standard streams of this process. Showing the progress of a long build, and programs that ask questions, need this. It belongs with the previous item, in a later proposal. `Request` can get a field for it.
- Leave the program in the process group of this process. Ctrl-C would reach it, but an interruption could not stop what the program has started.
- Leave programs running when a signal ends this process, and say so. A compiler that goes on after its build was stopped with Ctrl-C looks like a defect of the tool that started it.
- Fix the time between SIGTERM and SIGKILL. No program should depend on it. The prototype waits 2 seconds.
- Have no `max_output`. A program that does not stop writing would only be noticed when the memory runs out.

## Prior art

- `execFile` of `node:child_process` takes a list of arguments and has `maxBuffer` (1 MiB by default) and `timeout`. An exit code other than 0 is passed as an error.
- `output` of `std::process::Command` in Rust returns the status and both streams whatever the exit code is. Dropping a running child does not stop it.
- `os/exec` of Go stops the child when the context of `CommandContext` is cancelled, but not the programs that the child has started. An exit code other than 0 is an `ExitError`.
- `subprocess.run` of Python raises an exception for an exit code other than 0 only with `check=True`.

## Open questions

## Decision
