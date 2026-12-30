---
title: Std.Command, running other programs
authors: [Alliana]
status: implemented
issue:
touches: [lib.layers, api.std.command (new), api.std.process, target.wasm.external]
requires: []
related: [std-process, tcp, windows-release]
pr: 39
decided: 2026-12-29
implementation: emela-lang/emela#1518
---

# Std.Command, running other programs

## Summary

Adds `Std.Command` to the platform layer of std. Its effect `Command` has one operation, `run`, which starts another program, waits until it ends, and returns how it ended and what it wrote.

```emel
import Std.Bytes
import Std.Command.{Command, CommandFailure, OutputTooLarge, ProgramNotFound, UnexpectedExit}

## The name of the current branch.
pub fn branch() -> String
  fails UnexpectedExit | ProgramNotFound | OutputTooLarge | CommandFailure
  uses { Command } {
  output = Command.run_success(Command.new("git", ["branch", "--show-current"]))
  output.stdout |> Bytes.decode_utf8 |> Option.or("") |> String.trim
}
```

- No shell is involved. The arguments reach the program as they are.
- An exit code other than 0 is not a failure of `run`. It is in `status`. `run_success` makes it one.
- Neither an interruption of the waiting fiber nor Ctrl-C leaves the program, or what it has started, behind.
- `SystemCommand` runs on JS and native, on POSIX systems. Using it on WASM is a compile error (E5001). On Windows, `run` fails.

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
- What no host can start (an empty program, U+0000 in a string, `=` in the name of a variable) is CommandFailure with the same message on every target, given in `[api.std.command]`. Otherwise the message is the text of the host, which differs between hosts. A mistake in the request comes before the platform in the order of the cases, so it has the same message on Windows too.
- In PATH, a directory or a file that may not be executed is passed over, and the search goes on. A directory named `git` in an early entry of PATH does not hide the `git` of a later one.
- Without a PATH (after `clear_env`, or `without_env("PATH")`), a program without `/` is ProgramNotFound. Some hosts search default directories then, which differ between systems, so an implementation does not leave the search to the host. A program that clears the environment sets PATH or gives a path with `/`.
- An empty entry of PATH is passed over and does not mean the current directory, so that a file that happens to be there is not run.

#### Windows

The rules of `[api.std.command]` are written for POSIX systems, and they do not hold on Windows:

- A program in PATH is often a batch file next to a file of the same name without an extension (`npm` and `npm.cmd`). Finding it needs the extensions in PATHEXT, which the rule for PATH does not have.
- A batch file is started by `cmd.exe`, which splits and expands the arguments. Starting it without a shell is not possible.
- There are no process groups and no signals, so the rules for stopping a program and what it has started cannot be met.

The JS target is supported on Windows (windows-release), so a program that uses `Command` compiles for it. There `run` of `SystemCommand` fails with CommandFailure without starting anything, so that a Windows user gets a failure and not a program that half works. Rules for Windows can be added in a later proposal without changing the API. `TestCommand` works there, so tests of code that uses `Command` run on Windows.

#### The end of a program

- `run` returns when the program has ended and its output is closed, so `stdout` and `stderr` are whole.
- `max_output` bounds the memory that a program which does not stop writing can take. Its default is 64 MiB. A value less than 1 is a defect of `with_max_output`, as a `max` less than 1 is for `Tcp.read`.
- `run_success` is for the calls where an exit code other than 0 means that something went wrong, which are most of the calls in build tools and scripts. Without it, each caller writes the check, and forgetting it is not a type error. It takes the Request and not the Output, so that UnexpectedExit can say which program failed. `program`, `status` and `stderr` are what a person needs to see when the failure reaches main.
- `stderr` of UnexpectedExit is a String, so that the derived Show writes it as text when the failure reaches main (`stderr: "fatal: not a git repository\n"`). As Bytes it would be shown as `Bytes.hex("…")` (`[api.std.bytes]`). Bytes that are not UTF-8 are replaced by U+FFFD, as for the arguments of this process (`[api.std.process]`). A caller that needs the bytes uses `run` and `success`.

#### Leaving nothing behind

- The program has a process group of its own. This is what makes it possible to stop the programs that it has started as well.
- It also has a session of its own, so it has no controlling terminal. A program in another process group of the same session that reads the terminal is stopped by SIGTTIN, and `run` would wait until a timeout or Ctrl-C. Without a terminal, a program that asks a question (`git push` asking for credentials, `ssh` asking about a new host) fails at once when it opens the terminal. This is also the only choice on JS, where the way to give the child a process group of its own (`detached`) also gives it a session of its own; with a rule only for the group, native and JS would behave differently.
- When the waiting fiber is interrupted, the interruption goes on only after the group has ended. After `Task.timeout(1000, || cmd.run(request))` returns `None`, nothing of the program runs.
- Since the group is its own, the SIGINT that a terminal sends for Ctrl-C does not reach the program. `SystemCommand` therefore stops the programs it runs before SIGINT, SIGTERM or SIGHUP ends this process. The process then ends by that signal, so its parent sees the same as without `Command`.
- No fiber runs while that happens. Otherwise a fiber would receive the result of a program that was stopped, and could start the next one.
- A process that ends by SIGKILL cannot stop anything.

#### Request

`Request` is opaque. A later version will want more fields: the time between SIGTERM and SIGKILL for each request, and how the standard streams are given (see Alternatives). With an opaque type a field is added together with a function that sets it, and no program stops compiling. With a type whose constructor is visible, every program that writes the constructor in full, or a pattern of it without `..`, would.

A handler of `Command` still reads the request through `program`, `args` and `dir`. Cidery shows `program` and `args` in the plan of a build, and runs the same request with other arguments (`with_args`) to ask a tool for its version. Functions that read the other contents are added when a program needs them.

Only the functions of the module make a Request, so they check what they are given: `with_max_output` makes a value less than 1 a defect.

`Request` has `derive Show` for tests and debugging, but what it writes is not specified: the derived Show writes the contents, so it would change each time a field is added.

#### Tests

`TestCommand` answers with a function, `respond`, and keeps the requests it received. The function takes the whole request and its count, so a test can answer differently by the count (a retry that fails once and then succeeds), by the directory (two checkouts), and with a failure (`bun` not found, so that the caller falls back to `node`). `Answer` gives the failures as values, so a test writes them without a handler of its own.

- `respond` returns `Option[Answer]`, and None is a defect and not ProgramNotFound: otherwise a test could not tell a forgotten answer from the case of a missing program.
- The request is appended to the end of `received` before `respond` is called, and the count is the length before the append. A test compares `received` with `==` and gets the order of the calls.
- `==` of Request compares the last change to each environment variable, not the order in which the changes were made, since the order between different names has no effect on the program. It compares the changes and not the environment that results, so it does not depend on the environment of this process.
- `TestCommand` does not check the request for what no host can start. The result of `run` in a test is what `respond` says and nothing else, and a test of such a failure answers with `CannotStart`.
- `CommandScript` holds a function, so it has neither Eq nor Show.

## Diagnostics

None are added. Reaching `run` of `SystemCommand` on WASM is E5001 (`[ext.decl]`). `with Process() { ... }` alone is not, since operations that are not called are not checked.

## Compatibility

Only additions. No program changes its meaning. The module is under `Std`, so it does not collide with a module of a user.

`Process` gets `SystemCommand`, and `Process` is also written on WASM, where `SystemTcp` runs. `[api.std.command]` says that `SystemCommand` has no state and that its init and release call no external function, so a WASM program with `with Process() { ... }` that does not call `run` does not become E5001.

## Implementation

There is a prototype for emela 0.29.2 on JS and native.

- JS uses `node:child_process`. Native uses `posix_spawn` and the event loop (`[ext.c-host]`), and a thread for each program that waits for its end.
- Its tests cover the rules of `[api.std.command]` on both targets, except for a JS host without `node:child_process`. The rule about signals was checked with native, Node.js, Bun and Deno and each of the three signals, including a program that ignores SIGTERM and one that the program has started.
- The prototype was written before `Request` became opaque and before `run_success`, the session of its own, the rule for Windows, `respond` and `Answer` of `TestCommand`, and the fixed messages of CommandFailure were added. They are not in it yet.
- It has run on macOS only. It has not been tried on Linux. On JS, telling a process that has ended but was not collected from one that runs uses `/proc` there, and that code has not run yet.
- When a caller is interrupted, the releases of the implementation of the operation it called end before the caller goes on (`[task.interrupt]`). The runtimes did not wait for them. That was fixed on its own in emela-lang/emela#1158.

## Alternatives

- Make an exit code other than 0 a failure. `grep` and `diff` answer with 1 in normal use, so the caller decides. `Command.success` makes the check one line.
- Take a command line for a shell. A value with a space or a quote in it then runs something else than was meant. A shell can still be asked for by name.
- Return the output as a String. Output that is not UTF-8 (images, archives) could not be read. `Bytes.decode_utf8` is one more step.
- Put it in `Std.Process`. That module is for what the process has exactly one of (std-process). A program can start any number of others.
- Return a value for the running program, with operations to read its output and to wait for it. Development servers and reading output as it comes need this. How long such a value lives has to be decided first, and it would be opened with a `with`. `run` can be written on top of it, so `run` is not lost when it comes.
- Let the program inherit the standard streams of this process. Showing the progress of a long build, and programs that ask questions, need this. It belongs with the previous item, in a later proposal. `Request` can get a field for it. The rule that the program has a session of its own is for `run` and does not bind that proposal: a program that answers questions on the terminal has to be in the foreground process group of the terminal, so that proposal will either leave the program in the process group of this process, and give up stopping what it starts, or give it the foreground of the terminal and take it back. Until then, the cost of the rule is that a program started by `run` cannot use the terminal.
- Leave `Request` a type with a visible constructor, so that a handler can write a pattern of it. Each added field would then break programs that wrote the constructor in full or a pattern without `..`, and the specification could only ask them not to.
- Keep `stderr` of UnexpectedExit as Bytes, and write its Show by hand to decode it. The value in the error would keep every byte, but the fields of an error would no longer be shown the way every other error shows them, and a caller that reads `stderr` would decode it every time.
- Keep `stderr` as Bytes with the derived Show, and expect callers to read it with `escape`. A failure that reaches main would show hex.
- Answer from a list of `(program, args, output)`, as the first version did. A test could not answer the same command differently, and could not make `run` fail.
- Remove the answer from the list when it is used. Retries would work, but not answers that depend on the directory, and failures would still need another form.
- Let `respond` fail with the errors of `run` instead of returning `Answer`. A function value with `fails` in its type would make `CommandScript` harder to write, and the other test handlers of std give failures as values (`TestServer` returns None for ConnectionFailed).
- Leave out `run_success`, or make it `require_success(output)`. Without it, each Pome that runs programs writes its own error type and helper, and they are hard to replace when std gets one later. `require_success` takes only the output, so its error could not say which program failed.
- Start the program on Windows, with the rules of PATHEXT and of `cmd.exe`. The rules for stopping a program would need another mechanism (job objects), and the native target does not run on Windows yet. This is for a later proposal.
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

Adopted by Allianaab2m without the approval of the language's author or of two members of the Core team. Approved by somnicattus.

somnicattus:

`69e0a816` を読みました．3 回目のレビューの細かい点（PATH がないときと空の項目，`CommandFailure` の `message` の優先順位と `TestCommand` の扱い，`Request` の `==`，PR 本文の更新）と `main` への rebase（`spec/library/15-stdlib.md`・`Process()` の表記）がすべて反映されていることを確かめました．

採択を止める点はないので，改めて approve します．
