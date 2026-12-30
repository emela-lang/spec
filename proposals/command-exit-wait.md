---
title: Std.Command, how long the end of this process waits after SIGKILL
authors: [Alliana]
status: implemented
issue: emela-lang/spec#116
touches: [api.std.command]
requires: []
related: [std-command]
pr: 119
decided: 2026-12-30
implementation: emela-lang/emela#1575
---

# Std.Command, how long the end of this process waits after SIGKILL

## Summary

When a signal ends this process, or when the launch ends, `SystemCommand` MAY stop waiting for a program an implementation-defined time after it has sent SIGKILL. When a fiber is interrupted, it waits until all of the program has ended, as today.

## Motivation

`[api.std.command]` says that to stop a program is to send SIGTERM, then SIGKILL, "and to wait until all of it has ended". It has no exception. When SIGINT, SIGTERM or SIGHUP ends this process, every program is stopped in this way first.

A process that waits inside the kernel (for a disk or a network file system that does not answer) does not end by SIGKILL until that wait is over. With the rule as it is, such a program keeps this process from ending too. No fiber runs in between, and the signal is already being handled, so Ctrl-C does nothing any more. Only a SIGKILL from outside ends it.

The implementation already gives up in this case, against the specification (emela-lang/emela#1530):

| Case | JS | Native |
|---|---|---|
| A signal ends this process | 2 seconds after SIGKILL | 2 seconds after SIGKILL |
| The launch ends while a program is being stopped | SIGKILL is sent at once, and the end of the launch does not wait | SIGKILL is sent at once, and 2 seconds after it |
| The fiber waiting in `run` is interrupted | No limit | No limit |

## Proposal

### Syntax

None.

### Meaning

- The limit starts when SIGKILL has been sent. Its length is implementation-defined, as is the time between SIGTERM and SIGKILL, and it MAY be zero when the launch ends.
- It is for two cases: a signal ends this process, and the launch ends. After the wait, the process ends by the signal, or the launch ends, as when nothing is left. The end of a launch is not always the end of the process: a host that called an `@export` fn goes on. A process that SIGKILL was sent to and that is left ends when the kernel lets it.
- An interrupted fiber has no limit. `Task.timeout(1000, || cmd.run(request))` returns `None` only when nothing of the process group of the program runs any more, and code after it relies on that (a file that the program wrote, a port that it listened on). A process that has left the group is not waited for, as today. The other fibers go on while it waits. A signal still ends the process: the program is then stopped under the rule for a signal, whose wait MAY have the limit.

### Typing rules

None.

## Diagnostics

None.

## Compatibility

No program changes. The implementation does this already. No fiber of the launch runs after the wait, so none can observe the difference. A host that called an `@export` fn, and a later launch in the same process, can: a program that was sent SIGKILL may still be there.

## Implementation

None is needed. In `command.mjs` the limit is in `onEnding`. In `command.c` it is in `emela_command_on_signal` and `emela_command_on_stop_cancel`. `stop` and `emela_command_on_tick`, for an interrupted fiber, have none.

This was found by reading. A process that does not end by SIGKILL could not be made for a test.

## Alternatives

- **No limit, as the text says now.** A process that hangs at Ctrl-C is worse than a program that ends a little later than it.
- **The same limit for an interrupted fiber.** `run` would then end while the program may still run, and nothing would tell the caller. A failure cannot tell it either: an interruption is not a value (`[task.cause]`). The cost of having no limit is that such a `Task.timeout` does not return while the kernel keeps the program from ending. That is rare, and the other fibers and Ctrl-C still work meanwhile. With a limit, no caller could rely on the program having ended.
- **Fix the time (2 seconds).** No program should depend on it. `std-command` left the time between SIGTERM and SIGKILL open for the same reason.

## Prior art

Service managers send a signal, wait for a set time, send SIGKILL, and go on after a second set time with the unit marked as failed (`TimeoutStopSec` of systemd).

## Open questions

## Decision

Adopted by Allianaab2m without the approval of the language's author or of two members of the Core team.
