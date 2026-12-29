---
title: Std.Command, a missing directory is reported before a missing program
authors: [Alliana]
status: draft
issue: emela-lang/spec#116
touches: [api.std.command]
requires: []
related: [std-command]
---

# Std.Command, a missing directory is reported before a missing program

## Summary

When the program cannot run in the directory given by `in_dir`, `run` of `SystemCommand` fails with CommandFailure without looking the program up. ProgramNotFound therefore means that the directory is usable and the program is not there.

## Motivation

`[api.std.command]` gives a failure for each of the two mistakes and does not say which one is reported when a request has both:

- "When there is no such file, `run` fails with ProgramNotFound."
- "`run` fails with CommandFailure when the program cannot be started for another reason (a directory that does not exist, no permission)."

"For another reason" can be read as putting ProgramNotFound first. A caller acts on the difference: it catches ProgramNotFound to try another program (`bun`, then `node`), and with a wrong directory it would go through all of them and end by saying that none is installed.

## Proposal

### Syntax

None.

### Meaning

The checks of a request are made in this order, and the first that fails decides the failure:

1. The cases of the table in `[api.std.command]` (an empty program, U+0000 and so on): CommandFailure with the message of the table.
2. The directory of `in_dir`: when there is none, when it is not a directory, or when this process may not enter it, CommandFailure with the text of the host.
3. The program: ProgramNotFound when there is no such file, and CommandFailure when it cannot be executed.

The order is the same for every form of `program`. A relative path, in `program` or in PATH, is resolved from the directory, so without the directory it names no file. An absolute one could be looked up, but one order for all is simpler to rely on.

Without `in_dir` there is nothing to check in step 2.

### Typing rules

None.

## Diagnostics

None.

## Compatibility

No program changes. JS and native already do this. With emela 0.30.0-dev (`85a1898`), these requests give CommandFailure on both targets:

| `in_dir` | `program` |
|---|---|
| A directory that does not exist | A name that is not on PATH, a name with PATH removed, an absolute path and a relative path that do not exist, a file that is not executable |
| A file | A name that is not on PATH |
| `""` | A name that is not on PATH |

## Implementation

None is needed. A test for a request with both mistakes is added on JS and native.

## Alternatives

- **The program first.** For a relative path it would have to say that a file is missing below a directory that is missing. For the others, the caller above would go on with the next program.
- **Leave it open.** The two targets could then differ, which this module avoids everywhere else.
- **A failure of its own for the directory** (`DirectoryNotFound`). It would be an addition to the `fails` of `run`, which stops handlers and callers of `Command` from compiling. No program needs it yet.

## Prior art

`posix_spawn` with a change of directory reports both as ENOENT, and the caller cannot tell them apart. Since the directory is changed before the file is executed, a missing directory is met first there.

## Open questions

- Is the order of the steps above right: the directory before the program, also when `program` is an absolute path (recommended)?

## Decision
