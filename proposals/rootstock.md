---
title: Rootstock, the modules of the bundled sources only
authors: [Alliana]
status: accepted
issue: 46
touches: [kw.annotation, module.name, module.resolution, module.pome, lib.layers, lib.api-rules, api, api.string, lsp.completion, cmd.lib-dir, diag.list]
requires: []
related: []
pr: 64
decided: 2026-12-26
implementation: emela-lang/emela#1216
---

# Rootstock, the modules of the bundled sources only

## Summary

The bundled sources get a place for what the standard library is built on and programs must not touch: the modules under `Rootstock` (`Rootstock.Runtime`). Only the bundled core and std can import them; for every other module they do not exist. The attribute `@internal` is removed, because a module under `Rootstock` does what it did.

```emel
# std/queue.emel, a bundled source
import Rootstock.Runtime

# src/main.emel, a program
import Rootstock.Runtime # error[E2004]: undefined module `Rootstock.Runtime`
```

| Part | Modules | Who can use it |
|---|---|---|
| core | The Prelude, `List`, `String`, ... | Every module, without an import |
| core | Under `Rootstock` (`Rootstock.Runtime`) | The bundled core and std, through an import |
| std | Under `Std` (`Std.Queue`) | Every module, through an import |

## Motivation

- The scheduler, the lines of Queue and Semaphore, the steps of a generator and the search for exhaustion do not depend on the target, but are written once for each: in JS, in C and in the WASM backend. An experiment wrote them once in Emela, on a few intrinsics, and the same source ran on the three targets (`docs/runtime-in-emela.md` on the branch `experimental/runtime-in-emela` of emela-lang/emela).
- That source needs things that a program must not have: a value that changes, and code that can be stopped, kept and continued. With them a program can use a handler after its release, and a function without effects can return another value on each call. The experiment had to put them in `Std`, where every program can import them.
- `@internal` hides one fn at a time. It cannot hide a type or a module, and only one fn of the bundled sources has it (`String.show_nested`).
- `[lib.layers]` says that core cannot be separated from the compiler and std can, and then makes an exception for the modules of std that have `@intrinsic`. A place for the parts that depend on the compiler lets std lose that exception, module by module.

## Proposal

### Meaning

- The modules under `Rootstock` are part of core (`[lib.layers]`). Their sources are under `rootstock/` of the bundled sources (`rootstock/runtime.emel` is `Rootstock.Runtime`).
- Only a module of the bundled core or std can import a module under `Rootstock`. For any other module it does not exist: an import of it is E2004, and completion does not show it. They are not visible without an import, as every core module whose name has more than one segment (`[module.resolution]`).
- `Rootstock` is reserved as `Std` is: `rootstock.emel` and `rootstock/` directly under the source root are E2002, and so is a dependency whose root name is `Rootstock` (`[module.pome]`).
- What the modules under `Rootstock` contain is not specified, and MAY change in any release. The specification describes what a program can observe through the Prelude, the other core modules and std. The rules of the language hold for that, whatever a module under `Rootstock` uses to provide it.
- A pub declaration of std or of a core module that a program can use MUST NOT have a type of a module under `Rootstock` in its signature (`[lib.api-rules]`).
- A new `@intrinsic` is declared in core, not in std. The modules of std that have one keep it until what they need is under `Rootstock` or can be written in Emela.
- `@internal` is removed, with E2205 and E2206. `String.show_nested` moves to a module under `Rootstock`.

### Syntax

None.

## Diagnostics

- [ ] E2004: also for an import of a module under `Rootstock` outside the bundled sources, with the note ``= note: the modules under `Rootstock` are only for the standard library``. The help that suggests a module with a similar name does not suggest one under `Rootstock`.
- [ ] E2002: also for `Rootstock`.
- [ ] Retired: E2205 and E2206.

## Compatibility

- A project with `rootstock.emel` or `rootstock/` directly under its source root, or with a dependency whose root name is `Rootstock`, stops compiling (E2002). The file, the directory or the root name is renamed. This is a breaking change, so it lands in a minor release (0.30).
- `@internal` could only be written in the bundled sources, so no program changes when it is removed.
- Nothing else changes for programs. Moving a part of std to a module under `Rootstock` is not a change of the specification.

## Implementation

- emela-resolve: the reserved name, and the check of the importing module. The bundled sources are known by their origin, also when they are read from `EMELA_LIB_DIR` (`[cmd.lib-dir]`).
- emela-driver: E2004 with its note, and completion.
- The move of the runtime into `Rootstock.Runtime` follows on its own, target by target. It starts with Queue.

## Alternatives

- Put these modules under `Std` and refuse to import them. Some modules of `Std` could then be used and others not, and the name would not tell which.
- Put them under `Std` for every program to use, with a warning in their documentation. The guarantees of the type system would depend on programs not using them.
- Extend `@internal` to types and modules. Each declaration would have to be marked, and one that is forgotten would be public.
- Leave the name out of the specification, as a matter of the compiler. `Rootstock` has to be reserved, which programs notice.
- The name `Core` or `Emela`. Programs use these names: the sources of emela-lang/cidery have `core/`, `emela.emel` and `emela/`, and would stop compiling. A rootstock is the root on which the variety that bears the fruit is grafted; a program is unlikely to use the name.
- A diagnostic of its own for the import. To a program the module does not exist, and the note says why.
- Specify the contents of `Rootstock.Runtime`. No program can use them, and every change of the runtime would need a proposal.

## Prior art

## Open questions

## Decision

Adopted by Allianaab2m without the approvals of two members of the Core team.
