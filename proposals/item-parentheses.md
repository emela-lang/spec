---
title: Parentheses on the items of a with that make or run something
authors: [Alliana]
status: accepted
issue: emela-lang/spec#18
touches: [diag.list, grammar.decl, grammar.expr, module.resolution, effect.use, effect.with, effect.handler, effect.layer, effect.label, task.group, task.combinators, task.deferred, task.queue, ext.decl, test, lib.layers, lib.http-service, api.std.process, api.std.platform, lsp.code-action]
requires: []
related: [handler-init-arguments, layer-parameters, with-parenthesized-items, handler-value-by-self]
pr: 35
decided: 2026-12-26
implementation: emela-lang/emela#1240
---

# Parentheses on the items of a with that make or run something

## Summary

- An item has parentheses when something is made or run for it, also without arguments: a handler that has an init (`with PrimaryDb()`), a layer (`with AppBase()`), a handler member (`with Files.Scratch()`) and a built-in handler (`with tasks = Task.Group()`).
- A handler that has no init, fields or release only provides its effects, and is written without parentheses, as now: `with ConsoleLogger`, `L by FileLog`. So are a label and an effect: `with L`, `L by E`.
- The name of a built-in handler that is also the name of its effect (`Queue`, `Deferred`, `Semaphore`) means the handler when parentheses follow, and the effect otherwise.

## Motivation

### An init runs without a trace

- `with PrimaryDb` connects to a database, while `with ConsoleLogger` only says which functions serve Logger. `with AppBase` runs every init of a layer, while `with L` provides again what is already there. The item looks the same in each case (spec#18).
- `[effect.handler]` says that `H(...)` at a with is a call of init, but an init without parameters is called by writing `H`, and `H()` is an error (E4104).

### A name with two meanings

`with d = Deferred` opens a handler whose name is also that of an effect, and `[module.resolution]` needs a list of positions to say which of the two is meant. `L by Queue` cannot refer to the outer Queue.

### Three ways to write an item without arguments

`with H` and `with AppBase` cannot have parentheses (E4104), `with E.M` can, and `with c.M()` must.

## Proposal

### Syntax

```emel
with PrimaryDb(), ConsoleLogger { ... }

layer AppBase {
  EnvConfig
  ConsoleLogger
  PrimaryDb()
}

with AppBase(), AuditLog by FileLog { ... }

with tasks = Task.Group(), log = ConsoleLogger { ... }
```

The grammar is not changed: a supply already has optional parentheses. Whether they are written depends on what the name was declared as.

### Meaning

Parentheses are the call of an init, or stand for what runs in its place. The rule is the same for an item of a with, an item of a layer and the right of `by`.

| The item names | Written | Why |
|---|---|---|
| a handler that has an init | `H()`, `H(x: ...)` | Its init is called |
| a handler that has a release and no init | `H()` | Its release runs at the end of the with |
| a built-in handler (`@intrinsic`) | `Task.Group()`, `Deferred()` | It makes a state, which its declaration does not show |
| a layer | `AppBase()`, `AppLive(db_url: ...)` | It opens its items, and which of them have an init is not shown by the layer |
| a handler member | `Files.Scratch()`, `c.Scratch()` | The handler that implements it can have an init, and the effect does not say whether it does |
| any other handler | `ConsoleLogger`, `InMemoryRepo[UserId, User]` | There is no init to call. The item only provides its effects |
| a label, or an effect on the right of `by` | `L`, `L by E` | It refers to what already exists |

- A handler with fields has an init (E4006), so it is in the first row.
- The rule looks at the declaration of the handler, not at whether the declaration has parentheses: `handler H(): E` without init and release is opened as `H`. The declaration of a layer is not changed (`layer AppBase { ... }`).
- A handler that has no init, fields or release cannot be written with parentheses (E4104, as now), so each item is written in one way.
- A name that is both a built-in handler and its effect names the handler when parentheses follow, and the effect otherwise.

## Diagnostics

- [ ] W4101 (new, until 0.30) and E4108 (new, from 0.30): an item of a with or a layer, or the right of `by`, lacks the parentheses it has to have. Help: ``write `FakeKv()` ``, with a quick fix that adds `()`
- [ ] E4104: `H()` for a handler whose init takes no parameters, and `AppBase()` for a layer without parameters, are no longer reported. An argument given to them still is, and so are parentheses after a handler that has no init, fields or release, after a label and after an effect

## Compatibility

- The parentheses are accepted, and the forms that lack them are warned about (W4101), from the patch release that implements this proposal. From 0.30 they are errors (E4108).
- The items to rewrite are layers (`Platform`, `Process`), built-in handlers (`Task.Group`, `Deferred`) and handlers whose init takes no parameters. The System and Test handlers of std stay as they are, except `SystemTcp`, which has an init.
- The quick fix rewrites one item at a time. Rewriting a whole project is the work of a command (`emela fix`), to be proposed separately, because it serves every deprecated form. This proposal does not depend on it: the forms that lack the parentheses keep compiling until 0.30.
- No program changes its meaning. A label cannot stand for `Queue`, `Deferred` or `Semaphore` (E4201), so no program that compiles has one of these names on the right of `by` to mean the effect.
- Adding an init without parameters to a `pub handler` that has none now breaks the programs that open it, which have to add `()`.

## Implementation

- The parser already reads `H()` as an item; the type checker stops rejecting it (E4104) where the parentheses are required.
- The quick fix of W4101 and E4108 inserts `()` after the name and its type arguments.
- The sources of std, the documentation and the tests are rewritten.

## Alternatives

- **Parentheses on every item that opens a handler (`with ConsoleLogger()`).** An item without parentheses would then always refer to something that exists. But `ConsoleLogger()` would look like a call where there is nothing to call, and nearly every with would be rewritten. Under this proposal `with ConsoleLogger` and `with L` are still written alike; what they share is that nothing is made or run for the item.
- **Accepting both `ConsoleLogger` and `ConsoleLogger()`.** One item would have two spellings, and the parentheses would no longer say that something runs.
- **Parentheses only with arguments, as now, and only the differences among handler members repaired.** Whether an init runs still does not show.
- **Parentheses decided by what a handler captures or requires.** That is computed from the bodies of its operations. The rule here needs only the declaration: whether it has an init, fields or a release. Adding an init changes the places that open the handler, as adding a field to a constructor without fields changes the places that use it, and what changes is that something now runs there.

The constructors without fields of types, errors and enums (the second axis of spec#18) are not changed. They are written without parentheses, as a handler that has no init, fields or release is.

## Prior art

Not surveyed. The rule tells apart two uses of a name that only Emela's with has.

## Open questions

## Decision

Adopted by Allianaab2m without the approvals of two members of the Core team. Approved by somnicattus.

somnicattus:

反映ありがとうございます．implicit init の分離も，init・フィールド・release のない handler を括弧なし（E4104 のまま）にする「何かが走る／走らない」の線も，どちらも納得しました．LGTM です．
