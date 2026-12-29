---
title: Calling an operation of a handler through self
authors: [Alliana]
status: draft
issue: emela-lang/spec#115
touches: [effect.handler, type.rules, lsp.completion, diag.list]
requires: []
related: [capability-identity, fn-delegation-by, handler-value-by-self, method-call, multi-effect-handler]
---

# Calling an operation of a handler through self

## Summary

In an operation body, in release and in the e of `fn name by e`, `self.op(arguments)` calls the operation op of the same handler. `self.f` is the field f when the handler has one, and otherwise the operation f.

```emel
effect Counter {
  fn next(n: Int) -> Int
  fn twice(n: Int) -> Int
}

handler Plus: Counter {
  fn next(n) { n + 1 }

  fn twice(n) { self.next(self.next(n)) }
}
```

## Motivation

`[effect.handler]` says that `self` is the capability of the handler, with the added power of reading the fields. An operation of a capability is called as `c.op(...)` (`[effect.use]`), so `self.next(n)` reads as allowed. The same section says that the type of `self` is the handler type, and `[type.rules]` looks up a method on a type with a name among its fields and functions only. By that rule it is E3106, which is what the compiler reports. Nothing says which one holds.

Passing `self` to a function reaches the operation today:

```emel
handler Plus: Counter {
  fn next(n) { n + 1 }

  fn twice(n) { apply(self, n) }
}

fn apply(c: use Counter, n: Int) -> Int { c.next(c.next(n)) }
```

This does not work in every handler. When the effect has a suspend operation as well, a call of a function that takes the capability counts as a call that may suspend (`[effect.decl]`), so an fn operation cannot make it:

```emel
effect Clock {
  suspend fn sleep(ms: Int) -> ()
  fn now() -> Int
  fn later() -> Int
}

handler Fixed: Clock {
  fn sleep(_) { () }

  fn now() { 1 }

  fn later() { later_of(self) } # E4303
}

fn later_of(c: use Clock) -> Int { c.now() + 1 }
```

The help of that E4303 is to call the fn operations of Clock directly instead of through a function. For `self` there is no such call, so what `now` and `later` share has to be moved into a function that takes every field it needs.

## Proposal

### Syntax

None. `self.f` and `self.f(arguments)` are already parsed.

### Meaning

- `self.op(arguments)` runs the implementation of op in the same handler, in the same instance. It does not look for a provider by name: a call through an effect alias (`c <- Counter; c.next(n)`) in an operation body still goes to the handler outside, and makes Counter a requirement.
- The effects that the implementation of op uses by name are provided where the handler is opened, also when the call is inside a with that provides the same effect. This follows from calling it through a capability.
- `self.op` without a call is a function value that captures `self`, as `c.op` is.
- In an inner handler, `self` is the inner handler, so the operations are those of the effects that it implements. Those of the outer handler are not reached (`[effect.handler]`).
- A handler of several effects calls the operations of each of them. They have different names (E4012).

`self.f` is looked up in this order, with and without a call:

1. the field f
2. the operation f

The field comes first because programs already use the name so. A handler often implements an operation with the function in the field of the same name, and `self.get(id)` below calls the field today:

```emel
handler Fake(get: fn(Int) -> String): Users {
  init(get: fn(Int) -> String) { Self(get:) }

  fn get(id) { self.get(id) }
}
```

An operation hidden by a field is reached by renaming the field, or by passing `self` to a parameter of type `use E`, which has no fields.

The rule is for `self` itself and not for every value of the handler type. In an init, `v = Self(...)` has that type too, and is not a capability yet.

### Typing rules

They are those of a call through a capability (`[effect.use]`, `[type.rules]`), with the capability `self`:

- E: the `fails` of the declaration of op. The operation that makes the call has to declare it or escape it, and release has to escape it (E4007).
- R: `{ self }`. It is not in requires(H), from which `[type.rules]` already leaves the capability of `self` out. What the implementation of op requires is in requires(H) already, as the R of its own body.
- Whether the call may suspend is decided by the declaration of op. An fn operation that calls a suspend operation of its own handler is E4303. One that calls an fn operation is not, whatever other operations the effect has.

## Diagnostics

- E3106: for `self` in a handler, reported when the handler has neither a field nor an operation of that name. An operation is not reported any more.

None are added.

## Compatibility

Only programs that are E3106 today change: they compile. No program changes its meaning, since a field keeps its precedence.

## Implementation

- `emela-types`: `infer_dot` (`body/methods.rs`) takes the capability type of `self` (`self_as_capability` in `body/args.rs`, used today for arguments) when the receiver is `self` and no field is found, and goes on as for a capability.
- `emela-core`: `self_capability` (`lower/expr.rs`) makes the capability from the state of the handler. A direct call of the implementation is an optimization.
- `emela-lsp`: completion after `self.`.

There is no prototype. The programs above were run with emela 0.30.0-dev (`85a1898`).

## Alternatives

- **Forbid it, and give E3106 a help** that says to pass `self` to a parameter of type `use E`. The help would be wrong for an fn operation of an effect that has a suspend operation (Motivation), and `self` would be a capability on which no operation can be called.
- **The operation first.** `fn get(id) { self.get(id) }` above would become a call of itself that never ends, without a diagnostic.
- **E3110 when a called name is both.** This is the rule for a field and a trait function. It would reject the handler above, which compiles today.
- **An error for a field with the name of an operation**, as E3109 is for a field and a function of a module. It would reject the same handler, and `handler SystemChildProcess(child: Child)` of std, whose operation `child` returns the field `child`.
- **Make the type of `self` the capability type.** Fields could then not be read through it. The proposal for dynamic handlers (#111) removes fields and gives `self` that type. `self.op(...)` means the same there.

## Prior art

Open recursion (a method that calls another method of the same object through the receiver) in object calculi. There is no inheritance here, so `self.op` always reaches the implementation written in the same handler.

## Open questions

- When a field and an operation have the same name, is the field taken (recommended, since no program changes), or is a call E3110?
- Are handler members opened through `self` too (`with r = self.Open(path) { ... }` in an operation body)? The grammar has no such form: the capability before the `.` is a lower_name (`supply`, `[grammar.decl]`). Recommended: leave it to a proposal of its own.

## Decision
