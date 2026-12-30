---
title: An effect alias as an argument
authors: [bea4dev]
status: implemented
issue: emela-lang/spec#19
touches: [effect.use, effect.escape, lsp.code-action, diag.list]
requires: [bind-by-name-provider]
related: [effect-alias, capability-identity, named-item-not-by-name, remove-labels]
pr: 100
decided: 2026-12-30
implementation: emela-lang/emela#1574
---

# An effect alias as an argument

## Summary

- An effect alias can be written as an argument of a call: `drain(q)` after `q <- Queue[Int]`.
- It is a short form of the named item `x = E` (`bind-by-name-provider`, spec#37): `drain(q)` means `with h = Queue[Int] { drain(h) }`, where h is a fresh name.
- Types, R and the check that the capability does not leave the call (E4405) follow from that form. The proposal adds no typing rule.

```emel
fn drain(q: use Queue[Int]) -> Int {
  q.try_take() match {
    Some(n) -> n + drain(q)
    None    -> 0
  }
}

fn rest() -> Int uses { Queue[Int] } {
  q <- Queue[Int]
  _ = q.try_offer(1)
  drain(q)
}
```

## Motivation

A function that receives an effect by name passes its handler to a capability parameter by binding it with `with x = E` (`[effect.with]`). When the function also calls operations through an effect alias, the same handler gets two names, and the call moves into a block:

```emel
fn rest() -> Int uses { Queue[Int] } {
  q <- Queue[Int]
  _ = q.try_offer(1)
  with queue = Queue[Int] { drain(queue) }
}
```

The alias is already there, and it is the name that the program writes first: `drain(q)`. It is E4404 today only because q is not a value. Where the capability is needed for one call, the with says nothing that the call does not.

## Proposal

### Syntax

None. An argument that is the name of an effect alias, by position (`f(x)`), with a label (`f(log: x)`) or with the label alone (`f(log:)`), is accepted. So is an alias on the left side of `|>`, since `x |> f(a)` is the same as `f(x, a)` (`[fn.pipe]`).

### Meaning

- A call `f(..., x, ...)` where x is an effect alias of E means `with h = E { f(..., h, ...) }`, where h is a fresh name. E is what the alias names, an effect with its type arguments or a label.
- Only the arguments of the call itself are replaced. In `f(g(x))`, the with is around `g(x)`; in `f(|| g(x))`, it is inside the anonymous function, so E is in the R of that function.
- The arguments that are aliases of the same effect, with the same type arguments, or of the same label share one h, so `copy(q, q)` passes one capability twice. For the others, the with has one item each: `f(a, b)` with `a <- A` and `b <- B` means `with h1 = A, h2 = B { f(h1, h2) }`.
- For an alias of a label L of E (`x <- AuditLog`), the item is `h = L`. As `bind-by-name-provider` defines, h has the type `use E` of the underlying effect, and the call adds L to R.
- An alias is still not a value. Everywhere but the receiver of an operation and an argument of a call, it stays E4404: the right side of a binding (`y = x`), an element of a list or a tuple, a result, an initial value of a loop expression, and an argument of an item of a with or a layer, of the right of `by`, or of a handler member that is opened. An item outlives the evaluation of its arguments, so a with around the call could not hold the capability long enough.

### Typing rules

None of its own. These follow from the form with a with:

- The call adds E to R, not h.
- The value and the error of the call cannot contain h (E4405, `[effect.escape]`). So a constructor never takes an alias: `Box(log: x)` holds its argument in its result.
- The call is in the body of a with, so it is not in tail position (`[fn.loop]`). A self call that takes an alias as an argument is not guaranteed to run without consuming stack, and a call to the name of a loop expression that takes one is E3111. Passing a capability parameter on, as `drain(q)` inside `drain` does, is not affected: q is not an alias there.

```emel
fn hold(log: use Logger) { || log.info("late") }

fn make() uses { Logger } {
  log <- Logger
  hold(log) # E4405: the R of the closure contains the capability, which leaves the call
}
```

## Diagnostics

- E4404: not given for an argument of a call. The message becomes `` `log` is an effect alias, not a value: only `log.op(...)`, `log.op` and an argument `f(log)` can be written``. The help does not change.
- E4405: for an effect alias that is an argument of a call, the message is ``capability `log` leaves the call that it was passed to``, with the label at the argument and the note ``= note: an effect alias passed as an argument is a capability for that call only``. Messages name h by the alias, the first one written when several share it.
- W4401: for `use E` that is an argument of a call where an effect alias can be written (`f(use E)`), the help is ``= help: write `x <- Logger` before the call, and pass `x` ``. It has no quick fix, since the rewrite is E4405 when the result holds the capability.

## Compatibility

Adds a form. A program that compiles now keeps its meaning, since the argument was E4404.

## Implementation

- `emela-resolve`: accept the name of an alias as an argument of a call, and rewrite the call to a with that has an item `h = E` for each effect or label.
- `emela-types` and lowering: nothing beyond `bind-by-name-provider`.
- `emela-driver`: the messages of E4404, E4405 and W4401. E4405 needs to know that the with was made from a call, and the name of the alias.

`calyx-reloaded` of bea4dev/emela has a prototype of an earlier version of this proposal, which gave the call an identity of its own instead of rewriting it.

## Alternatives

- **Only `with x = E`.** It covers every case that this proposal covers. Both are adopted because they serve different uses. `with x = E` is needed to store the capability in a value, to pass it to an item of a with, and to give several calls the same handler. Where a program only passes the capability to one call, the short form keeps one name for the handler and no block.
- **Only an alias as an argument.** It leaves those uses without a form.
- **An identity that belongs to the call, with its own typing rules.** An earlier version of this proposal defined the argument so, without `with x = E`. It accepts and rejects the same uses, but states again for calls what `[effect.with]` and `[effect.escape]` state for a with.
- **Give the argument the type that `use E` written as an expression has.** In a prototype, `make` above then compiled without a diagnostic, and the closure called the handler after its release where another handler provides Logger.

## Prior art

## Open questions

## Decision

Approved by Allianaab2m.
