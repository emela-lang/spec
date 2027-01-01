---
title: A closure with a name takes a capability-bound value of any capability
authors: [bea4dev]
status: draft
issue:
touches: [fn.block, fn.local, type.rules, diag.list]
requires: []
related: [capability-type, local-fn, closure-r-by-caller]
---

# A closure with a name takes a capability-bound value of any capability

## Summary

A closure or a local fn whose parameter has a written capability-bound type (`type Ticket uses Desk`) takes a value of any capability of Desk, as long as it does not keep it and no parameter is a capability itself (`c: use Db`). Today all its uses together take those of one capability, so a closure that is given a name cannot be used twice where the same closure written in place at each use can.

```emel
type Ticket(n: Int) uses Desk

fn pressed[Q](f: fn(Ticket) -> () fails {} uses { Q }) -> () uses { Q } {
  with desk = Counter {
    f(desk.stamp())
  }
}

fn main() {
  with sum = State(0) {
    pressed(|t| sum.set(sum.get() + t.n)) # accepted today

    add = |t: Ticket| sum.set(sum.get() + t.n)
    pressed(add)
    pressed(add) # with this second use, today E4405
  }
}
```

## Motivation

- `[type.rules]` quantifies a capability-bound type in a parameter of a function type (`fn(Ticket) -> ()`), and a closure written where such a type is expected receives an unknown set. A closure without an expected type is not quantified: "the set of its parameter is an ordinary set variable decided by its uses". So `pressed(|t| ...)` compiles any number of times, and `add = |t: Ticket| ...` with two calls of `pressed(add)` is E4405: each call has a capability of its own, and the one set of the parameter cannot be both. With one call it compiles.
- The message says that a capability leaves a function, although nothing in the program lets it leave. Giving a name to an expression, or using the name once more, changes whether the program compiles.
- The workarounds are to write the whole function type at the binding (`add: fn(Ticket) -> () = |t| ...`), which cannot be done for a local fn, to write the closure at each place, or to write a top-level fn that takes what the closure captures as parameters. A handler of an event that two buttons share is where this is met: each press gives a ticket of its own.

## Proposal

### Syntax

None.

### Typing rules

In `[type.rules]`, for a closure without an expected type and for a local fn:

- When its parameters have written types that contain a capability-bound type and no capability type, each set of these types is quantified, as at a function type written with the same parameters, if the closure does not let the set leave: it is in neither the type of the result nor a type fixed outside the closure. An error cannot hold it (`[error.decl]`).
- Otherwise the sets are ordinary set variables decided by the uses, as today.
- When a definition has an error with its closures quantified by this rule, and has none with none of them quantified, none is. This is for a use that needs two closures to have one type (`[none, both]` with `none = |t: Ticket| []` and `both = |t: Ticket| [t]`).
- A call of a closure that is quantified takes the set of each argument, as a call of a function of a quantified type does.

```emel
same = |t: Ticket| t               # not quantified: the result has the set
kept_n = |t: Ticket| kept.set(t.n) # quantified: only an Int is kept
keep = |t: Ticket| kept.set(Some(t)) # not quantified
```

- The type has to be written. In `|t| ...` nothing says that t is of a capability-bound type before its uses are known.
- A parameter of a capability type (`|c: use Db| ...`) is not affected. `[fn.loop]` relies on it for the right side of `for`.
- Quantifying is a property of the closure, not a generalization: the closure stays monomorphic in everything else (`[fn.block]`).

### Meaning

None.

## Diagnostics

- [ ] E4405: where a closure that was bound to a name without the types of its parameters written is placed at a function type whose parameters have a capability-bound type and no capability type, the help is ``= help: a closure with a name takes a value of any capability if the type of its parameter is written: `add = |t: Ticket| ...` ``. A closure written in place has no such help: it is quantified already.

## Compatibility

A program that compiles now keeps compiling: that is what the last rule says. It is seldom needed. A closure that lets the set leave has the type that it has today. For one that does not, the set of its parameter was only in its R, and each call now takes the set of its own argument, which is at most the union that it had.

## Implementation

- `emela-types` (`body/lambdas.rs`): infer the closure with unknown sets, as when it is checked against a quantified type. If one of them leaves, infer the definition again with that closure not quantified. Not quantifying one only makes more sets flow together, so one that let a set leave still does, and this ends.
- It is implemented in `calyx-reloaded` of bea4dev/emela. Random programs with closures of this kind that compile without it (about 1,200 with 0.29.3, and 720 with `main` of emela-lang/emela on 2026-12-28) all compile with it.

## Alternatives

- **Quantify always when the type is written.** Simpler to state, but it rejects programs that compile now.
- **Quantify where the closure is used.** A closure is used after it is checked, possibly several times.
- **Generalize closures and local fns.** `[fn.block]` decides against it for all types. This proposal needs only the sets.
- **The same rule for a parameter of a capability type** (`|c: use Db| ...`). `[fn.loop]` relies on the rule of today: a closure defined outside of a `for` cannot be its right side. If it is needed, it is a proposal of its own.
- **Leave it, and change only the message.** The help could name a top-level fn. What the closure captures then has to be passed.

## Prior art

## Open questions

## Decision
