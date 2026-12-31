---
title: Std.Reactive, values that computations follow
authors: [bea4dev]
status: draft
issue:
touches: [intro.experimental, dyn.memory, lib.layers, api.std.reactive (new)]
requires: []
related: [state-handler, rootstock, experimental-features, capability-identity]
---

# Std.Reactive, values that computations follow

## Summary

A module of std, `Std.Reactive`, as the experimental feature `reactive`. It has a value that can be written, `Held`, and computations that are run again when a value that they read is written. What a computation reads is not declared; it is noted while the computation runs.

It is what a library that shows something is built on, and knows nothing of a screen. A function that is kept, to be run again or later, has what it uses in the type of the place where it is kept. So nothing runs with a handler that has ended.

```emel
import Std.Reactive

fn main() {
  Reactive.run(|scope, _| {
    count = Reactive.held(scope, 1)
    total = || Reactive.get(count) * 500
    (first, reads) = Reactive.compute(scope, total)
    _ = dbg(first) # 500
    Reactive.follow(scope, reads, total, (), |_, now| {
      _ = dbg(now) # 1000
      ()
    })
    Reactive.put(count, 2)
    Reactive.settle(scope)
  })
}
```

## Motivation

- A program that keeps something in step with a value, as a screen, has to know what to do again when the value changes. Written by hand, some of it is forgotten, and what a program does because of a change can change the value again, without an end.
- With `State` alone, a library can only run everything again after each write, also when one row of 1,000 changed.
- A library outside of std cannot write this. It needs a value that changes and is kept in a data structure, and a function that is kept with the handlers of the place where it was made. The first is what `Rootstock` keeps from programs. The second is E4405 for a capability and has no form at all for an effect by name.

### What it is not

- `observable-state` (spec#96) keeps the latest value of a state for tasks that wait for it. A reader is a task, which decides when it looks. Here a reader is a computation without a task, which is run again, in an order that is defined, and only when something that it read changed. spec#96 says that it does not handle computations that are run again. Neither can be written with the other.
- It has no components, no tree and no elements. Those differ from screen to screen, and are up to the libraries.

## Proposal

The declarations are in `[api.std.reactive]`. In short:

| | |
|---|---|
| `Held`: `held`, `get`, `peek`, `put`, `forget` | A value that is written, and that computations follow |
| `compute`, `once`, `follow`, `settle` | Computations |
| `Memo`: `memo`, `while_read`, `result` | The result of a computation that runs for those that read it |
| `Scope`, `OwnedScope`: `run`, `within`, `inner`, `apart`, `scope`, `end_with`, `narrowed`, `end`, `on_end` | Where things are kept, and what ends with it |
| `Jobs`: `spawn` | Tasks that end with a scope |
| `turn`, `listen`, `happened` | Something happened |

### A value that is written

`Held` is a new place of mutable state (`[dyn.memory]`). It differs from State in that it is a value: it is not opened with a with and does not end with one, and it can be kept in a list or a record. `get`, `peek`, `put` and `forget` have `Reactive` in their R, which only `run` provides. So a function that reads or writes one says so in its type, and a Held that is returned from `run` cannot be read there (E4301).

A state of a screen has to be of this kind. The part that shows it returns before anything happens, so a with around the part would have ended by the time of the first click.

### What is kept says what it uses

A function that is given to `follow`, `on_end`, `listen` or `spawn` runs later, with the handlers of the place where it was given. `Scope[R]` has in its type what may be used until it ends. `follow` takes a function that uses `R` only with a scope of at least `R`:

```emel
with file = Open("a") {
  # E4405: capability `file` leaves the `with` that made it
  Reactive.follow(scope, reads, || file.read(), (), |_, _| ())

  # The scope ends before the file does
  Reactive.within(scope, |scope| {
    Reactive.follow(scope, reads, || file.read(), (), |_, _| ())
  })
}
```

The result of a computation can be read long after that. `memo` therefore does not ask the scope for what `f` uses. It returns `Memo[S, R]`, and `result` has that `R` in its own R. As `f` runs only for those that read the result, and whatever reads it is itself kept where `R` can be used, `f` never runs without its handlers.

A task differs: the end of a scope interrupts it, but does not wait until it has unwound, and its releases can use handlers. `run` waits for all tasks. So `run` gives a value `Jobs[R]` with what was open when it was called, and a task uses nothing else.

### Tickets

A library wants to let a program write only when something happened, and not in a computation. `turn` gives a ticket for this, and the library asks for one where a program writes:

```emel
import Std.Reactive
import Std.Reactive.{EventTicket, Held, Reactive}

## What a library gives to programs.
pub opaque type Signal[S](held: Held[S])

fn get[S](it: Signal[S]) -> S uses { Reactive } {
  Reactive.get(it.held)
}

fn update[S](it: Signal[S], _ticket: EventTicket, f: fn(S) -> S) -> () uses { Reactive } {
  Reactive.put(it.held, f(Reactive.peek(it.held)))
}

fn main() {
  Reactive.run(|scope, _| {
    count = Signal(held: Reactive.held(scope, 1))
    Reactive.listen(scope, 7, || Reactive.turn(scope, |ticket| count.update(ticket, |n| n + 1)))
    Reactive.happened(scope, 7)
    _ = dbg(count.get()) # 2
  })
}
```

The ticket is a value of the capability of `Happening`, whose operation is a suspend fn. So a computation, whose R is Immediate, cannot use one (E4302), also when it is made inside of `turn`. Nothing that is kept outside of the function can use one either (E4405).

`put` itself needs no ticket, since `next` of a computation writes as well. That such writes come to an end is up to the library.

### Meaning

The rules that a library can rely on:

- Computations are run again in the order in which `follow` was called. When no `next` puts a value that its own computation, or one before it, follows, each runs at most once in a `settle`, however many of its values changed, and it never sees an old value next to a new one.
- A write does not run anything. `settle` does, until nothing is left.
- What a computation follows is what it read the last time that it ran.
- When a scope ends, what was kept in it is not run any more, and its tasks are interrupted.

### Tasks that bring a value

What starts work for a value and shows the result when it is there is written with this module, and is not in it:

```emel
## What `work` returns for the result of `key`, and None until it does.
fn fetched[T, M, K: Eq, V, Q: Immediate, R](
  jobs: Jobs[{ Reactive, R, T }],
  scope: Scope[{ Reactive, Q, R, M }],
  key: fn() -> K fails {} uses { Q },
  work: fn(K) -> V fails {} uses { Async, R },
) -> Held[Option[V]] uses { Reactive, Q, R } {
  it = Reactive.held(scope, None)
  running = Reactive.inner(scope)
  start = |k: K| Reactive.spawn(jobs, running, || {
    value = work(k)
    Reactive.put(it, Some(value))
    Reactive.settle(scope)
  })
  (first, reads) = Reactive.compute(scope, key)
  Reactive.follow(scope, reads, key, first, |was, now| {
    if now != was {
      Reactive.end(running)
      Reactive.put(it, None)
      start(now)
    }
    now
  })
  start(first)
  it
}
```

### Why in std

It uses `Rootstock`, which only the bundled sources can import. As a separate Pome, it would need a way to import a part of `Rootstock`, with which any Pome could use a handler after its release. The module gives programs only what the types can check.

### Syntax

None.

### Typing rules

None. The feature is the module: its rules are those of effects, of capability-bound types (`[type.rules]`) and of Immediate.

## Diagnostics

- [ ] E2004: an import of `Std.Reactive` where the feature is not enabled carries the note and the help of an experimental feature (`[intro.experimental]`).

## Compatibility

Adds a module. A program that does not enable the feature does not see it.

With `Held`, a value can hold itself: `Reactive.put(h, Some(|| Reactive.peek(h)))`. `State` does not allow this (E4405). When memory is freed is unspecified (`[dyn.memory]`), so nothing changes in what a program means. On the targets that count references, such a value is not freed until the implementation collects cycles.

## Implementation

- `std/reactive.emel`, about 800 lines of Emela on `Rootstock`. It uses no operation that is new in the compiler, except for a weak reference to a cell in `Rootstock.Kernel`, which keeps the module itself free of cycles.
- `Rootstock.Kernel` gets `bound` and `bound_task`, which give a function the handlers of the place where they are called.
- A collector of cycles for the native target is a separate change. It needs no change of the specification.
- A prototype runs on JS and native. `antiwebui-emelx`, a library for native windows, was moved to it. Of its 13 test programs, 12 run without a change of their source. The other one uses a form that this proposal replaces.

## Alternatives

- **A separate Pome.** Above.
- **States that are opened with a with** (`with count = Writable(scope, 1) { ... }`), as an earlier version of this proposal had them. A computation that is kept in `scope` can run after that with, so with `Scope[R]` it does not compile. It would have to be kept in a scope inside of the with, which then waits there for as long as the state is shown.
- **`Scope` without `R`.** A kept function runs with a handler after its release, which `[effect.escape]` rules out.
- **`Scope` and `Held` as types bound to `Reactive`** (`uses Reactive`). An operation has no type parameters of its own (E1213), so `held[S]` cannot be an operation of the handler that would have to make them.
- **Tasks that use what a scope allows.** The scope would have to wait for its tasks where it ends. That is inside of a computation when a part of a screen is replaced, and a computation cannot wait.
- **A defect for a ticket that is kept.** An earlier version had it. The types reject it now.
- **Find a state by its type alone** (`m <- State[Model]`). Where a part and the part around it have states of the same type, the inner one is found.
- **Declare what a computation reads.** A program can forget one, and a computation that reads another value each time has no fixed list.
- **Run the computations in the write.** What handles an event and writes two values would run what follows both of them twice, once with an old value.
- **Let a computation write.** A computation that writes what it follows does not end. With the ticket, a library rejects it by type, and what is written because of a change is computed instead (`memo`).
- **`listen` and `happened` outside of std.** They name what happened by a number that a host gives. A library could keep such a table itself, but would have to keep functions with their handlers for it, which only this module can.

## Prior art

Signals in SolidJS, Preact and Angular, and Compose's snapshot state, note what a computation reads while it runs. In these, a write in a computation is allowed, or found at run time.

## Open questions

## Decision
