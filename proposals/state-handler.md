---
title: State as an item of a with
authors: [somnicattus]
status: implemented
issue:
touches: [effect.state, effect.decl, module.resolution, trait.builtin, dyn.memory, lib.layers, api.std.state, api.std.console, api.std.http, api.test-handlers, open.next]
requires: []
related: [generic-handler, item-parentheses]
pr: 54
decided: 2026-12-27
implementation: emela-lang/emela#1309
---

# State as an item of a with

## Summary

- The bundled core gets a built-in handler `State[S](initial: S)` with the name of its effect. `with count = State(0) { ... }` opens a new state, and `count` is its capability. Without a name, `with State(0) { ... }` provides `State[Int]` by name.
- The value of the state at the end is read in the body (`count.get()`). The with returns the value of its body, as any with does.
- `State.run` is deprecated, and removed after one minor version.
- The test handlers of std keep requiring State by name. A test lists them with an item `State(...)` without a name in the same with.

```emel
with hits = State(0), misses = State(0) {
  work(hits, misses)
}
```

Open proposals that touch the same ground: spec#37 (`bind-by-name-provider`, the meaning of `with x = State[Int]`), spec#36 (`init-provide`), spec#39 (`std-command`, whose TestCommand keeps its state in State), spec#40 (`block-decorator`, which names `State.run` among the wrappers it flattens) and spec#17 (`label-no-capability`). The adopted `item-parentheses` requires parentheses on an item that makes something, and `State(...)` always has them, since it always takes an argument.

## Motivation

- **Several states nest, and their final values come back as nested tuples.** Each `State.run` takes a closure and returns `(A, S)`. A test that uses a test handler and a state of its own today writes `((result, reads), _) = State.run(..., || State.run(..., || with ... { ... }))`. With three states the pattern is `(((_, misses), hits), lines)` (checked with `0.29.2+cc70949`). Handlers are listed side by side in one with.
- **A state cannot be listed where handlers are listed.** `State.run` is a function, not a handler, so it cannot be an item of a layer (`[effect.layer]`), nor be plugged into a label (`Hits by ...`, `[effect.label]`). `[effect.label]` already writes `Hits by Memory[Int](initial: 0)` as its example of a handler with type parameters on the right of `by`, but a handler written by a user cannot open the storage of such a state for itself. The fields of a handler are immutable, the mutable containers are those of `[dyn.memory]`, and a with inside an init cannot keep the capability it makes (E4405, `[effect.handler]`).
- **Two states of the same type need wrapper types.** `[effect.state]` says to wrap them in different types (`State[Hits]` and `State[Misses]`). A named item gives each state its own capability, so code that takes the capability as a parameter (`fn bump(c: use State[Int])`) needs no wrapper.

What the specification allows today:

- Nest `State.run` and destructure the tuples.
- Wrap the state in a type of its own, or declare a label of State, to tell states of the same type apart.
- Neither opens a state in a layer or on the right of `by`.

## Proposal

### Syntax

No new syntax. `State(...)` is an item of a with, an item of a layer, or the right of `by`, as the other built-in handlers with the name of their effect (`Queue(capacity: 8)`, `[task.queue]`).

```emel
@intrinsic
pub handler State[S](initial: S): State[S]
```

### Meaning

- `with x = State(initial) { body }` opens a new state whose value is `initial`, and binds x to its capability (`use State[S]`). The body reads and changes it through x. The value of the with is the value of the body.
- `with State(initial) { body }` provides `State[S]` by name in the body, as any item without a name.
- The state ends at the end of the with. Its release does nothing. When the body fails, the error propagates and the state is not observable afterwards. To keep the state at the point of failure, the body escapes and turns the error into a value, as with `State.run` today.
- Even if the body suspends, the state carries over after it resumes. `update` runs at once, and other tasks do not see a state in the middle of an update (`[task.basic]`), as today.
- A State is a mutable container (`[dyn.memory]`). dbg shows the capability as `<state>` (`[trait.builtin]`), as it shows those of Semaphore, Queue and Generator without their contents. Showing the contents of the four is left to a separate proposal.
- `State` names the handler where it is followed by parentheses in an item of a with or a layer or on the right of `by`, and the effect everywhere else (`[module.resolution]`). `State.run` keeps naming the function `run` of the module `Std.State`: State has no handler member called `run` (`[module.resolution]`).
- With `bind-by-name-provider` (spec#37), `with x = State[Int] { ... }` binds the handler that provides `State[Int]` by name and opens nothing. `State` always takes an argument, so the item that opens a new state is always written with parentheses.

```emel
fn bump(c: use State[Int]) {
  c.update(|n| n + 1)
}

fn counts() -> (Int, Int) {
  with hits = State(0), misses = State(0) {
    bump(hits)
    bump(hits)
    bump(misses)
    (hits.get(), misses.get())
  }
}
```

```emel
layer Counters {
  State(initial: 0)
}

effect Hits of State[Int]

fn labelled() {
  with Hits by State(0) { record() }
}
```

### Typing rules

No new rule. The rules for a handler with type parameters (`[effect.with]`, `[effect.layer]`, `[effect.label]`) apply:

- The type argument S is inferred from the argument of init. When the argument does not fix it (`State([])`), it is inferred from the R of the body for an item without a name, from how x is used for `x = State(...)`, and from the underlying effect of the label on the right of `by`. In a layer it is inferred only from the argument of init (`[effect.layer]`), so `State([])` there is written with its type argument (`State[List[Int]]([])`). Otherwise it is E4107.
- The capability does not leave the with (`[effect.escape]`, E4405).

### `State.run`

`State.run` is deprecated with `@deprecated` together with the addition of the handler, and remains for one minor version, as `join` of String (`[api.string]`) and the functions of `Std.Http` that moved (`[api.std.http]`). `[open.next]` gets an item for its removal. While it remains, it is the following function, written in Emela over the new handler, and no longer a built-in function. Its signature and its meaning do not change.

```emel
pub fn run[S, A, E, R](initial: S, body: fn() -> A fails E uses { State[S], R }) -> (A, S)
  fails E
  uses { R } {
  with State(initial) {
    value = body()
    st <- State[S]
    (value, st.get())
  }
}
```

### Test handlers

The test handlers of std (TestConsole, TestStdin, TestStdout, TestStderr, TestClock, TestHttp, TestFileSystem) do not change. They require State by name, and an item `State(...)` without a name in the same with provides it (`[effect.with]`). Its type argument is inferred from the requirement of the test handler. The test reads the state through an effect alias in the body.

`[lib.layers]` gives as the reason for providing no bundle of test handlers that bundling them only nests `State.run`. The reason no longer holds, since a state can be an item of a layer; the sentence keeps saying that no bundle is provided, without the reason. This proposal does not add a bundle.

```emel
@test
fn greets() {
  with State([]), TestConsole {
    greet(1)
    lines <- State[List[String]]
    assert lines.get() == ["Hello, 1!"]
  }
}

@test
fn waits() {
  with State(Instant.from_unix_milliseconds(0)), TestClock {
    clock <- Clock
    clock.sleep(1000)
    time <- State[Instant]
    assert Instant.to_unix_milliseconds(time.get()) == 1000
  }
}
```

## Diagnostics

- [ ] `with x = State(0)` and `with State(0)` are accepted (E4202 and E4104 today).
- [ ] `with State { ... }` without an argument: E4104, ``handler `State` needs arguments for its `init` `` with ``= help: write `State(initial: ...)` ``, as for Queue today.
- [ ] `with s = State([]) { ... }` where nothing fixes the type of the elements: E4107 with ``= help: write them, like `State[...]` ``, as for Queue today.
- [ ] A closure that captures x and leaves the with: E4405.
- [ ] A call of `State.run`: the warning of `@deprecated`, once the separate change makes it warn (see Implementation).

## Compatibility

- Adding the handler changes no program: every item that names `State` as a handler is a compile error today (E4202, and E4104 for `State(...)`).
- The deprecation of `State.run` marks it `@deprecated` in a patch release and removes nothing for one minor version (it warns once `@deprecated` does, see Implementation). Its removal is a breaking change of a minor release. Every use has a replacement from the patch on: `(a, n) = State.run(0, || e)` becomes `with st = State(0) { a = e; n = st.get(); ... }`, where the code in e that used `State[Int]` by name takes the capability `st` as a parameter instead (`fn bump(c: use State[Int])`, `[effect.state]`). The replacement is a named item, which provides nothing by name (`[effect.with]`), so the state is reached only through `st`.
- The test handlers do not change.
- In this repository, `State.run` appears in 6 files of the bundled sources (14 lines, mostly doc comments), 2 examples, 12 Emela test programs, and 128 lines of Rust test sources (counted at `cc70949`).

## Implementation

- `std/state.emel`: add `@intrinsic pub handler State[S](initial: S): State[S]`. The lowering of `State.run` (`crates/emela-core/src/lower/call.rs`, `state_run`) already makes a cell for the state and a handler record for the three operations; the init of the built-in handler makes the same cell, and the item provides the same record.
- `State.run`: replace it with the function above, and remove the lowering that writes it in place (`state_run` and `is_state_run` in `crates/emela-core/src/lower/call.rs`, and `is_runtime_handler` in `crates/emela-core/src/intrinsics.rs` with its use in `sources.rs`). A nested call that provides `State[String]` inside one that provides `State[Int]` keeps the two apart through a function with a type parameter: checked with a handler with type parameters standing in for State, on js, wasm and native (`0.29.2+cc70949`).
- The examples, the documentation comments (including those of the test handlers), and the tests that use `State.run`.
- `@deprecated` produces no warning in `0.29.2+cc70949` (a use of `String.join`, which has `@deprecated`, compiles without one), and `[diag.list]` has no code for it. A separate change makes it warn. The deprecation of `State.run` does not wait for that change, as the deprecations of `String.join` and of `Std.Http` did not.

## Alternatives

- **Keep only `State.run`.** The nesting, the tuples, and the absence of state from layers and labels remain.
- **A handler written in Emela (`Memory[S]`).** It cannot open its own storage: the fields of a handler are immutable, and a with inside its init cannot keep the capability it makes (E4405). It can only receive the capability of a mutable container opened outside, which leaves the problem where it is.
- **A built-in handler with a name other than that of its effect.** Tasks, Semaphore, Queue and Generator already have the name of their effect (`[module.resolution]`), and spec#37 (`bind-by-name-provider`) gives `with x = E` and `with x = E(...)` different meanings that fit State as they fit Queue.
- **Test handlers that take the capability of their state as an argument of init** (`handler TestConsole(lines: use State[List[String]]): Console`, written `with lines = State([]) { with TestConsole(lines:) { greet(1) }; ... }`). Then the code under test that uses a `State[List[String]]` of its own no longer shares it with TestConsole. Left to a separate proposal: the change breaks every use of the test handlers, and the handler of the new form cannot keep the old meaning under the same name, so its migration needs a decision of its own. This proposal does not depend on it.

## Prior art

- Koka: `var x := 0` declares a local mutable variable whose scope is a block, with an effect that does not escape the function.
- Effekt: a local mutable variable (`var x = 0`) lives as long as its scope, and a variable allocated in a named region (`region r { var x in r = 0 }`) lives as long as the region.

## Open questions

## Decision

Adopted by Allianaab2m without the approvals of two members of the Core team.
