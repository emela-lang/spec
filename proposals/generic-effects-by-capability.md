---
title: Effects with type parameters only through capabilities
authors: [somnicattus]
status: accepted
issue: emela-lang/spec#52
touches: [effect.decl, effect.use, effect.with, effect.handler, effect.dyn-handler, effect.layer, effect.escape, effect.state, effect.label, type.fn, type.rules, task.group, task.background, ext.decl, dyn.with, dyn.defect, grammar.decl, grammar.expr, lib.layers, lib.http-service, api.std.state, api.std.console, api.std.process, api.std.clock, api.std.http, api.std.command, api.std.file-system, api.std.platform, api.test-handlers, lsp.completion, lsp.inlay-hint, lsp.code-action, target.wasm.output, diag.list, open.list, open.next]
requires: [state-handler]
related: [generic-handler, named-item-not-by-name, capability-identity, remove-labels, bind-by-name-provider, effect-alias-argument, std-command, concurrency-primitives, handler-field-capability, item-parentheses, generator, http-service, task, dyn-handler, http-task-process-host, external-type-uses]
pr: 57
decided: 2026-12-31
implementation: emela-lang/emela#1785
---

# Effects with type parameters only through capabilities

## Summary

- An effect with type parameters (State, and the built-in effects Tasks, Spawn, Queue, Generator and Yield of std, and an effect declared as `effect Repo[K, V]`) is used only through capabilities and labels. Its capability is made by a named item (`with count = State(0)`) and passed as a value (`c: use State[Int]`). A label fixes its type arguments and is used by name (`effect Hits of State[Int]`).
- Its name is not an element of any R. Writing it in a uses clause, in the R of a function type or in an effect set written as a type argument, declaring an effect alias of it, binding it with a named item (`with s = State[Int]`, `with tasks = Tasks`), opening a handler member through its name, writing it on the right of `by`, and a result type in which a capability set would be its name are compile errors (E4306). An item without a name that would provide it by name — a handler, an item that opens a handler member, an item `X by S` whose X is such an effect (`State[Int] by c`, `Queue[Node] by q`), or an item of a layer — is a compile error (E4109).
- The eight test handlers of std (TestConsole, TestClock, TestStdin, TestStdout, TestStderr, TestFileSystem, TestHttp and TestCommand) take the capabilities of their states as arguments of init (`TestConsole(out:, err:)`), and the app of `Http.serve` takes the capability of the background of its launch as its second parameter.

```emel
# compile errors with this proposal (E4306)
fn count() -> Int uses { State[Int] } {
  st <- State[Int]
  st.get()
}

# std test handlers take the capabilities of their states instead of requiring State by name
@test
fn greets() {
  with out = State([]), err = State([]) {
    with TestConsole(out:, err:) { greet(1) }
    assert out.get() == ["Hello, 1!"]
    assert err.get() == []
  }
}
```

Items without a name that provide an effect with type parameters (`with State(0)`, `with Tasks()`, `with State[Int] by c`) become E4109, while named items that open a handler (`with count = State(0)`) and labels (`effect Hits of State[Int]`, `with Hits by State(0)`) stay.

This decides `[open.list]` #35, and spec#52 (two `Task.Background` items whose `Spawn`s differ in set type arguments) by making both of its items compile errors. It builds on `state-handler` (spec#54), which adds the named item `with count = State(0)`, and lands in the minor version that removes `State.run` or a later one, since the signature of `State.run` uses State by name.

## Motivation

**The meaning of a generic function changes with its type arguments.** This function means to count the calls of f:

```emel
import Std.State.{State}

fn twice[S](f: fn() -> () fails {} uses { State[S] }) -> Int uses { State[S] } {
  with State(0) {
    count <- State[Int]
    f()
    count.update(|n| n + 1)
    f()
    count.update(|n| n + 1)
    count.get()
  }
}
```

With `S = String` and an f that appends to the state, `twice` returns 2 and the outer state is appended to twice. With `S = Int` and an f that adds 10, it returns 22, and the outer state is not changed: the calls of f reach the inner `State(0)`, because `State[S]` is `State[Int]` there. Checked with `0.30.0-dev+1c608f0d` on js (and earlier with `State.run` on `0.29.2+cc70949` on js and wasm). The type of `twice` says nothing of this; its meaning depends on a type argument that it treats as unknown.

The same happens through a hidden set. In `fn run[R](f: fn() -> () uses { R }) -> Int uses { R }`, whose body calls `f()` inside `with State(0) { ... }`, an f that uses `State[Int]` reaches the inner state and one that uses `State[String]` reaches the outer one (checked on `0.29.2+cc70949` with `State.run`).

The cause is that a call through the name of an effect reaches the innermost handler that provides that name (`[effect.use]`). For an effect without type parameters the name says which effect the call wants, and the with that provides it is the one the program chose. For an effect with type parameters, the type arguments that would tell two uses apart are often unknown where the with is written: a type parameter, or a hidden set. Treating all States as one effect does not help either: the calls of an f that uses `State[String]` would then meet `count` in the body of `with State(0)`, which is a type error inside `twice`, and a with over a hidden set would take calls whose type arguments it cannot know. A capability refers to its own handler, and a label has no type parameters, so neither needs the type arguments to find the handler.

**The rules and the implementation approximate the identity.** Telling effects apart by type arguments needs them to be known where effects are compared, and they often are not:

- `[open.list]` #35: when a set holds two instances of an effect whose type arguments are not determined yet, the type checker compares against the first that unifies, and the key that finds a handler at run time leaves out the E and R of function types and makes undetermined type variables one key.
- `[effect.with]` has two E4107 rules for the cases where the choice cannot be decided: two effects of the body fit one item, and an item may override another.
- spec#52: two `Task.Background` items whose `Spawn`s differ only in set type arguments. `[task.background]` satisfies a requirement with ⊆, so both may satisfy it, and nothing decides which; the type checker uses one item and the generated code the other. emela-lang/emela#1176 (an item whose type arguments are not determined meets the requirement of another item on its own effect) and #1177 (two effects whose type arguments differ only in the uses of a function type) come from the same comparisons. emela-lang/emela#1178 (Tasks used by name in a task of a named group reaches that group, not the outer group without a name) comes from providing Tasks by name.

**Test handlers share their state with the code under test.** TestConsole requires `State[List[String]]` by name, so code under test that keeps a `State[List[String]]` of its own appends to the same list. `print_error_line` drops its line, since there is one state. A test that uses two test handlers provides two States by name, and only their type arguments keep them apart.

What the specification allows today:

- To keep a function's own state apart from the states it is given, wrap it in a type of its own (`State[Calls]`), or declare a label. Neither stops a caller from instantiating a type parameter so that the two meet.
- With `state-handler`, open the state as a named item (`with count = State(0)`), which provides nothing by name: `twice` written with a capability (`fn twice[R](f: fn() -> () uses { R })`) already returns 2 for every f, because an f that changes a caller's state captures its capability rather than naming `State[Int]`. Yet `twice` written with an item `State(0)` without a name, or `with State[Int] by c`, still compiles, and nothing points at it.

## Proposal

### Syntax

No new syntax. The grammar keeps accepting an effect with type arguments in a uses clause, in a named item (`x = E`), and on either side of `by`; the rules below make them compile errors.

### Meaning

The rule:

- An effect with type parameters is used only through capabilities and labels. This holds for the effects of std with type parameters (State, and the built-in effects Tasks, Spawn, Queue, Generator and Yield) as for the effects that users declare. Effects without type parameters — including the built-in effects Semaphore and Permit — are not affected.
- Its name is not an element of any R. These are compile errors (E4306), at the name (at the result type for the last):
  - a uses clause, the R of a function type, or an effect set written as a type argument that writes it (`uses { State[Int] }`, `Handler[{}, { State[Int] }]`, `use Tasks[{}, { State[Int] }]`);
  - an effect alias of it (`st <- State[Int]`);
  - a named item that binds it (`with s = State[Int]`, `with tasks = Tasks`, `with q = Queue[Int]`, `[effect.with]`);
  - opening a handler member through its name (`E.M(arguments)` as an item of a with or a layer, on the right of `by`, or as an expression in an init); `L.M(arguments)` through a label and `c.M(arguments)` through a capability stay;
  - the right of `by` written as the effect (`Users by Repo[Int, String]`, with `effect Users of Repo[Int, String]`, and `Hits by State[Int]`, where `State` without parentheses refers to the effect by `[module.resolution]`; checked on `0.30.0-dev+1c608f0d`, where `with Hits by State[Int]` reports E4301 for effect `State[Int]`). `[effect.label]` lists what the right of `by` can then be for a label of an effect with type parameters: a handler (`Hits by State(0)`), an item that opens a handler member through an effect without type parameters, a capability or a label (`Hits by CounterPool.Counter()`, `Hits by pool.Counter()`), another label of the same effect with the same type arguments, or a capability of it (`Hits by count`);
  - a result type of a function with a capability type of it, or a capability-bound type of it (`Task[A]` of Tasks), in it, when no parameter has a capability of it: written in the result type (`fn f() -> Task[Int]`), inside another type there (`Option[use State[Int]]`, `fn() -> use State[Int]`), or as the hidden set of a field of a declaration named there (`-> Counter` with `type Counter(st: use State[Int])`). `[type.rules]` makes such a set the name of the effect, which would put the name into R. Checked on `0.30.0-dev+1c608f0d` (and earlier on `0.29.2+cc70949` with `BoxTask`): calling `t.join()` or `st.get()` on the result in `main` is E4301 (``effect `Tasks` is not provided in `main` ``, ``effect `State[Int]` is not provided in `main` ``). E4306 is at the result type. The text of `[type.rules]` said "written in the result type" and did not name the types inside other types and the hidden sets of fields; it now names them, as the implementation treats them for every effect (a field `use Db` of an effect without type parameters gets the name `Db` too).
- `use State[Int]` written as an expression is not added to the list: from 0.30 `use E` written as an expression is a compile error for every effect (E4410, `[effect.use]`). Its help and its quick fixes change for such an effect, since they lead to the name of the effect (Diagnostics). This change comes no earlier than 0.31: 0.30 is the first minor version with the built-in handler State, and `State.run` is removed in a later one. So the patch versions that warn before this change are those of 0.30 or later.
- An item without a name that would provide it by name is a compile error (E4109), at the item. This covers:
  - a handler or a built-in handler (`with State(0)`, `with Tasks()`, `with Queue(capacity: 1)`), including a handler that implements several effects when one of them has type parameters;
  - an item that opens a handler member whose effects(M) include one;
  - an item `X by S` whose X is an effect with type parameters (`with State[Int] by c`, `with Queue[Node] by q`, `with Tasks[{}, { Http }] by g`), also when its type arguments are omitted (`with State by c`, reported as E4109 rather than E4008). Built-in effects without type parameters (`Semaphore by s`, `Permit by p`) remain allowed as X;
  - every item of a layer, since a layer has no named items.

What stays:

- `use E[T]` as the type of a parameter, a field, a binding or a type argument (`fn bump(c: use State[Int])`), with the rules of `[effect.use]` and `[type.rules]` on capabilities.
- Named items that open a handler or handler member: `with x = State(0)`, `with tasks = Tasks()`, `with bg = Task.Background(on_failure: ...)`, `with q = Queue(capacity: 100)`, `with g = Generator(...)`, `with x = c.M(arguments)` through a capability, and `with x = L.M(arguments)` through a label.
- Named items that bind an effect without type parameters or a label (`with log = Logger`, `with sem = Semaphore`, `with hits = Hits`, `[effect.with]`). For a label `effect Hits of State[Int]`, `hits` has the type `use State[Int]`.
- The `uses E` of a type or an enum declaration (`type Task[A] uses Tasks`, `type Cursor[K](key: K) uses Repo[K]`, `[type.rules]`). It is not a uses clause: it names the effect whose capability the values contain, and puts no name in an R. Its type arguments can be left out, as std does for Task and as today (checked on `0.30.0-dev+2cbae3ed`, js: a type declared with `uses Repo[K]` and with `uses Repo` both run). An `@external type` cannot have it for any effect (E5007, `external-type-uses`, spec#184).
- Labels: `effect Hits of State[Int]`, `with Hits by State(0)`, `with Hits by count`, and `hits <- Hits`. A label has no type parameters, so it is used by name as any effect without them is.
- A handler that implements an effect with type parameters (`handler Memory[S](value: S): State[S]`). It is opened as a named item or on the right of `by`.

Consequences in each section:

- `[effect.use]`: an effect alias, also one written as an argument of a call (`effect-alias-argument`, spec#100), is of an effect without type parameters or of a label. `drain(q)` after `q <- Queue[Int]` is E4306 at the alias; the function takes the capability as a parameter, or opens the queue as a named item, and passes that. With a label (`effect Hits of State[Int]`), `hits <- Hits` and `bump(hits)` stay. The arguments that share one capability are the aliases of the same effect or label, since no alias has type arguments. The named item that binds the capability that provides an effect by name, which takes the place of `use E` written as an expression, is of an effect without type parameters.
- `[effect.with]`: the type arguments of an item are inferred from the arguments of init, from how x is used for `x = Item`, and from the underlying effect of a label on the right of `by`. An item without a name never provides an effect with type parameters, so the inference from the R of the body and the two E4107 rules for undecidable choices go away. A type argument left undetermined is generalized or is E4107 as today (`fn peek() { with x = Blank { x.get() } }`, with `handler Blank[S]: State[S]`, is `∀ S. fn() -> S`). A named item `x = E` accepts only effects without type parameters and labels (`with sem = Semaphore` binds, while `Tasks`, `Queue`, `State` and `Generator` without parentheses are E4306).
- `[effect.label]`: the source of a label serves it only when the type arguments agree. With `effect Hits of State[Int]` and `effect Names of State[String]`, `Hits by Names` is E4203, as today (checked on `0.30.0-dev+2cbae3ed`). The section says so now, since the sentence that effects with different type arguments are different effects no longer applies to an R.
- `[effect.layer]`: a layer that needs such an effect takes its capability as a parameter and passes it to its items (`layer App(users: use Repo[Int, String]) { RepoDirectory(users:) }`). E4102 no longer needs to compare type arguments.
- `[effect.handler]`: a handler that uses such an effect takes its capability as an argument of init and keeps it in a field. Calling it through `self` does not add the effect to requires(H); the capability enters captures(H) at the with (`[effect.use]`, `[type.rules]`). A capability-bound type of E returned by an operation records the name E only when the operation is called through the name of an effect without type parameters.
- `[effect.dyn-handler]` (experimental `dyn-handler`, spec#111): a `dyn handler` binds an effect that its operations use before its `provide`, with a named item. For an effect with type parameters, binding by name (`with s = State[Int]`) is E4306. The handler takes the capability as a parameter (`dyn handler TestConsole(out: use State[List[String]], err: use State[List[String]]) -> Console`), or opens a handler of the effect around the `provide` (`with count = State(0) { provide { ... } }`), and the operations capture it. The rules on items hold for a `dyn handler`, a `dyn handler` member and a static `handler` member as for any handler and handler member: an item without a name that opens one that implements such an effect is E4109, and opening a member through the name of such an effect is E4306.
- `[effect.escape]`: the example of a function that provides E by name to an argument becomes `f` of `run[R](f: fn() -> () uses { Logger, R })`, since `State.run` is removed in this minor version or before, and Spawn is no longer provided by name.
- `[effect.state]`: two states of the same type are two named items, or two labels of State. The wrapper types (`State[Hits]`, `State[Misses]`) no longer tell states apart, since they cannot be used by name. The description of `State.run` is removed, since it is removed in this minor version or before.
- `[type.fn]`: a type parameter in a set type parameter position of a built-in effect is illustrated with `use Tasks[E, R]` instead of `uses { Tasks[E, R] }`.
- `[type.rules]`: the elements of R are effects without type parameters, labels, capabilities and host kinds; the `uses E` of a type or an enum declaration accepts an effect with type parameters; the result type above is E4306, and the rule on the set of a result type names the sets inside other types and in fields of a declaration named there; the name of E recorded by an operation called through the name is that of an effect without type parameters.
- `[task.group]`, `[task.background]`: `Tasks` and `Spawn` are used only through capabilities (`with tasks = Tasks()`, `with bg = Task.Background(...)`); the rules that let an effect alias or a named item omit their type arguments, and the by-name satisfaction of `Tasks[E1, R1]` and `Spawn[E1, R1]` in an R, go away.
- `[dyn.with]`: the rule that orders a `Tasks` or a `Task.Background` after an item `x = E` whose capability its type arguments contain now covers every named item written before it in the same with, including one that opens a handler. A group or a background is now always a named item, and so is a state that its tasks share (`with count = State(0), tasks = Tasks() { ... }`), so its tasks usually reach the items before it through their capabilities. The implementation already orders the items this way.
- `[dyn.defect]`: the example of a wait on an unnamed item changes from `` `take` of `Queue[Int]` `` to `` `read_line` of `Stdin` ``, since Queue is opened only as a named item.
- `[target.wasm.output]`: "the tasks started with Spawn" becomes "the tasks the fn started".
- `[lsp.completion]`: right after `uses`, inside its braces and in an effect set written as a type argument, effects with type parameters are not offered, except in the `uses E` of a type or an enum declaration. Right after `use`, which begins a capability type, they are. Right after `with`, neither they nor the handlers that implement one are offered, since an item without a name cannot provide them (E4109); after `x = ` in an item such a handler is offered as any definition or imported name is. Right after `by`, the underlying effect of X is offered only when it has no type parameters (a built-in handler of the same name, such as `State`, is still offered as a handler). After `.` in an item of a with or a layer or on the right of `by` (experimental `dyn-handler`), handler members are offered on a capability, a label or an effect without type parameters, not on an effect with type parameters, since a member is not opened through its name (E4306).
- `[lsp.inlay-hint]`: the example of inferred type arguments changes from `InMemoryRepo` (which would be unnamed) to `State` in `count = State(0)`.
- `[ext.decl]`: the example of reachability, which relied on effects with different type arguments being different effects, is restated with capabilities: calling `put` through a capability of `Store[String]` does not make the `put` of a handler for `Store[Int]` reachable.

### State

`State.run` is removed by the minor version after the one that adds the built-in handler State (`state-handler`); this change lands in that minor version or a later one. Its signature (`body: fn() -> A fails E uses { State[S], R }`) uses State by name, so it could not stay. The migration that `state-handler` gives for it (`with st = State(0) { a = e; n = st.get(); ... }`, with the capability passed to the code that used State by name) is a named item, so it keeps working after this change.

### Test handlers

The eight test handlers of std take the capability of each of their states as an argument of init and keep it in a field. They no longer require State (their with captures the capability they are given, `[type.rules]`; State is Immediate, so TestConsole and the others remain usable inside Immediate contexts as today). The types that exist only to tell States apart by type (StdinLines, StdoutText and StderrText) are removed; TestFiles, TestServer and CommandScript, which have more than one field, stay.

| Handler | Before | After |
|---|---|---|
| TestConsole | requires `State[List[String]]`, drops `print_error_line` | `TestConsole(out: use State[List[String]], err: use State[List[String]])`: `print_line` appends to out, `print_error_line` to err |
| TestClock | requires `State[Instant]` | `TestClock(now: use State[Instant])` |
| TestStdin | requires `State[StdinLines]` | `TestStdin(lines: use State[List[String]])` |
| TestStdout | requires `State[StdoutText]` | `TestStdout(out: use State[String])` |
| TestStderr | requires `State[StderrText]` | `TestStderr(err: use State[String])` |
| TestFileSystem | requires `State[TestFiles]` | `TestFileSystem(files: use State[TestFiles])` |
| TestHttp | requires `State[TestServer]` | `TestHttp(server: use State[TestServer])` |
| TestCommand | requires `State[CommandScript]` | `TestCommand(script: use State[CommandScript])` |

The arguments of the items of a with are evaluated outside the with (`[effect.with]`), so the states are opened by an outer with:

```emel
@test
fn greets() {
  with out = State([]), err = State([]) {
    with TestConsole(out:, err:) { greet(1) }
    assert out.get() == ["Hello, 1!"]
    assert err.get() == []
  }
}
```

Their behavior does not change otherwise: TestClock keeps its virtual time in the state it is given, and the rules of `[api.std.file-system]`, `[api.std.http]` and `[api.std.command]` hold for the states of TestFileSystem, TestHttp and TestCommand. The handlers keep their names: the new form cannot be offered under the old names before the change, and the rule of `[lib.layers]` names test handlers with the prefix `Test` (its list now has all eight). Their descriptions now say that they answer on the spot, not that they resume, since `generator` removed `resume`.

### Http.serve

`serve` opens a `Task.Background` for each request, as today, and passes its capability to the app as the second parameter, instead of providing Spawn by name:

```text
serve[E, F](app: fn(Request, use Spawn[F, { Async, ProcessHost }]) -> Response fails E uses { Async, ProcessHost }, incoming: Incoming) -> Outgoing uses { Async, ProcessHost }
```

The R of the background stays `{ Async, ProcessHost }` (`http-task-process-host`, spec#178), so `with Process() { ... }` can be written in the app and in its tasks (Async brings `Io` with it, `[effect.host-access]`). Checked on `0.29.2+cc70949`, js and wasm, with a launcher written in Emela standing in for `serve`: a task started through `use Spawn[{}, { Async, ProcessHost }]` opens `Process` and writes to standard output. The set is written as it is, also by an app that starts no task: the type of the app is unified with the type that `serve` takes, so an app whose second parameter has another type (`use Spawn[{}, {}]`, `use Spawn[{}, { Async }]`) does not fit `serve`. Checked as above: such a fn passed to the launcher is E4301 at the call. Under `@entry(Http.serve)` the checker reports an error inside the entry adapter as E5105 at the annotation (`` `app` does not fit `Http.serve` ``; checked on `0.29.2+cc70949` with an app that takes an extra parameter), so `[lib.http-service]` gives E5105.

An app that starts no task names the parameter `_spawn` (`fn app(request: Request, _spawn: use Spawn[{}, { Async, ProcessHost }]) -> Response`), since a parameter of a fn is a name and `_` cannot be written there (E1101). When the app returns, the response is handed to the host at once, and the launch ends when the release of the background ends, after the tasks the app started. A task cannot start further tasks in that background (`[task.background]`); it opens one of its own when it needs to.

The patch versions before the change report every fn with `@entry(Http.serve)` (W5101), since the app of every service changes type, whether or not it starts tasks. The help tells the form from the next minor version, which cannot be written before it.

### Typing rules

- An R holds effects without type parameters, labels, capabilities, host effects and host kinds, External, and set type parameters. An effect with type parameters is not one of its elements; it appears only in the type of a capability (`use E[T]`), in the underlying effect of a label, in the effects that a handler or a handler member is declared to implement, and in the `uses E` of a type or an enum declaration. A capability, a label or a handler of an effect is of it with its type arguments. Two names in an R are the same effect when they name the same declaration.
- A capability type or a capability-bound type of an effect with type parameters, in the result type of a function (also inside another type there, or in a field of a declaration named there), takes its set from the parameters; when no parameter has one, the signature is E4306, instead of the name of the effect.
- provides(H) of an item without a name contains no effect with type parameters (E4109 otherwise). The removal of the provided effects from the R of the body (`with H { e }` in `[type.rules]`) therefore never needs to unify type arguments.

## Diagnostics

- E4306 (new): the name of an effect with type parameters where only a capability or a label can stand: a uses clause, the R of a function type or an effect set written as a type argument, an effect alias, a named item that binds it (`with s = State[Int]`, `with tasks = Tasks`), the opening of a handler member through the name (as an item of a with or a layer, on the right of `by`, or in an init), the right of `by`, or a result type of a function in which a capability set would be the name. At the name (at the result type for the last). Where the name itself stands in these places, it is reported in place of E4008 when the type arguments are left out (`uses { State }`, `with s = State`, `Users by Repo` and `st <- State` are E4008 today; checked on `0.29.2+cc70949`, where an alias is checked only when it is used), since writing them would not make it valid. A capability type without them (`use State`), also in a result type, stays E4008. ``effect `State` has type parameters, so it cannot be used by name``, with ``= help: take a capability, like `c: use State[Int]`, or declare a label, like `effect Hits of State[Int]` ``. For a built-in effect (Tasks, Spawn, Queue, Generator, Yield), which cannot have labels (E4201), the help is ``= help: take a capability, like `tasks: use Tasks[E, R]` ``. For a named item of a built-in handler that has the name of its effect written without parentheses (`with q = Queue`, `with s = State`, `with tasks = Tasks`, `with g = Generator`), ``or open a new one: `Queue(capacity: ...)` `` (with the name of the handler and its arguments) is appended.
- E4109 (new): an item without a name provides an effect with type parameters by name. At the item. Covers a handler or built-in handler, an item that opens a handler member, an item `X by S` whose X is such an effect (also when its type arguments are omitted, `State by c`), and every item of a layer. ``item `State(0)` would provide `State[Int]` by name``, with ``= help: name the item, like `count = State(0)`, and pass `count` to what uses it`` for a handler or a handler member in a with, ``= help: pass the capability directly, or declare a label, like `effect Hits of State[Int]` and write `Hits by ...` `` for `X by S` (``= help: pass the capability directly instead of providing it by name`` when X is a built-in effect, E4201), and ``= help: take the capability as a parameter of the layer`` in a layer.
- E4107: the cases "two or more effects of the body fit" and "may override another item" are removed, with their messages.
- E4108: clarifies that for a named item of a built-in handler that has the name of its effect without parentheses, `x = Semaphore` binds while `x = Tasks` is E4306.
- E4102: the sentence on type arguments is removed.
- E4008: the list of positions becomes `use State` as a type, the head of a handler, and the underlying effect of a label. Where the name of the effect cannot stand, E4306 (or E4109 as the X of `X by S`) is reported instead.
- E4301: the example of the note on a named item becomes `log`, a named item of Logger, since a named group no longer stands beside a group without a name. In the patch versions that report W4102, the help of that note for an effect with type parameters is only ``= help: call through `tasks` ``: its other half, to remove the name of the item, leads to an item that W4102 reports. A State of std keeps both halves, since today a test handler finds its State only by name. After the change the note is never given for such an effect, whose name is E4306 before it is looked up.
- E4301 and W4003 in a handler (experimental `dyn-handler`), only in the patch versions that report W4301: their help says to bind the effect before the `provide` (`with x = Logger { provide { ... } }`). For an effect with type parameters, `with x = State[Int]` is a program that W4301 reports, so the help gives the two forms that stay valid: ``= help: take a capability as a parameter of `LoggedFiles`, like `x: use State[Int]`, or open a handler of `State` as a named item around its `provide` `` for E4301 in a `dyn handler`, and ``= help: make `LoggedRepo` a `dyn handler`, and take a capability as a parameter, like `x: use State[Int]`, or open a handler of `State` as a named item around its `provide` `` for W4003, and for E4301 in a `dyn handler` member of a `handler`. The second help of both, to provide the effect by name with `with Logger by x`, is not added for such an effect (W4102). After the change, neither diagnostic is given for such an effect.
- E4410: for an effect with type parameters, the help is that of E4306 without its part for a named item, and there is no quick fix. The helps of today (`` write `st <- State[Int]` ``, `` write `x <- State[Int]`, or bind it: `with x = State[Int] { ... }` ``) and the rewrites of the quick fixes are programs that E4306 reports, and W4301 in the patch versions before the change, which give the new help too. When the type arguments are left out (`use State`, `use Tasks`), only E4410 is reported; today `st = use State` is E4008 too (checked on `0.30.0-dev+778287a`), and writing them would not make it valid. The mention of the type arguments in the help and in the quick fix (`[lsp.code-action]`) is removed.
- E4404: remove the mention of type arguments on the effect in its help, since an effect alias does not hold effects with type parameters.
- E4405: removes the mention of the name of the effect that a group or background provides, since neither is provided by name.
- W4301, W4102 (new, only in the patch versions before the change): what E4306 and E4109 report after it. The program keeps its meaning. ``using `State[Int]` by name is deprecated``, ``providing `State[Int]` by name is deprecated``, each with the help of its error. For State of std, whatever its type arguments and wherever it is used, both have the note ``= note: a State that a test handler of std requires, like `State[List[String]]` of `TestConsole`, is rewritten together with the handler, from the next minor version (W4103)``: the help of E4306 and E4109 does not apply to such a State, since today the test handler finds it only by name. For Spawn, wherever it is used, W4301 has the note ``= note: the Spawn that `Http.serve` provides to its app is rewritten together with the app, from the next minor version (W5101)``, since an app cannot take the capability of its background before the change. A Spawn of a background that the program opens itself can be rewritten at once, as the help says.
- W4103 (new, only in the patch versions before the change): an item that opens one of the eight test handlers without arguments. ``from the next minor version, `TestConsole` takes its states as arguments``, with ``= help: from the next minor version, write `with out = State([]), err = State([]) { with TestConsole(out:, err:) { ... } }`, and read the state with `out.get()` `` (the form and the capability of each handler). The form cannot be written before that version, so the help says when it applies.
- W5101 (new, only in the patch versions before the change): an fn with `@entry(Http.serve)`. At the fn. ``from the next minor version, the app of `Http.serve` takes the capability of its background``, with ``= help: from the next minor version, write `fn app(request: Request, spawn: use Spawn[{}, { Async, ProcessHost }])`, and start tasks with `spawn.start` `` (with the error of the tasks in place of `{}`) for an fn whose R has Spawn, and ``= help: from the next minor version, write `fn app(request: Request, _spawn: use Spawn[{}, { Async, ProcessHost }])` `` for one whose R has no Spawn, which starts no task. After the change, an fn that takes only the request is E5105.
- An item that opens a test handler without arguments after the change: E4104, as for any handler whose init takes parameters.

## Compatibility

Programs that stop compiling after the change (every change of meaning comes with an error; no program changes meaning silently):

- Every use of an effect with type parameters by name: uses clauses, function types, effect sets written as type arguments, effect aliases, named items that bind it (`with s = State[Int]`), `E.M(...)` through the name, the effect on the right of `by`, and result types whose capability set would be its name (E4306). `use E` of it written as an expression is a compile error from 0.30 already (E4410).
- Every item without a name of such an effect, in a with (including `X by S` where X has type parameters) or a layer (E4109).
- Every use of the eight test handlers (E4104), and every use of StdinLines, StdoutText and StderrText.
- Every app of `Http.serve`, whose type gains the second parameter.

How much is written by name today: emela-lang/emela at `cc70949`, counting the lines that use the effects of std with type parameters by name (uses clauses, aliases, `use` expressions, items without a name), had 37 lines in 6 files of the bundled sources (clock 4, console 3, file_system 10, http 6, process 10, state 4), 4 lines in 2 examples, 45 lines in 14 Emela test programs, 238 lines in 26 Rust test sources, 301 lines in 39 snapshots, and 32 lines in 18 Rust sources of the compiler (mostly diagnostics and their tests). The documentation had none. Uses of user effects with type parameters were not counted. Most of the bundled lines are the test handlers and the uses of `State.run`, which `state-handler` already rewrites.

Release:

- The change lands in one minor version (`feat!`): the one that removes `State.run`, or a later one. It is recorded in `[open.next]`. The warnings are added in the patch versions of the minor version just before it, so that their words "from the next minor version" hold. Those patch versions report W4301, W4102, W4103 and W5101 at the programs above. So every program that E4306, E4109, E4104 of a test handler, or E5105 of an app stops has a warning before. Some of them cannot be rewritten before the change: the States that a test handler requires, whose warnings (W4301, W4102) have a note that refers to W4103, and the Spawn that `Http.serve` provides, whose warning (W4301) has a note that refers to W5101. The new form of the test handlers and of `Http.serve` cannot be offered before, since they keep their names.
- It is not an experimental feature. Function types cross Pomes: a Pome that enabled the rule could call a function of another Pome whose R holds `State[Int]` only by having State by name in its own R, which the rule forbids, and a Pome that did not enable it could pass such a function to one that did. A feature enabled per Pome would make the same function type valid in one Pome and invalid in another.

Open proposals that touch the same ground:

- spec#13 (`request-queue`): `RequestQueue[Q, A]` is used through capabilities in its examples, which this proposal keeps. The alias `sleepers <- State[...]` in its text would be E4306; the state is a named item there.
- spec#36 (`init-provide`): `dyn-handler` (spec#111), which is adopted, replaces it.
- spec#110 (`deprecated-attribute`): it says that `State.run` is removed in 0.31 at the earliest, which agrees with this change. If it is adopted, `@deprecated` on StdinLines, StdoutText and StderrText in the patch versions before gives a warning (W2103) also to a function that only names one of these types.
- spec#123 (`bound-group-earlier-items`): it is about the tasks of `x = Tasks`, which is E4306 here, so it has no subject if this proposal is adopted. Its text says so.
- spec#144 (`http-stream`): its `TestHttpStream` requires `State[TestStreamServer]` by name. Whichever of the two is adopted later gives it the capability as an argument of init, and adds it to W4103 if it has been released.

## Implementation

- `emela-types`: E4306 where an effect is resolved in a uses clause, a function type, an effect set as a type argument, an alias, a named item `x = E`, the opening of a handler member through the name (an item of a with or a layer, the right of `by`, an expression in an init), and the right of `by`, and where the set of a result type would be the name of an effect with type parameters. E4109 where the items of a with (including `X by S`) and a layer are collected (`body/items.rs`, `decl/layer.rs`). The inference of type arguments from the R of the body, the two E4107 rules, and the comparison of type arguments in `keep_last` and E4102 go away.
- `emela-core`: the keys of the evidence table, through which a call by name finds its handler, no longer meet type arguments, so their approximations (function types without E and R, undetermined variables as `_`, in `tag_key` and `key_ty`) are no longer needed there. `tag_key`, `key_ty` and `effect_id` also find the IR `EffectDef` of capabilities, handlers and labels, which keep their type arguments (`State[fn() -> () uses { ... }]`, `Tasks[E, R]`); that use does not change.
- `std`: the eight test handlers and their doc comments; the removal of StdinLines, StdoutText and StderrText; `serve` and `launch` in `std/http.emel`, with `use Spawn[F, { Async, ProcessHost }]` as the second parameter of the app (the JS side, `$serve` of the runtime and `serve.mjs`, runs the launch of the entry and does not see the type of the app, so it does not change); `std/state.emel` loses the advice to wrap states in different types; every use by name in the bundled sources (the counts above).
- The patch versions before: W4301 and W4102 at the places above, W4103 and W5101. The help of E4301 for a named item of an effect with type parameters is shortened in them, and the helps of E4301 and W4003 in a handler and the help and the quick fixes of E4410 do not use such an effect by name, as Diagnostics says. Except for a result type, whether to report the warnings, and with which note, is decided from the names that are resolved, without type arguments: the effect that a name refers to, the effects that an item provides, and, for W5101, `@entry(Http.serve)` on the fn.
- `emela-driver` (`ide/complete.rs`, which the language server calls): completion leaves out effects with type parameters right after `uses` (except in a type or an enum declaration), inside its braces, in effect sets, right after `with` (for the X of `X by S`, and together with the handlers that implement one), and right after `by` (for the underlying effect of X, while keeping built-in handlers of the same name). After `.` in an item of a with or a layer or on the right of `by`, it leaves out the members of an effect with type parameters. Right after `use` it keeps them; today `use` and `uses` share one case there.
- No prototype of the rules themselves. What was checked with `0.30.0-dev+1c608f0d` (and earlier with `0.29.2+cc70949` on js and wasm): the Motivation `twice` with `with State(0)` returns `(22, 0)` for `S = Int` and `(2, "aa")` for `S = String` on js; the replacements type-check today (`twice` with `with count = State(0)`, the test handler form `TestConsole(out:, err:)`, `with Hits by State(0)`, a launcher standing in for `Http.serve` whose app takes `use Spawn[F, { Async, ProcessHost }]` and opens `Process()` in a task, handlers that keep a capability in a field, a layer `App(users: use Repo[Int, String])`, and `fn peek() { with x = Blank { x.get() } }`), and `with Hits by State[Int]` (without parentheses) resolves to the effect `State[Int]`. With `0.30.0-dev+778287a` on js, `with Hits by count` for a capability `count` of State runs, and so do the two forms of a `dyn handler` that replace a State used by name: one that takes `n: use State[Int]` as a parameter, and one that opens `with n = State(10)` around its `provide`. The hidden-set `State.run` example and the other test handler replacements ran on js and wasm with `0.29.2+cc70949`. The order of `[dyn.with]` was checked with `0.30.0-dev+85a1898f` on js: the tasks of a group or a background end before the release of a named item before it that they use, for a handler, a handler member and an item `x = E`.

## Alternatives

- **Tell effects apart by name alone** (all States one effect, with the type arguments of the uses in one set unified). It decides #35 and spec#52, but keeps providing by name: `twice` with an f that uses `State[String]` is then a type error inside `State.run`, and a with over a hidden set takes calls whose type arguments it cannot know, which needs a further rule (an item without a name cannot provide over a hidden set that may contain the effect). This proposal removes the case instead of ruling on it.
- **Keep telling effects apart by type arguments, and make the keys exact** (`[open.list]` #35). This removes the approximations, but `twice` still means two things: the problem of Motivation is the rule, not its implementation.
- **Allow `X by S` in a layer, or allow `X by c` when X has type parameters.** `X by c` where X has type parameters (`State[Int] by c`, `Queue[Node] by q`) would still provide X by name, bringing back the generic-function collision and identity approximations of Motivation. For layers, a layer can take capabilities as parameters (`layer-parameters`), so the state is opened outside and passed in; nothing needs labels or `X by S` there.
- **Leave out W4301 and W4102 for the States that a test handler requires, and W4301 for Spawn in an fn with `@entry(Http.serve)`**, since they cannot be rewritten before the change. A test then has one warning (W4103) instead of up to three, and an app one (W5101). Telling such a State from another one takes its type arguments, which an item `State([])` has only after inference, and a search through the withs around it, for warnings that exist only in the patch versions before the change; and a warning left out by mistake is a program that stops compiling without one. In an app, that program is one that opens a `Task.Background` of its own and uses its Spawn by name (checked on `0.30.0-dev+2cbae3ed`: such an app compiles today). Without W4301 at that use, naming the item, as W4102 says, and leaving the use would send its tasks to the background of `serve` without a diagnostic (checked on js with two nested `Task.Background` items). The notes tell the same without the analysis.
- **Labels for the built-in effects** (E4201 today), so that Queue or two Spawns can be provided by name side by side. Tasks, Spawn, Generator and Yield have set type parameters or operations with type parameters, which the rule that a label writes concrete types does not cover, and all of them are given as capabilities; lifting E4201 for Queue alone is a change of its own (`remove-labels`).
- **Two adapters for `Http.serve`** (one whose app takes a background, one without), or **no background** for an app that starts no task. One adapter keeps `@entry(Http.serve)` the only form, and `_spawn` costs one parameter.
- **Test handlers that are given their states in the same with** (`with out = State([]), TestConsole(out:)`): this needs the arguments of an item to see the named items before it, which `[effect.with]` does not allow. **Test handlers that keep their state themselves** (a `State` around the `provide` of a `dyn handler`, spec#111) and read it through an effect of their own, or **labels** (`effect ConsoleLines of State[List[String]]`): both are compatible with this proposal and can be added later.
- **Keep StdinLines, StdoutText and StderrText.** They exist only to tell States apart by type, which this proposal makes unnecessary; keeping them would make every test write `State(StdoutText(text: ""))`.

## Prior art

- Lexically scoped handlers with capabilities (Effekt, "Effects as Capabilities", Brachthäuser et al., 2020): a call reaches the handler whose capability it was given, so a handler cannot take a call by accident. This proposal makes that the only path for effects whose identity depends on type arguments, and keeps providing by name for the others.
- Row types with at most one field per label (Gaster and Jones, "A Polymorphic Type System for Extensible Records and Variants", 1996), and scoped labels (Leijen, "Extensible records with scoped labels", 2005; used for effect rows in Koka): both keep the identity of an effect in a row by name and settle what happens when two instances meet. Here two instances never meet in a row, since an effect with type parameters is not an element of it.

## Open questions

## Decision

Approved by Allianaab2m.

Allianaab2m:

A call through the name of an effect reaches the innermost handler of that name, so for an effect with type parameters the meaning of a generic function changes with its type arguments (`twice[S]` at `S = Int`). A capability refers to its own handler and a label has no type parameters, so using such effects only through them removes the case instead of ruling on it. Making the comparison of type arguments exact was rejected: the problem is the rule, not its implementation. The cost is accepted: a state is always opened as a named item, and the app of `Http.serve` always takes the capability of its background.
