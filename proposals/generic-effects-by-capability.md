---
title: Effects with type parameters only through capabilities
authors: [somnicattus]
status: draft
issue: emela-lang/spec#52
touches: [module.resolution, effect.decl, effect.use, effect.with, effect.handler, effect.layer, effect.escape, effect.state, effect.label, type.fn, type.rules, task.group, task.background, ext.decl, grammar.expr, lib.layers, lib.http-service, api.std.state, api.std.console, api.std.process, api.std.clock, api.std.task, api.std.http, api.std.file-system, api.std.platform, api.test-handlers, lsp.completion, lsp.inlay-hint, target.wasm.output, diag.list, open.list, open.next]
requires: [state-handler]
related: [generic-handler, named-item-not-by-name, capability-identity, background-never-closes, http-service, task]
---

# Effects with type parameters only through capabilities

## Summary

- An effect with type parameters (State, TaskGroup, Spawn, Deferred and Queue of std, and an effect declared as `effect Repo[K, V]`) is used only through capabilities and labels. Its capability is made by a named item (`with count = State(0)`) and passed as a value (`c: use State[Int]`). A label fixes its type arguments and is used by name (`effect Hits of State[Int]`).
- Its name is not an element of any R. Writing it in a uses clause, in the R of a function type or in an effect set written as a type argument, declaring an effect alias of it, opening a handler member through its name, writing it on the right of `by`, and a result type in which a capability set would be its name are compile errors (E4306). An item without a name that would provide it by name, in a with or in a layer, is a compile error (E4109), and so is a `default` label of it (E4206).
- A task cannot use the capability of its own group or background: the exception of `[task.group]` is removed (E4405). A task that needs more tasks asks the body that started it, for example through a Queue, or opens a group of its own.
- The test handlers of std take the capabilities of their states as arguments of init (`TestConsole(out:, err:)`), and the app of `Http.serve` takes the capability of the background of its launch as its second parameter.

```emel
fn twice[R](f: fn() -> () uses { R }) -> Int uses { R } {
  with count = State(0) {
    f()
    count.update(|n| n + 1)
    f()
    count.update(|n| n + 1)
    count.get()
  }
}
```

`twice` returns 2 for every f. An f that changes a state of the caller captures its capability (`twice(|| total.update(|n| n + 10))`), so its R holds that capability, which the with of `count` does not provide.

This decides `[open.list]` #35, and spec#52 (two `Spawn`s whose set type arguments differ) by making both of its items compile errors. It requires `state-handler` (spec#54), which adds the named item `with count = State(0)`, and lands in the minor version that removes `State.run` or a later one, since the signature of `State.run` uses State by name.

## Motivation

**The meaning of a generic function changes with its type arguments.** This function means to count the calls of f:

```emel
import Std.State
import Std.State.{State}

fn twice[S](f: fn() -> () fails {} uses { State[S] }) -> Int uses { State[S] } {
  (_, calls) = State.run(0, || {
    count <- State[Int]
    f()
    count.update(|n| n + 1)
    f()
    count.update(|n| n + 1)
  })
  calls
}
```

With `S = String` and an f that appends to the state, `twice` returns 2 and the outer state is appended to twice. With `S = Int` and an f that adds 10, it returns 22, and the outer state is not changed: the calls of f reach the state of `State.run`, because `State[S]` is `State[Int]` there. Checked with `0.29.2+cc70949` on js and wasm. The type of `twice` says nothing of this; its meaning depends on a type argument that it treats as unknown.

The same happens through a hidden set. In `fn run[R](f: fn() -> () uses { R }) -> Int uses { R }`, whose body calls `f()` inside `State.run(0, ...)`, an f that uses `State[Int]` reaches the inner state and one that uses `State[String]` reaches the outer one (checked as above).

The cause is that a call through the name of an effect reaches the innermost handler that provides that name (`[effect.use]`). For an effect without type parameters the name says which effect the call wants, and the with that provides it is the one the program chose. For an effect with type parameters, the type arguments that would tell two uses apart are often unknown where the with is written: a type parameter, or a hidden set. Treating all States as one effect does not help either: the calls of an f that uses `State[String]` would then meet `count` in the body of `State.run`, which is a type error inside `twice`, and a with over a hidden set would take calls whose type arguments it cannot know. A capability refers to its own handler, and a label has no type parameters, so neither needs the type arguments to find the handler.

**The rules and the implementation approximate the identity.** Telling effects apart by type arguments needs them to be known where effects are compared, and they often are not:

- `[open.list]` #35: when a set holds two instances of an effect whose type arguments are not determined yet, the type checker compares against the first that unifies, and the key that finds a handler at run time leaves out the E and R of function types and makes undetermined type variables one key.
- `[effect.with]` has two E4107 rules for the cases where the choice cannot be decided: two effects of the body fit one item, and an item may override another.
- spec#52: two `Task.Background` items whose `Spawn` differ only in set type arguments. `[task.background]` satisfies a requirement with ⊆, so both may satisfy it, and nothing decides which; the type checker uses one item and the generated code the other. emela-lang/emela#1176 (an item whose type arguments are not determined meets the requirement of another item on its own effect) and #1177 (two effects whose type arguments differ only in the uses of a function type) come from the same comparisons. emela-lang/emela#1178 (TaskGroup used by name in a task of a named group reaches that group, not the outer group without a name) comes from providing TaskGroup by name.

**Test handlers share their state with the code under test.** TestConsole requires `State[List[String]]` by name, so code under test that keeps a `State[List[String]]` of its own appends to the same list. `print_error_line` drops its line, since there is one state. A test that uses two test handlers provides two States by name, and only their type arguments keep them apart.

**The exception of `[task.group]` makes the rules about a group depend on how a type is written.** `[task.group]` lets the R of a task contain the capability of its own group, so that a task can start siblings. Three things follow from it, checked with `0.29.2+cc70949`:

- The implementation admits the capability by putting it into the R of the group or background itself, so the exception holds only where that R is inferred. A function that takes a background as `use Spawn[{}, {}]` cannot be given `bg` once a task of `bg` uses `bg`: `with bg = Task.Background(...) { pin(bg); bg.start(|| bg.start(|| ())) }` is E4301 at `pin(bg)` (``expected `uses {}`, found `uses { bg }` ``). The text of the exception reads as admitting the capability without putting it in the R; that reading would accept this program.
- Under that reading, the rule has to know which group the receiver of `start` is. A value can hold two groups (`pick = if c { outer } else { inner }`, and `[outer, inner]`, both accepted), so a rule that lets the R of f contain the capabilities of the receiver lets a task of the outer group, started through `pick`, use the inner group, which ends first. Keeping the exception sound needs a rule that names the receiver exactly, which neither the text nor the implementation has.
- `[task.group]` says that a task that captures a Task of its own group has the group in its R, which the R of the group cannot contain. With the exception, the implementation accepts that task (`a = tasks.start(|| 1); b = tasks.start(|| a.join() + 1); b.join()` returns 2 on js and wasm), so that sentence does not hold.

Without the exception, all three are decided by the rule that already exists: a capability made by a with cannot be in the R of the group, which is fixed outside the with (`[effect.escape]`). A task that wants a sibling asks the body, which holds the capability. This was checked with a build of `0.29.2+cc70949` that removes the exception (`item <= i` made `item < i` in `check_task_items`, `body/errors.rs`): the task that starts a sibling through `bg` is E4405 with or without `pin`, and so is the task that joins a Task of its own group. A value that holds two groups is still accepted, and needs no rule, since no task of either group can use it. A crawler whose tasks ask the body through a Queue (below) is accepted unchanged.

What the specification allows today:

- To keep a function's own state apart from the states it is given, wrap it in a type of its own (`State[Calls]`), or declare a label. Neither stops a caller from instantiating a type parameter so that the two meet.
- With `state-handler`, open the state as a named item, which provides nothing by name. `twice` written that way counts correctly, but `twice` written with `State.run`, or with an item `State(0)` without a name, still compiles, and nothing points at it.

## Proposal

### Syntax

No new syntax. The grammar keeps accepting an effect with type arguments on the right of `by` and in a uses clause; the rules below make them compile errors.

### Meaning

The rule:

- An effect with type parameters is used only through capabilities and labels. This holds for the effects of std with type parameters (State, and the built-in effects TaskGroup, Spawn, Deferred and Queue) as for the effects that users declare. An effect without type parameters is not affected.
- Its name is not an element of any R. These are compile errors (E4306), at the name (at the result type for the last):
  - a uses clause, the R of a function type, or an effect set written as a type argument that writes it (`uses { State[Int] }`, `Handler[{}, { State[Int] }]`, `use TaskGroup[{}, { State[Int] }]`);
  - an effect alias of it (`st <- State[Int]`);
  - opening a handler member through its name (`E.M(arguments)` as an item of a with or a layer, on the right of `by`, or as an expression in an init); `L.M(arguments)` through a label and `c.M(arguments)` through a capability stay;
  - the right of `by` written as the effect (`Users by Repo[Int, String]`, with `effect Users of Repo[Int, String]`). A built-in handler with the name of its effect is the handler there (`[module.resolution]`), so `Hits by State[Int]` names the handler State without the argument of its init, which is E4104 already; `[module.resolution]` and `[effect.label]` say so with that example, in place of `L by Queue` (Queue cannot have labels, E4201). `[effect.label]` lists what the right of `by` can then be: a handler, an item that opens a handler member through an effect without type parameters, a capability or a label (`Hits by CounterPool.Counter()`, `Hits by pool.Counter()`), or another label of the same effect.
  - a result type of a function with a capability type of it, or a capability-bound type of it (`Task[A]` of TaskGroup), in it, when no parameter has a capability of it: written in the result type (`fn f() -> Task[Int]`), inside another type there (`Option[use State[Int]]`, `fn() -> use State[Int]`), or as the hidden set of a field of a declaration named there (`-> Counter` with `type Counter(st: use State[Int])`). `[type.rules]` makes such a set the name of the effect, which would put the name into R. Checked on `0.29.2+cc70949`: a caller with `uses { Async }` of each of these, and of a function returning `BoxTask` with `type BoxTask(t: Task[Int])`, is E4301 (``effect `State[Int]` is not declared in `uses` ``, and `TaskGroup` in place of `State[Int]` for the tasks). E4306 is at the result type. The text of `[type.rules]` said "written in the result type" and did not name the types inside other types and the hidden sets of fields; it now names them, as the implementation treats them for every effect (a field `use Db` of an effect without type parameters gets the name `Db` too, checked as above).
- A `use` expression of such an effect (`use State[Int]` written as an expression) is not added to the list: from 0.30 `use E` written as an expression is a compile error for every effect (`[effect.use]`), and this change comes no earlier, since `State.run` is removed in a minor version after the one that adds the built-in handler State, which is 0.30 at the earliest. Before that, W4401 reports it, and W4301 is not added.
- An item without a name that would provide it by name is a compile error (E4109), at the item. This covers a handler or a built-in handler (`with State(0)`, `with Task.Group`), a handler that implements several effects when one of them has type parameters, an item that opens a handler member whose effects(M) include one, a label item `L` whose underlying effect has type parameters, and every item of a layer, since a layer has no named items.
- A label of such an effect cannot be declared `default` (E4206), since no item provides its underlying effect by name.

What stays:

- `use E[T]` as the type of a parameter, a field, a binding or a type argument (`fn bump(c: use State[Int])`), with the rules of `[effect.use]` and `[type.rules]` on capabilities.
- Named items: `with x = State(0)`, `with tasks = Task.Group`, `with bg = Task.Background(on_failure: ...)`, `with x = c.M(arguments)` through a capability, and `with x = L by H`.
- Labels: `effect Hits of State[Int]`, `with Hits by State(0)`, and `hits <- Hits`. A label has no type parameters, so it is used by name as any effect without them is.
- A handler that implements an effect with type parameters (`handler Memory[S](value: S): State[S]`). It is opened as a named item or on the right of `by`.

Consequences in each section:

- `[effect.with]`: the type arguments of an item are inferred from the arguments of init, from how x is used for `x = Item`, and from the underlying effect of a label on the right of `by`. An item without a name never provides an effect with type parameters, so the inference from the R of the body and the two E4107 rules for undecidable choices go away. A type argument left undetermined is generalized or is E4107 as today (`fn peek() { with x = Blank { x.get() } }`, with `handler Blank[S]: State[S]`, is `∀ S. fn() -> S`).
- `[effect.layer]`: a layer that needs such an effect takes its capability as a parameter and passes it to its items (`layer App(users: use Repo[Int, String]) { RepoDirectory(users:) }`). E4102 no longer needs to compare type arguments.
- `[effect.handler]`: a handler that uses such an effect takes its capability as an argument of init and keeps it in a field. Calling it through `self` does not make the effect a requirement of the handler. The example of a suspend fn that continues after resume (RemoteLog) takes `spawn: use Spawn[{}, { Async }]`. A capability-bound type of E returned by an operation records the name E only when the operation is called through the name of an effect without type parameters.
- `[effect.escape]`: the example of a function that provides E by name to an argument becomes `f` of `run[R](f: fn() -> () uses { Logger, R })`, since `State.run` is removed in this minor version or before, and Spawn is no longer provided by name.
- `[effect.state]`: two states of the same type are two named items, or two labels of State. The wrapper types (`State[Hits]`, `State[Misses]`) no longer tell states apart, since they cannot be used by name. The description of `State.run` is removed, since it is removed in this minor version or before.
- `[type.rules]`: the elements of R are effects without type parameters, labels, capabilities and host kinds; the result type above is E4306, and the rule on the set of a result type names the sets inside other types and in fields of a declaration named there; the name of E recorded by an operation called through the name is that of an effect without type parameters.
- `[target.wasm.output]`: "the tasks started with Spawn" becomes "the tasks the fn started".
- `[lsp.completion]`: right after `uses`, inside its braces and in an effect set written as a type argument, effects with type parameters are not offered. Right after `use`, which begins a capability type, they are.
- `[ext.decl]`: the example of reachability, which relied on effects with different type arguments being different effects, is restated with capabilities: calling `put` through a capability of `Store[String]` does not make the `put` of a handler for `Store[Int]` reachable.

### Tasks

- `[task.group]`: a group is opened as a named item. The type of its capability writes its type arguments (`use TaskGroup[E, R]`, E4008). The exception that let the R of a task contain the capability of its own group is removed: the R of the group is fixed outside the with, and the capability is made by the with, so a task that uses it is E4405 by `[effect.escape]` as it stands. The sentence that a task capturing a Task of its own group is rejected then holds.
- A task that needs more tasks asks the body, which started it. The specification shows the form with a Queue: each task sends `Found(page)` for each page it finds and `Done` when it ends, and the body starts a task for each `Found` and counts the tasks that have not sent `Done`:

```emel
with jobs = Queue(capacity: 100), tasks = Task.Group {
  fn serve(pending: Int) -> () fails QueueClosed {
    if pending == 0 {
      ()
    } else {
      jobs.take() match {
        Found(page) -> {
          _ = tasks.start(|| visit(page, jobs))
          serve(pending + 1)
        }
        Done -> serve(pending - 1)
      }
    }
  }
  _ = tasks.start(|| visit(home, jobs))
  serve(1)
}
```

- A failure of a task still reaches the body: it is delivered at the next suspension point of the body (the `take`), and the with ends with it (`[task.group]`). Checked with a crawler of this form on `0.29.2+cc70949`, js and wasm: depth 2 visits 7 pages, and a `fail Boom` in page 13 at depth 3 leaves the with, where an escape of the caller catches it. The tasks do not use their group, so the same program is accepted unchanged by the build that removes the exception.
- A task MAY open a group of its own inside it, and start tasks there; it then waits for them before it ends.
- `[task.background]`: the same rules. A background is opened as a named item, the type of its capability is `use Spawn[E, R]`, and a task cannot use its own background. `on_failure` is an argument of init, evaluated outside the with, so it cannot use it either. The rules on starts after the body has ended, while the release waits, stay as they are: a background does not close, and a start on it is never a defect. One path reaches such a start today: a handler that keeps the capability of the background in a field, and calls `start` in the implementation of a suspend fn after it has called resume, runs that call when its caller next suspends, which can be in the release (checked on `0.29.2+cc70949`: the task is started after the last line of the body, and the release waits for it). That path uses the handler after its with has released it, a soundness problem of its own that does not depend on this proposal, so `[task.background]` does not describe it; keeping the rules keeps a start through it defined until that problem is settled.
- No helper for the form above is added to std now. The body writes the counting itself; a helper can be added later without changing the rules.

### State

`State.run` is removed by the minor version after the one that adds the built-in handler State (`state-handler`); this change lands in that minor version or a later one. Its signature (`body: fn() -> A fails E uses { State[S], R }`) uses State by name, so it could not stay. The migration that `state-handler` gives for it (`with st = State(0) { a = e; n = st.get(); ... }`, with the capability passed to the code that used State by name) is a named item, so it keeps working after this change.

### Test handlers

The seven test handlers of std take the capability of each of their states as an argument of init and keep it in a field. They no longer require State. The types that exist only to tell States apart by type (StdinLines, StdoutText and StderrText) are removed; TestFiles and TestServer, which have more than one field, stay.

| Handler | Before | After |
|---|---|---|
| TestConsole | requires `State[List[String]]`, drops `print_error_line` | `TestConsole(out: use State[List[String]], err: use State[List[String]])`: `print_line` appends to out, `print_error_line` to err |
| TestClock | requires `State[Instant]` | `TestClock(now: use State[Instant])` |
| TestStdin | requires `State[StdinLines]` | `TestStdin(lines: use State[List[String]])` |
| TestStdout | requires `State[StdoutText]` | `TestStdout(out: use State[String])` |
| TestStderr | requires `State[StderrText]` | `TestStderr(err: use State[String])` |
| TestFileSystem | requires `State[TestFiles]` | `TestFileSystem(files: use State[TestFiles])` |
| TestHttp | requires `State[TestServer]` | `TestHttp(server: use State[TestServer])` |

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

Their behavior does not change otherwise: TestClock keeps its virtual time in the state it is given, and the rules of `[api.std.file-system]` and `[api.std.http]` hold for the states of TestFileSystem and TestHttp. The handlers keep their names: the new form cannot be offered under the old names before the change, and the rule of `[lib.layers]` names test handlers with the prefix `Test`.

spec#39 (`std-command`) adds TestCommand, which requires `State[CommandScript]` by name. Whichever of the two proposals is adopted later gives it the same form (`TestCommand(script: use State[CommandScript])`).

### Http.serve

`serve` opens a `Task.Background` for each request, as today, and passes its capability to the app as the second parameter, instead of providing Spawn by name:

```text
serve[E, F](app: fn(Request, use Spawn[F, { Async, ProcessHost }]) -> Response fails E uses { Async, ProcessHost }, incoming: Incoming) -> Outgoing uses { Async, ProcessHost }
```

The R of the background becomes `{ Async, ProcessHost }` (today `serve` provides Spawn with `{ Async }`): `serve` provides ProcessHost to the app (`[lib.http-service]`), so `with Process { ... }` can be written in the app, and its tasks get the same. The type of every app changes in this proposal anyway; adding ProcessHost later would change it again. Checked on `0.29.2+cc70949`, js and wasm, with a launcher written in Emela standing in for `serve`: a task started through `use Spawn[{}, { Async, ProcessHost }]` opens `Process` and writes to standard output. The set is written as it is, also by an app that starts no task: the type of the app is unified with the type that `serve` takes, so an app whose second parameter has another type (`use Spawn[{}, {}]`, `use Spawn[{}, { Async }]`) does not fit `serve`. Checked as above: such a fn passed to the launcher is E4301 at the call. Under `@entry(Http.serve)` the checker reports an error inside the entry adapter as E5105 at the annotation (`` `app` does not fit `Http.serve` ``; checked on `0.29.2+cc70949` with an app that takes an extra parameter), so `[lib.http-service]` gives E5105.

An app that starts no task names the parameter `_spawn` (`fn app(request: Request, _spawn: use Spawn[{}, { Async, ProcessHost }]) -> Response`), since a parameter of a fn is a name and `_` cannot be written there (E1101). When the app returns, the response is handed to the host at once, and the launch ends when the release of the background ends, after the tasks the app started. A task cannot start further tasks in that background (`[task.background]`); it opens one of its own when it needs to. The row of `serve` in `[api.std.http]` also gets the ProcessHost that `[lib.http-service]` already says `serve` provides.

The patch versions before the change report every fn with `@entry(Http.serve)` (W5101), since the app of every service changes type, whether or not it starts tasks. The help tells the form from the next minor version, which cannot be written before it.

### Typing rules

- An R holds effects without type parameters, labels, capabilities, host effects and host kinds, External, and set type parameters. An effect with type parameters is not one of its elements; it appears only in the type of a capability (`use E[T]`) and in the underlying effect of a label. Two names in an R are the same effect when they name the same declaration.
- A capability type or a capability-bound type of an effect with type parameters, in the result type of a function (also inside another type there, or in a field of a declaration named there), takes its set from the parameters; when no parameter has one, the signature is E4306, instead of the name of the effect.
- provides(H) of an item without a name contains no effect with type parameters (E4109 otherwise). The removal of the provided effects from the R of the body (`with H { e }` in `[type.rules]`) therefore never needs to unify type arguments.
- The R of a group or a background is fixed outside its with, and its capability is made by the with. A task whose R contains that capability is E4405, with no exception.

## Diagnostics

- [ ] E4306 (new): the name of an effect with type parameters where only a capability or a label can stand: a uses clause, the R of a function type or an effect set written as a type argument, an effect alias, the opening of a handler member through the name (as an item of a with or a layer, on the right of `by`, or in an init), the right of `by`, or a result type of a function in which a capability set would be the name. At the name (at the result type for the last). Where the name itself stands in these places, it is reported in place of E4008 when the type arguments are left out (`uses { State }`, `Users by Repo` and `st <- State` are E4008 today; checked on `0.29.2+cc70949`, where an alias is checked only when it is used), since writing them would not make it valid. A capability type without them (`use State`), also in a result type, stays E4008. ``effect `State` has type parameters, so it cannot be used by name``, with ``= help: take a capability, like `c: use State[Int]`, or declare a label, like `effect Hits of State[Int]` ``. For a built-in effect (TaskGroup, Spawn, Deferred, Queue), which cannot have labels (E4201), the help is ``= help: take a capability, like `tasks: use TaskGroup[E, R]` ``.
- [ ] E4109 (new): an item without a name provides an effect with type parameters by name. At the item. ``item `State(0)` would provide `State[Int]` by name``, with ``= help: name the item, like `count = State(0)`, and pass `count` to what uses it`` for a handler or a handler member in a with, ``= help: use the label by name instead, like `hits <- Hits` `` for a label item `L` (a label item cannot be named, E4105), and ``= help: take the capability as a parameter of the layer`` in a layer.
- [ ] E4206 (new): a label of an effect with type parameters is declared `default`. At `default`. ``label `Hits` of `State[Int]` cannot be `default` ``, with ``= help: remove `default`, and plug a handler into the label with `by` ``.
- [ ] E4405: when the capability is the group or the background whose task has it in its R, the message is ``a task cannot use its own group `tasks` `` (``its own background `bg` ``), with ``= help: ask the body to start the task, for example through a `Queue`, or open a group inside the task`` (``a background inside the task`` for a background) when the task uses the capability itself (starts a task through it, passes it to a function or captures it), and ``= help: join it in the body, which started both tasks`` when the task uses only a Task of its own group, which records the capability.
- [ ] E4105: for an item `x = L` whose underlying effect has type parameters, where `L` cannot be listed without a name either (E4109), the help is ``= help: remove the item, and write `hits <- Hits` in the body``. An item `x = L by P` where P is an effect with type parameters (`x = Users by Repo[Int, String]`) is E4306 at P, not E4105: the help of E4105 would lead to `Users by Repo[Int, String]` without a name, which is E4306 too.
- [ ] W4401: in the patch versions before the change, the help for an effect with type parameters does not name an effect alias (which W4301 would report), and is that of E4306; the language server offers no quick fix for it, since both quick fixes write an effect alias.
- [ ] E4305: the help becomes ``= help: start the rest as a task of a `Task.Background` before calling `resume` ``, since Spawn is no longer provided by name.
- [ ] E4107: the cases "two or more effects of the body fit" and "may override another item" are removed, with their messages.
- [ ] E4102: the sentence on type arguments is removed.
- [ ] E4008: the list of positions becomes `use State` as a type, the head of a handler, and the underlying effect of a label. Where the name of the effect cannot stand, E4306 is reported instead.
- [ ] E4301: the example of the note on a named item becomes `log`, a named item of Logger, since a named group no longer stands beside a group without a name.
- [ ] W4301, W4103, W4203, W4402 (new, only in the patch versions before the change): what E4306, E4109, E4206 and E4405 (a task that uses its own group or background) report after it. The program keeps its meaning. ``using `State[Int]` by name is deprecated``, ``providing `State[Int]` by name is deprecated``, ``a `default` label of `State[Int]` is deprecated``, ``a task using its own group `tasks` is deprecated``, each with the help of its error. W4103 is not reported for an item `State(...)` that provides the State that a test handler of std requires, opened in the same with or in a with inside its body; W4301 is not reported for the uses by name of that State (`State[List[String]]` for TestConsole) in the body of the with that provides it to the test handler, nor for Spawn in an fn with `@entry(Http.serve)`: those uses cannot be rewritten before the change, and W4104 and W5101 report them once.
- [ ] W4104 (new, only in the patch versions before the change): an item that opens one of the seven test handlers without arguments. ``from the next minor version, `TestConsole` takes its states as arguments``, with ``= help: from the next minor version, write `with out = State([]), err = State([]) { with TestConsole(out:, err:) { ... } }` `` (the form of each handler). The form cannot be written before that version, so the help says when it applies.
- [ ] W5101 (new, only in the patch versions before the change): an fn with `@entry(Http.serve)`. At the fn. ``from the next minor version, the app of `Http.serve` takes the capability of its background``, with ``= help: from the next minor version, write `fn app(request: Request, spawn: use Spawn[{}, { Async, ProcessHost }])`, and start tasks with `spawn.start` `` (with the error of the tasks in place of `{}`) for an fn whose R has Spawn, and ``= help: from the next minor version, write `fn app(request: Request, _spawn: use Spawn[{}, { Async, ProcessHost }])` `` for one whose R has no Spawn, which starts no task. After the change, an fn that takes only the request is E5105.
- [ ] An item that opens a test handler without arguments after the change: E4104, as for any handler whose init takes parameters.

The codes avoid those that open proposals claim: E4108 and W4101 (spec#35), W4102 (spec#37), and E4205 and W4202 (spec#17).

## Compatibility

Programs that stop compiling after the change (every change of meaning comes with an error; no program changes meaning silently):

- Every use of an effect with type parameters by name: uses clauses, function types, effect sets written as type arguments, effect aliases, `E.M(...)` through the name, the effect on the right of `by`, and result types whose capability set would be its name (E4306). A `use` expression of it is a compile error from 0.30 already.
- Every item without a name of such an effect, in a with or a layer (E4109), and every `default` label of it (E4206).
- A task that uses its own group or background (E4405). Its replacement is the Queue form above, or a group opened inside the task. One form has no replacement without a change of shape: a handler opened inside a task of a background, which starts more tasks in that background from its release (`StartOnRelease` in the tests of emela-lang/emela). It is written by opening the background inside the task, so the task waits for what it starts.
- Every use of the seven test handlers (E4104), and every use of StdinLines, StdoutText and StderrText.
- Every app of `Http.serve`, whose type gains the second parameter.

How much is written by name today: emela-lang/emela at `cc70949`, counting the lines that use the effects of std with type parameters by name (uses clauses, aliases, `use` expressions, items without a name), has 37 lines in 6 files of the bundled sources (clock 4, console 3, file_system 10, http 6, process 10, state 4), 4 lines in 2 examples, 45 lines in 14 Emela test programs, 238 lines in 26 Rust test sources, 301 lines in 39 snapshots, and 32 lines in 18 Rust sources of the compiler (mostly diagnostics and their tests). The documentation has none. Uses of user effects with type parameters were not counted. Most of the bundled lines are the test handlers and the uses of `State.run`, which `state-handler` already rewrites.

Release:

- The change lands in one minor version (`feat!`): the one that removes `State.run`, or a later one. It is recorded in `[open.next]`. The warnings are added in the patch versions of the minor version just before it, so that their words "from the next minor version" hold. Those patch versions report W4301, W4103, W4203, W4402, W4104 and W5101 at the programs above. Each use is reported once, by the warning whose help names the rewrite, and the uses that cannot be rewritten before the change (the States a test handler requires, Spawn in the app of `Http.serve`) are reported by W4104 and W5101 only. The new form of the test handlers and of `Http.serve` cannot be offered before, since they keep their names.
- It is not an experimental feature. Function types cross Pomes: a Pome that enabled the rule could call a function of another Pome whose R holds `State[Int]` only by having State by name in its own R, which the rule forbids, and a Pome that did not enable it could pass such a function to one that did. A feature enabled per Pome would make the same function type valid in one Pome and invalid in another.

Open proposals that touch the same ground:

- spec#37 (`bind-by-name-provider`): `with x = E` binds the handler that provides E by name. No item provides an effect with type parameters by name after this change, so `x = State[Int]`, `x = TaskGroup[...]` and `x = Deferred[Int]` would be E4306. Its rules for effects without type parameters and for labels are unaffected.
- spec#13 (`request-queue`): `RequestQueue[Q, A]` is used through capabilities in its examples, which this proposal keeps. The alias `sleepers <- State[...]` in its text would be E4306; the state is a named item there.
- spec#36 (`init-provide`): an init that keeps a state around its `provide` opens it as a named item and passes the capability to the handler value; an item without a name there is E4109, as in any with.
- spec#39 (`std-command`): TestCommand, above.
- spec#40 (`block-decorator`): it names `State.run` among the wrappers it flattens, which is removed in the minor version of this change or before.
- spec#17 (`label-no-capability`): a label cannot be a capability type. Labels are used by name here, so the two agree.

## Implementation

- `emela-types`: E4306 where an effect is resolved in a uses clause, a function type, an effect set as a type argument, an alias, the opening of a handler member through the name (an item of a with or a layer, the right of `by`, an expression in an init), and the right of `by`, and where the set of a result type would be the name of an effect with type parameters. E4109 where the items of a with and a layer are collected (`body/items.rs`, `decl/layer.rs`). E4206 at the declaration of a label. The inference of type arguments from the R of the body, the two E4107 rules, and the comparison of type arguments in `keep_last` and E4102 go away. The exception of `[task.group]` is `item <= i` in `check_task_items` (`body/errors.rs`), which lets the R of the tasks of an item hold the capability of that item; with `item < i` the existing E4405 applies, and the message of E4405 gets the case of its own group. `with_own_tag` in `decl/signature.rs`, which adds TaskGroup or Spawn by name to the R of the function that `start` takes, goes away with it.
- `emela-core`: the keys of the evidence table, through which a call by name finds its handler, no longer meet type arguments, so their approximations (function types without E and R, undetermined variables as `_`, in `tag_key` and `key_ty`) are no longer needed there. `tag_key`, `key_ty` and `effect_id` also find the IR `EffectDef` of capabilities, handlers and labels, which keep their type arguments (`State[fn() -> () uses { ... }]`, `TaskGroup[E, R]`); that use does not change. In `StartCall::apply` (`lower/fiber.rs`), the `Expr::Provide` that adds `{ TaskGroup: c }` to the table of a task goes away; the wrapping of the task function for the runtime stays.
- `std`: the seven test handlers and their doc comments; the removal of StdinLines, StdoutText and StderrText; `serve` and `launch` in `std/http.emel`, with `use Spawn[F, { Async, ProcessHost }]` as the second parameter of the app (the JS side, `$serve` of the runtime and `serve.mjs`, runs the launch of the entry and does not see the type of the app, so it does not change); `std/state.emel` loses the advice to wrap states in different types; every use by name in the bundled sources (the counts above).
- The patch versions before: W4301, W4103, W4203, W4402 at the places above, W4104 and W5101, and the cases where W4103 and W4301 are left to W4104 and W5101.
- `emela-driver` (`ide/complete.rs`, which the language server calls): completion leaves out effects with type parameters right after `uses`, inside its braces and in effect sets. Right after `use` it keeps them; today `use` and `uses` share one case there.
- No prototype of the rules themselves. What was checked with `0.29.2+cc70949`, on js and wasm: the replacements run today (the test handlers written as user code with `TestConsole(out:, err:)` and the other six forms, `use` expressions standing in for named states; a launcher written in Emela, standing in for `Http.serve`, that passes `use Spawn[F, { Async }]` to its app, and one whose tasks get `{ Async, ProcessHost }`; handlers that keep a capability in a field; a layer that takes a capability as a parameter; the Queue crawler; the examples of the specification, with `State.run` standing in for the built-in handler State, which `state-handler` adds). The removal of the exception of `[task.group]` was checked with a temporary build (`item < i` in `check_task_items`): the programs of Motivation that use their own group or background become E4405, recursive starts written with a local fn become E4405, and the Queue crawler and the examples of the specification are accepted unchanged.

## Alternatives

- **Tell effects apart by name alone** (all States one effect, with the type arguments of the uses in one set unified). It decides #35 and spec#52, but keeps providing by name: `twice` with an f that uses `State[String]` is then a type error inside `State.run`, and a with over a hidden set takes calls whose type arguments it cannot know, which needs a further rule (an item without a name cannot provide over a hidden set that may contain the effect). This proposal removes the case instead of ruling on it.
- **Keep telling effects apart by type arguments, and make the keys exact** (`[open.list]` #35). This removes the approximations, but `twice` still means two things: the problem of Motivation is the rule, not its implementation.
- **Allow label items in a layer** (`layer App { Hits by State(0) }`). A layer can take capabilities as parameters (`layer-parameters`), so the state is opened outside and passed in; nothing needs labels there.
- **Labels for the built-in effects** (E4201 today), so that two Spawns can be provided by name side by side. Not needed: they are given as capabilities.
- **Keep the exception of `[task.group]`, and make it exact** (admit the capability in the R of f only when the receiver of `start` is that one capability, not a value that may hold two groups). It keeps `StartOnRelease` and recursive starts working, but adds a rule about receivers that no other part of the type system has, and still has to settle the Task of its own group. A task that starts siblings through the name of TaskGroup or Spawn was the reason for the exception, and goes away with the rule above.
- **Pass a function that starts tasks** (`spawn: fn(Page) -> ()`) to the task, instead of a Queue. A function that closes over the capability of the group has that capability in its R, so it is the same E4405; a task can only be given ways to ask the body.
- **Two adapters for `Http.serve`** (one whose app takes a background, one without), or **no background** for an app that starts no task. One adapter keeps `@entry(Http.serve)` the only form, and `_spawn` costs one parameter.
- **Test handlers that are given their states in the same with** (`with out = State([]), TestConsole(out:)`): this needs the arguments of an item to see the named items before it, which `[effect.with]` does not allow. **Test handlers that keep their state themselves** (`provide` of spec#36) and read it through an effect of their own, or **labels** (`effect ConsoleLines of State[List[String]]`): both are compatible with this proposal and can be added later.
- **Keep StdinLines, StdoutText and StderrText.** They exist only to tell States apart by type, which this proposal makes unnecessary; keeping them would make every test write `State(StdoutText(text: ""))`.
- **A helper in std for the Queue form** (a function that runs the body's loop of counting and starting). Left for later: the loop is a few lines, and its shape (which messages, how failures are counted) is not settled.

## Prior art

- Lexically scoped handlers with capabilities (Effekt, "Effects as Capabilities", Brachthäuser et al., 2020): a call reaches the handler whose capability it was given, so a handler cannot take a call by accident. This proposal makes that the only path for effects whose identity depends on type arguments, and keeps providing by name for the others.
- Row types with at most one field per label (Gaster and Jones, "A Polymorphic Type System for Extensible Records and Variants", 1996), and scoped labels (Leijen, "Extensible records with scoped labels", 2005; used for effect rows in Koka): both keep the identity of an effect in a row by name and settle what happens when two instances meet. Here two instances never meet in a row, since an effect with type parameters is not an element of it.
- Structured concurrency, where a task scope is closed by its body and its tasks report back to it (Smith, "Notes on structured concurrency", 2018): the Queue form keeps the starting of tasks in the body that owns the group.

## Open questions

## Decision
