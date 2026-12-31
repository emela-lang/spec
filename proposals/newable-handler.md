---
title: Opening a handler many times in one with
authors: [somnicattus]
status: draft
issue:
touches: [glossary.terms, intro.experimental, kw.contextual, module.resolution, grammar.expr, grammar.type, fn.args, error.decl, effect.decl, effect.use, effect.with, effect.handler, effect.dyn-handler, effect.newable (new), effect.layer, effect.escape, effect.state, type.inference, type.rules, type.effect-bound, trait.builtin, ext.boundary, dyn.with, dyn.memory, fmt.space, lsp.hover, lsp.navigation, lsp.completion, lsp.code-action, lsp.semantic-tokens, diag.list]
requires: [dyn-handler, generic-effects-by-capability]
related: [experimental-features, state-handler, capability-identity, capability-type, handler-member]
---

# Opening a handler many times in one with

## Summary

For a handler H without a release, `with x = newable H { ... }` can be written. This with opens no H yet. Each `new x(arguments)` in its body opens one H, and the value of the expression is its capability. The handlers opened live until the end of the with that binds x. Inside that with, their capabilities can be returned from functions and put into data structures; they cannot leave it. It lands as the experimental feature `newable-handler`.

The first use is State: a program can make a number of states that is known only when it runs.

```emel
import Std.State.{State}

fn main() {
  with state = newable State {
    counter = new state(0) # use State[Int]
    label = new state("title") # use State[String]
    counter.update(|n| n + 1)
    label.set("#{label.get()}!")
    _ = dbg((counter.get(), label.get())) # (1, "title!")
  }
}
```

## Motivation

### A State cannot leave the with that opened it

A State is opened only as an item of a with, and lives until the end of that with (`[effect.state]`). Taking its capability out of the with is E4405 (`[effect.escape]`). So the following cannot be written directly. Each was checked to be E4405 with the compiler (main 9bcfd3fb).

- **Returning a function that has a state**: a with whose value is a function that captured its State (`with n = State(0) { || { ... } }`).
- **Adding a State later to a data structure outside**: making a State for each row when the row is added to a list, and putting it into the state that holds the list (`with row = State(1) { rows.set([row]) }`).
- **Using a State opened in the body of a group from a task of the group**: the R of a group is decided outside its with, so it cannot contain a capability made in the body (`[task.group]`).

### A number of tasks known only at run time can be made by an expression, and a number of states cannot

`tasks.start(f)` can be written anywhere in the body of the with of `Tasks()`, any number of times, because the with of the group is responsible for the lifetimes of all its tasks, and not one with for each task. State has nothing that plays the part of the group. Each State needs a with block of its own, and the lifetimes of states are always nested.

### Workarounds and what they cost

| Workaround | Checked | Cost |
|---|---|---|
| Make a task for each State, which keeps its with open by waiting | Works | One task for each State, and a Queue for the requests and one for the replies. Reading and writing become operations that wait, so an Immediate function cannot use them |
| Open one `State[Map[Int, S]]` outside, and look a state up by a number | Works | A number is not a reference to a state, so the content stays in the table when the number is no longer used, and the program decides when to remove it. Each type of content needs a table |
| Nest the withs by recursion, and collect the states opened in a list | Works | The code that uses the states goes into the innermost call. A state cannot be added later, and one in the middle cannot be given up alone |

The first one was named in the discussion of emela-lang/spec#108 as a way to keep the state of a part of a screen until the part goes away, with the remark that it costs a task for each part that has a state.

**That this workaround works is the reason for this proposal.** A program can already make a number of states that is known only when it runs, refer to them from a data structure and add one later, and do all of this inside a function with `uses {}`. In the program that was checked (main 2c0b9427, JS and WASM), a function starts a task that opens `State(initial)` and answers requests, and returns the number that names the state. So the current rules do not keep such states out of programs. They only make each one cost a task and operations that wait, and leave it to the program to bring each request to the right task. A state that is no longer used stays, with its task, until the program tells the task to stop or the group ends. This proposal gives such states a direct form: one with still decides how long they live and what is in R. It also makes possible something that the workaround does not: a cycle of references ("Cycles").

The cost was measured in the same discussion, for a screen of 1000 rows with a state each: 103.6 ms to create it and a heap of 50.6 MiB with a task for each row, and 73.7 ms and 31.7 MiB with the states as plain values.

In that workaround the task has two roles. It keeps the State alive, by waiting inside the with that opened it, and it cleans up when the part goes away: interrupting the task unwinds it, which runs the releases of the withs it has open (`[task.interrupt]`), for example to stop following a change or to remove an event listener. This proposal takes over only the first role. A State no longer needs a task to stay alive, so the number of tasks follows from what has to wait or to be cleaned up, and not from the number of states. What has to be cleaned up still needs a with that ends at the right time, and so a task that is interrupted, or what emela-lang/spec#11 asks for.

### It is not only State

The same holds for every handler that has nothing to clean up. A mutable array or hash map written as a handler needs a with for each one made. When a State holds a whole `Array` and `Array.set` replaces an element, each write copies the whole array (measured in "Implementation"), since the cost that `[api.std.array]` promises for `Array.set` does not cover an array held by a State. One State for each element avoids the copy, and needs a number of states that is known only at run time.

emela-lang/spec#11 asks for a way to open and clean up resources whose number is known at run time. This proposal covers only **those that need no cleanup**. Opening the others in the same way needs a decision on when the cleanups that pile up are run; without a cleanup that question does not arise.

### Users cannot write something that follows the changes of a state

A program that runs a computation again only when a value it read has changed (the state of the parts of a screen, results that are kept) makes a number of states known at run time, and keeps the functions that read them in data structures. emela-lang/spec#99 proposes such a mechanism as `Std.Reactive`, and gives as one reason that it cannot be written outside the standard library: a value that changes cannot be kept in a data structure, and neither can a function together with the handlers of the place where it was made.

With this proposal both can be written by users inside one with ("Examples of use"), because a capability made inside the with can be put into a state made in the same with.

### Why a with is needed at all

A State has nothing to clean up: its release does nothing (`[effect.state]`), and when memory is freed cannot be observed (`[dyn.memory]`), so a state that is taken anywhere is never read after it is freed. The with is there **to decide where reads and writes may be removed from R**. When no state made in the with leaves it, its reads and writes cannot be observed from outside, and the function that opens the with stays pure. If a State could be taken out with nothing in R, a function that takes no capability and has an empty R could return a different value at each call, and calling a function with an empty E and an empty R pure (`[type.judgment]`) would mean nothing.

### Relation to earlier decisions

`[open.list]` #21 decided on 2026-10-12 that there is no Ref, and that mutable state is represented by State. This proposal adds no reference that can go anywhere, and does not change that decision.

- The value of `new state(0)` is the same capability of State as today (`use State[S]`). No type or operation that represents mutable state is added. The type that is added, `newable State`, makes states and has none itself.
- The value cannot leave the with where it was made. It is treated much as a value of a capability-bound type (`Task[A]`) is: its type records which capability it came from, and leaving the with of that capability is E4405.
- Reads and writes still go through the effect. They are in R as `{ state }`, and only `with state = newable State` removes them. #21 chose State to keep the principle that side effects are passed as effects (`[intro.pillars]`), and that principle is unchanged.

What changes is where a State can be made, and how many. That a reference to a State is passed around as a value was already decided by `capability-type`.

## Proposal

The syntax and the rules below apply only where the experimental feature `newable-handler` is enabled (`[intro.experimental]`). No other feature is needed: `dyn handler` is not experimental (`[effect.dyn-handler]`).

### Syntax

`...` stands for the current rule (`[grammar.expr]`, `[grammar.type]`).

```ebnf
with_item  = ...
           | lower_name "=" "newable" type_ref
primary    = ...
           | new_expr
new_expr   = "new" cap_path "(" [ args ] ")"
type       = ...
           | "newable" type_ref
```

- `newable` and `new` are contextual keywords.
- `newable` is a keyword only after the `=` of a named item of a with and at the start of a type, when a type name follows it on the same line. It is an identifier everywhere else.
- `new` is a keyword only at the start of a `primary`, when a lower_name or `self` follows it on the same line, so it can be written after an operator (`1 + new state(0).get()`). It is an identifier everywhere else, because the standard library uses it as the name of functions (`Command.new(...)`). The `new` of `fn new by inner.new` is not at the start of a `primary`, so it is a name.
- `newable` followed by a type name on the same line, as an item without a name, on the right of `by` or as an item of a layer, is read as a mistaken `newable H`, and `new` followed by a type name on the same line (`new State(0)`) as a mistaken `new x(...)`. Each is one E1101 ("Diagnostics").
- The name after `newable` is that of a handler. Where a built-in handler has the name of its effect (`[module.resolution]`), `newable State` is the handler, both in an item and in a type. The type is written without `use`, because what follows `use` is an effect, and H is a handler.
- `new x(...)` is not a call of a function. The parentheses cannot be left out, `new x` is not a function value, and `|>` does not pass its left side as an argument of `new x(...)`. To pass it as a function, write `|v| new state(v)`.
- What follows `new` is a name bound by an item `newable H`, or a parameter or a field that received it, and not the name of the handler. `new State(0)` cannot be written, because the name decides the with that the handler lives in.
- `newable H` has no parentheses, because the item makes and runs nothing (`[effect.with]` decides the parentheses of an item in this way). The arguments are written at `new`.
- `newable H` has no type arguments either, in an item or in a type. Each `new` decides them.
- `newable H` cannot be an item without a name (`with newable State { ... }`), the right of `by`, or an item of a layer.
- The arguments of `new x(...)` follow the rules of a call (`[fn.args]`): they can be named (`new state(initial: 0)`), also in the short form (`new state(initial:)`), with the parameter names of H, which the type of x gives. A trailing `..` cannot be written (E2111).

### Meaning

- `with x = newable H { body }` binds x to a capability that opens H. x has no operation of H. It can be opened with `new x(...)`, and passed as a value (as an argument, in a data structure, as the result of a function). The item runs nothing, and leaves nothing to clean up at the end of the with.
- `new x(arguments)` evaluates the arguments, opens one H, and has its capability as the value. Each evaluation opens another handler. When H implements several effects, the type of the value is `use E1 + ... + En`.
- The handlers opened live until the end of the with that binds x, and so do the withs that enclose the `provide` in the setup of H. Neither has anything to clean up, so when they end cannot be observed. When the memory of what is no longer used is freed is unspecified, as today (`[dyn.memory]`).
- When the setup fails, the expression `new x(...)` fails with that error. A defect of the setup comes out of it too.
- The effects that H needs (requires(H)) are provided at the item `with x = newable H`, and not at `new`: by an item without a name of the same with, or by the withs outside, as for any other item (`with FixedClock, x = newable H`). If they were provided at `new`, the handler opened could go on using a handler after the with that provided it has ended.
- The item also decides which handlers satisfy requires(H). x keeps the handlers that provide these effects by name at the item, and every `new x(...)` uses them, also inside a with that provides the same effect again.
- requires(H) contains no effect with type parameters (`generic-effects-by-capability`), so what the item needs does not depend on the type arguments that each `new` decides. That is why this proposal requires that one.
- The order among the items of a with is decided as for an item `x = E` (`[dyn.with]`). `x = newable H` comes after the items without a name of the same with that provide the effects of requires(H), and a `Tasks` or a `Task.Background` whose type arguments contain x comes after it. So in `with x = newable H, tasks = Tasks(), K() { ... }`, where K provides requires(H), the release of K runs after all the tasks of the group have ended.

Adding rows to a list. The R of `total` stays empty.

```emel
import Std.State.{State}

type Row(name: String, count: use State[Int])

fn new_row(state: newable State, name: String) -> Row {
  Row(name:, count: new state(0))
}

fn bump(c: use State[Int]) {
  c.update(|n| n + 1)
}

fn total(names: List[String]) -> Int uses {} {
  with state = newable State {
    rows = new state([])
    List.each(names, |name| {
      row = new_row(state, name)
      rows.set([row, ..rows.get()])
    })
    List.each(rows.get(), |row| bump(row.count))
    List.fold(rows.get(), 0, |acc, row| acc + row.count.get())
  }
}
```

Returning a function that has a state, and using states from tasks. `newable State` is written before the group.

```emel
import Std.State.{State}
import Std.Task.{Tasks}

fn counter(state: newable State) {
  n = new state(0)
  || {
    n.update(|x| x + 1)
    n.get()
  }
}

fn main() {
  with state = newable State, tasks = Tasks() {
    next = counter(state)
    _ = next()
    hits = new state(0)
    a = tasks.start(|| hits.update(|n| n + 1))
    a.join()
    _ = dbg((next(), hits.get())) # (2, 1)
  }
}
```

A handler of a user: a mutable array. It has one State for each element, so `put` does not copy the array. `snapshot`, which takes the content out as an immutable `Array`, copies all of it, and is an operation of its own for that reason.

```emel
import Std.Array
import Std.Array.{Array}
import Std.State.{State}

effect ArrayState[A] {
  fn size() -> Int
  fn at(index: Int) -> Option[A]
  fn put(index: Int, value: A) -> ()
  fn snapshot() -> Array[A]
}

dyn handler Slots[A](items: Array[A]) -> ArrayState[A] {
  with state = newable State {
    slots = Array.map(items, |x| new state(x))
    provide {
      fn size() { Array.size(slots) }
      fn at(index) { Array.get(slots, index) |> Option.map(|slot| slot.get()) }
      fn put(index, value) {
        Array.get(slots, index) match {
          Some(slot) -> slot.set(value)
          None       -> panic("index out of range")
        }
      }
      fn snapshot() { Array.map(slots, |slot| slot.get()) }
    }
  }
}

fn squares(n: Int) -> Array[Int] uses {} {
  with arrays = newable Slots {
    a = new arrays(Array.repeat(0, n))
    List.each(List.range(0, n), |i| a.put(i, i * i))
    a.snapshot()
  }
}
```

#### The handlers that can be newable

`newable H` can be written when H is one of the following. Any other handler is a compile error.

- The built-in handler `State`.
- A top-level `dyn handler` with a body, for which both of these hold:
  - None of its `provide`s has a `release` of its own. The `release` of a handler member implemented inside the `provide` does not count, because the side that uses the member opens it with another with, which cleans it up.
  - Every item of a with that encloses a `provide` is one of these:
    - a handler that can be newable as described here (`s = State(initial)`, another `dyn handler`), also when it is opened on the right of `by` (`Hits by State(initial)`)
    - a static `handler` or a static `handler` member, neither of which can have a release (`[effect.dyn-handler]`)
    - `x = newable K`
    - an item that opens no handler: `x = E`, `x = L`, `X by Y` and `X by c` (E is an effect, L a label, Y an effect or a label, c a capability)

The items of a with that encloses a `provide` are counted as follows.

- An item that is a layer is counted as each of the items it is expanded into (`[effect.with]`).
- An item that a later item overrides, and that is therefore not opened, is counted too.
- A `dyn handler` that opens itself, or several that open each other, satisfy the conditions when no `dyn handler` that can be reached breaks them for another reason. For example, `dyn handler Nest(n: Int)`, which opens itself with `with inner = Nest(n - 1)` until n is 0, can be newable when it has no release.

A handler with a release is not allowed because the time of its cleanup would be lost. In the prototype, when a handler with a release could be opened by an expression, its release ran right after it was opened, and its operations could still be called afterwards.

This limit keeps the first version simple. If use of the experimental feature shows a need, handlers with a release can be allowed later, together with a way to release one of them before the end of the with ("Alternatives", emela-lang/spec#11).

The following are not allowed, also when their release does nothing.

- **The built-in handlers with an operation that waits (`Queue`, `Semaphore` and so on).** That a wait never ends (a defect `deadlock`) is found for each with that made what is waited for (`[dyn.suspend]`). A Queue made with `new` would be made by the with of x. When that with stays open for long, code that nobody can wake any more is not found while other code in the same with still runs.
- **A `dyn handler` member of an effect (`with x = newable c.M`).** The side that received `c: use Files` does not know which handler implements the member, and cannot check that it has no release.
- **A handler declared with `handler` that has an init.** That form is deprecated, and `dyn handler` replaces it (`[effect.handler]`).
- **A static `handler`.** It has no parameters and no state, so there is no use in opening it many times. The capability of one opening, `with x = ConsoleLogger`, can be used instead.

When a release is added to H, the code that writes `newable H` becomes a compile error. For a `dyn handler` that is public to other Pomes, adding a release breaks the users, as adding an effect to requires(H) does. Whether `newable H` can be written is decided from the body of H at the place where it is written; the declaration of H does not say it.

### Typing rules

- The type of x in `with x = newable H` is written the same, `newable H`. x is one capability and has one identity.
- The type and the E of `with x = newable H { e }` are those of e. Its R is the R of e without x, together with requires(H). There are no arguments, so no E or R of arguments and no captures(H).
- `newable H` is a capability type, as `use E` is. The rules on capability types hold for it as they are: it can be passed as a value, it does not leave the with that made it, a field of it gives the declaration a hidden set type parameter, it cannot be in a field of an error, it has no `==`, and so on. It differs in that it has no operation of an effect, provides nothing by name, and is not interchangeable with `use E`.
- `dbg` shows x as the type is written: `<newable State>`.
- `newable H` does not satisfy the built-in trait `Capability`, which keeps the rule that only `use E` does (`[trait.builtin]`).
- **A capability made by `new` has no identity of its own, and counts by the identity of x.** Those made from one x cannot be told apart in types or in R.
- When H has type parameters, each `new x(...)` decides the type arguments from its arguments and its use. One x makes both a `State[Int]` and a `State[String]`. The bounds of the type parameters are checked at `new` (E3302). Whether they are determined is decided when it is decided for an item of a with, and E4107 is reported if they are not. When the arguments alone do not determine them (`new state(None)`), a type written on the binding does (`c: use State[Option[Int]] = new state(None)`).
- **The type of `new x(arguments)` is `use E1 + ... + En`, with the effects that H implements, and its set of capabilities is the union of the set of x and of the sets of capabilities in the types of the arguments.** The arguments count because the handler opened can go on using their capabilities. As for the arguments of an item of a with, a capability in the uses clause of a function type is not one of them (`[type.rules]`). It does not get out in this way: with `new state(|| q.try_take())`, the type of the capability is `use State[fn() -> Option[Int] uses { q }]`, which contains `q`, so leaving the with of `q` is E4405 (`[effect.escape]`); and a function that uses `q` cannot be passed to a parameter `f: fn() -> Int` of a `dyn handler`, whose omitted clauses are empty (E4301, `[type.fn]`).
- The E of `new x(arguments)` is the union of the E of the arguments and the E of opening H. Its R is the union of the R of the arguments, the set of x, and the sets of capabilities in the types of the arguments. The last one is by the rule that an item of a with has the capabilities of its arguments in R (captures(H), `[type.rules]`).
- When the setup of H may suspend, so may `new x(...)`, and in the body of an operation that is not a `suspend fn` it is E4303. The requires of the setup are provided at the item of the with, so the R of `new` does not show whether it suspends. The type of x decides H, and the body of H decides whether its setup may suspend.
- **x is Immediate (`[type.effect-bound]`) only when the setup of H does not suspend and every effect that H implements is Immediate.** The set of a parameter or a field of type `newable H` is judged in the same way. The effects count because the capabilities of the handlers opened are counted by the identity of x: also when the setup does not suspend, if H implements an effect with `suspend fn wait()`, the R of `|| s.wait()`, which captured `s = new x()`, is `{ x }`, and it MUST NOT be accepted as an `R: Immediate` (E4302). State satisfies both.
- **To decide the set of a `use E` in the result type of a function, the parameters of type `newable H` count as capabilities of E when H implements E.** Those inside another type (`List[newable H]`) and the hidden sets of fields count too. When H has type parameters, they count when there are type arguments with which it implements E. The same holds for a capability-bound type of E in the result type. For a result type `use E1 + ... + En`, they count when H implements all of E1 to En with one choice of type arguments. One in a parameter of a function type (`fn(newable State) -> Int`) is quantified in that function type, as `use E` is, and does not count. `[type.rules]` decides the set of a `use E` in a result type as the union of the sets of the capabilities of E in the parameters. Without this rule, a function with a written result type, as `new_row(state: newable State, ...) -> Row`, could not return what it made.
- A function that returns a handler which also captured the capability of an argument (`fn f(xs: newable Of, q: use Queue[Int]) -> use Counter`) leaves its result type out, because `q` is not a capability of `Counter` and does not count.
- The set of a `newable H` in a result type is the union of the sets of the `newable H` of the same H in the parameter types. When no parameter has one, the result type is a compile error (E4306), as it is for a `use E` whose E has type parameters (`generic-effects-by-capability`): a handler has no name that is an element of an R.
- **What decides the set in a result type is not part of this proposal.** `[type.rules]` decides it for `use E` and capability-bound types today, and the rules above only add how a `newable H` counts. emela-lang/spec#195 discusses whether it should be decided in another way, whether a set can be written in source, and what holds for a local `fn`. It is not specific to `newable`: a function that takes two States and returns one of them meets it today. This proposal does not wait for it, and when the rules change, `newable H` follows them.
- With the rules of today, a function that returns what it made with the only capability of E in its parameters (`new_row` above) can write its result type. When another parameter has a capability of E, that one counts too: the result of `fn renew(state: newable State, old: use State[Int]) -> use State[Int] { new state(old.get()) }` cannot leave the with of `old` either, although it does not hold `old`. This matters only when that with ends before the one of `state`. Without the result type, the body decides the set.
- The type of x in `new x(...)` has to be determined there. If it is not (`|x| new x(0)`), it is E3005.
- An effect alias `s` cannot be opened with `new s(...)`, and cannot be an argument of `new x(...)` either (E4404). An alias that is an argument of a call is bound for that call only (`[effect.use]`), and the handler opened would keep the capability after it. The capability is bound with `with log = Logger` instead, as for an argument of an item of a with.

The rest follows from the current rules.

- The R of an operation on the value of `new state(0)` is `{ state }`, and `with state = newable State` removes it. It is not the name of an effect, so no with that provides something by name removes it. Whichever state made from one x is read or written, R is the same `{ state }`, and does not show which one is used.
- What was opened, a value that holds it, and a function that captured it cannot leave the with of x (E4405).

```emel
fn bad() {
  with state = newable State {
    new state(0) # E4405
  }
}
```

- `newable H`, as `use E`, cannot be written in the result type of an operation (E4406), in a field of an error (E4411) or in the type of an external function (E5006). It can be the type of a parameter of a layer.
- What was opened cannot leave the with of a capability passed as an argument. When a Queue opened inside is passed, leaving the with of that Queue is E4405.
- Putting something made with an inner `newable State` into a State made with an outer one is E4405.
- Opening `newable State` in the body of a group and using a State made with it from a task is E4405, because the R of the group is decided outside that with.
- A State made with `new` and one opened by a with can be in one list (the sets are joined). It can be the right of `by` (`Hits by counter`).
- **The function passed to `update` cannot capture a value that holds a State.** The capabilities in the type of a captured value are in the R of the function even if they are not read or written, so it is E4301. A row is added to the list above with `rows.set([row, ..rows.get()])`, and not with `rows.update(|rs| [row, ..rs])`. A State opened by a with has the same limit today.
- **A function that puts something made with one argument into a container that is another argument cannot be written.** The sets of the two arguments of `fn add(state: newable State, rows: use State[List[Row]], name: String)` are different type parameters (`[type.rules]`). The function returns the row, or a new list with the row (`fn add(state: newable State, rows: List[Row], name: String) -> List[Row]`), and the caller puts it in; or the type of the element is a type parameter (`fn add[A](rows: use State[List[A]], row: A)`).

### Examples of use

#### Keeping results, and evaluating later

A function can make the State that keeps a result, so keeping results can be written as an ordinary function that takes a function and returns one. `memoize` and `delay` below take only functions that do not fail (`fails {}`), so that they need not decide whether a failure is kept.

```emel
import Std.Map
import Std.State.{State}

fn memoize[K: Ord, V](state: newable State, f: fn(K) -> V fails {}) -> fn(K) -> V {
  table = new state(Map.empty())
  |key: K| Map.get(table.get(), key) match {
    Some(value) -> value
    None -> {
      value = f(key)
      table.set(Map.insert(table.get(), key, value))
      value
    }
  }
}

fn delay[A](state: newable State, f: fn() -> A fails {}) -> fn() -> A {
  cell = new state(None)
  || cell.get() match {
    Some(value) -> value
    None -> {
      value = f()
      cell.set(Some(value))
      value
    }
  }
}

fn squares(xs: List[Int]) -> List[Int] uses {} {
  with state = newable State {
    square = memoize(state, |n: Int| n * n) # computed once for each n
    List.map(xs, square)
  }
}
```

The R of `squares` is empty, so nothing outside sees that results are kept. A recursive function can be written too, when the function that looks up the table is defined inside the with, or inside a function that takes `state`.

What can be written in this way is **used up inside the with**. These three cannot be written with this proposal either.

- **Taking the result of `memoize(state, f)` out of the with.** It is E4405.
- **Passing it as an argument that takes a function with `uses {}`.** The R of the result has `state`, so it is E4301.
- **A generic function that takes the way of recursion as an argument (`memoize_rec(state, |fib, n| ...)`).** The R of the "itself" passed to that function has `state`, and that set cannot be written in the type of the argument (the capabilities in the `uses` of a function type are inferred, and are not written in source, `[type.fn]`).

Of what emela-lang/spec#87 asks for, the form that takes a pure function and returns a pure function falls under the first two. This proposal does not solve it, and it is left to that issue.

#### A State that records its reads and writes

A handler `ReactiveState`, which records that it was read or written, is written as a handler of State. `Graph` is an effect that remembers which computation read which state.

```emel
import Std.State.{State}

effect Graph {
  ## Makes a number for a state or a computation
  fn id() -> Int
  ## Records that the current computation read id
  fn read(id: Int) -> ()
  ## Marks every computation that read id, directly or through others, as stale
  fn wrote(id: Int) -> ()
  ## Starts the computation id, and forgets what it read before
  fn begin(id: Int) -> ()
  fn end() -> ()
  ## Whether the result of the computation id is not stale
  fn is_fresh(id: Int) -> Bool
}

dyn handler ReactiveState[S](graph: use Graph, initial: S) -> State[S] {
  id = graph.id()
  with value = State(initial) {
    provide {
      fn get() {
        graph.read(id)
        value.get()
      }
      fn set(next) {
        value.set(next)
        graph.wrote(id)
      }
      fn update(f) {
        value.update(f)
        graph.wrote(id)
      }
    }
  }
}

## Returns a function that keeps the result of compute until a state that compute read changes
fn memo[A](state: newable State, graph: use Graph, compute: fn() -> A fails {}) {
  id = graph.id()
  cache = new state(None)
  || {
    graph.read(id)
    kept = if graph.is_fresh(id) { cache.get() } else { None }
    kept match {
      Some(value) -> value
      None -> {
        graph.begin(id)
        value = compute()
        graph.end()
        cache.set(Some(value))
        value
      }
    }
  }
}
```

It is used as follows. `Tracking` is an ordinary `dyn handler` that implements the operations of `Graph` with four states: the next number, the stack of current computations, the table of what was read, and the table of what is stale.

```emel
type Row(name: String, count: use State[Int])

fn bump(count: use State[Int]) {
  count.update(|n| n + 1)
}

fn main() {
  with graph = Tracking(), state = newable State, reactive = newable ReactiveState {
    rows = List.map(["a", "b", "c"], |name| Row(name:, count: new reactive(graph, 1)))
    total = memo(state, graph, || List.fold(rows, 0, |acc, row| acc + row.count.get()))
    label = memo(state, graph, || "total: #{total()}")
    _ = dbg((label(), label())) # adds up once: ("total: 3", "total: 3")
    List.each(rows, |row| if row.name == "b" { bump(row.count) })
    _ = dbg(label()) # "total: 4"
  }
}
```

- The value of `new reactive(graph, 1)` has the type `use State[Int]`, as any State. `Row` and `bump` are written without knowing whether changes are followed, and do not change when `new state(1)` takes its place.
- `with count = ReactiveState(graph, 1)` can be written today. This proposal adds making a number of them known at run time, and making a State and returning a function, as `memo` does.
- Functions that perform side effects when a state changes can be kept in a list in a State too, and the stale ones called again after a write. Such a function cannot capture a handler opened by a with inside the with of that list (E4405), so a handler that has been released is never used by a function called later.
- Reads and writes are in R (`{ reactive, graph }` in the example). They do not leave the with, and the R of a function that uses all of it up inside the with is empty.

This example does not replace all of `Std.Reactive` of emela-lang/spec#99. Stopping and cleaning up a function that follows changes, and combining it with computations that wait or with tasks, are not covered here. `Tracking` also keeps what it recorded for each number until the end of its with.

### Handlers that hold an object of the host

On a target where the garbage collector of the host frees memory (JS), a handler that holds an object of the host, for example a `Map` of JavaScript, can also be written without a release, and can be newable. A handler that holds something that has to be closed, as a file or a connection, needs a release there too.

When the external functions that read and write the object are declared without `pure`, `Io` is in requires(H), and stays in the R of `with x = newable H`. Declared as a `pure fn`, it does not. `pure` is a promise of the one who declares it, and the compiler does not check it (`[ext.call]`). Which one to use for a handler that is used up inside its with and cannot be observed outside is a question of convention, and not of the rules of this proposal (emela-lang/spec#88).

### Guidance

These are not rules.

- **When one State is used in one block**, open it with `with n = State(0)`, as today.
- **A function that only reads and writes** takes a `use State[S]`. It works with a State made in either way, and a test can pass another handler. `newable State` names the handler, so it cannot be replaced.
- **A function for which the way of making has to be replaceable** takes it as a function (`make: fn(Int) -> use State[Int]`). A function type has no type parameters, so `make` makes states of one type only. With a `newable State`, both a `State[Int]` and a `State[String]` can be made, and the handler cannot be replaced.
- **A function that makes a value and returns it** returns the plain value S, and the caller makes it a State with `new state(...)`. The function stays pure, and the caller decides whether it becomes a state, and in which with.
- Only a function that **goes on using the same State after it returned**, or that **returns a structure that holds a State**, takes a `newable State` (`counter`, `new_row`).

### Cycles

**A State made with `new` can hold a value that reaches the State itself.** With the current rules no cycle can be made: the type of the content of `with a = State(...)` is decided outside the with, and cannot contain a or a capability made inside (`[effect.with]`, `[effect.escape]`). A State holds only capabilities made outside it, so references go from the inside to the outside and never back, also when another State is opened to hold capabilities. The states made with `new` all count by the identity of x, and the type of their content is decided at `new`, so they can hold each other. Cycles are something that this proposal newly makes possible.

```emel
type Node(id: Int, next: use State[Option[Node]])

fn main() {
  with state = newable State {
    a = new state(None)
    a.set(Some(Node(id: 1, next: a)))
    a.set(None) # breaks the cycle
  }
}
```

This proposal does not forbid cycles. On the targets that count references (WASM and native), the memory of what is in a cycle may stay in use until the program ends, also after the with has ended. When memory is freed is unspecified (`[dyn.memory]`), so this does not conflict with the rules. A program that runs for long empties the content before it gives a cycle up. In the prototype on native, 1000 rings left 4000 allocations, and none when the content was emptied first.

### Not in this proposal

- **Mutable containers in the standard library** (`ArrayState`, `MapState`, `SetState`, `ListState`). The idea is that an operation on one element does not copy the whole, and that the operation that takes the content out as an immutable value (`snapshot`), which copies it, has its own name. The standard library can use the `Cell` of `Rootstock.Kernel`, so they can be written without waiting for this proposal (an `ArrayState` was written with the compiler of main 9bcfd3fb, works on JS and WASM, and can be used in a function with `uses {}` and in a `const`). Without this proposal each container needs a with; with it, those declared as a `dyn handler` without a release can be made any number of times. An average O(1) for `MapState` and `SetState` needs hashing (emela-lang/spec#164); with `Ord` it is O(log n).
- **Opening a number known at run time of things that need cleanup** (emela-lang/spec#11).
- **Syntax that says that the sets of capabilities of two arguments are the same, and what decides the set in a result type** (emela-lang/spec#185, emela-lang/spec#195).
- **Taking something that keeps results out of the with, as a pure function or a value** (emela-lang/spec#87, "Examples of use").
- **Tasks written with `newable` and `new`** ("Alternatives").
- **Opening the built-in handlers with an operation that waits (`Queue` and so on) with `newable` and `new`** ("Alternatives").

## Diagnostics

New codes:

- E4412: `newable H`, in an item or in a type, where H cannot be newable. The note gives the reason: the `release` of a `provide`, an item of a with that encloses a `provide`, a built-in handler other than State, a handler declared with `handler`, or a handler member. The help is ``= help: open it as an item of `with`: `with x = H(...)` ``; for a static `handler`, which has no parentheses, ``= help: open it once, and use its capability: `with x = ConsoleLogger` ``.
- E4413: the x of `new x(...)` has a type that is not `newable H`.

Codes that are also reported for the new forms:

- In a module that does not enable the feature: E1101 at `newable` for an item of a with, E1102 at `newable` for a type, and E1109 at `new` for `new x(...)` and `new State(0)`. Each is one diagnostic, with the note of the feature and the help that enables it.
- E1101:
  - `newable H` in an item without a name: ``= help: give it a name: `with x = newable State` ``
  - on the right of `by`: ``= help: write the handler that serves `Hits`, like `Hits by State(...)` ``. A name would no longer provide `Hits`, so the help does not suggest one
  - in a layer: ``= help: a layer cannot hold `newable`; write `x = newable State` in a `with` ``. An item of a layer cannot have a name
  - type arguments after `newable H`: ``= help: the type arguments are decided at each `new` ``
  - `new x` without parentheses, and parentheses after `newable H` in a type (`x: newable State(0)`)
  - `new State(0)`: ``= help: bind it with `with state = newable State`, and write `new state(...)` ``
- E1102: `use newable H` as a type, with ``= help: write `newable State` without `use` ``.
- E2106: the name after `newable` is not a handler (an effect, a layer).
- E2111: a trailing `..` in the arguments of `new x(...)`, with ``= help: write every argument``. The other mistakes in the arguments are E3101, E3103 and E3104, as in a call.
- E3001: a `newable State` passed where a `use State[S]` is expected. When H implements every effect expected, the help is ``= help: open one with `new state(...)` ``.
- E3005: the type of the x of `new x(...)` is not determined.
- E4104: parentheses after `newable H` in an item, with ``= help: write the arguments at `new` ``.
- E4107: the type arguments of H are not determined at `new x(...)`, with ``= help: write the type of the binding, like `c: use State[Option[Int]] = new state(None)` ``.
- E4301: when the function passed to `update` only captured a value that holds a capability, the help is ``= help: write `rows.set(...)` with `rows.get()` ``.
- E4302: x is in an R that has to be Immediate, and the setup of H may suspend, or H implements an effect that is not Immediate. It is the same for a function that uses what was opened (`|| s.wait()`) and for one that opens (`|| new x()`). The note says which of the two it is.
- E4303: `new x(...)` in the body of an operation that is not a `suspend fn`, when the setup of H may suspend. A note points at the call in the setup that may.
- E4306: a `newable H` in a result type, when no parameter has one.
- E4401: an operation written after `.` on a value of type `newable H`, whatever its name, since `newable H` has no operation. When an effect of H has an operation of that name, the help is ``= help: open one with `new state(...)`, and call its operation``.
- E4404: the x of `new x(...)`, or an argument of it, is an effect alias.
- E4405: when what leaves was made with `new`, the label is at the item `with x = newable H`. When a task uses something opened in the body of its group, the help is ``= help: open `newable State` before the group``.

## Compatibility

- The feature is experimental, so nothing happens in a Pome that does not enable it. When it is enabled, no current program changes its meaning. `newable` and `new` stop being read as names only in the following sequences ("Syntax"), and each of them is a syntax error today (checked with main 9bcfd3fb). Everywhere else both can be used as names as before.
  - `newable` followed by a type name on the same line, after the `=` of a named item of a with, at the start of a type, in an item without a name, on the right of `by`, and in an item of a layer. The last three are still E1101 with the new rules.
  - `new` at the start of a `primary`, followed on the same line by a lower name, `self` or a type name (both `y = new x(0)` and `1 + new x(0)` are E1109 today). The one with a type name (`new State(0)`) is still E1101 with the new rules.
- Counting `newable H` in the set of a result type matters only for a function that has a `newable H` in a parameter, so the types of current functions do not change.
- Only states made with `new` can make a cycle ("Cycles"). States opened by a with are not affected. Today a program can also make a cycle with those through the leak of emela-lang/emela#1783, which is a defect; when it is fixed, it cannot.

## Implementation

What changes:

- Syntax: the contextual keywords `newable` and `new`, the item of a with, and the type `newable H`; the formatter, and the grammars of the editors.
- The language server, as in `[lsp.hover]`, `[lsp.navigation]`, `[lsp.completion]`, `[lsp.code-action]` and `[lsp.semantic-tokens]`. Inlay hints do not change: the value of `x = new state(0)` is a capability, for which no type is shown today.
- `emela doc`: show whether a `dyn handler` can be newable (the specification has no section on the form of its output).
- emela-types: which handlers can be newable, the type `newable H`, the type of `new`, and the sets of result types.
- Lowering: for State, the handler value that an item `State(e)` makes is made at the place of an expression. A `dyn handler` takes the rest of the program after it is opened as a function; passed a function that returns the handler value it receives, it gives that value. At run time x holds the handlers that satisfy requires(H), and nothing when requires(H) is empty, as for State.
- Until the version that reports E4306 for the names of effects with type parameters (`generic-effects-by-capability`), requires(H) can still contain a type parameter of H (`with s = State[A] { provide { ... } }`), and the item of the with could not decide what to provide. If this feature is implemented before that version, such an H is E4412.

### Prototype

The compiler (main 9bcfd3fb) was changed to check typing and running. The syntax was not built; the forms were read as follows.

- `with state = newable State` as opening a handler of an additional built-in effect, and `new state(e)` as opening a handler member of that effect in an expression.
- A handler of a user as a `dyn handler` member of an effect, opened in an expression.

The sets and the lowering were those of this proposal. The forms that `generic-effects-by-capability` has since made compile errors are left out of the table.

| Checked | Result |
|---|---|
| The example of the Summary, `total`, `counter`, and the one with a task, including states of different types made from one `state` | As expected on JS, WASM and native |
| A list with a State opened by a with, and using all of it up in a `const` | As expected on JS, WASM and native |
| An `ArrayState` with one State for each element, and a hash table that grows, with one State for each bucket | As expected on JS and WASM |
| An array that a State holds as a whole `Array` | As expected on JS, WASM and native (each write copies it) |
| Opening an item `newable` in the setup of what `new` opens, and using `new` there | As expected on JS, WASM and native |
| Returning from a function with the result type `-> Row` or `-> use State[Int]` | E3001 without the rule that counts the `newable H` of the parameters, accepted with it |
| Taking the capability, a function that captured it, or a `Row` that holds it out of the with | E4405 |
| Passing a Queue opened inside, and leaving the with of the Queue | E4405 |
| Putting something made in an inner with into an outer State, also when that holds an empty list | E4405 |
| Opening in the body of a group, and using it from a task | E4405 |
| Making a State with `new` and reading it in a place that takes only pure functions | E4301 |
| Opening a handler with a release in an expression | The release runs right after it is opened, and operations can still be called afterwards (why it is not allowed) |
| A setup that fails | The error comes out of the `new` expression, and `escape` handles it |
| Deciding the type of `new state(None)` with a type on the binding | Accepted, and E4405 when it leaves the with |
| A cycle of a State that holds a function which captured it | Runs on JS and native. The same with `with a = State(None)` is E4405 |
| Making a cycle with states opened by a with today (putting one into itself, two into each other, opening a State for capabilities outside, through the arguments of functions and operations) | Compile errors (E4405, E4301, E3002). Checked with main 9bcfd3fb, not with the prototype |
| 1000 of the cycles above (native, `EMELA_LEAK_CHECK`) | 4000 allocations are left; none without a cycle, or when the content is emptied first |
| `memoize`, `delay`, and the table of a recursive function | As expected on JS, WASM and native. Each argument is computed once. The R of a function that uses all of it up is empty. 1000 of them on native leave no allocation (`delay` and the recursive table) |
| Passing the result of `delay` to an argument with `uses {}`, and taking it out of the with | E4301, E4405 |
| A generic `memoize_rec` | E4301, also with a type parameter for R |
| 1000 cycles in which the result of `delay` is a function that captured itself (native) | 7000 allocations are left; none when the content of the State is replaced first |
| `ReactiveState`, `memo`, and functions that perform side effects when a state changes | As expected on JS, WASM and native. Changing a state that is no longer read does not run a computation again |
| Taking a capability of `ReactiveState` out of the with, and putting a function that captured a State of an inner with into the list | E4405 |
| Passing a function that captured a Queue opened by an inner with | `new state(f)` is accepted, `tasks.start(f)` is E4405 ("Tasks written with `newable` and `new`" in "Alternatives") |
| Functions that work as a Queue does, with Queues opened in one with as the signals of the waiting tasks, kept in a State (in place of `newable Queue`, with a fixed number) | As expected on JS and WASM with main 9bcfd3fb. It is `deadlock` when nobody can wake a task. When a task waits for a Queue opened by an outer with, there is no `deadlock` until the other tasks in that with have ended |
| A chain and a cycle of `type Node(next: use State[Option[Node]])` | E4405, by the second defect of "To fix first". With its cause removed, both run on JS |

For the specification text, programs with the same types, in which the states are opened by a with, were run in place of the examples of `[effect.newable]` (main 9bcfd3fb, JS).

The time for a number of writes, including the start of the program (the shortest of three runs). The arrays are written as many times as they have elements, and the hash table twice as many times.

| Form | JS, 20,000 | JS, 80,000 | WASM, 20,000 | WASM, 80,000 |
|---|---|---|---|---|
| An array with one State for each element | 0.06 s | 0.09 s | 0.03 s | 0.05 s |
| An array that a State holds as a whole `Array` | 0.28 s | 3.67 s | 0.09 s | 1.54 s |
| A hash table that grows | 0.09 s | 0.26 s | 0.04 s | 0.19 s |

### To fix first

Both are defects from before this proposal, and happen with today's standard library alone. They are not a condition for adopting it, and are to be fixed before the feature can be used.

1. **emela-lang/emela#1783: a leak through a value of a type with type parameters is missed.** When a capability of an inner with is put into an outer State through a value of `type Slot[A](st: use State[A])`, it is not E4405, and the handler can be called after its release (main 8d6cc34e). `newable State` makes values that hold a State more common, so programs meet this more often.
2. **emela-lang/emela#1784: the set of a type that holds a capability, written in a type argument of an effect, is taken as empty.** `fn sum(rows: use State[List[Row]])` and `type App(rows: use State[List[Row]])` give E4405 for every value passed (main 8d6cc34e). A list of states cannot be passed to a function or kept in a field, and the `Node` of "Cycles" cannot be used, so most uses of this proposal meet it. Until it is fixed, the element is taken as a type parameter (`fn sum[A](rows: use State[List[A]], ...)`).

Fixing only the second makes more programs meet the first, so the first is fixed before it or together with it.

### Not checked

- The order of the item `newable H`, whether x is Immediate, and named arguments of `new`: only the rules are written. With the current main, it was checked that passing a function that uses what `with x = SlowOp()` opened to an `R: Immediate` is E4302, that a `dyn handler` that opens itself runs, and that in `with x = H(), tasks = Tasks(), K()` the release of K comes after the tasks have ended.
- The syntax itself: in particular `newable` on a top-level `dyn handler` (a member was tried), the type `newable H`, providing requires(H) at the item, and E4107 when the type arguments of `new` are not determined.
- Combinations with layers and labels; the speed of the other rows of the table above; and what memory is left on WASM.
- Soundness in the Lean model of `model/`. It has an invariant that the type of the content of a State names only the resources that can be seen where the State is opened (emela-lang/spec#146, still open). It has to be checked whether it can be kept for a State whose S is decided at each `new`.

## Alternatives

- **Add nothing.** The costs in the table of "Workarounds and what they cost" remain.
- **Add a built-in effect `Stateful`, and open a State as a handler member of it** (`with stateful = Stateful()`, `stateful.State(0)`). In general form, a handler member without a release could be opened in an expression. It needs no syntax for `newable` and `new`, and a test can replace the handler. Not chosen because it needs another effect, a mark in the declaration of a member that it has no release, and type parameters on members to decide the type of the content for each member. With type parameters on the effect instead, a value that holds a State of the region cannot be put into the same region (E4405 in the prototype).
- **Add a type `Mut[S]` that wraps a State.** `stateful.new(0)` returns a `Mut[S]`, whose field `state` is the capability of the State. Not chosen because it is a mechanism for State only, `.state` has to be written, and a typing rule is needed that holds only for the field of `Mut`.
- **Open no region, and have an effect `Mut` in R that only the entry of a launch provides.** A statement `mut x = State(0)` makes a State that can go anywhere. Not chosen because no with removes it, so a function that makes a State and uses it up is not pure either, and `Mut` is in every R up to main. Opening one `newable State` in main lets states go almost as far.
- **Show nothing in R, and exclude it from the check of leaks.** Not chosen because a function with an empty R could return a different value at each call.
- **Allow `newable` on a handler with a release, and run the releases together at the end of the with.** Not chosen because resources that are not cleaned up pile up in a with that lasts long, and a way to clean up one of them earlier has to be decided too. This is what emela-lang/spec#11 covers. The syntax of `newable` and `new` does not prevent extending it to this form later.
- **Tasks written with `newable` and `new`** (`with tasks = newable Task`, `a = new tasks(f)`). The shape is the same: there is one with, and an expression inside it makes any number of them. The type parameters of the operations `start` and `join`, the capability-bound type `Task[A]`, and the function `join` apart from the operation would not be needed. Not chosen because it needs more rules, while today's `Tasks` causes no trouble. It can be added later. The rules it needs in addition are four.
  - The function passed runs until the end of the group, also when the value of `new` is dropped. The rule for `new` only counts the capabilities that the arguments captured in the type of the value, so a function that captured a Queue opened by an inner with could use the Queue after its release. Today's `Tasks` decides the R of the group outside the with, and makes this E4405 (`[task.group]`). The same rule is needed when a handler with a release can be newable (emela-lang/spec#11).
  - A task cannot use the capability of its own group. A State made with `new` can hold a State made from the same x.
  - The failure of a task goes to the place where the body of the group waits next, and not to the `new` expression. E and R would be decided at the item of the with, and the type would need arguments (`newable Task[E, { Http, R }]`).
  - At the end of the with, and when one task fails, the remaining tasks are interrupted together. This is a behavior of the whole group, and not the release of each handler.
- **Allow `newable` on the built-in handlers with an operation that waits (`Queue` and so on).** One Queue for each waiting task could be made as its signal and kept in a list in a State, so things that wait, as Queue and Semaphore do, could be written as an ordinary `dyn handler` instead of being built in. A Queue made with `new` cannot leave the with of x either, so `deadlock` would not be reported by mistake. Not chosen because `deadlock` would be found only when all the code inside the with of x waits. At run time, x would also have to know which with a Queue it makes belongs to. Adding it later does not change the rules of this proposal.

Alternatives for single rules:

- **Other words and spellings.** The chosen `newable`, `new` and `newable H` say directly that something can be made with `new`: they are not misread on a handler that has no state, and tell that nothing has been made yet. An item, a type and the output of `dbg` have the same spelling, and only an effect follows `use`, as today. The costs are that `newable` is a coined word, and that there is one more way to write a capability type, so that `use` alone no longer tells whether a value can leave its with. Compared:
  - `mut` (`with state = mut State`, with the type `use mut State`). It is short, and is already in `[kw.future]`. Not chosen because it is misread on a handler without an operation that changes something, and looks like a variable that can be bound again (`mut x = ...`).
  - `stateful` (`with state = stateful State`). Not chosen because it is misread on a handler without a state, and in `stateful State` two words with the same meaning are side by side.
  - `use` in the type (`use newable State`). Every capability type would start with `use`. Not chosen because the name of a handler would follow `use`.
  - `state(0)` without `new`. It is short. Not chosen because it cannot be told from a call of a function.
  - The name of the handler too, as in `new State(0) in state`. Not chosen because the type of `state` decides the handler, so writing it adds no information.
- **Count only the items of the withs around `provide` that are opened, and not those that are overridden.** In `with AppBase(), Quiet { with log = Log { provide { ... } } }`, when Quiet overrides the handler with a release in AppBase, `newable` could be written. The E, requires(H) and captures(H) of a with do not count overridden items either (`[effect.with]`, `[type.rules]`). Not chosen because it can be allowed later, when a program needs it, without changing any program.
- **Reject any layer in the withs around `provide`, without looking inside.** Whether `newable` can be written would not depend on changes to the content of a layer. Not chosen because layers that contain no handler with a release could not be used either.
- **Provide requires(H) at `new`.** Not chosen because the handler opened could go on using a handler after the with that provided it has ended. Provided at the item of the with, the rules of `with x = H(...)` are enough.
- **Do not allow `newable` on a handler whose requires(H) is not empty.** Not chosen because it would shut out the handlers that use `Io`, as those that wrap an object of the host.
- **Let `newable H` satisfy `Capability` too.** The rules on capability types would have no exception. Not chosen because x, with which nothing is open yet, could be passed to a function that takes the capability of an open handler. No function of the bundled core and std uses `Capability`, and x can be passed to a type parameter without bounds, so nothing is lost. Letting it satisfy `Capability` later changes no program. emela-lang/spec#75 proposes to remove `Capability`.
- **Leave the output of `dbg` for x open, or show only `<newable>`.** Not chosen because `dbg` shows a value of any type (`[trait.builtin]`), so leaving it open leaves a gap in the specification. The capability of a handler of a user has no form today, and passing it to `dbg` stops the build (emela-lang/emela#1230). `<newable>` does not say which handler it is.
- **Allow `newable` on a handler member of an effect that is marked as having no release.** Not chosen because it needs syntax for the mark. Its main advantage is that the implementation can be replaced, and taking the way of making as a function does that without a mark. Adding it later does not change the rules of this proposal.
- **Have the declaration of a `dyn handler` say that it has no release.** Adding a release would then be an error at the declaration, and not at the uses. Not chosen because it needs syntax for the mark, and a handler whose author forgot it could not be newable. requires(H) is not written in the declaration either, and is decided by the body, and adding to it breaks the users; writing only the release would not make compatibility visible from the declaration.
- **Do not count the `newable H` of the parameters for a `use E` in the result type.** It needs no rule. Not chosen because a function such as `new_row(...) -> Row` could not write its result type, and `emela lint` reports W3003 for a public function that omits it (`[module.pub-signature]`).
- **Allow `newable H` as an item without a name, on the right of `by` and in a layer.** A function with `uses { newable State }` could write `new State(0)`, and x would not have to be passed. Not chosen because it adds another kind of element to R, and passing x does the same with named items alone. Adding it later does not change the programs written with the rules of this proposal.
- **Add syntax that says that the sets of capabilities of two arguments are the same.** Not chosen because it is not specific to this proposal, and is to be decided together with how set type parameters are written (emela-lang/spec#185, emela-lang/spec#195). A function that returns the row or the new list can be written with the current rules.
- **Prevent cycles, or prevent them from staying in memory.** Three ways were compared: forbidding an S that contains a State, remembering everything that a with made and emptying it at the end, and adding weak references. Not chosen because the first also forbids a list of `Row`; with the second, what is no longer used stays until the end of the with too, or another mechanism is needed to avoid it; and the third can be added later. When memory is freed is unspecified (`[dyn.memory]`), so allowing cycles does not conflict with the current rules.
- **Make it part of `dyn-handler`, without an experimental feature of its own.** Not chosen because `dyn-handler` is stable now, and the removal of the old form of `handler` has started with it (`[effect.handler]`). As one feature, either that would have had to wait for `newable`, or `newable` would be stable before it has been tried enough.

## Prior art

- **Showing reads and writes of mutable places in types by region, and removing them only where they cannot be observed from outside**: the heap effect of Koka (`st<h>`), and the `ST` monad of Haskell. Both tell regions apart by a type parameter, and remove them on the condition that it is not left in the result.
- **Separating a name from a mutable place, and making the reference to the place a first-class value**: the reference cells (`ref`) of the languages of the ML family. Reads and writes are not in types.
- **A type for something that can be made with `new`**: the construct signatures of TypeScript (`new (...) => T`), the type of a value that can be called with `new`. Such a value is informally called newable.
- **Reference counting and cycles**: an implementation that frees memory by counting references alone does not free cycles. Users write weak references, or a separate process looks for cycles.

## Open questions

## Decision
