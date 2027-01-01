---
title: Opening a handler many times in one with
authors: [somnicattus]
status: draft
issue:
touches: [glossary.terms, intro.experimental, module.resolution, grammar.expr, fn.decl, fn.block, effect.with, effect.handler, effect.dyn-handler, effect.handler-function (new), effect.escape, effect.state, type.rules, type.effect-bound, dyn.with, lsp.hover, lsp.completion, diag.list]
requires: [dyn-handler, generic-effects-by-capability]
related: [experimental-features, state-handler, capability-identity, capability-type, handler-member]
---

# Opening a handler many times in one with

## Summary

For a handler H without a release, an item `x = fn H` of a with opens no H, and binds x to a function. Each call of x in the body opens one H, and the value of the call is its capability. The handlers opened live until the end of the with that binds x. Inside that with, their capabilities can be returned from functions and put into data structures; they cannot leave it. It lands as the experimental feature `handler-function`.

The first use is State: a program can make a number of states that is known only when it runs.

```emel
import Std.State.{State}

fn main() {
  with counter = fn State {
    counters = List.map([10, 20, 30], counter) # here counter: fn(Int) -> use State[Int]
    List.each(counters, |c| c.update(|n| n + 1))
    _ = dbg(List.map(counters, |c| c.get())) # [11, 21, 31]
  }
}
```

One x opens handlers of different types. The type arguments of H are determined each time the name x is used, as at each use of a top-level function with type parameters:

```emel
with state = fn State { # state: ∀ S. fn(S) -> use State[S]
  count = state(0)
  label = state("title")
  _ = dbg((count.get(), label.get())) # (0, "title")
}
```

The type arguments can contain only what can be seen outside the with of x. So the handlers opened through one x cannot hold each other, and no cycle of references can be made.

The item, and the type parameters of its name, are the only things added. Each use of x is an ordinary function value with an ordinary function type.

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

**That this workaround works is the reason for this proposal.** A program can already make a number of states that is known only when it runs, refer to them from a data structure and add one later, and do all of this inside a function with `uses {}`. In the program that was checked (main 2c0b9427, JS and WASM), a function starts a task that opens `State(initial)` and answers requests, and returns the number that names the state. So the current rules do not keep such states out of programs. They only make each one cost a task and operations that wait, and leave it to the program to bring each request to the right task. A state that is no longer used stays, with its task, until the program tells the task to stop or the group ends. This proposal gives such states a direct form: one with still decides how long they live and what is in R.

The cost was measured in the same discussion, for a screen of 1000 rows with a state each: 103.6 ms to create it and a heap of 50.6 MiB with a task for each row, and 73.7 ms and 31.7 MiB with the states as plain values.

In that workaround the task has two roles. It keeps the State alive, by waiting inside the with that opened it, and it cleans up when the part goes away: interrupting the task unwinds it, which runs the releases of the withs it has open (`[task.interrupt]`), for example to stop following a change or to remove an event listener. This proposal takes over only the first role. A State no longer needs a task to stay alive, so the number of tasks follows from what has to wait or to be cleaned up, and not from the number of states. What has to be cleaned up still needs a with that ends at the right time, and so a task that is interrupted, or what emela-lang/spec#11 asks for.

### It is not only State

The same holds for every handler that has nothing to clean up. A mutable array or hash map written as a handler needs a with for each one made. When a State holds a whole `Array` and `Array.set` replaces an element, each write copies the whole array (measured in "Implementation"), since the cost that `[api.std.array]` promises for `Array.set` does not cover an array held by a State. One State for each element avoids the copy, and needs a number of states that is known only at run time.

emela-lang/spec#11 asks for a way to open and clean up resources whose number is known at run time. This proposal covers only **those that need no cleanup**. Opening the others in the same way needs a decision on how to clean one of them up before the with ends, since they pile up in a with that lasts long; without a cleanup that question does not arise.

### Users cannot write something that follows the changes of a state

A program that runs a computation again only when a value it read has changed (the state of the parts of a screen, results that are kept) makes a number of states known at run time, and keeps the functions that read them in data structures. emela-lang/spec#99 proposes such a mechanism as `Std.Reactive`, and gives as one reason that it cannot be written outside the standard library: a value that changes cannot be kept in a data structure, and neither can a function together with the handlers of the place where it was made.

With this proposal both can be written by users, and used up inside a few withs ("Examples of use"). The values are states made by an outer with, and the functions that read them are kept in a state of an inner one.

### Why a with is needed at all

A State has nothing to clean up: its release does nothing (`[effect.state]`), and when memory is freed cannot be observed (`[dyn.memory]`), so a state that is taken anywhere is never read after it is freed. The with is there **to decide where reads and writes may be removed from R**. When no state made in the with leaves it, its reads and writes cannot be observed from outside, and the function that opens the with stays pure. If a State could be taken out with nothing in R, a function that takes no capability and has an empty R could return a different value at each call, and calling a function with an empty E and an empty R pure (`[type.judgment]`) would mean nothing.

### Relation to earlier decisions

`[open.list]` #21 decided on 2026-10-12 that there is no Ref, and that mutable state is represented by State. This proposal adds no reference that can go anywhere, and does not change that decision.

- The value of a call of `counter` is the same capability of State as today (`use State[S]`). No type or operation that represents mutable state is added.
- The value cannot leave the with that binds `counter`. Its type records which item it came from, and leaving the with of that item is E4405.
- Reads and writes still go through the effect. They are in R as `{ counter }`, and only the with of `counter = fn State` removes them. #21 chose State to keep the principle that side effects are passed as effects (`[intro.pillars]`), and that principle is unchanged.

What changes is where a State can be made, and how many. That a reference to a State is passed around as a value was already decided by `capability-type`.

## Proposal

The syntax and the rules below apply only where the experimental feature `handler-function` is enabled (`[intro.experimental]`). No other feature is needed: `dyn handler` is not experimental (`[effect.dyn-handler]`).

### Syntax

`...` stands for the current rule (`[grammar.expr]`).

```ebnf
with_item  = ...
           | lower_name "=" "fn" type_ref [ "[" type_arg { "," type_arg } "]" ]
```

- `fn` followed by a type name stands for the handler of that name as a function. Everywhere else, `fn` is followed by a name in lower case (a declaration, an operation) or by `(` (a function type).
- A word is needed there, because `x = Name` already has meanings. With the name of an effect, it binds the capability that provides the effect (`x = Clock`), and a built-in handler such as State has the name of its effect. With a static `handler`, it opens the handler, and x is its capability (`x = ConsoleLogger`). With a `dyn handler`, it is a mistake, the parentheses left out (E4104, E4108). Without the word, whether x is a capability or a function would depend on how the name is declared.
- `fn H` as an item without a name, on the right of `by` or as an item of a layer is one E1101 ("Diagnostics").
- The name after `fn` is that of a handler. Where a built-in handler has the name of its effect (`[module.resolution]`), `fn State` is the handler.
- `fn H` has no parentheses, because the item makes and runs nothing (`[effect.with]` decides the parentheses of an item in this way). The arguments are written where x is called.
- The type arguments of H MAY be written (`cell = fn State[Option[Int]]`), as for any item (`[effect.with]`). x then opens handlers of that type only.

### Meaning

- `with x = fn H { body }` binds x to a function value with the parameters of H. The item runs nothing, and leaves nothing to clean up at the end of the with.
- A call of x evaluates the arguments, opens one H, and has its capability as the value. Each call opens another handler. When H implements several effects, the type of the value is `use E1 + ... + En`.
- x is called, passed and kept as any function value: `List.map(items, counter)`, `0 |> counter()`, `|name| Row(name:, count: counter(0))`. As for any function value, its arguments are positional (`[fn.args]`). When H has type parameters, each use is a function of one type ("Typing rules").
- **A call of x cannot be an item of a with or the right of `by`.** `with c = counter(0) { ... }` and `with Hits by counter(0) { ... }` are E1101. x has the parameters of H, so it may look as if it could be written where H is, but what it opens differs from what an item opens in two ways:
  - An item `c = State(0)` opens a state that ends with its with. A state opened by `counter(0)` lives until the end of the with of `counter`, so an inner with would look as if it ended the state.
  - An item `c = State(0)` makes the identity c, and its with removes c from R. A state opened by `counter(0)` has the identity `counter`, so an inner with would remove nothing. A function that receives `counter` has it in its R, even when it uses up the state inside.

  The value is bound with a statement, `c = counter(0)`, and then `Hits by c` can be written. A State that is used up in one block is opened with `with c = State(0)`, as today.
- The handlers opened live until the end of the with that binds x, and so do the withs that enclose the `provide` in the setup of H. Neither has anything to clean up, so when they end cannot be observed. When the memory of what is no longer used is freed is unspecified, as today (`[dyn.memory]`).
- When the setup fails, the call fails with that error. A defect of the setup comes out of it too.
- The effects that H needs (requires(H)) are provided at the item `x = fn H`, and not where x is called: by an item without a name of the same with, or by the withs outside, as for any other item (`with FixedClock, x = fn H`). x keeps the handlers that provide these effects by name at the item, and every handler opened through x uses them, even when x is called inside a with that provides the same effect again. If they were provided at the call, the handler opened could go on using a handler after the with that provided it has ended.
- The order among the items of a with is decided as for an item `x = E` (`[dyn.with]`). `x = fn H` comes after the items without a name of the same with that provide the effects of requires(H), and a `Tasks` or a `Task.Background` whose type arguments contain x comes after it. So in `with x = fn H, tasks = Tasks(), K() { ... }`, where K provides requires(H), the release of K runs after all the tasks of the group have ended.

Adding rows to a list. Nothing of the states is left in the R of `total`, so it can have `uses {}` and be called in a `const`.

```emel
import Std.State.{State}

type Row(name: String, count: use State[Int])

fn new_row(count: fn(Int) -> use State[Int], name: String) -> Row {
  Row(name:, count: count(0))
}

fn bump(c: use State[Int]) {
  c.update(|n| n + 1)
}

fn total(names: List[String]) -> Int uses {} {
  scoped with count = fn State
  with rows = State([]) {
    List.each(names, |name| {
      row = new_row(count, name)
      rows.set([row, ..rows.get()])
    })
    List.each(rows.get(), |row| bump(row.count))
    List.fold(rows.get(), 0, |acc, row| acc + row.count.get())
  }
}
```

Returning a function that has a state, and using states from tasks. `fn State` is written before the group.

```emel
import Std.State.{State}
import Std.Task.{Tasks}

fn counter(state: fn(Int) -> use State[Int]) {
  n = state(0)
  || {
    n.update(|x| x + 1)
    n.get()
  }
}

fn main() {
  with state = fn State, tasks = Tasks() {
    next = counter(state)
    _ = next()
    hits = state(0)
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
  with slot = fn State {
    slots = Array.map(items, slot)
    provide {
      fn size() { Array.size(slots) }
      fn at(index) { Array.get(slots, index) |> Option.map(|s| s.get()) }
      fn put(index, value) {
        Array.get(slots, index) match {
          Some(s) -> s.set(value)
          None    -> panic("index out of range")
        }
      }
      fn snapshot() { Array.map(slots, |s| s.get()) }
    }
  }
}

fn squares(n: Int) -> Array[Int] uses {} {
  with array = fn Slots {
    a = array(Array.repeat(0, n))
    List.each(List.range(0, n), |i| a.put(i, i * i))
    a.snapshot()
  }
}
```

#### The handlers that can be bound as a function

`fn H` can be written when H is one of the following. Any other handler is a compile error.

- The built-in handler `State`.
- A top-level `dyn handler` with a body, for which both of these hold:
  - None of its `provide`s has a `release` of its own. The `release` of a handler member implemented inside the `provide` does not count, because the side that uses the member opens it with another with, which cleans it up.
  - Every item of a with that encloses a `provide` is one of these:
    - a handler that can be bound as a function as described here (`s = State(initial)`, another `dyn handler`), also when it is opened on the right of `by` (`Hits by State(initial)`)
    - a static `handler` or a static `handler` member, neither of which can have a release (`[effect.dyn-handler]`)
    - `x = fn K`
    - an item that opens no handler: `x = E`, `x = L`, `X by Y` and `X by c` (E is an effect, L a label, Y an effect or a label, c a capability)

The items of a with that encloses a `provide` are counted as follows.

- An item that is a layer is counted as each of the items it is expanded into (`[effect.with]`).
- An item that a later item overrides, and that is therefore not opened, is counted too.
- A `dyn handler` that opens itself, or several that open each other, satisfy the conditions when no `dyn handler` that can be reached breaks them for another reason. For example, `dyn handler Nest(n: Int)`, which opens itself with `with inner = Nest(n - 1)` until n is 0, can be bound as a function when it has no release.

The with that binds x does nothing for the handlers opened through x, neither while they are open nor at its end. A handler that needs its with to do something for it is opened as an item of a with.

The with of a handler can have work at its end, which is its release, or while it is open. Only built-in handlers give a with work while it is open: it delivers the failure of a task to its body, and finds code that waits forever for something made in it. A handler of a user has such work only through a built-in handler opened around its `provide`.

So three kinds of handlers are not allowed. The first has work at the end of its with, and the other two while it is open.

- **A handler with a release.** The typing rules below already make sure that everything a handler opened through x receives lives at least as long as the with that binds x, so its release could run at the end of that with. What is not decided is how to release one of them earlier, without which resources pile up in a with that lasts long. Such a handler is opened as an item of a with. `Task.Background` is one of these, and so is a `dyn handler` that opens one around its `provide`: its release waits for its tasks.
- **A handler that makes a group of its own each time it is opened**, with a `Tasks` that encloses its `provide`. A failure of a task is delivered to the body of the with that opens the handler (`[effect.dyn-handler]`), and a call of x has no such body. The group is opened by an item outside instead, and the handler takes its capability as a parameter (`tasks: use Tasks[Late, { Clock }]`). The failure is then delivered to the body of the with of that group, however many handlers are opened. This form has a limit of today: the tasks that the handler starts cannot use a capability, such as that of a State (E4301), because the type of the parameter cannot name it.
- **A handler that makes, each time it is opened, something that code waits for**: the built-in handlers `Queue`, `Semaphore` and `Generator`, and a `dyn handler` in which an item of one of them encloses a `provide`. That a wait never ends (a defect `deadlock`) is found by the with that made what is waited for (`[dyn.suspend]`). If a call of x made a Queue, that with would be the one of x. When it stays open for long, code that nobody can wake any more is not found while other code in the same with still runs. Having an operation that waits is not the problem. A `dyn handler` with a `suspend fn` can be bound as a function when it waits for something made outside, such as a Queue that it takes as a parameter (`q: use Queue[Int]`), for the time of a Clock, or for the host: the with of that Queue finds the `deadlock` as before.

This keeps the first version simple. If use of the experimental feature shows a need, more handlers can be allowed later ("Alternatives").

The following are not allowed either.

- **A `dyn handler` member of an effect (`with x = fn c.M`).** The side that received `c: use Files` does not know which handler implements the member, and cannot check that it is not one of the three kinds above.
- **A handler declared with `handler` that has an init.** That form is deprecated, and `dyn handler` replaces it (`[effect.handler]`).
- **A static `handler`.** It has no parameters and no state, so there is no use in opening it many times. The capability of one opening, `with x = ConsoleLogger`, can be used instead.

When a release is added to H, or an item that the conditions above do not allow is added around its `provide`, the code that writes `fn H` becomes a compile error. For a `dyn handler` that is public to other Pomes, such a change breaks the users, as adding an effect to requires(H) does. Whether `fn H` can be written is decided from the body of H at the place where it is written; the declaration of H does not say it.

### Typing rules

- In `with x = fn H { e }`, each use of the name x in e has the type `fn(P1, ..., Pn) -> use E1 + ... + Em fails F`: the parameters of H, the effects that H implements, and the E of opening H. Its R is the identity x together with the capabilities in the types P1 to Pn, and so is the set that the `use` of its return type records. For `counter = fn State` and an argument of type Int it is `fn(Int) -> use State[Int]`, and a call of it has `{ counter }` in its R. For `reactive = fn ReactiveState` ("Examples of use"), whose first parameter takes the capability `graph`, both sets are `{ reactive, graph }`.
- The type and the E of the with are those of e. Its R is the R of e without x, together with requires(H). The capabilities given to the parameters of H are in the R of e already, through the calls of x.
- **x is polymorphic in the type parameters of H.** Each use of the name x determines the type arguments, as a use of a top-level function with type parameters does. So one `state = fn State` opens a `State[Int]` with `state(0)` and a `State[String]` with `state("title")`. The bounds are checked at each use (E3302). This is an exception to `[fn.block]`, which makes only top-level functions and consts polymorphic. What x is quantified over comes from H, which is declared at the top level, so nothing inside a block has to be generalized by inference.
- Each use is a function of one type. When x is passed to a parameter or bound to another name (`make = state`), it has one type there, as a top-level function with type parameters has. A helper that makes states of two types takes two parameters, and the caller writes `state` twice (`panel(state, state)`).
- Type arguments written at the item are those of every use, and their bounds are checked at the item (E3302). x is then not polymorphic.
- **What a use of x determines cannot contain a capability made inside the with of x** (E4405): neither one that a call of x makes, nor one that another item of the same with or a with inside the body makes. This holds for the type arguments, and for the set of a capability type in P1 to Pn (`graph: use Graph`), which each use determines too. The type arguments of an item that opens a handler have the same limit today (`[effect.with]`). Such an item determines them once, and x determines them at each use. The limit has two effects:
  - Everything a handler opened through x receives lives at least as long as the with that binds x.
  - The handlers opened through one x cannot hold each other, whatever their types are. A state cannot reach itself, so no cycle of references can be made, as with the states opened by a with today.
- **x is Immediate (`[type.effect-bound]`) only when the setup of H does not suspend and every effect that H implements is Immediate.** The effects count because the capabilities of the handlers opened have the identity x: even when the setup does not suspend, if H implements an effect with `suspend fn wait()`, the R of `|| s.wait()`, which captured `s = x()`, is `{ x }`, and it MUST NOT be accepted as an `R: Immediate` (E4302). State satisfies both. Whether a call of x may suspend (E4303) follows from this, as for any function value (`[effect.decl]`).

The rest follows from the current rules.

- The R of an operation on the value of `counter(0)` is `{ counter }`, and the with of `counter = fn State` removes it. It is not the name of an effect, so no with that provides something by name removes it. Whichever state of Int made through one x is read or written, R is the same, and does not show which one is used.
- What was opened, a value that holds it, a function that captured it, and x itself cannot leave the with of x (E4405).

```emel
fn bad() {
  with state = fn State {
    state(0) # E4405
  }
}
```

- A function that receives x writes its result type with the current rules, as `new_row(...) -> Row` does: the set of a `use E` in a result type is the union of those in the parameter types, and the `use State[Int]` in the type of the parameter `count` is one of them (`[type.rules]`). When another parameter has a capability of E, that one counts too: the result of `fn renew(state: fn(Int) -> use State[Int], old: use State[Int]) -> use State[Int] { state(old.get()) }` cannot leave the with of `old` either, although it does not hold `old`. emela-lang/spec#195 discusses whether the set should be decided in another way; this proposal adds nothing to that question and does not wait for it.
- A list of things that hold a state made through x is kept in a state of another with, inside the one of x (`rows` in `total` above). In one with (`with count = fn State, rows = State([])`) it is E4405, because the type of the content of `rows` is determined outside that with.
- Opening `fn State` in the body of a group and using a State made through it from a task is E4405, because the R of the group is decided outside that with.
- A state opened through x and one opened by a with can be in one list (the sets are joined). It can be the right of `by` (`Hits by c`).
- When a parameter of H has a capability type, x cannot be passed to a parameter whose written type has that parameter (`fn(use Graph, Int) -> use State[Int]`): such a type is quantified over the capability, and one use of x takes only the capabilities determined for that use (E4405). A function that gives the capability is passed instead (`|n| reactive(graph, n)`), with the type `fn(Int) -> use State[Int]`.
- **The function passed to `update` cannot capture a value that holds a State.** The capabilities in the type of a captured value are in the R of the function even if they are not read or written, so it is E4301. A row is added to the list above with `rows.set([row, ..rows.get()])`, and not with `rows.update(|rs| [row, ..rs])`. A State opened by a with has the same limit today.
- **A function that puts something made with one argument into a container that is another argument cannot be written.** The sets of the two arguments of `fn add(count: fn(Int) -> use State[Int], rows: use State[List[Row]], name: String)` are different type parameters (`[type.rules]`). The function returns the row, or a new list with the row (`fn add(count: fn(Int) -> use State[Int], rows: List[Row], name: String) -> List[Row]`), and the caller puts it in.

### What cannot be written

These follow from the limit on what a use of x determines. "Type arguments determined in another way" in "Alternatives" compares it with the other choices.

- A list of rows, kept in a state, and the states in the rows through one x. The list needs a with of its own, inside (`rows` in `total` above).
- A structure in which a state holds another state made through the same x, of the same type or another: a linked list of nodes, a graph, or a tree of rows whose depth is known only at run time.
- A state that holds a capability of a with opened later, inside the with of x.
- A function that returns something that holds a state of a type that its caller does not see. It takes a function for each type of state that it makes and keeps (`cell` in `memo` below), so these types are in its signature. The caller gives the same `state` for all of them.

### Examples of use

#### Keeping results, and evaluating later

A function can make the State that keeps a result, so keeping results can be written as an ordinary function that takes a function and returns one. `memoize` and `delay` below take only functions that do not fail (`fails {}`), so that they need not decide whether a failure is kept.

```emel
import Std.Map
import Std.Map.{Map}
import Std.State.{State}

fn memoize[K: Ord, V](
  table: fn(Map[K, V]) -> use State[Map[K, V]],
  f: fn(K) -> V fails {},
) -> fn(K) -> V {
  kept = table(Map.empty())
  |key: K| Map.get(kept.get(), key) match {
    Some(value) -> value
    None -> {
      value = f(key)
      kept.set(Map.insert(kept.get(), key, value))
      value
    }
  }
}

fn delay[A](cell: fn(Option[A]) -> use State[Option[A]], f: fn() -> A fails {}) -> fn() -> A {
  kept = cell(None)
  || kept.get() match {
    Some(value) -> value
    None -> {
      value = f()
      kept.set(Some(value))
      value
    }
  }
}

fn squares(xs: List[Int]) -> List[Int] uses {} {
  with table = fn State {
    square = memoize(table, |n: Int| n * n) # computed once for each n
    List.map(xs, square)
  }
}
```

The R of `squares` is empty, so nothing outside sees that results are kept.

What can be written in this way is **used up inside the with**. These two cannot be written with this proposal either.

- **Taking the result of `memoize(table, f)` out of the with.** It is E4405.
- **Passing it as an argument that takes a function with `uses {}`.** The R of the result has `table`, so it is E4301.

Of what emela-lang/spec#87 asks for, the form that takes a pure function and returns a pure function falls under these. This proposal does not solve it, and it is left to that issue.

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
fn memo[A](
  cell: fn(Option[A]) -> use State[Option[A]],
  graph: use Graph,
  compute: fn() -> A fails {},
) {
  id = graph.id()
  cache = cell(None)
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
  scoped with graph = Tracking()
  with state = fn State, reactive = fn ReactiveState {
    rows = List.map(["a", "b", "c"], |name| Row(name:, count: reactive(graph, 1)))
    total = memo(state, graph, || List.fold(rows, 0, |acc, row| acc + row.count.get()))
    label = memo(state, graph, || "total: #{total()}")
    _ = dbg((label(), label())) # adds up once: ("total: 3", "total: 3")
    List.each(rows, |row| if row.name == "b" { bump(row.count) })
    _ = dbg(label()) # "total: 4"
  }
}
```

- One `state` makes both the state that keeps a result of type Int and the one that keeps a String: each use of the name determines the A of `memo`.
- The value of `reactive(graph, 1)` has the type `use State[Int]`, as any State. `Row` and `bump` are written without knowing whether changes are followed.
- `with count = ReactiveState(graph, 1)` can be written today. This proposal adds making a number of them known at run time, and making a State and returning a function, as `memo` does.
- Functions that perform side effects when a state changes can be kept in a list in a State of an inner with, and the stale ones called again after a write. Such a function cannot capture a handler opened by a with inside the with of that list (E4405), so a handler that has been released is never used by a function called later.
- Reads and writes are in R (`row.count.get()` has `{ reactive, graph }`). They do not leave the withs of `reactive` and `graph`, and the R of a function that uses all of it up inside them is empty.

This example does not replace all of `Std.Reactive` of emela-lang/spec#99. Stopping and cleaning up a function that follows changes, and combining it with computations that wait or with tasks, are not covered here. `Tracking` also keeps what it recorded for each number until the end of its with.

### Handlers that hold an object of the host

On a target where the garbage collector of the host frees memory (JS), a handler that holds an object of the host, for example a `Map` of JavaScript, can also be written without a release, and can be bound as a function. A handler that holds something that has to be closed, as a file or a connection, needs a release there too.

When the external functions that read and write the object are declared without `pure`, `Io` is in requires(H), and stays in the R of `with x = fn H`. Declared as a `pure fn`, it does not. `pure` is a promise of the one who declares it, and the compiler does not check it (`[ext.call]`). Which one to use for a handler that is used up inside its with and cannot be observed outside is a question of convention, and not of the rules of this proposal (emela-lang/spec#88).

### Guidance

These are not rules.

- **When one State is used in one block**, open it with `with n = State(0)`, as today.
- **A function that only reads and writes** takes a `use State[S]`. It works with a State made in either way.
- **A function that makes a value and returns it** returns the plain value S, and the caller makes it a State. The function stays pure, and the caller decides whether it becomes a state, and in which with.
- Only a function that **goes on using the same State after it returned**, or that **returns a structure that holds a State**, takes the function that makes it (`counter`, `new_row`). Its type names no handler, so a test can pass a function that opens another one.
- One `fn State` in a with is enough for states of several types, and is named after the handler (`state`). A second one is written when its states hold those of the first or need another lifetime, or when two names make the code easier to read (`count`, `rows`). A parameter is named after what the function makes with it (`count`, `cell`, `table`), since it makes states of one type.

### Future direction: values bound to an identity

With this proposal, three kinds of values cannot leave a with because of what their types record:

- a capability, of a type `use E`
- a value of a capability-bound type, declared with `uses E` (`Task[A]`)
- the function x of `x = fn H`

In all three, what the type records, and what is checked at the end of the with, is an identity (`[type.rules]`, `[effect.escape]`). For the first two, it was enough to describe this as being bound to a capability. The third one shows the difference: x is not a capability, and its one identity is shared by every handler opened through it. A value of a capability-bound type that such a handler makes is bound to the with of x, and not to that one handler. So "identity-bound" describes the three better than "capability-bound" does.

The specification may need to unify them as one concept in the future. This proposal does not do so, and changes neither the term "capability-bound type" nor its definition ("whose values live only while a capability of E does"). The definition still holds here, because every handler opened through x lives until the end of the with of x. It would no longer hold if one of these handlers could be released earlier (emela-lang/spec#11), since a value that it made could then outlive it. At the latest, the concept has to be reviewed together with that.

### Not in this proposal

- **Mutable containers in the standard library** (`ArrayState`, `MapState`, `SetState`, `ListState`). The idea is that an operation on one element does not copy the whole, and that the operation that takes the content out as an immutable value (`snapshot`), which copies it, has its own name. The standard library can use the `Cell` of `Rootstock.Kernel`, so they can be written without waiting for this proposal (an `ArrayState` was written with the compiler of main 9bcfd3fb, works on JS and WASM, and can be used in a function with `uses {}` and in a `const`). Without this proposal each container needs a with; with it, those declared as a `dyn handler` without a release can be made any number of times. An average O(1) for `MapState` and `SetState` needs hashing (emela-lang/spec#164); with `Ord` it is O(log n).
- **Opening a number known at run time of things that need cleanup** (emela-lang/spec#11).
- **Syntax that says that the sets of capabilities of two arguments are the same, and what decides the set in a result type** (emela-lang/spec#185, emela-lang/spec#195).
- **Taking something that keeps results out of the with, as a pure function or a value** (emela-lang/spec#87, "Examples of use").
- **Tasks bound as a function** ("Alternatives").
- **Binding as a function a handler that makes something that code waits for, such as `Queue`** ("Alternatives").

## Diagnostics

One new code:

- E4412: `x = fn H` where H cannot be bound as a function. The note gives the reason: the `release` of a `provide`, an item of a with that encloses a `provide`, a built-in handler other than State, a handler declared with `handler`, or a handler member. The help is ``= help: open it as an item of `with`: `with x = H(...)` ``; for a static `handler`, which has no parentheses, ``= help: open it once, and use its capability: `with x = ConsoleLogger` ``.

Codes that are also reported for the new item. The helps show the names in the program in place of `State`, `state`, `Hits` and `rows`:

- In a module that does not enable the feature: E1101 at `fn`, one diagnostic with the note of the feature and the help that enables it.
- E1101:
  - `fn H` in an item without a name: ``= help: give it a name: `with x = fn State` ``
  - on the right of `by`: ``= help: write the handler that serves `Hits`, like `Hits by State(...)` ``. A name would no longer provide `Hits`, so the help does not suggest one
  - in a layer: ``= help: a layer cannot bind a handler as a function; write `x = fn State` in a `with` ``. An item of a layer cannot have a name
  - a call as an item (`with c = state(0)`): ``expected a handler, found a call of `state` ``, with ``= help: bind the value with a statement: `c = state(0)` ``
  - a call on the right of `by`: the same message, with ``= help: bind the value with a statement, `c = state(0)`, and write `Hits by c` ``. Both are one diagnostic. Today each of these gives three or four errors and no help (main 2c0b942)
- E2106: the name after `fn` is not a handler (an effect, a layer).
- E3101: type arguments that H does not take. E3302: a type argument does not satisfy its bounds, at the item when it is written there and at the use of x otherwise.
- E4104: parentheses after `fn H`, with ``= help: write the arguments where `x` is called``.
- E4301: when the function passed to `update` only captured a value that holds a capability, the help is ``= help: write `rows.set(...)` with `rows.get()` ``.
- E4302: x is in an R that has to be Immediate, and the setup of H may suspend, or H implements an effect that is not Immediate. The note says which of the two it is.
- E4405: when what leaves was made by a call of x, the label is at the item `x = fn H`. When it enters a type argument of x itself or of an item of the same with, the help is ``= help: open `fn State` in a `with` around this one``. When a task uses something opened in the body of its group, the help is ``= help: open `fn State` before the group``.

## Compatibility

- The feature is experimental, so nothing happens in a Pome that does not enable it. When it is enabled, no current program changes its meaning. `fn` followed by a type name is a syntax error today in an item of a with (with or without a name), on the right of `by` and in an item of a layer (checked with main 2c0b942). With the new rules, only the one in an item with a name is accepted; the others are still E1101. `fn` is a reserved word already, so no name stops being usable.
- The types of current functions do not change. One current rule gets an exception: by `[fn.block]`, a name bound inside a block is not polymorphic, but the name x of an item `x = fn H` is. No current program has such an item, so none changes its meaning.

## Implementation

What changes:

- Syntax: the item of a with, and one diagnostic for a call written as an item or on the right of `by`; the formatter, and the grammars of the editors.
- The language server, as in `[lsp.hover]` and `[lsp.completion]`.
- `emela doc`: show whether a `dyn handler` can be bound as a function (the specification has no section on the form of its output).
- emela-types: which handlers can be bound as a function, the type of x and its type parameters, the limit on what a use of x determines, and how the identity x counts for Immediate. In the prototype, the limit took 32 lines: a type variable made at a use of x belongs to the scope outside the with of x, so the current check of leaks reports a capability that enters it.
- Lowering: each use of x is a function for the type arguments of that use, as a use of a top-level function with type parameters is. For State, its body makes the handler value that an item `State(e)` makes. A `dyn handler` takes the rest of the program after it is opened as a function; passed a function that returns the handler value it receives, it gives that value. The handlers that satisfy requires(H) do not depend on the type arguments. They are decided at the item, and every use of x holds them; when requires(H) is empty, as for State, it holds nothing. This works because H has no release: today a `dyn handler` is not split into a part that opens it and a part that releases it, which a handler with a release would need.
- Until the version that reports E4306 for the names of effects with type parameters (`generic-effects-by-capability`), requires(H) can still contain a type parameter of H (`with s = State[A] { provide { ... } }`), and the item of the with could not decide what to provide. If this feature is implemented before that version, such an H is E4412.

### Prototype

The syntax was not built. The compiler (main 9bcfd3fb) was changed so that a `dyn handler` member of an effect can be opened in an expression, and `with state = fn State` was written as follows: a handler of an effect with a member `State[S](initial: S) -> State[S]`, which opens a State, is opened as `with h = Stateful()`, and each use of `state` is written as the function `|initial| h.State(initial)`. Each such function determines its own S. The compiler was changed further so that S can contain only what can be seen outside the with of h, as in this proposal. The handlers of users were written as members too.

| Checked | Result |
|---|---|
| The example of the Summary, `total`, `counter` with a task, `Slots` with `squares`, `memoize`, `delay`, and `ReactiveState` with `memo` at two types through one `state` | As expected on JS and native |
| `total` with `uses {}`, and called in a `const` | Accepted |
| Passing x to a function with the written result type `-> Row` or `-> use State[Int]` | Accepted, with the current rules |
| Passing x itself to `List.map` and `Array.map`, and writing `5 \|> counter()` | As expected on JS and native |
| Taking the capability, a function that captured it, or x itself out of the with | E4405 |
| States of two types through one x, also in a function with a type parameter, through a helper with two parameters, and read and written from a task | As expected on JS and native |
| A name bound to x (`make = state`), used at two types | E3001 |
| The list of rows through the x of its states, in one with | E4405; with the list in a with inside, as expected on JS and native |
| A handler of a user opened at two types through one x | Accepted by the type check; not run, because the prototype does not compile a user's member with type parameters |
| The list of rows in an item of the same with as x | E4405 |
| A state that holds itself, directly or through a function that captured it, and two states of different types that hold each other | E4405 |
| A state that holds a capability of an inner with, also when it is passed through a generic function | E4405 |
| A capability of an inner with as the argument of a capability parameter of H | E4405; one of an outer with is accepted |
| Passing x, whose H has a capability parameter, as `fn(use State[Int], Int) -> use State[Int]` | E4405; passing `\|n\| x(total, n)` is accepted |
| Opening in the body of a group, and using it from a task | E4405 |
| Two handlers that take the same group as a parameter, one of whose tasks fails | The failure is delivered to the body of the with of the group (JS) |
| Two handlers that wait on the same Queue, which they take as a parameter, when nobody sends to it and a task outside still runs | `deadlock`, found by the with of the Queue (JS) |
| Passing the result of `delay` to an argument with `uses {}` | E4301 |
| Passing to `update` a function that captured a row | E4301 |

The time for a number of writes, including the start of the program (the shortest of three runs). It was measured when each `new state(...)` of an earlier version of this proposal opened a State in an expression, which runs as a call of x does. The arrays are written as many times as they have elements, and the hash table twice as many times.

| Form | JS, 20,000 | JS, 80,000 | WASM, 20,000 | WASM, 80,000 |
|---|---|---|---|---|
| An array with one State for each element | 0.06 s | 0.09 s | 0.03 s | 0.05 s |
| An array that a State holds as a whole `Array` | 0.28 s | 3.67 s | 0.09 s | 1.54 s |
| A hash table that grows | 0.09 s | 0.26 s | 0.04 s | 0.19 s |

### To fix first

Both are defects from before this proposal, and happen with today's standard library alone. They are not a condition for adopting it, and are to be fixed before the feature can be used.

1. **emela-lang/emela#1783: a leak through a value of a type with type parameters is missed.** When a capability of an inner with is put into an outer State through a value of `type Slot[A](st: use State[A])`, it is not E4405, and the handler can be called after its release (main 8d6cc34e). A state can be made to reach itself in the same way, so cycles are not excluded until this is fixed. This proposal makes values that hold a State more common, so programs meet this more often.
2. **emela-lang/emela#1784: the set of a type that holds a capability, written in a type argument of an effect, is taken as empty.** `fn sum(rows: use State[List[Row]])` and `type App(rows: use State[List[Row]])` give E4405 for every value passed (main 8d6cc34e), so a state that holds a list of rows cannot be passed to a function or kept in a field. Until it is fixed, the element is taken as a type parameter (`fn sum[A](rows: use State[List[A]], ...)`).

Fixing only the second makes more programs meet the first, so the first is fixed before it or together with it.

### Not checked

- The item itself: in particular binding a top-level `dyn handler` at several types and running it (a member was tried), providing requires(H) at the item, and the order of the item among the others.
- Whether x is Immediate. In the prototype, a capability opened through another capability is counted by the effect of the latter, so reading a state opened through an effect that also has a member that waits is E4302. The identity x has to be counted by the effects of H instead.
- Combinations with layers and labels, and what memory is left on WASM.
- Soundness in the Lean model of `model/`. It has an invariant that the type of the content of a State names only the resources that can be seen where the State is opened (emela-lang/spec#146, still open). Here each use of x determines its own S, but S names only what can be seen at the item, and the invariant is expected to hold, but this has not been proved.

## Alternatives

- **Add nothing.** The costs in the table of "Workarounds and what they cost" remain.
- **Type arguments determined in another way.** Two things can be chosen: how often the type arguments of H are determined, and whether they can contain what is made inside the with of x. Determined once for the item, they cannot contain it in any case, because an item fixes its type arguments outside its body (`[effect.with]`); this was the rule of an earlier version of this proposal. The three choices that are left were tried in the prototype:

  | | At each use, only what is seen outside (chosen) | Once for the item | At each use, without a limit |
  |---|---|---|---|
  | States of `Int` and `String` through one x | Accepted | E3001; two items are needed | Accepted |
  | A list of rows and the states of the rows through one x | E4405; two withs are needed | E3001; two withs are needed | Accepted |
  | A state that holds itself, or two states that hold each other | E4405 | E4405 | Accepted, and a cycle of references is made |
  | A state that holds a function using an inner Queue, used up inside the with of the Queue | E4405 | E4405 | Accepted |
  | The same, taken out of the with of the Queue | E4405 | E4405 | E4405 |
  | A handler whose release uses an argument, opened with the capability of an inner with | E4405 | E4405 | Accepted, so its release must not wait for the end of the with of x |

  - **Once for the item** was not chosen because a with needs an item for each type of state, although all of them live equally long, and the code that adds a state of a new type has to change the with. It needs no exception to `[fn.block]`. In exchange it reports type arguments that are not determined (E4107), which a use of x leaves open, as a use of a top-level function does.
  - **Without a limit** was not chosen because states can hold each other. On the targets that count references (WASM and native), the memory in a cycle can stay in use until the program ends; in an earlier prototype on native, 1000 rings left 4000 allocations. Handlers with a release would need another rule as well.

  The chosen rule is expected to accept every program that the rule "once for the item" accepts, except one in which the type at one use of x is determined only by another use. Removing the limit later is expected to reject no program, and adding it later would reject programs. Neither has been checked.
- **A type `newable H` for x, and an expression `new x(...)` that opens H.** This was an earlier version of this proposal, in which the type arguments are determined at each `new`, without a limit. It was changed after isoshigi pointed out in the review that its type names a concrete handler, and that cycles of references become possible. Not chosen because a function that receives x would name a handler in its type (`state: newable State`), and could not be given another one; because it adds two keywords, a kind of type and an expression; and because the rule on the set of a result type would have to count `newable H`.
- **A built-in effect `States` whose operation makes a State, and an expression `handler: E { ... }` that makes a handler** (isoshigi/emela-spec#1, a draft by isoshigi for the same problem). `with s = States()` opens the effect, `s.make(0)` has the type `use State[Int]`, and an ordinary function returns a handler of a user by writing it as an expression. It can do things that this proposal cannot:
  - A state can hold another one of the same with. So a list of rows and the states in the rows need one with, and linked lists and graphs can be written. The runtime cuts the cycles at the end of the with.
  - `States` has no type parameters, so it can be provided by name. A function with `uses { States }` needs no parameter for it, and the types of the states that it makes and keeps are not in its signature.
  - A handler written as an expression has no place for a release, so nothing has to be checked in the body of a handler as E4412 does.

  Not chosen for these reasons. States that can hold each other make cycles of references, whose memory needs a mechanism of its own in the runtime. `make` needs an exception to the rule that an operation does not return a capability (E4406), and a rule of its own for the set of a result type. `States` makes only the built-in State, so a function that is to work with another handler of State too has to take a function all the same. With `x = fn H`, a `dyn handler` that exists can be opened many times as it is, including one that wraps an object of the host, a case that the draft leaves open. The expression `handler: E { ... }` does not conflict with this proposal, and can be considered on its own.
- **Open a handler member of an effect in an expression** (`with state = Runtime.State { state(0) }`, `runtime.State(0)`), with an effect `Runtime` or `States` that has State as a member. Not chosen because the function type of x already hides the handler from the code that receives it, so the effect would add a declaration and a handler without hiding more. It also has costs of its own:
  - When the effect also has a member that waits, requiring the effect by name makes every function that opens a State through it not Immediate (E4302 in the trial), and a member that waits without being declared so is missed.
  - The effect does not say whether the handler that implements the member has a release.
  - A State could not be opened in a function with `uses {}` when the effect is required by name (E4301).
  - A handler member fits where opening is a part of the abstraction, as `Files.Open` is.
- **Add a type `Mut[S]` that wraps a State, and a built-in effect whose operation makes one.** `stateful.new(0)` returns a `Mut[S]`, whose field `state` is the capability of the State. Not chosen because it is a mechanism for State only, `.state` has to be written, and a typing rule is needed that holds only for the field of `Mut`.
- **Open no region, and have an effect `Mut` in R that only the entry of a launch provides.** A statement `mut x = State(0)` makes a State that can go anywhere. Not chosen because no with removes it, so a function that makes a State and uses it up is not pure either, and `Mut` is in every R up to main. Opening one `fn State` in main lets states go almost as far.
- **Show nothing in R, and exclude it from the check of leaks.** Not chosen because a function with an empty R could return a different value at each call.
- **Allow a handler with a release, and run the releases together at the end of the with.** The typing rules of this proposal allow it: what a handler opened through x receives outlives the with of x, so the releases can run there in the reverse order of opening. This relies on the limit on what a use of x determines. If the limit is removed later, it has to stay for the handlers with a release, or their releases need another rule. Not chosen for the first version because a way to clean up one of them earlier has to be decided too, which is what emela-lang/spec#11 covers, and because the implementation has to open and release a handler in two separate steps ("Implementation"). It would not remove the conditions on the items that enclose a `provide` either: a handler that makes a group or a Queue of its own would still be excluded. Running the releases at the end of the with has not been tried. Allowing it later does not change the programs written with the rules of this proposal.
- **Allow a handler member.** For `x = fn Files.Open` and `x = fn c.Open`, allowing a release is not enough: the declaration of a member says neither whether its handler has a release nor whether it makes a group or a Queue of its own. A form that names the handler (`x = fn H().M`) does not have this problem, because the implementation of M is known at the item. It can be added later.
- **Tasks bound as a function** (`with task = fn TaskGroup().Task { a = task(f) }`). The item opens the group once, and each call of `task` starts one task in it. The failure of a task is delivered to the body of that with, and the group interrupts the remaining tasks and waits for them, so a `Task` has nothing to do at the end. With `task = |f| tasks.start(f)` in its place, this works as expected today (main 2c0b942, JS). Not chosen because today's `Tasks` causes no trouble, and two points remain. It can be added later.
  - Whether one `task` can start tasks with results of different types has not been tried. The rule for the type arguments of x allows it, but `Task` is a member, which has to be opened through the group that the item opened, and members are not allowed in this proposal.
  - `Task` would have `join` as a `suspend fn`, so `task` would not be Immediate, and a call of it would count as a call that may suspend. `tasks.start` is an operation that does not suspend.
- **Allow a handler that makes something that code waits for**, a built-in one (`Queue`, `Semaphore`, `Generator`) or a `dyn handler` that opens one around its `provide`. One Queue for each waiting task could be made as its signal, so things that wait, as Queue and Semaphore do, could be written as an ordinary `dyn handler` instead of being built in. Not chosen because `deadlock` would be found only when all the code inside the with of x waits. At run time, x would also have to know which with a Queue it makes belongs to. Adding it later does not change the rules of this proposal.

Alternatives for single rules:

- **Other words and spellings.** `fn` says what x is: a function, whose parameters are those of the handler. It is a reserved word, so the language gets no new keyword. Its cost is that it says neither that many handlers can be opened nor how long they live. Compared:
  - `many` (`with state = many State`). It is a plain and short word, and says what the item is for: a number of states. Not chosen because `state` looks like a collection of states, and nothing shows that it is a function that has to be called. It would also be a new contextual keyword.
  - `newable` (`with state = newable State`), the word of earlier versions of this proposal. It says that the item makes nothing yet and that many can be made from it. Not chosen because it is a coined word for what `new` can be applied to, and this proposal no longer has an expression `new x(...)`.
  - `handler` (`with state = handler State`). It is a reserved word too, and says that State is the handler and not the effect. Not chosen because `state` looks like the handler itself, and not like a function that opens one.
  - `open` (`with state = open State`). It is the word that the specification uses for what a call of x does. Not chosen because the item looks as if it opened a State itself.
  - `opener` and `repeatable`. They name what x is or what can be done with it. Not chosen because each would be a new contextual keyword that still does not say that x is a function.
  - `dyn` (`with state = dyn State`). Not chosen because it would not mean what it means in `dyn handler`: a `dyn handler` can also be opened by an item, once.
  - No word (`with state = State`). Not chosen because x would be a capability or a function depending on how the name is declared ("Syntax"), and because parentheses left out by mistake would no longer be reported where they are missing.
  - `mut` (`with state = mut State`). It is short, and is already in `[kw.future]`. Not chosen because it is misread on a handler without an operation that changes something, and looks like a variable that can be bound again (`mut x = ...`).
  - `stateful` (`with state = stateful State`). Not chosen because it is misread on a handler without a state, and in `stateful State` two words with the same meaning are side by side.
  - `State.New`, a `dyn handler` in the module `State`, used as `with state = State.New`. Not chosen because leaving out the parentheses of `State.New(0)` would again mean something else than a mistake, and the handler would need a second name for this purpose, also one of a user.
- **Named arguments at a call of x** (`state(initial: 0)`). Not chosen because x is a function value, which has no parameter names (`[fn.args]`). The parameter that received x could not have them either.
- **Count only the items of the withs around `provide` that are opened, and not those that are overridden.** In `with AppBase(), Quiet { with log = Log { provide { ... } } }`, when Quiet overrides the handler with a release in AppBase, `fn H` could be written. The E, requires(H) and captures(H) of a with do not count overridden items either (`[effect.with]`, `[type.rules]`). Not chosen because it can be allowed later, when a program needs it, without changing any program.
- **Reject any layer in the withs around `provide`, without looking inside.** Whether `fn H` can be written would not depend on changes to the content of a layer. Not chosen because layers that contain no handler with a release could not be used either.
- **Provide requires(H) where x is called.** Not chosen because the handler opened could go on using a handler after the with that provided it has ended. Provided at the item of the with, the rules of `with x = H(...)` are enough.
- **Do not allow a handler whose requires(H) is not empty.** Not chosen because it would shut out the handlers that use `Io`, as those that wrap an object of the host.
- **Have the declaration of a `dyn handler` say that it has no release.** Adding a release would then be an error at the declaration, and not at the uses. Not chosen because it needs syntax for the mark, and a handler whose author forgot it could not be bound as a function. requires(H) is not written in the declaration either, and is decided by the body, and adding to it breaks the users; writing only the release would not make compatibility visible from the declaration.
- **Allow `fn H` as an item without a name, on the right of `by` and in a layer.** Not chosen because there would be no name to call, or it would add another kind of element to R. Passing x does the same with named items alone. Adding it later does not change the programs written with the rules of this proposal.
- **Make it part of `dyn-handler`, without an experimental feature of its own.** Not chosen because `dyn-handler` is stable now, and the removal of the old form of `handler` has started with it (`[effect.handler]`). As one feature, either that would have had to wait for `x = fn H`, or `x = fn H` would be stable before it has been tried enough.

## Prior art

- **Showing reads and writes of mutable places in types by region, and removing them only where they cannot be observed from outside**: the heap effect of Koka (`st<h>`), and the `ST` monad of Haskell. Both tell regions apart by a type parameter, and remove them on the condition that it is not left in the result. A region there can hold references of any type, which refer to each other.
- **Separating a name from a mutable place, and making the reference to the place a first-class value**: the reference cells (`ref`) of the languages of the ML family. Reads and writes are not in types.
- **Reference counting and cycles**: an implementation that frees memory by counting references alone does not free cycles. Users write weak references, or a separate process looks for cycles.

## Open questions

## Decision
