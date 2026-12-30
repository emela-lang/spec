---
title: Generators, for, and handlers without resume
authors: [Alliana]
status: implemented
issue: emela-lang/spec#46
touches: [diag.list, glossary.context, glossary.terms, grammar.lex, grammar.decl, grammar.expr, intro.premises, kw, kw.reserved, kw.future, kw.non-keyword, kw.annotation, module.resolution, fn.loop, error.defect, effect.decl, effect.use, effect.handler, effect.async, effect.host, type.rules, trait.builtin, task, task.group, ext.call, ext.c-host, dyn.suspend, dyn.memory, lib.layers, open.list, target.unspecified, target.js.abort, fmt.block, lsp.completion, lsp.code-action, cmd.test.outcome, api.std.generator (new), api.std.seq (new)]
requires: [handler-field-capability, host-side-effects]
related: [handler-member-gaps-2]
pr: 60
decided: 2026-12-26
implementation: emela-lang/emela#1259
---

# Generators, for, and handlers without resume

## Summary

A generator is a computation that produces values one at a time: it stops where it yields a value and is continued by `next`. It yields through a capability that it is given (`out.yield(x)`). A program uses generators through `for` and the functions of `Std.Seq`, or steps them with `next`. The implementation of a suspend fn operation returns its result as a value, and no longer receives `resume`.

```emel
## Every item of a paged API, one at a time. The requests go to whichever Http handler is outside.
fn items(out: use Yield[Item, ()], base: String) -> ()
  fails ConnectionFailed | InvalidUrl | ResponseNotText
  uses { Http } {
  loop page(n: 1) {
    res = Http.get("#{base}/items?page=#{n}")
    batch = parse_items(res.body)
    if List.is_empty(batch) {
      ()
    } else {
      for item <- Seq.from_list(batch) { out.yield(item) }
      page(n + 1)
    }
  }
}

with Platform() {
  for item <- |out| items(out, "https://api.example.com") {
    if item.id == target { break } # the generator is closed: page 2 is not fetched
    save(item)
  }
}
```

A generator can also be given a value at each step. Here the body yields questions, and each answer decides what it asks or returns next:

```emel
import Std.Generator.{Done, Generator, Yield, Yielded}

## Asks for what it needs. The result of `out.yield` is the answer.
fn order(out: use Yield[String, String], name: String) -> String {
  drink = out.yield("Hello #{name}, tea or coffee?")
  if drink == "tea" {
    leaf = out.yield("Green or black?")
    "#{leaf} tea for #{name}"
  } else {
    "coffee for #{name}"
  }
}

fn main() {
  with talk = Generator(order) {
    dbg(talk.next("Ann")) # Yielded("Hello Ann, tea or coffee?"): the first input is `name`
    dbg(talk.next("tea")) # Yielded("Green or black?"): "tea" is the result of the first `yield`
    talk.next("green") match {
      Yielded(question) -> dbg("one more question: #{question}")
      Done(result)      -> dbg("result: #{result}") # "result: green tea for Ann"
    }
    ()
  }
}
```

```emel
handler SystemClock: Clock {
  # no resume and no suspend: the value of the body is the result
  fn sleep(ms) { sleep_milliseconds(ms) }
  fn now() { Instant.from_unix_milliseconds(now_milliseconds()) }
}
```

## Motivation

- A handler that waits is written with a continuation: it receives `resume` and calls it when it has the result. emela-lang/spec#46 lays out a model in which the runtime decides what runs and the host only does I/O; a continuation that a program can hold does not fit it.
- `resume` is an ordinary function value. It can be stored, called twice, called from another task, or dropped, and each of these needs a rule at run time: a second resume is a defect, a dropped one unwinds as interrupted at the end of its group, E4305 forbids suspending after it, a failure after it is a defect at the top level, the body of a suspend fn must be `()`, and any use of it other than a direct call adds Async to the handler. In std (Clock, FileSystem, Http, Process, Tcp) and the examples, every implementation calls an external function, waits, and calls `resume(v)` once at the end. The other uses appear only in the tests of these rules (emela-lang/emela#1078).
- When the caller of an operation is interrupted, a host operation can be cancelled only if the implementation waited for it with an `@external suspend fn`. A callback that calls `resume` cannot be cancelled (emela-lang/emela#1078).
- A program cannot express a sequence produced step by step (the items of a paged API, the lines of a file, the nodes of a tree) except as a whole List, a callback, or a task and a Queue. `for` and `break` are reserved for this (`[kw.future]`).
- Recursion and `loop` repeat a step whose next state the code itself computes. They do not separate the code that produces the values from the code that uses them: a function that walks the pages of an API has to take what to do with each item as a callback, and the callback can stop the walk only by failing. A task and a Queue separate the two, but the program chooses a capacity, closes the queue, escapes QueueClosed, and the producer runs ahead of what is used. With `yield` and `for`, the producer runs only when the next value is asked for, and leaving the `for` ends it.
- In a conversation, a protocol or a search, the code outside steps the code inside and answers it at each step. This is hard to write with the operations of an effect: an operation does not return control to the outside until it has its answer. A generator returns to the outside at each `yield`, and the input of the next `next` is the answer.

## Proposal

### Meaning

#### Generators

- `Generator` is a built-in effect and a built-in handler of the same name (`[api.std.generator]`). The effect has E as an error set parameter, declared so by the effect itself (it appears only in the `fails` of `next`); the handler also has R, the effects of the body, as a set parameter, as `Group` and `Background` have (`[task.group]`). R is a requirement of the handler, not part of the effect, so a capability of a generator is `use Generator[Y, I, A, E]`:

  ```emel
  @intrinsic
  effect Yield[Y, I] {
    suspend fn yield(value: Y) -> I
  }

  @intrinsic
  effect Generator[Y, I, A, E] {
    suspend fn next(input: I) -> Step[Y, A] fails E
  }

  @intrinsic
  handler Generator[Y, I, A, E, R](
    body: fn(use Yield[Y, I], I) -> A fails E uses { R },
  ): Generator[Y, I, A, E]
  ```

  The type arguments are inferred from `body`; a program writes `with g = Generator(...)`.
- `with g = Generator(body) { ... }` makes a generator from `body: fn(use Yield[Y, I], I) -> A fails E uses { R }`. g is a capability, so it cannot leave the with (`[effect.escape]`), and when the with ends while the generator is stopped, its release closes it.
- `g.next(input)` runs the body until it yields or ends, and returns `Yielded(y)` or `Done(a)` (`enum Step[Y, A]`, which derives Eq and Show, so that a test can compare the result). The first `next` passes its input to the body as the second argument; each later `next` passes its input as the result of the `yield` that gave the value the previous `next` returned, and continues the code that stopped there.
- The body and the tasks started inside it MAY all yield. Code that yields stops there, and the values wait in the order in which they were yielded (the order of tasks, exhaustion). `next` returns the first value that waits; the code that yielded it stays stopped until the next `next` continues it. While the generator is stopped, the other tasks inside it keep running.
- The body ends after the tasks started inside it: a group inside the body closes its tasks when its body ends (`[task.group]`), so no value is yielded after `Done`.
- When `next` is called while another call of `next` on the same generator has not returned, it waits, and the calls are served in the order in which they started to wait, as for `take` of a Queue (`[task.queue]`).
- A call of `next` that is interrupted before it returns leaves the line; the generator is not closed. The code it continued keeps running, and the value it yields, or the end of the body, is returned by the next call of `next`. The input of that call then has no `yield` to go to, and is discarded. The same holds when the code that gave the last value has ended (a task inside the body that was interrupted): the input of the next `next` is discarded.
- Only a `yield` through the capability of the generator stops its `next`. An operation of another effect that the body calls is a request to the handlers outside the with, as for any code in it: R is a requirement of the handler `Generator`, so it appears in the R of the with.
- A failure of the body is the failure of `next` (E). A task inside the body that fails while the generator is stopped closes its siblings as usual (`[task.group]`); the failure reaches the body when the next `next` continues it, and that `next` fails with it.
- Calling `next` on a generator that has returned `Done(a)` returns `Done(a)` again. Calling it on a generator whose body failed ends again with the same error or defect. Values are immutable, so the same result can be given any number of times.
- Closing a stopped generator interrupts it at the `yield` it stopped at: the releases of the withs inside it run, from the inside out, and nothing after the `yield` runs. One that still runs after an interrupted `next` is interrupted where it waits, and the release of the generator waits until the body and its tasks have unwound. The body of a generator on which `next` was never called does not run. A failure of a task inside it that has not reached the body follows the rule for a group interrupted from outside (`[task.group]`).
- A release (`[effect.handler]`) MUST NOT use a capability of Yield (E4016), whether it is in its R or in a field of the handler. A handler may keep the capability in a field for its operations.
- A release can still reach a `yield` through an operation of another effect whose handler has the capability, since the R of the release has only that effect. While the body runs to its end, the value goes to `next` as any other. While the generator is being closed, no `next` comes, and the `yield` waits as code that nothing continues. Finding this by types would need the R of an operation to say what its handler does.
- `Yield[Y, I]` is a built-in effect with one operation, the suspend fn `yield`, which takes a Y and returns the I given to the next `next`. Only `Generator` provides it (E4003 for a handler of it), and only as a capability: the body receives it as its first argument, conventionally named `out`, and calls `out.yield(x)`. There is no syntax for it, and nothing provides Yield by name, so it is not written in a uses clause.
- The capability is an ordinary one (`[effect.use]`, `[effect.escape]`). It can be passed to a function (`out: use Yield[Y, I]`), captured by a task inside the body, and given to a handler inside the body. It cannot leave the body (E4405), so no code yields to a generator that has ended. Where generators are nested, the capability decides which of them receives the value, and the code of the inner one can yield to the outer one.
- The Y and I of the capability are those of its type. In an anonymous function whose parameter has no type annotation, the calls of `yield` and `next` determine them, as for any type (`[type.inference]`); when nothing does, it is E4107. `for` and the functions of `Std.Seq` run generators whose I is `()`; an I other than `()` comes from the input of `next`.

#### Where `@intrinsic` is declared

- `[lib.layers]`: "A new `@intrinsic` is declared in core, not in std" becomes "An `@intrinsic` that programs do not use by name is declared under `Rootstock`; one that they use by name can be in std". `[kw.annotation]` and E2201 say "the bundled sources" accordingly, not "the bundled core". `Generator` and `Yield` are new, and programs import them by name as they import `Queue`. Under `Rootstock` a program could not name them, and as a core module with a short name they would reserve `generator.emel`. They cannot be written in Emela either, since only a built-in effect or handler has set parameters (E4009). What Rootstock keeps from programs is the declarations that they must not touch, not the ones they use.

#### Suspend fn operations

- A suspend fn operation, like an fn operation, takes the parameters of its declaration and returns the value of its body as its result. It does not take `resume`.
- The body may suspend: it may call an `@external suspend fn` and suspend operations of other effects. A failure of the body is the failure of the operation, in the caller's E.
- `suspend` is written only in a declaration without a body: an operation or a handler member of an effect (`[effect.decl]`), or an external function (`[ext.decl]`). There it says what the body, which the reader does not see, may do. An fn with a body does not have it: the implementation of an operation is written `fn`, and whether its body may suspend follows from the declaration. E4004 (an implementation whose `suspend` differs from the declaration) is retired.
- Calling a suspend operation stops the caller until the operation has its result; other tasks may run meanwhile. How an implementation stops and continues the caller is not observable, and is not described with generators.
- Removed, because a program cannot hold a continuation any more: a second resume (defect), a discarded continuation (unwinding as interrupted at the end of its group), E4305, the defect for a failure after resume, the rule that the body of a suspend fn is `()`, and rules 2 to 4 of `[dyn.suspend]`.
- `[effect.async]`: Async is added to the requirements of a handler only by calling what requires it. The rule that a use of `resume` other than a direct call adds Async is removed.

#### for and break

- `for x <- e { body }` runs `body` for each value that e yields, with x bound to it. e is a function `fn(use Yield[Y, ()]) -> A`, whose result is discarded, so an A that is not determined, as when e ends with `fail` or `panic`, is not an error; in `with g = Generator(...)` it is E4107. Its E and R are in those of the `for`. An expression that is not such a function, such as a List, is a type error (E3001), whose help names `Seq.from_list` for a List, and an anonymous function `|out| ...` otherwise.
- A function that takes only the capability is written by its name (`for x <- ticks { ... }`). One that takes more is called in an anonymous function (`for item <- |out| items(out, url) { ... }`), and code written in place is the body of one (`for x <- |out| { ... } { ... }`).
- `for` is an expression of type `()`. It can be the body of an anonymous function or of an arm. When e ends, the `for` ends; when e fails, the `for` fails with it.
- `break` is an expression of type Never. It ends the innermost `for` that lexically encloses it. It takes no value. It is a compile error outside a `for`, and inside an anonymous function, a local fn or the right side of another `for` in the body of a `for` (E3113). It is not an error, so no `escape` catches it. Leaving a `for` by `break`, by a failure of `body` or by an interruption closes the generator.
- `for x <- e { body }` means

  ```emel
  with g = Generator(|out, _| e(out)) {
    loop step() {
      g.next(()) match {
        Yielded(x) -> {
          body
          step()
        }
        Done(_) -> ()
      }
    }
  }
  ```

  with `break` leaving the loop, and `out` and `g` names that neither e nor `body` can refer to. e is evaluated once, inside the generator, when the loop starts.
- The capability is made anew for each `for`. A local fn, and an anonymous function bound to a variable, are not generalized over the capability that they take, so passing one that was defined outside the `for` as e is E4405. The same holds today for a function that takes a capability of a Queue. A top-level fn, or an anonymous function written as e, takes it.
- The pattern on the left of `<-` is an irrefutable pattern (`for (i, item) <- ...`). Its type is determined by e: `body` is checked after e.
- The body of a `for` can yield to a generator around it: `|out| for x <- e { out.yield(f(x)) }` is a sequence again. There is no `for ... yield` form.
- In the implementation of an fn operation whose R is not Immediate, a `for` is E4303 also when it only walks a List, since `next` is a suspend fn (`[effect.decl]`). It has no rule of its own: written in a function of its own, whose R is Immediate, it is allowed.
- `[fn.loop]`: "There is no for or while. Repetition is written with recursion, with a loop expression (below), or with functions such as `List.map` and `List.fold`." becomes "There is no while. Repetition is written with recursion, with a loop expression (below), with functions such as `List.map` and `List.fold`, or, over the values that a generator yields, with `for`."
- `[intro.premises]`: "Continuations are one-shot only" is removed, because a program has no continuation. "There is no loop syntax." becomes "There is no loop that repeats by changing a variable: `for` binds a new variable for each value."

#### Std.Seq

- `Std.Seq` has the functions on sequences. A sequence is a function that takes the capability, as the right side of `for` is; below, `Seq[A, E, R]` stands for `fn(use Yield[A, ()]) -> () fails E uses { R }`.
- The functions that transform a sequence return one, so their calls nest and can be the right side of `for` (`for item <- Seq.take(ticks, 30) { ... }`). The functions that consume a sequence return a value.
- The functions given to them are pure. A transformation that uses effects is written as a `for` that yields.

  ```emel
  pub fn map[A, B, E, R](seq: Seq[A, E, R], f: fn(A) -> B fails {} uses {}) -> Seq[B, E, R]
  pub fn filter[A, E, R](seq: Seq[A, E, R], keep: fn(A) -> Bool fails {} uses {}) -> Seq[A, E, R]
  pub fn take[A, E, R](seq: Seq[A, E, R], n: Int) -> Seq[A, E, R]
  pub fn scan[A, S, E, R](seq: Seq[A, E, R], init: S, f: fn(S, A) -> S fails {} uses {}) -> Seq[(S, A), E, R]

  pub fn to_list[A, E, R](seq: Seq[A, E, R]) -> List[A] fails E uses { R }
  pub fn find[A, E, R](seq: Seq[A, E, R], matches: fn(A) -> Bool) -> Option[A] fails E uses { R }
  pub fn fold[A, S, E, R](seq: Seq[A, E, R], init: S, f: fn(S, A) -> S) -> S fails E uses { R }
  ```

- `scan` yields the accumulated value after the element, with the element (`(f(acc, x), x)`). Stopping on an accumulated value is `find` over `scan`.
- The functions that stop early (`take`, `find`) close the generator when they stop. `take` with an `n` of 0 or less yields nothing and does not start the sequence.
- `Seq.from_list(xs)` yields the elements of xs in order: `pub fn from_list[A](xs: List[A]) -> Seq[A, {}, {}]`. It is in `Std.Seq`, not in `List`, because `List.each(xs, f)` already exists and Emela has no overloading.
- Transformations nest (`Seq.filter(Seq.map(|out| items(out, url), f), keep)`). For more than one step, a function with a `for` that yields reads better.

### Syntax

```ebnf
expr = ... | "for" pattern "<-" expr block | "break" ;
```

`for` and `break` move from `[kw.future]` to `[kw.reserved]`. `yield` leaves `[kw.future]` and is an ordinary name, so that it can be the name of the operation.

In `[grammar.decl]`, the implementations of operations in a handler lose `[ "suspend" ]` from 0.30 (both the form with a block and the form with `by`).

## Diagnostics

- E3113: `break` outside a `for` (``break` is only allowed inside `for``), including inside an anonymous function, a local fn or the right side of another `for` in the body of a `for`.
- E4016: a capability of Yield used by a release, from its R or from a field of the handler (``a release cannot `yield` ``).
- E4017: an implementation written `suspend fn`, with or without `resume` (``the implementation of `wait` cannot take `resume` ``), with a code action that rewrites it when `resume` is called directly once at the end.
- E3001: the right side of `<-` in a `for` is not a function. Only this error is reported for it, with the helps above.
- E4303: for a `for`, the reason is ``this `for` may suspend``, and the help also proposes a function of its own.
- E2201: the message says "the bundled sources".
- Retired: E4305, and E4004 from 0.30.

## Compatibility

- It lands in 0.30 as a breaking change, without an experimental feature, together with handler-field-capability, generator, exhaustion and concurrency-primitives, on top of host-side-effects (emela-lang/spec#56). They depend on each other, and a feature that a module enables cannot choose the runtime and the version of std, which the whole program shares. The old forms are compile errors from 0.30, with code actions where the rewrite is mechanical.
- The rewrite is mechanical: write `fn` for `suspend fn`, remove the `resume` parameter and replace the final `resume(x)` by `x`. The diagnostic comes with a code action that does it when `resume` is called directly once at the end. Other uses of `resume` have no mechanical rewrite; std and the examples have none.
- What can no longer be written, with the replacement (emela-lang/emela#1078):

  | Today | Replacement |
  |---|---|
  | Wait for an external function, then `resume(v)` once | Return the value |
  | Call `resume` in a callback of a non-suspending external function | Call an `@external suspend fn`. The host operation can now be cancelled when the caller is interrupted |
  | `resume(())`, then hand the rest to a task | Start the task, then return |
  | Code after `resume` | Write it before the return |
  | End without calling `resume` (the caller is interrupted) | `fail` with an error of the operation, or end the enclosing `Task.Group` |
  | Store `resume` and call it from another operation | A Queue or a Semaphore in a field of the handler (handler-field-capability) |

- What is lost without `resume` (emela-lang/emela#1078), and what generators give back:
  - Among generators that a program runs itself, it chooses which one to continue, so a scheduler or a virtual clock over its own generators can be written.
  - Continuing one chosen task among the tasks of a `Task.Group` (a virtual clock over the tasks of the code under test, a mock that orders responses) is not possible with `next`. Answering one chosen waiting task is what request queues do (emela-lang/spec#13).
- `for` and `break` are reserved from 0.30 (`[kw.future]`), so no program uses them as identifiers. `yield` has been reserved, so no program changes when it becomes a name.
- No program that does not implement a suspend fn changes.

## Implementation

- emela-syntax: `for` and `break`; `yield` is no longer a reserved word.
- emela-types: `Generator` and `Yield` as built-in effects and handlers with set parameters (as TaskGroup), the typing of `for` by its expansion, without E4107 for an undetermined A, the new form of suspend fn implementations and the errors for the old forms, and the removal of the rules for `resume`.
  - Tests of a `for` whose A is not determined, one that ends with `fail` and one that ends with `panic`:

    ```emel
    for x <- |out| {
      out.yield(1)
      fail Boom
    } {
      dbg(x)
    }

    for x <- |out| {
      out.yield(1)
      panic("boom")
    } {
      dbg(x)
    }
    ```
- The backends already compile functions that may suspend to resumable code (`[target.js.start]`). A generator is the same resumable code, stepped by `next`. A `for` over a generator whose R is Immediate is compiled to a plain loop when the generator does not stop for anything but `yield`.
- std: rewrite the 30 implementations of suspend fns, add `Std.Seq` with `Seq.from_list`.

## Alternatives

- Keep `resume` and add generators beside it. There would be two mechanisms for suspension, and the rules for `resume` would stay.
- Declare an external function that waits with Async in its uses clause (`fn ... uses { Async }`), not as a `suspend fn`. What a call adds is written before `fn`: nothing for `pure fn`, `Io` for `fn`, `Io` and Async for `suspend fn` (host-side-effects). Waiting alone would be written in the uses clause, which otherwise says which hosts have the function.
- Make `next` return every request of the body, not only `yield`. A program that uses a generator would forward every request it does not know by hand.
- Add, beside `next`, a lower-level form that returns every request, so that a program can answer requests other than `yield`. The side that only wants the values would have to answer or pass on the effects of the body, and a stopped generator would be a continuation that a program can hold and order again, which removing `resume` takes away.
- Define tasks and groups on top of `Generator`, so that a program could write its own. It needs operations with type parameters (E1213), effects with set parameters (E4009) and a number of generators decided at run time (E4405) in the language, only for this. `Task.Group` and `Task.Background` stay built in, beside `Generator`.
- Keep `next` for std only, and let programs use generators only through `for`. A program could not walk two sequences in step, pass a value in at each `yield`, or let several tasks take from one sequence without a task and a Queue for each. What this would avoid is settled by rules instead: calls wait in order, an ended generator gives its result again, and closing is not an operation.
- Discard the input of the first `next`. A value passed by the program would reach nothing.
- `for` as a statement only. The body of an anonymous function or an arm would need a block around it, and the value of a block that ends with a `for` a rule of its own.
- Do not count a `for` whose generator and body do not suspend as a call that may suspend (E4303). It would be a rule for `for` alone, and the same code written with `next` would still be E4303.
- Remove the input of `next`. The type would be `Yield[Y]`, with fewer rules, but an answer would have to go through State, and the types would not catch a step that forgets to set it. Adding the input later would add a type argument to Yield and Generator, which is a breaking change.
- Make `next` on an ended generator a defect, or prevent it by types. A defect is a mistake found only at run time, while giving the same result again is well defined; types would need values that can be used at most once, which the language does not have.
- Make `yield` from a task a defect, or forbid a task to capture the capability. Forbidding it by types needs a constraint that a set does not contain a capability, because the combinators take the R of their tasks as a type parameter. Letting tasks yield in order is well defined, and lets a generator hand out values that are produced concurrently.
- Make a second `next` while one is running a defect. With tasks that yield and tasks that take values from one generator, waiting in order is the meaning a program expects.
- Make `yield` in a release a defect only while the generator is being closed. The type check finds every direct use in a release, and a value at the end can be yielded at the end of the body instead.
- `break` with a value, labels, or a `while` condition on `for`. Finding a value and stopping on accumulated state are written with `find` and `scan` of `Std.Seq`, and stopping from a function called by the body with a failure and `escape`. A value for `break` can be added later.
- A `for` that names a function to continue, as a loop expression does. It can stop, accumulate and return a value, but reads as a loop expression rather than a walk over a sequence.
- A trait for sequences, so that `for x <- xs` works on a List directly. The trait would need effect set parameters. It can be added later as sugar.
- `List.each(xs)` for the elements of a List. `List.each(xs, f)` already exists, and Emela has no overloading by the number of arguments. Retiring `List.each(xs, f)` in favour of `for` would free the name, at the cost of a breaking change for a common function.
- `for ... yield`. The body of a `for` can yield already.
- Provide Yield by name: `yield x` as an expression whose R contains `Yield[Y, I]`. Yield has type parameters, so a generic function that takes a function and makes a generator could receive its values or not, depending on type arguments that it treats as unknown (emela-lang/spec#57). With a capability, which generator receives a value does not depend on types, and a `for` over an expression that yields nothing is a type error instead of a loop that never runs.
- Keep `yield x` as a short form of `out.yield(x)`. It needs a rule for which capability it uses: with nested generators there are two in scope, and one in a field (`self.out`) is not found by it. Adding it later would reserve `yield` again, which breaks programs that use it as a name.
- Keep `yield` reserved, and allow it only as the name of an operation. It needs a rule of its own in the grammar, only to leave room for the short form.
- More functions in `Std.Seq` (`take_while`, `enumerate`, `fold_until`). Each is a few lines with `for` or the functions above, and can be added in a patch release when programs need it.

## Prior art

- Generators that receive a value at each resumption: generators in JavaScript, where the input of the first `next` is discarded, and in Python, where the first value sent must be `None`.
- A comprehension over values produced one at a time, with `<-` for drawing a value: the `for` of Scala.

## Open questions

## Decision

Adopted by Allianaab2m without the approvals of two members of the Core team.
