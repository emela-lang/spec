---
title: Generators, for, and handlers without resume
authors: [Alliana]
status: draft
issue: emela-lang/spec#46
touches: [diag.list, glossary.context, glossary.terms, grammar.lex, grammar.decl, grammar.expr, intro.premises, kw, kw.reserved, kw.contextual, kw.future, kw.non-keyword, module.resolution, fn.loop, error.defect, effect.decl, effect.use, effect.handler, effect.async, effect.host, type.inference, task, task.group, ext.decl, ext.call, ext.boundary, ext.c-host, dyn.suspend, lib.layers, api.std.clock, open.list, open.next, target.js.value, target.js.abort, target.native.event-loop, target.wasm.external, fmt.signature, lsp.hover, lsp.code-action, cmd.test.outcome, api.std.generator (new), api.std.seq (new)]
requires: [handler-field-capability, host-side-effects]
related: [handler-member-gaps-2]
---

# Generators, for, and handlers without resume

## Summary

A generator is a computation that produces values one at a time: it stops at `yield` and is continued by `next`. A program uses generators through `for` and the functions of `Std.Seq`, or steps them with `next`. The implementation of a suspend fn operation returns its result as a value, and no longer receives `resume`; an external function that waits is declared with `uses { Async }`.

```emel
## Every item of a paged API, one at a time. The requests go to whichever Http handler is outside.
fn items(base: String) -> ()
  fails ConnectionFailed | InvalidUrl | ResponseNotText
  uses { Yield[Item, ()], Http } {
  loop page(n: 1) {
    res = Http.get("#{base}/items?page=#{n}")
    batch = parse_items(res.body)
    if List.is_empty(batch) {
      ()
    } else {
      for item <- Seq.from_list(batch) { yield item }
      page(n + 1)
    }
  }
}

with Platform {
  for item <- items("https://api.example.com") {
    if item.id == target { break } # the generator is closed: page 2 is not fetched
    save(item)
  }
}
```

A generator can also be given a value at each step. Here the body yields questions, and each answer decides what it asks or returns next:

```emel
import Std.Generator.{Done, Generator, Yield, Yielded}

## Asks for what it needs. The value of `yield` is the answer.
fn order(name: String) -> String uses { Yield[String, String] } {
  drink = yield "Hello #{name}, tea or coffee?"
  if drink == "tea" {
    leaf: String = yield "Green or black?"
    "#{leaf} tea for #{name}"
  } else {
    "coffee for #{name}"
  }
}

fn main() {
  with talk = Generator(order) {
    dbg(talk.next("Ann")) # Yielded("Hello Ann, tea or coffee?"): the first input is `name`
    dbg(talk.next("tea")) # Yielded("Green or black?"): "tea" is the value of the first `yield`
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
- A program cannot express a sequence produced step by step (the items of a paged API, the lines of a file, the nodes of a tree) except as a whole List, a callback, or a task and a Queue. `for`, `yield` and `break` are reserved for this (`[kw.future]`).
- Recursion and `loop` repeat a step whose next state the code itself computes. They do not separate the code that produces the values from the code that uses them: a function that walks the pages of an API has to take what to do with each item as a callback, and the callback can stop the walk only by failing. A task and a Queue separate the two, but the program chooses a capacity, closes the queue, escapes QueueClosed, and the producer runs ahead of what is used. With `yield` and `for`, the producer runs only when the next value is asked for, and leaving the `for` ends it.
- In a conversation, a protocol or a search, the code outside steps the code inside and answers it at each step. This is hard to write with the operations of an effect: an operation does not return control to the outside until it has its answer. A generator returns to the outside at each `yield`, and the input of the next `next` is the answer.

## Proposal

### Meaning

#### Generators

- `Generator` is a built-in effect and a built-in handler of the same name (`[api.std.generator]`). The effect has E as an error set parameter, declared so by the effect itself (it appears only in the `fails` of `next`); the handler also has R, the effects of the body, as a set parameter, as `Group` and `Background` have (`[task.group]`). R is a requirement of the handler, not part of the effect, so a capability of a generator is `use Generator[Y, I, A, E]`:

  ```emel
  @intrinsic
  effect Generator[Y, I, A, E] {
    suspend fn next(input: I) -> Step[Y, A] fails E
  }

  @intrinsic
  handler Generator[Y, I, A, E, R](
    body: fn(I) -> A fails E uses { Yield[Y, I], R },
  ): Generator[Y, I, A, E]
  ```

  The type arguments are inferred from `body`; a program writes `with g = Generator(...)`.
- `with g = Generator(body) { ... }` makes a generator from `body: fn(I) -> A fails E uses { Yield[Y, I], R }`. g is a capability, so it cannot leave the with (`[effect.escape]`), and when the with ends while the generator is stopped, its release closes it.
- `g.next(input)` runs the body until it yields or ends, and returns `Yielded(y)` or `Done(a)` (`enum Step[Y, A]`). The first `next` passes its input to the body as the argument; each later `next` passes its input as the value of the `yield` that gave the value the previous `next` returned, and continues the code that stopped there.
- The body and the tasks started inside it MAY all yield. Code that yields stops there, and the values wait in the order in which they were yielded (the order of tasks, exhaustion). `next` returns the first value that waits; the code that yielded it stays stopped until the next `next` continues it. While the generator is stopped, the other tasks inside it keep running.
- The body ends after the tasks started inside it: a group inside the body closes its tasks when its body ends (`[task.group]`), so no value is yielded after `Done`.
- When `next` is called while another call of `next` on the same generator has not returned, it waits, and the calls are served in the order in which they started to wait, as for `take` of a Queue (`[task.queue]`).
- A call of `next` that is interrupted before it returns leaves the line; the generator is not closed. The code it continued keeps running, and the value it yields, or the end of the body, is returned by the next call of `next`. The input of that call then has no `yield` to go to, and is discarded. The same holds when the code that gave the last value has ended (a task inside the body that was interrupted): the input of the next `next` is discarded.
- Only `Yield` stops `next`. An operation of another effect that the body calls is a request to the handlers outside the with, as for any code in it: R is a requirement of the handler `Generator`, so it appears in the R of the with.
- A failure of the body is the failure of `next` (E). A task inside the body that fails while the generator is stopped closes its siblings as usual (`[task.group]`); the failure reaches the body when the next `next` continues it, and that `next` fails with it.
- Calling `next` on a generator that has returned `Done(a)` returns `Done(a)` again. Calling it on a generator whose body failed fails again with the same error. Values are immutable, so the same result can be given any number of times.
- Closing a stopped generator interrupts it at the `yield` it stopped at: the releases of the withs inside it run, from the inside out, and nothing after the `yield` runs. A failure of a task inside it that has not reached the body follows the rule for a group interrupted from outside (`[task.group]`).
- The R of a release (`[effect.handler]`) MUST NOT contain Yield (E4016). A release therefore never stops a generator, also while the generator is being closed. A handler has no set type parameters (E4009), so the R of its release is always known and the check is exact.
- `Yield[Y, I]` is a built-in effect with one operation, a suspend fn that takes a Y and returns an I. The operation has no name: it is called only by the expression `yield x`, and there is no form that calls it through an effect alias or a capability. The value of `yield x` is the I given to the next `next`. `yield` is a reserved word (`[kw.reserved]`). Only the handler `Generator` provides Yield (E4003 for a handler of it).
- The I of a `Yield[Y, I]` is the one written in the uses clause. When it is not written there, the uses of the value of `yield` and the inputs given to `next` determine it. When nothing does, it is `()`. `for` and the functions of `Std.Seq` run generators whose I is `()`; an I other than `()` comes from the input of `next`.

#### Suspend fn operations

- A suspend fn operation, like an fn operation, takes the parameters of its declaration and returns the value of its body as its result. It does not take `resume`.
- The body may suspend: it may call external functions that wait and suspend operations of other effects. A failure of the body is the failure of the operation, in the caller's E.
- The `suspend` of the declaration stays: it tells the caller where another task may run (`[effect.decl]`). The implementation is written `fn`, whether the operation is a suspend fn or not; whether its body may suspend follows from the declaration. E4004 (an implementation whose `suspend` differs from the declaration) is retired.
- Calling a suspend operation stops the caller until the operation has its result; other tasks may run meanwhile. How an implementation stops and continues the caller is not observable, and is not described with generators.
- Removed, because a program cannot hold a continuation any more: a second resume (defect), a discarded continuation (unwinding as interrupted at the end of its group), E4305, the defect for a failure after resume, the rule that the body of a suspend fn is `()`, and rules 2 to 4 of `[dyn.suspend]`.
- `[effect.async]`: Async is added to the requirements of a handler only by calling what requires it. The rule that a use of `resume` other than a direct call adds Async is removed.

#### External functions that wait

- An external function that waits for the host is declared with Async in its uses clause (`fn sleep_milliseconds(ms: Int) -> () uses { Async }`), not as a `suspend fn`. What the call does and adds to R does not change: in JS the host function returns a Promise and receives an `AbortSignal` as its last argument (`[target.js.external]`, `[target.js.abort]`), and in C it reports its completion later (`[ext.c-host]`).
- The uses clause of an external function contains host kinds and Async (`[ext.call]`). A `pure fn` (host-side-effects, emela-lang/spec#56) has none.
- After this, `suspend` is written only in the declarations of an effect: its operations and handler members. An operation still has no uses clause (E1211): whether it waits for the host depends on its handler, so its declaration cannot say it.

#### for and break

- `for x <- e { body }` evaluates e as the body of a generator, and runs `body` for each value e yields, with x bound to it. e is an expression whose R contains `Yield[Y, ()]`; it is not evaluated before the loop. The other effects of e are in the R of the `for`, as for any other code.
- `for` is a statement whose value is `()`. When e ends, the `for` ends; when e fails, the `for` fails with it.
- `break` is an expression of type Never. It ends the innermost `for` that lexically encloses it. It takes no value. It is a compile error outside a `for`, and inside an anonymous function or a local fn in the body of a `for` (E3113). Leaving a `for` by `break`, by a failure of `body` or by an interruption closes the generator.
- `for x <- e { body }` means

  ```emel
  with g = Generator(|_| e) {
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

  with `break` leaving the loop.
- The pattern on the left of `<-` is an irrefutable pattern (`for (i, item) <- ...`). Its type is determined by e: `body` is checked after e.
- A `for` whose body contains `yield` is itself an expression that yields, and can be the right side of another `for`. There is no `for ... yield` form.
- `[fn.loop]`: "There is no for or while. Repetition is written with recursion, with a loop expression (below), or with functions such as `List.map` and `List.fold`." becomes "There is no while. Repetition is written with recursion, with a loop expression (below), with functions such as `List.map` and `List.fold`, or, over the values that a generator yields, with `for`."
- `[intro.premises]`: "Continuations are one-shot only" is removed, because a program has no continuation. "There is no loop syntax." becomes "There is no loop that repeats by changing a variable: `for` binds a new variable for each value."

#### Std.Seq

- `Std.Seq` has the functions on sequences. A sequence is passed as a function value, because an argument is evaluated before the call; below, `Seq[A, E, R]` stands for `fn() -> () fails E uses { Yield[A, ()], R }`.
- The functions that transform a sequence are themselves code that yields, so they can be the right side of `for` (`for item <- Seq.take(|| items(url), 30) { ... }`). The functions that consume a sequence return a value.
- The functions given to them are pure. A transformation that uses effects is written as a `for` that yields.

  ```emel
  pub fn map[A, B, E, R](seq: Seq[A, E, R], f: fn(A) -> B) -> () fails E uses { Yield[B, ()], R }
  pub fn filter[A, E, R](seq: Seq[A, E, R], keep: fn(A) -> Bool) -> () fails E uses { Yield[A, ()], R }
  pub fn take[A, E, R](seq: Seq[A, E, R], n: Int) -> () fails E uses { Yield[A, ()], R }
  pub fn scan[A, S, E, R](seq: Seq[A, E, R], init: S, f: fn(S, A) -> S) -> () fails E uses { Yield[(S, A), ()], R }

  pub fn to_list[A, E, R](seq: Seq[A, E, R]) -> List[A] fails E uses { R }
  pub fn find[A, E, R](seq: Seq[A, E, R], matches: fn(A) -> Bool) -> Option[A] fails E uses { R }
  pub fn fold[A, S, E, R](seq: Seq[A, E, R], init: S, f: fn(S, A) -> S) -> S fails E uses { R }
  ```

- `scan` yields the accumulated value after the element, with the element (`(f(acc, x), x)`). Stopping on an accumulated value is `find` over `scan`.
- The functions that stop early (`take`, `find`) close the generator when they stop.
- `Seq.from_list(xs)` yields the elements of xs in order: `pub fn from_list[A](xs: List[A]) -> () uses { Yield[A, ()] }`. It is in `Std.Seq`, not in `List`, because `List.each(xs, f)` already exists and Emela has no overloading.
- Transformations nest as function values (`Seq.filter(|| Seq.map(|| items(url), f), keep)`). For more than one step, a function with a `for` that yields reads better.

### Syntax

```ebnf
for_stmt   = "for" pattern "<-" expr block ;
break_expr = "break" ;
yield_expr = "yield" expr ;
```

`for`, `break` and `yield` move from `[kw.future]` to `[kw.reserved]`.

In `[grammar.decl]`, the implementations of operations in a handler lose `[ "suspend" ]` from 0.30 (both the form with a block and the form with `by`). So does `fn_decl`. `suspend` stays in the declarations of operations and handler members of an effect (`op_sig`, `member_sig`).

## Diagnostics

- [ ] E3113: `break` outside a `for` (``break` is only allowed inside `for``), including inside an anonymous function or a local fn in the body of a `for`.
- [ ] E4016: Yield in the R of a release (``a release cannot `yield` ``).
- [ ] E4017: an implementation written `suspend fn`, with or without `resume` (``the implementation of `wait` cannot take `resume` ``), with a code action that rewrites it when `resume` is called directly once at the end.
- [ ] E1407: a top-level `suspend fn` (help: ``write `uses { Async }` instead of `suspend` ``), with a code action.
- [ ] E5002: Async is allowed in the uses clause of an external function that is not a `pure fn`.
- [ ] Retired: E4305, and E4004 from 0.30.

## Compatibility

- It lands in 0.30 as a breaking change, without an experimental feature, together with handler-field-capability, generator, exhaustion and concurrency-primitives, on top of host-side-effects (emela-lang/spec#56). They depend on each other, and a feature that a module enables cannot choose the runtime and the version of std, which the whole program shares. The old forms are compile errors from 0.30, with code actions where the rewrite is mechanical.
- The rewrite is mechanical: write `fn` for `suspend fn`, remove the `resume` parameter and replace the final `resume(x)` by `x`. The diagnostic comes with a code action that does it when `resume` is called directly once at the end. Other uses of `resume` have no mechanical rewrite; std and the examples have none.
- What can no longer be written, with the replacement (emela-lang/emela#1078):

  | Today | Replacement |
  |---|---|
  | Wait for an external function, then `resume(v)` once | Return the value |
  | Call `resume` in a callback of a non-suspending external function | Call an external function with `uses { Async }`. The host operation can now be cancelled when the caller is interrupted |
  | `resume(())`, then hand the rest to a task | Start the task, then return |
  | Code after `resume` | Write it before the return |
  | End without calling `resume` (the caller is interrupted) | `fail` with an error of the operation, or end the enclosing `Task.Group` |
  | Store `resume` and call it from another operation | A Queue or a Semaphore in a field of the handler (handler-field-capability) |

- What is lost without `resume` (emela-lang/emela#1078), and what generators give back:
  - Among generators that a program runs itself, it chooses which one to continue, so a scheduler or a virtual clock over its own generators can be written.
  - Continuing one chosen task among the tasks of a `Task.Group` (a virtual clock over the tasks of the code under test, a mock that orders responses) is not possible with `next`. Answering one chosen waiting task is what request queues do (emela-lang/spec#13).
- `for`, `break` and `yield` are reserved from 0.30 (`[kw.future]`), so no program uses them as identifiers.
- No program that does not implement a suspend fn changes.

## Implementation

- emela-syntax: `for`, `break`, `yield x`.
- emela-types: `Generator` and `Yield` as built-in effects and handlers with set parameters (as TaskGroup), the typing of `for` by its expansion, the new form of suspend fn implementations and the errors for the old forms, and the removal of the rules for `resume`.
- The backends already compile functions that may suspend to resumable code (`[target.js.start]`). A generator is the same resumable code, stepped by `next`. A `for` over a generator whose R is Immediate is compiled to a plain loop when the generator does not stop for anything but `yield`.
- std: rewrite the 30 implementations of suspend fns, add `Std.Seq` with `Seq.from_list`.

## Alternatives

- Keep `resume` and add generators beside it. There would be two mechanisms for suspension, and the rules for `resume` would stay.
- Make `next` return every request of the body, not only `yield`. A program that uses a generator would forward every request it does not know by hand.
- Add, beside `next`, a lower-level form that returns every request, so that a program can answer requests other than `yield`. The side that only wants the values would have to answer or pass on the effects of the body, and a stopped generator would be a continuation that a program can hold and order again, which removing `resume` takes away.
- Define tasks and groups on top of `Generator`, so that a program could write its own. It needs operations with type parameters (E1213), effects with set parameters (E4009) and a number of generators decided at run time (E4405) in the language, only for this. `Task.Group` and `Task.Background` stay built in, beside `Generator`.
- Keep `next` for std only, and let programs use generators only through `for`. A program could not walk two sequences in step, pass a value in at each `yield`, or let several tasks take from one sequence without a task and a Queue for each. What this would avoid is settled by rules instead: calls wait in order, an ended generator gives its result again, and closing is not an operation.
- Discard the input of the first `next`. A value passed by the program would reach nothing.
- Remove the input of `next`. The type would be `Yield[Y]`, with fewer rules, but an answer would have to go through State, and the types would not catch a step that forgets to set it. Adding the input later would add a type argument to Yield and Generator, which is a breaking change.
- Make `next` on an ended generator a defect, or prevent it by types. A defect is a mistake found only at run time, while giving the same result again is well defined; types would need values that can be used at most once, which the language does not have.
- Make `yield` from a task a defect, or forbid Yield in the R of a task. Forbidding it by types needs a constraint that a set does not contain an effect, because the combinators take the R of their tasks as a type parameter. Letting tasks yield in order is well defined, and lets a generator hand out values that are produced concurrently.
- Make a second `next` while one is running a defect. With tasks that yield and tasks that take values from one generator, waiting in order is the meaning a program expects.
- Make `yield` in a release a defect only while the generator is being closed. The type check is exact for releases, and a value at the end can be yielded at the end of the body instead.
- `break` with a value, labels, or a `while` condition on `for`. Finding a value and stopping on accumulated state are written with `find` and `scan` of `Std.Seq`, and stopping from a function called by the body with a failure and `escape`. A value for `break` can be added later.
- A `for` that names a function to continue, as a loop expression does. It can stop, accumulate and return a value, but reads as a loop expression rather than a walk over a sequence.
- A trait for sequences, so that `for x <- xs` works on a List directly. The right side of `for` would be a value, so a call such as `items(url)` would have to be wrapped, and the trait would need effect set parameters. It can be added later as sugar.
- `List.each(xs)` for the elements of a List. `List.each(xs, f)` already exists, and Emela has no overloading by the number of arguments. Retiring `List.each(xs, f)` in favour of `for` would free the name, at the cost of a breaking change for a common function.
- `for ... yield`. A `for` that contains `yield` already yields.
- More functions in `Std.Seq` (`take_while`, `enumerate`, `fold_until`). Each is a few lines with `for` or the functions above, and can be added in a patch release when programs need it.

## Prior art

- Generators that receive a value at each resumption: generators in JavaScript, where the input of the first `next` is discarded, and in Python, where the first value sent must be `None`.
- A comprehension over values produced one at a time, with `<-` for drawing a value: the `for` of Scala.

## Open questions


## Decision
