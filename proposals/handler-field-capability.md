---
title: The capabilities given to a handler are in the R of the with that opens it
authors: [Alliana]
status: implemented
issue:
touches: [glossary.context, effect.use, effect.with, effect.handler, effect.layer, type.rules, lsp.hover]
requires: []
related: [handler-member-gaps, handler-member-gaps-2, capability-identity]
pr: 58
decided: 2026-12-26
implementation: emela-lang/emela#1257
---

# The capabilities given to a handler are in the R of the with that opens it

## Summary

A handler can hold, in a field, a capability that an enclosing with made (`handler IntQueueSink(queue: use Queue[Int])`). Today, calling an operation of it through `self` adds nothing to the requirements of the handler, so the R of the with that opens the handler does not show that its body may wait for that capability. This proposal adds the capabilities in the arguments given to the init to the R of the with that opens the handler, in the same way as the capabilities that a closure captures are part of its R.

```emel
import Std.Queue.{Queue, QueueClosed}
import Std.Task.{Task}

effect IntSink {
  suspend fn put_int(n: Int) -> () fails QueueClosed
}

handler IntQueueSink(queue: use Queue[Int]): IntSink {
  init(queue: use Queue[Int]) { Self(queue:) }

  suspend fn put_int(n, resume) {
    self.queue.offer(n)
    resume(())
  }
}

fn main() -> () fails QueueClosed {
  with q = Queue[Int](capacity: 1), group = Task.Group() {
    _ = group.start(|| {
      with IntQueueSink(queue: q) { # today: R of this with is {}; with this proposal: { q }
        s <- IntSink
        s.put_int(1)
        s.put_int(2) # waits until the other task takes from q
      }
    })
    _ = group.start(|| {
      _ = q.take()
      _ = q.take()
    })
  }
}
```

## Motivation

- R says what a piece of code needs from outside, and whether it may suspend is decided from it (E4303, `[type.effect-bound]`). The with of `IntQueueSink(queue: q)` waits for `q`, which another task, outside the with, takes from. Its R is `{}` today, because requires(H) leaves out the calls through fields (`[effect.use]`, `[effect.handler]`).
- The body of an fn operation must not suspend (E4303), but a with of such a handler inside it is accepted, and the operation then suspends. With emela 0.29.2 (JS), `emela check` reports nothing for the program below (with `IntSink` and `IntQueueSink` of the Summary), and `emela run` ends with `interrupted` and exit code 130, from inside `run`:

  ```emel
  effect Run {
    fn run() -> () fails QueueClosed
  }

  handler Runner(q: use Queue[Int]): Run {
    init(q: use Queue[Int]) { Self(q:) }

    fn run() {
      with IntQueueSink(queue: self.q) {
        s <- IntSink
        s.put_int(1)
        s.put_int(2) # q has room for one: this waits, inside an fn operation
      }
    }
  }

  fn main() -> () fails QueueClosed {
    with q = Queue[Int](capacity: 1) {
      with Runner(q:) {
        r <- Run
        r.run()
      }
    }
  }
  ```

  With this proposal, the R of the with is `{ q }`, which is not Immediate, and the body of `run` is E4303.
- Without an fn operation, the check of E4303 is not involved, but the R is still wrong. `get` below has no uses clause, and its inferred R is `{}` today, so the program ends with `interrupted` although another task offers the value (emela 0.29.2, JS). With this proposal, the R of `get` is `{ q }`, and the program prints `got 42`:

  ```emel
  import Std.Console.{SystemConsole}
  import Std.Queue.{Queue, QueueClosed}
  import Std.Task.{Task}

  effect Recv {
    suspend fn recv() -> Int fails QueueClosed
  }

  handler FromQueue(q: use Queue[Int]): Recv {
    init(q: use Queue[Int]) { Self(q:) }

    suspend fn recv(resume) { resume(self.q.take()) }
  }

  fn get(q: use Queue[Int]) -> Int fails QueueClosed {
    with FromQueue(q:) {
      r <- Recv
      r.recv()
    }
  }

  fn main() -> () fails QueueClosed {
    with q = Queue[Int](capacity: 1), tasks = Task.Group() {
      _ = tasks.start(|| q.offer(42))
      with c = SystemConsole { c.print_line("got #{get(q)}") }
    }
  }
  ```
- A closure already works this way: the capabilities in the types of the values it captures are in its R (`[effect.use]`). A handler that holds a capability in a field is the same situation, and is the only place where a capability can be used without appearing in any R.

## Proposal

### Meaning

- An item of a with captures all the capabilities in the types of the arguments it gives to the init: captures(H) for `H(a)`, captures(E.M(a)) for `E.M(a)`. The R of the with contains them, next to requires(H). What the init does with them does not matter: it can put them in a field, use them, pass them to a handler member it opens, or leave them.
- The capabilities in a type are those that a closure capturing a value of that type captures: also inside `List[use Queue[Int]]`, `(use Queue[Int], Int)`, a type with a field of type `use Queue[Int]`, and a capability-bound type. A capability in the uses clause of a function type is not one of them, for a closure as for an item: it enters R where the function is called. A handler whose init has no parameters captures nothing, whatever its type arguments are.
- The captured capabilities are separate from the requirements. The arguments of init are evaluated outside the with (`[effect.with]`), so a captured capability comes from outside: no item of the same with or layer provides it, it does not decide the initialization order, and it makes no cycle (E4101). This matters when the set has the name of an effect. In the program below, `Named` holds a `Ticket` of the outer `Desk`, and `Loud`, which provides `Desk` in the same with, requires `Label`, which `Named` provides. The program works today and keeps working; if `Desk` were a requirement of `Named`, it would be a cycle:

  ```emel
  type Ticket(n: Int) uses Desk

  effect Desk {
    fn issue() -> Ticket
  }

  effect Label {
    fn label() -> Int
  }

  handler Loud: Desk {
    fn issue() {
      l <- Label
      Ticket(n: l.label())
    }
  }

  handler Named(t: Ticket): Label {
    init(t: Ticket) { Self(t:) }

    fn label() { self.t.n + 1 }
  }

  fn both() -> Int { # uses { Desk }: the outer Desk
    outer <- Desk
    t = outer.issue()
    with Loud, Named(t:) {
      d <- Desk
      d.issue().n
    }
  }
  ```
- The same holds when the init uses what its arguments bring. The init of `Cached` below opens `Named(t:)`, so its R has the set of `t`, which is not in requires(Cached). `with Loud, Cached(t:)` in place of `Loud, Named(t:)` in `both` is not a cycle, as today:

  ```emel
  handler Cached(n: Int): Label {
    init(t: Ticket) {
      with Named(t:) {
        l <- Label
        Self(n: l.label())
      }
    }

    fn label() { self.n }
  }
  ```
- The with that made the capability removes it from R, as for any other use of it. Outside that with, R does not change.
- What the init needs from its own requirements is in requires(H), as today. With `Ticket`, `Desk` and `Label` as above, `Desk` is a requirement of `Keeper`, which another item of the same with can provide:

  ```emel
  handler Plain: Desk {
    fn issue() { Ticket(n: 1) }
  }

  handler Keeper(t: Ticket): Label {
    init() {
      d <- Desk
      Self(t: d.issue())
    }

    fn label() { self.t.n + 10 }
  }

  fn main() -> () {
    with Plain, Keeper() { # Plain provides Desk to the init of Keeper
      l <- Label
      dbg(l.label()) # 11
      ()
    }
  }
  ```
- requires(H) is made from the R of the init without the capability sets of the parameters of the init, and from the Rs of the operation bodies and of release without the capability sets of the fields and the capability of `self`, which ends with the body. This holds for an inner handler as well, whose requirements are those of the outer handler.
- In an operation body and in release, the special rule for calls through fields is removed: a capability held in a field is in R as any other. For E4302, E4303 and E4305, each capability set in the type of the field counts as the effects of the capability type or capability-bound type it belongs to (`use E1 + E2` has two), wherever that is in the declared type (a tuple, a field of `Box`).
- In release, calling a suspend fn of a field still makes Async a requirement of the handler, as today.

Changes to the specification:

- `[effect.use]`: the bullet on calls through `self` is replaced by what an item captures, and by how a capability held in a field counts in an operation body and in release.
- `[effect.with]`: the captured capabilities are not among the requirements that items of the same with satisfy.
- `[effect.handler]`: requires(H) refers to its definition in `[type.rules]`, and so do the bullets on inner handlers and on `fn name by e`. The bullet on fields of type `use E` says where the capability comes from.
- `[effect.layer]`: the initialization order is decided from requires(H) as defined in `[type.rules]`, and the captured capabilities remain in the R of the with.
- `[type.rules]`: captures(H), captures(E.M(a)) and captures(c.M(a)) have one definition, and are added to the R of the rows of with; requires(H) is defined as in Meaning; a layer contributes the captures of its items. The bullet on what a closure captures says that the uses clause of a function type does not count.
- `[glossary.context]`: the term captures(H).
- `[lsp.hover]`: the `uses` line of a handler and of a layer also shows the captured capabilities.

## Diagnostics

- None are added. E4301, E4302, E4303 and E4305 report the capability as for any other element of R.

## Compatibility

- Outside the with that made the capability, no R changes, so the R of `main`, of a test and of every function whose uses clause names only effects is unchanged. The exception is a value whose type records an effect that nothing used: the result of `fn none() -> List[Ticket] uses {} { [] }` records `Desk` (`[type.rules]`), so a with that gives it to an init (`with Many(ts: none())`) has `Desk` in its R, and is E4301 in `main`. A closure that captures the same value is E4301 today.
- Inside it, the R of a with that gives the capability to an init gains the capability, and so does the inferred R of a function without a uses clause that contains the with. A program gets a new compile error only where that R is checked and the capability is not in it already:
  - a body that must not suspend (E4303), when the capability's effect is not Immediate and the body calls a suspend fn operation in such a with, or calls such a function (`get(self.q)` in an fn operation). A body that only opens the handler and calls fn operations has no call that may suspend, and stays accepted (`[effect.decl]`);
  - such a call after resume in a suspend fn (E4305);
  - an `R: Immediate` parameter (E4302), for a closure that does not capture the capability itself: `on_click(|| with Waiter(s: self.s) { 0 })` in an operation body, which captures only `self`.
- A closure that captures the capability itself already has it in its R, so it is an error today as well: `|| with IntQueueSink(queue: q) { ... }` where the expected type has `uses {}` (E4301), and `on_click(|| with Waiter(s: c) { 0 })` (E4302).
- An init whose R has the set of an argument today, through a closure that captures the argument (`read = || t.n`), no longer requires it. `with Loud, Cached(t:)` with such an init is E4101 today, and compiles. In `with Cached(t:), Noisy()`, where `Noisy` provides `Desk`, `Noisy` is initialized first today, and the written order is kept with this proposal.
- The result of a program can change without a compile error: where a wait was cut off because the R did not show it, the program now goes on (`get` in the Motivation ends with `interrupted` today, and prints `got 42` with this proposal).
- The new errors err on the safe side. R says that `q` was given to a handler, not whether the handler waits for it, so it also has a capability that the init does not use: with `handler Ignore(n: Int): Wait { init(c: use Clock) { Self(n: 4) } ... }`, where `Wait` has `suspend fn wait() -> Int`, an fn operation whose body calls `wait` in `with Ignore(c:)` runs today, and is E4303 with this proposal. A program that does not wait can become an error. The same holds for a handler that uses it without waiting. The one below only completes a Deferred and resumes on the spot; an fn operation whose body calls `pause` in a with that opens it runs to its end today, and is E4303 with this proposal:

  ```emel
  handler Recorder(d: use Deferred[Int]): Pause {
    init(d: use Deferred[Int]) { Self(d:) }

    suspend fn pause(n, resume) {
      self.d.complete(n)
      resume(())
    }
  }
  ```

  Whether this can be made more precise is left to the redefinition of Immediate (emela-lang/spec#46).
- In emela-lang/emela (std, examples, tests) and in the examples of the specification, 56 handlers have a field of a capability type. None of the programs becomes a compile error: every with that opens one is in a function without a uses clause or in the same function as the with that made the capability, and none is in a body that must not suspend. Nearly half of them fill the field with a handler member opened by their own init, which is not an argument. std and the examples have no such handler.
- The inferred R of five functions in the tests of emela-types grows by the capability (`closing`, `closing_local` and `opened` in `handlers/member.rs`, and `as_item` and `unused` in `capabilities.rs`). `unused` is the only one that gives a capability to an init of a handler that does not use it. The snapshots of these functions and the doc comments that describe the current rule change with the implementation.

## Implementation

- emela-types:
  - add the capabilities in the types of the arguments of an item to the R of the with, for a handler and for a handler member, also on the right of `by` and in a layer;
  - leave the sets of the parameters of the init out of the R of the init when requires(H) is made. The satisfaction of requirements in a with, the initialization order and what lowering passes to a handler then change only for the closures of Compatibility;
  - remove the special case for calls through `self`, and remove the sets of the fields from the R of an operation body and of release at the end of the body. The rule for release is kept;
  - in the checks of E4302, E4303 and E4305, count each capability set of a field in the R of a body as the effects of the capability type or capability-bound type it belongs to in the declared type of the field. These checks count such a set as Immediate today, so without this the example of the Motivation would still be accepted.
- emela-driver: show the captured capabilities in the hover of handlers and layers.

## Alternatives

- Make the capabilities in the fields part of requires(H), with exceptions for the items of the same with and for the initialization order. Every rule that uses requires(H) would need the exception; a separate set states once that a captured capability comes from outside the with.
- Keep the current rule, and look into the handler at each with to find what it waits for. The check would have to follow the fields through every handler, which is what R is for.
- Make the capability a requirement only when an operation of it is called. This follows the current wording more closely, but a field that is only passed on (to another function, or to a handler member) would be missed, and closures do not work this way.
- Add the effect of the field (`Queue[Int]`) instead of the capability (`q`). A capability is not widened to its effect (`[effect.use]`), and the effect would have to be provided by name, which it is not.
- Count only the capabilities that the init puts in a field, passes to a handler member it opens, or uses. R would not have a capability that is given and left unused, but the definition has to follow every way from an argument to a use, and versions of it kept missing one. For a handler member it cannot be followed at all: the item does not name the handler that implements the member.

## Prior art

## Open questions

## Decision

Adopted by Allianaab2m without the approvals of two members of the Core team.
