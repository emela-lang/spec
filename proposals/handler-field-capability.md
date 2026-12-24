---
title: The capabilities in the fields of a handler are requirements of the handler
authors: [Alliana]
status: draft
issue:
touches: [effect.use, effect.handler, type.rules]
requires: []
related: [handler-member-gaps, handler-member-gaps-2, capability-identity]
---

# The capabilities in the fields of a handler are requirements of the handler

## Summary

A handler can hold, in a field, a capability that an enclosing with made (`handler IntQueueSink(queue: use Queue[Int])`). Today, calling an operation of it through `self` adds nothing to the requirements of the handler, so the R of the with that opens the handler does not show that its body may wait for that capability. This proposal makes the capability sets of the fields of a handler part of requires(H), in the same way as the capabilities that a closure captures are part of its R.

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
  with q = Queue[Int](capacity: 1), group = Task.Group {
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
- A closure already works this way: the capabilities in the types of the values it captures are in its R (`[effect.use]`). A handler that holds a capability in a field is the same situation, and is the only place where a capability can be used without appearing in any R.

## Proposal

### Meaning

- The capability set of each field of a handler (of a capability type `use E`, or of a capability-bound type, `[type.rules]`) is part of requires(H). It is decided when an item of a with runs the init (`[effect.handler]`), so the R of the with contains exactly the capabilities given to the init.
- It does not depend on whether an operation of the field is called, as for a closure that captures a capability.
- A field whose declared type is a type parameter counts by its type at the item: `Keep[A](v: A)` opened as `Keep(v: x)` with a capability x has x in requires(H), as a closure that captures a value whose type contains a capability has it in its R.
- The order in which the items of a with or a layer are initialized does not change. A capability in a field comes from outside the with (the arguments of init are evaluated outside it, `[effect.with]`), so no item of the same with or layer provides it, and it stays in the R of the with.
- The with that made the capability removes it from R, as for any other use of it. Outside that with, R does not change.
- The same holds for the handler that a handler member opens (`Sources.Open(c, 1)`, `[effect.handler]`): the capability sets of its fields, given by the arguments of the member, are added to the R of the item that opens it (or of the expression `E.M(a)` or `c.M(a)` inside an init), in the same way as `{ E }` or `{ c }` of the item (`[type.rules]`).
- A capability opened by the init of the handler itself (a handler member, `[effect.handler]`) is not part of requires(H) through the field: it lives as long as the handler, and what its init requires is already a requirement of the handler (`{ E }` or `{ c }` of the item, `[type.rules]`).
- In an operation body, the special rule for calls through fields is removed: the call is a use of a capability in R, and E4303 decides from R whether the body may suspend, as for every other call.
- In release, calling a suspend fn of a field still makes Async a requirement of the handler, as today.

Changes to the specification:

- `[effect.use]`: replace the bullet "In an operation body of a handler, calling an operation of a capability held in a field through `self` ... does not make its effect a requirement of the handler ..." with: "The capability sets of the fields of a handler (of a capability type or a capability-bound type, 9.4) are requirements of the handler (requires(H), 9.4), whether or not their operations are called, as the capabilities in the types of the values a closure captures are in its R. The with that made such a capability removes it from R. A capability opened by the init of the handler itself (a handler member, 8.4) is not a requirement through the field: it lives as long as the handler, and what its init requires is already a requirement of the handler. In release, calling a suspend fn of a capability held in a field (`self.inner.read(max)`) also makes Async a requirement of the handler (9.4), so that the R of the with shows that leaving it may suspend."
- `[effect.handler]`: replace "Calling its operations through `self` does not make its effect a requirement of the handler. In an operation body, it counts for whether the body may suspend; in release, calling a suspend fn that way makes Async a requirement of the handler (8.2)." with: "Its capability set is a requirement of the handler; in release, calling a suspend fn of it also makes Async a requirement of the handler (8.2)."
- `[effect.handler]` (`fn name by e`): "So delegating to an operation of a capability held in a field (`fn query by self.inner.query`) calls it through `self` and does not make its effect a requirement of the handler (`[effect.use]`)" becomes "So delegating to an operation of a capability held in a field (`fn query by self.inner.query`) calls it through `self`, whose capability set is already a requirement of the handler (`[effect.use]`)".
- `[effect.use]`, after the bullet above: "The same holds for the handler that a handler member opens (8.4): the capability sets of its fields, given as arguments when the member is opened (`Sources.Open(c, 1)`), are requirements of the item or the expression that opens it."
- `[type.rules]`, before the bullet on effects(M): "An item that opens a handler member M (`E.M(a)`, `c.M(a)`, `x = E.M(a)`, `x = c.M(a)`, `L by E.M(a)`, `L by c.M(a)`, and the items of a layer that do so), and an expression `E.M(a)` or `c.M(a)` inside an init, also add to R the capability sets of the fields of the handler that it opens, except those opened by the init of that handler (`[effect.use]`). The init of the member decides them from a."
- `[type.rules]`: requires(H) is "the union of the Rs of the init, the release, and the operation bodies of H, and the capability sets of the fields of H, except those opened by the init of H (`[effect.use]`)".

## Diagnostics

- [ ] None are added. E4301, E4302 and E4303 report the capability as for any other element of R.

## Compatibility

- Outside the with that made the capability, no R changes, so the R of `main`, of a test and of every function whose uses clause names only effects is unchanged.
- Inside it, the R of a with that opens such a handler gains the capability. A program changes only where that region is checked:
  - an `R: Immediate` parameter or a body that must not suspend (E4302, E4303), when the capability's effect is not Immediate;
  - a function type or a uses clause that is checked against the R of a closure containing such a with (E4301).
  In each case the program waits for a capability from outside that the type did not show, and the check now reports it.
- In emela-lang/emela (std, examples, tests) and in the examples of the specification, 56 handlers have a field of a capability type. None of the programs becomes a compile error: every with that opens one is in a function without a uses clause or in the same function as the with that made the capability, and none is in a body that must not suspend. Nearly half of them fill the field with a handler member opened by their own init, which is excluded. std and the examples have no such handler.
- The inferred R of four functions in the tests of emela-types grows by the capability (`closing`, `closing_local` and `opened` in `handlers/member.rs`, and `as_item` in `capabilities.rs`). `as_item` opens a handler member whose init uses the capability it is given but does not put it in a field: the item does not name the handler that implements the member, so the prototype counts the capabilities of all the arguments. The snapshots of these functions and the doc comments that describe the current rule change with the implementation.

## Implementation

- emela-types: add the capability sets of the fields to requires(H) when an item of a with instantiates the handler, and remove the special case for calls through `self` in operation bodies. The rule for release is kept.

## Alternatives

- Keep the current rule, and look into the handler at each with to find what it waits for. The check would have to follow the fields through every handler, which is what R is for.
- Make the capability a requirement only when an operation of it is called. This follows the current wording more closely, but a field that is only passed on (to another function, or to a handler member) would be missed, and closures do not work this way.
- Add the effect of the field (`Queue[Int]`) instead of the capability (`q`). A capability is not widened to its effect (`[effect.use]`), and the effect would have to be provided by name, which it is not.

## Prior art

## Open questions
