---
title: Observing the latest value of a shared state
authors: [Nyanziba]
status: draft
issue: emela-lang/spec#71
touches: [glossary.terms, intro.experimental, effect.state, effect.watch (new), dyn.suspend, dyn.memory, lib.layers, api.std.watch (new)]
requires: []
related: [state-handler, multi-effect-handler, handler-member, concurrency-primitives, exhaustion, rootstock]
---

# Observing the latest value of a shared state

## Summary

The experimental module `Std.Watch` adds `ObservableState`, a handler of `State` and a read-only `Watch`. Each subscription can wait for a change or read the latest value without waiting. Several writes can result in a single delivery per subscription.

## Motivation

A control task needs the most recent estimate available at each tick. A display waits for changes to the same estimate. Neither reader should remove a value the other still needs. A producer should be able to publish while the display is busy.

A queue with capacity one holds the first outstanding value. Here `pending()` returns `Some(11)`.

```emel
import Std.Queue.{Queue}

fn pending() -> Option[Int] {
  with q = Queue(capacity: 1) {
    assert q.try_offer(11)
    assert !q.try_offer(22)
    q.try_take()
  }
}
```

One can use `State` alone when every reader polls. One can also give a fixed set of readers their own queues and store the latest value separately. That requires a notification protocol and a way to enroll and remove readers. Storing a queue opened by a new reader in an outer state can leak the reader's capability (`[effect.escape]`).

## Proposal

### Syntax

Enable `observable-state` as in `[intro.experimental]`. The existing syntax of a with, a handler member and a capability suffices (`[grammar.decl]`, `[grammar.expr]`).

```emel
import Std.State.{State}
import Std.Watch.{ObservableState, Watch}

fn advance(st: use State[Int]) {
  st.update(|n| n + 1)
}

fn latest(w: use Watch[Int]) -> Int {
  w.peek()
}

fn observe() {
  with obs = ObservableState(0) {
    with sub = obs.Subscribe() {
      assert sub.try_changed() == None
      advance(obs)
      obs.set(2)
      assert latest(obs) == 2
      assert sub.get() == 2
      assert sub.try_changed() == Some(2)
      assert sub.try_changed() == None
      obs.set(2)
      assert sub.changed() == 2
    }
  }
}
```

`advance` needs only the existing `State`. Passing `obs` to `latest` gives it no way to call `set`. A program that wants to wait opens one subscription per independent reader.

```emel
import Std.Task.{Tasks}
import Std.Watch.{ObservableState}

fn two_readers() -> (Int, Int) {
  with obs = ObservableState(0) {
    with a = obs.Subscribe(), b = obs.Subscribe(), tasks = Tasks() {
      x = tasks.start(|| a.changed())
      y = tasks.start(|| b.changed())
      tasks.start(|| {
        obs.set(1)
        obs.set(2)
      })
      (x.join(), y.join())
    }
  }
}
```

Both calls wait before the writer runs. The two writes run in a single turn and `two_readers()` returns `(2, 2)`. A reader resumed between the writes would have returned 1 and could still receive 2.

### Meaning

`[effect.watch]` specifies a single value and a position per subscription. At subscription the current version counts as seen. Each successful write advances the version even if the value compares equal. Only `changed` and a successful `try_changed` advance a subscription. Versions are logical and never exposed.

A single subscription can be passed to several tasks. Suppose calls X and Y wait on it in that order. A write of 1 reserves the next delivery for X. Another task polling that subscription gets `None`. A write of 2 before X resumes changes the value that X receives to 2. Y still waits for a subsequent write. Waking both X and Y for 1 would deliver one version twice on a shared subscription. Giving each task a separate subscription in the example above avoids sharing a position.

The reservation answers the wait for the purpose of interruption. Reading the value on resumption keeps writes that occur in the intervening turn from producing stale results. A waiting call belongs to the source for local exhaustion. A producer outside the subscription's with can still wake it.

Latest means last written. A result measured at time 70 may arrive after one measured at 98. A caller that needs measurement order should reject the older result before writing and apply its own freshness limit when reading. Watch makes no choice of clock or freshness limit.

### Typing rules

`Watch[A]` and `Watcher[A]` are ordinary effects. The bundled handler and its member have the behavior specified in `[api.std.watch]`. `Watch[A]` has no suspending member or operation. `Watcher[A]` has `suspend fn changed`. The ordinary Immediate rules apply to each (`[type.effect-bound]`). Opening a subscription does not wait. The state and its subscriptions belong to the same heap. Neither `Eq` nor a bound for copying between heaps is needed.

## Diagnostics

- E4401 for `w.set(1)` on `w: use Watch[Int]` and for a write through a subscription.
- E4405 for a subscription returned from its with, including in a closure.
- E4303 for `changed` in a non-suspending operation when the conditions of `[effect.decl]` are not met.
- E2004 for an import of `Std.Watch` while the feature is disabled.
- The existing `deadlock` defect applies when no task can wake a waiter under `[dyn.suspend]`. No new diagnostic code is needed.

## Compatibility

The experiment adds a module behind `observable-state`. It adds no Prelude names and changes neither the operations of `State` nor the behavior of `Queue`. No migration is required.

## Implementation

The scheduler needs an ordered list of pending calls, a reservation per subscription and a way to associate a wait with the source. A dirty bit and a reservation suffice per reader besides the wait list. A finite counter that wraps back to a slow reader's last seen value can lose a change. No history of values is required.

The queue example ran on the JS target. With declarations of the two effects and a local stand-in for the handler, the compiler checked both examples. It rejected writes through both read-only views with E4401, a subscription escaping its scope with E4405 and a direct wait in a non-suspending operation with E4303. The stand-in did not implement notification.

A Lean 4 model checks arbitrary finite traces of one subscription, independence under other readers' operations and the projection of one global FIFO scan onto each subscription. A reader whose wait is reserved receives the last write on resumption even after an interruption request. The model assumes atomic transitions and a well-scoped caller. It does not establish scheduling progress, exhaustion detection or a runtime implementation.

Conformance tests should cover the two examples, an update whose callback raises a defect, a waiter interrupted before a write, an interruption after a reservation, and two blocked calls sharing a subscription. Also test a producer outside the subscription's with and a source with no possible producer.

## Alternatives

- Wrap an existing state. An alias can then write without notifying readers.
- Put writes on `Watch`. This loses the read-only view obtained by passing a narrower capability.
- Give every reader every value. This requires a retention or backpressure policy for a reader that falls behind. The present use needs one value.
- Freeze the value at wakeup. Two immediate writes would then require two reads to reach the latest value.
- Add `close`. The existing `State.set` and `State.update` have no error for a closed source. A program can publish an end marker in its value type or bound the waiting task with `Tasks`.

## Prior art

`[effect.state]` supplies atomic updates. `[task.queue]` specifies FIFO waits and withdrawal on interruption. `[task.semaphore]` scopes a resource with a handler member. The discussion in [issue 71](https://github.com/emela-lang/spec/issues/71) separates explicit subscriptions from tracking dependencies of computations.

## Open questions

- Should simultaneous calls on one subscription queue as proposed, or should a second outstanding call be a defect?
- Should the value be sampled at resumption as proposed, or should each wake commit a specific value?
- Does an explicit end signal justify a separate writer interface with a close operation?
