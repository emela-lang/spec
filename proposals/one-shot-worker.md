---
title: One-shot workers for independent computation
authors: [Nyanziba]
status: draft
issue: emela-lang/spec#3
touches: [glossary.terms, intro.experimental, data.const, effect.decl, effect.async, task.interrupt, task.parallel, task.worker (new), dyn.suspend, lib.layers, api.std.worker (new), target.unspecified, target.js.event-loop, target.native.event-loop, target.wasm.run, diag.list]
requires: [] # Pending worker-transfer in emela-lang/spec#93. See Proposal before review.
related: [task, concurrency-primitives, exhaustion, host-side-effects, generic-handler, rootstock]
---

# One-shot workers for independent computation

## Summary

The experimental handler `Std.Worker.Worker` starts one pure function on a separate heap with an independent execution context. Its `join` operation waits for a remembered result. Leaving the handler requests interruption of unfinished work and waits for the worker to stop.

## Motivation

A control task runs every 2 ms. A second task processes an occasional large frame. Under `[task.basic]` a loop that never waits can keep the control task from running. This example also shows why an existing task cannot simply be moved to another heap.

```emel
import Std.State.{State}
import Std.Task.{Tasks}

fn main() {
  with state = State(0), tasks = Tasks() {
    work = tasks.start(|| {
      state.set(1)
      42
    })
    assert state.get() == 0
    assert work.join() == 42
    assert work.join() == 42
    assert state.get() == 1
  }
}
```

The closure can update the parent's state. Here the child first runs when the parent waits. Adding more tasks or a timeout cannot move the computation off the parent's thread. An external suspend function or a separate process can do that today, at the cost of an explicit host interface and a representation for each request and response.

## Proposal

This draft depends on [worker-transfer](https://github.com/emela-lang/spec/pull/93). Its slug can enter `requires` only once that proposal is in this repository. Before review, add `worker-transfer` to `requires` and check the final bound. This draft does not introduce a second rule for transfer.

### Syntax

Enable `one-shot-worker` as in `[intro.experimental]`. It also enables `transferable` in the same context. A worker is an item of a with, using the existing grammar (`[grammar.decl]`, `[grammar.expr]`).

```emel
import Std.Bytes.{Bytes}
import Std.Worker.{Worker, WorkerUnavailable}

type Frame(sequence: Int, data: Bytes)

fn count(frame: Frame) -> (Int, Int) {
  (frame.sequence, frame.data.to_list().filter(|b| b != 0).length())
}

fn analyze(left: Frame, right: Frame) -> ((Int, Int), (Int, Int))
  fails WorkerUnavailable
  uses { Async } {
  with job = Worker(count, left) {
    other = count(right)
    (job.join(), other)
  }
}
```

The two counts can proceed independently. Their positions in the pair are fixed. A parent that needs the current result still waits at `join`. In the control example, a separate parent-side task can join and publish a timestamped result locally. The control task can then use its most recent acceptable observation. The caller decides how old an observation may be.

### Meaning

`[task.worker]` defines the lifetime of one computation. The init either admits the job or fails with `WorkerUnavailable` before running the entry. A successful start gives the computation a place to run independently of the parent and other admitted workers. Silent execution on the caller's thread would recreate the original problem on the very hosts where the distinction matters.

The parent supplies a function by name and one value. The worker evaluates the function on a copy of that value. The result is copied back. A defect is reported using its diagnostic data. State, capabilities, heaps, pending operations and const caches belong to the execution that made them.

A job has one outcome. Repeated joins observe the same value or raise the same defect. Interrupting one waiter leaves the job available to others. The first answered join takes responsibility for a defect. If there is no such join, the release reports the defect under `[dyn.defect]`. This lets a caller handle a defect with `Exit.attempt` around a join without reporting it again when the scope ends.

| Order of events | What the caller can observe |
|---|---|
| An attempt to start fails | The body does not run. No worker remains |
| Release starts before the entry begins | The entry is withdrawn. Release waits for confirmation |
| The child completes before observing a stop request | A value can be discarded. An unobserved defect reaches release |
| A stop request takes effect first | The child unwinds. A defect in cleanup reaches release |
| A join is answered before its caller is interrupted | The caller receives its answer first |
| A join is interrupted while still waiting | It takes no answer and has no effect on another join |

Every ordinary task keeps the scheduling and interruption rules of chapter 11. Extra checks for a stop request apply only inside the worker. They supply no deadline. Waiting for cleanup can still take arbitrarily long.

### Typing rules

The operation has the ordinary effect `Job[B]`. Passing `use Job[B]` lets another task join within the scope. It cannot carry that capability out of the with. `Worker` is an intrinsic handler. Its init adds `WorkerUnavailable` to E and the handler requires `Async`, which includes `Io`. Neither the entry code nor an arbitrary closure is sent as data.

The entry is a monomorphic top-level Emela fn named directly. Its E and R are empty. Both input and result must satisfy the built-in `Transferable` bound. Return an ordinary enum to represent an expected negative outcome. For example, `Option[Int]` can represent an absent estimate. No error set is sent.

A pure external function might use unsynchronized scratch storage even though its result depends only on its arguments. For this experiment the compiler rejects a reference to an external function in the transitive set of declarations of the entry, even through a const or a helper. The check precedes elimination of unused branches.

## Diagnostics

- E4110 for a non-static or polymorphic entry. In `Worker(|x| count(x), frame)` the diagnostic points at the anonymous function. Pass `count` directly.
- E4111 for an external function reachable from the entry. A note shows a chain of declarations leading to the external function.
- E3001 for a mismatch in the argument or result type or the number of arguments. An entry with a nonempty E is E3201. A nonempty R is E4301. E3302 applies to both bounds. A function in a field of a frame fails the bound even if no code calls it.
- E3201 and E4301 apply to an unhandled init error and a missing effect. E4303 applies in a non-suspending operation. E4405 prevents a job from escaping its scope.
- E2004 for an import of `Std.Worker` while the feature is disabled.
- All diagnostics of the experiment follow `[intro.experimental]`. The bound retains the note for `transferable`.

## Compatibility

The experiment adds one opt-in module. `Task.map`, `Tasks`, `Task.Background`, existing imports and the scheduling of ordinary tasks are unchanged. A program enabling the experiment also opts in to the name `Transferable`. The proposal addresses one use of `[open.list]` item 13. Long-lived workers, messages, parallel collection operations, shared memory and host scheduling controls remain open.

## Implementation

`emela-resolve` identifies the bundled handler and resolves the entry at the item. `emela-types` checks its signature and the two bounds. Lowering retains the entry identity and the declarations it can use. Backends need separate runtime state, a copy operation for the instantiated types, worker interruption checks and delivery into the parent scheduler. A native backend must separate allocation, const evaluation, failure propagation and scheduler state before executing Emela code concurrently. The existing C host interface (`[ext.c-host]`) does not let another thread enter the parent's runtime.

The motivation ran on the JS target. With a synchronous local stand-in for the handler and the bound prototype in [emela-lang/emela#1353](https://github.com/emela-lang/emela/pull/1353), the frame example type checked. Adding a function field produced E3302 at the handler with a note naming the field. A function result also failed its bound. An entry calling `dbg` produced E4301, an entry with a declared error produced E3201, and returning the job from the with produced E4405. The stand-in does not run a worker or enforce static entry selection.

A Lean 4 model checks one entry at most, agreement of joins, withdrawal before entry, accounting for a defect on exit, and the need for both a close request and an acknowledgement before leaving. A separate check on a finite reference graph rejects an indirect external call through a cycle. For a small straight-line calculus the model connects copying the input, pure evaluation and returning a copy on each join. The model assumes sound graph extraction and atomic transitions. It proves no host scheduling guarantee, time bound or implementation property.

Tests should exercise the races in the table above, including a cleanup defect during parent unwinding. Check a host that refuses admission, a parent that can run while a worker computes, and a build with the feature disabled. Test that a delayed completion cannot reach a later invocation. A timing speedup alone cannot establish any of these properties.

## Alternatives

- Run a task with a shared heap. Existing tasks can capture the parent's capabilities and rely on cooperative atomicity.
- Admit an arbitrary pure closure. Its environment can still include heap-local data. Checking and reconstructing captures requires a separate design.
- Use the same thread when resources run out. This lets a successful launch delay the parent indefinitely. A typed refusal lets the application decide whether to retry, skip the work or run it locally.
- Interrupt the whole parent group as soon as a worker has a defect. This makes an unrelated parent operation a failure boundary. Reporting at join or release keeps the scope responsible without introducing asynchronous failure injection.
- Allow two-way messages immediately. Buffer limits, blocked sends, ordering, shutdown and supervision are independent decisions in [issue 3](https://github.com/emela-lang/spec/issues/3).

## Prior art

`[task.group]` binds a child to a with. `[task.cause]` remembers the result of a task. `[ext.entry]` checks a statically named function. `[dyn.defect]` orders defects during unwinding.

## Open questions

- Should a host with no independent execution context reject a build instead of reporting `WorkerUnavailable` at init?
- Should a child defect interrupt the body at its next suspension point even when nobody has joined?
- What additional contract would allow a pure external function to run concurrently?
