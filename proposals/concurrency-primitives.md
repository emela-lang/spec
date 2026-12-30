---
title: Tasks and Queue, without Async and Deferred
authors: [Alliana]
status: implemented
issue: emela-lang/spec#46
touches: [diag.list, glossary.terms, kw.annotation, module.resolution, effect.decl, effect.use, effect.with, effect.handler, effect.async, effect.state, effect.label, effect.host-access, type.fn, type.rules, trait.builtin, task, task.basic, task.group, task.background, task.combinators, task.interrupt, task.cause, task.semaphore, task.queue, task.deferred, dyn.memory, lib.layers, lib.http-service, api.std.clock, api.std.task, api.std.semaphore, api.std.queue, api.std.deferred, target.js.event-loop, lsp.completion, lsp.code-action]
requires: [generator, exhaustion]
related: [handler-field-capability, host-side-effects]
pr: 62
decided: 2026-12-26
implementation: emela-lang/emela#1272
---

# Tasks and Queue, without Async and Deferred

## Summary

`Task.Group` is renamed `Tasks`, `join` waits as a suspend operation of Tasks, Deferred is removed in favour of Queue, nothing in this chapter requires Async any more, and a task no longer uses its own group or background. The rest of Background, and Semaphore, stay as they are.

```emel
import Std.Task.{Tasks}

fn load_profile(id: Int) -> Profile uses { Http } {
  with tasks = Tasks() {
    user = tasks.start(|| fetch_user(id))
    orders = tasks.start(|| fetch_orders(id))
    Profile(user: user.join(), orders: orders.join())
  }
}
```

## Motivation

- Deferred, Semaphore and Queue are three built-in tools for waiting, with overlapping uses and different conventions: `poll` takes the value out of a Queue but only looks into a Deferred; `try_offer` of Queue returns a Bool while `TryPermits` of Semaphore fails with NoPermits; Queue has `try_offer` but no `try_take`. Deferred came first, as the smallest piece to write `race` in Emela; Queue came later (`semaphore-queue`, #515) and can now do what Deferred does.
- `join` waits, but says so only by `uses { Async }` (`[api.std.task]`). Once tasks no longer require Async, Async is left for waiting for the host, so without a change, code that joins a task would be Immediate.
- Starting tasks, groups, backgrounds, `join` and the combinators require Async (`[task.group]`, `[task.combinators]`). A pipeline of tasks that never waits for the host cannot run in an Immediate context, and a function built on `Task.map` is not Pure even when the function it maps is.
- `[task.group]` lets the R of a task contain the capability of its own group, so that the task can start siblings. The R of a group is fixed outside its with, and the capability is made by the with, so this is an exception to `[effect.escape]`. The exception holds only where the R of the group is inferred, and a value that may hold two groups (`if c { outer } else { inner }`) lets a task of the outer one use the inner one, which ends first (emela-lang/spec#57). The same section also says that a task cannot capture a Task of its own group, which contradicts the exception, and the compiler accepts such a task.

## Proposal

### Meaning

#### Async

- The rule that calling a suspend fn of a capability held in a field in release makes Async a requirement of the handler (`[effect.use]`, `[effect.handler]`) is removed. The capability of the field is already a requirement of the handler (handler-field-capability), and an effect with a suspend operation is not Immediate, so the R of the with already shows that leaving it may wait. Waiting for a task or a queue is not waiting for the host.
- `[effect.decl]`, in the list of what may suspend (E4303): a with item that opens a handler whose init or release may suspend, as the list already says for a handler member declared `suspend handler`. An init or a release is judged by the two conditions for the body of an fn operation. The releases of `Tasks` and `Task.Background` wait for their tasks and have no body to judge, so the list names them. The items `L by H(...)` and the items of a layer are included.
- Nothing in `[task]` requires Async: starting a task, a group, a background, `join`, a Semaphore and the combinators add no Async. The R of the with of a group or a background is the R of its tasks. Async comes only from waiting for the host (`[effect.async]`): a call of an `@external suspend fn`.
- `sleep` of TestClock does not require Async (`[effect.state]`, `[api.std.clock]`). It waits for the runtime itself, which advances the time. It was an external function only because the runtime was outside Emela. The R of a with that opens TestClock is `State[Instant]`. SystemClock waits for the host, and requires Async as before.
  - How the time advances does not change: when nothing else can run, the sleep that ends first is woken and the time moves to its end.
  - A with whose R is Immediate runs to its end before anything outside it runs (exhaustion), so in it the time advances when no code inside the with can run.
  - A sleep of TestClock is still not counted as exhaustion (`[dyn.suspend]`).

#### Tasks

```emel
## The capability to start tasks whose results are awaited, and to wait for them
@intrinsic
pub effect Tasks[E, R] {
  fn start[A](f: fn() -> A fails E uses { R }) -> Task[A]
  suspend fn join[A](task: Task[A]) -> A
}

## A task started by Tasks. It lives only while the capability does (`[type.rules]`)
@external
pub type Task[A] uses Tasks

## Provides Tasks. When the body ends, closes the tasks left and waits until they have unwound
@intrinsic
pub handler Tasks[E, R]: Tasks[E, R]
```

- `TaskGroup` (the effect) and `Group` (the handler) are renamed `Tasks`. A program writes `import Std.Task.{Tasks}` and `with tasks = Tasks() { ... }`.
- `join` stays a function of `Std.Task`: `@intrinsic pub fn join[A](task: Task[A]) -> A`. It calls the operation `join` of the capability that the type of task records (`[effect.handler]`: the result of `start` records the capability it is called on), with task, and its R is that capability. `t.join()` is the method call of this function (`[type.rules]`), so `t.join()`, `Task.join(t)` and `import Std.Task.{join}` keep working. The function cannot be written in Emela, because a program cannot name the capability that a task records. The operation `join` is called only through this function: calling it through a capability (`tasks.join(t)`) is a compile error (E4409).
- Tasks has a suspend operation, so it is not Immediate (`[type.effect-bound]`): code that joins a task is not Immediate while the capability is in its R, and a with that closes the Tasks removes the capability and the wait with it.
- A task cannot use its own group: the exception of `[task.group]` that lets the R of a task contain the capability of its own group is removed. A task that starts a sibling, or that captures and joins a Task of its own group, is E4405, by the rule that already exists (`[effect.escape]`). The same holds for the name Tasks that a group without a name provides, and for a background (`[task.background]`). The sentence that a task cannot capture a Task of its own group stays, and now holds. emela-lang/spec#57 has the same rule.
- No task is started while the release of a background waits: only its tasks still run then, and they cannot use it. `[task.background]` and `[api.std.task]` no longer describe that case. A task started with the Spawn that `Http.serve` provides cannot start further tasks with it after the response (`[lib.http-service]`): it opens a group or a background of its own, and the launch still waits for them.
- What a task did with its own group is written in one of these ways:
  - The body joins a task, and starts the next one with its value.
  - A task opens a group of its own, and joins the tasks that it started in it.
  - A task asks the body for more tasks through a Queue. The body holds the group, starts a task for each request, and counts the tasks that have not ended:

    ```emel
    enum Job {
      Found(Page)
      Done
    }

    # visit offers Found(page) for each page that it finds, and Done at its end
    with jobs = Queue(capacity: 100), tasks = Tasks() {
      tasks.start(|| visit(jobs, home))
      loop serve(pending: 1) {
        if pending > 0 {
          jobs.take() match {
            Found(page) -> {
              tasks.start(|| visit(jobs, page))
              serve(pending + 1)
            }
            Done -> serve(pending - 1)
          }
        }
      }
    }
    ```

- A task can use a group outside its own: the capability of an outer group is made outside the with of the inner one.
- The other rules of `[task.group]` stay, with the new names: the type arguments MAY be omitted in an effect alias, `Tasks[E1, R1]` is satisfied by `Tasks[E2, R2]` with E1 ⊆ E2 and R1 ⊆ R2, a failure of a task closes its siblings, and a start after the group has closed is a defect (`tasks were used after they closed`).

#### Queue

- `poll` is renamed `try_take`. Its meaning does not change: it takes the value at the front as `Some`, or returns `None` when the queue is empty, without waiting. As with `take`, a task that waits to offer then goes on.
- A value given to a task that waits to take is not lost. When the task is interrupted after it was given the value and before it runs again, `take` returns the value, and the interruption takes effect at the next suspension point of the task (`[task.interrupt]`). The same holds for an offer that was accepted and for the permits given to a task that waits for a Semaphore. The runtime behaves this way today, but `[task.queue]` and `[task.semaphore]` do not say it. A value given to a call of `next` (generator) is kept in the same way.
- `is_closed() -> Bool` is added. It tells whether the queue has been closed, without waiting.
- The capacity is at least 1, as today. A queue without capacity, where a value passes only when an offer meets a take, is not added: a generator already passes values that way.

```emel
@intrinsic
pub effect Queue[A] {
  suspend fn offer(value: A) -> () fails QueueClosed
  suspend fn take() -> A fails QueueClosed
  fn try_offer(value: A) -> Bool
  fn try_take() -> Option[A]
  fn size() -> Int
  fn close() -> ()
  fn is_closed() -> Bool
}
```

#### Deferred is removed

- `Std.Deferred`, `[task.deferred]` and `[api.std.deferred]` are removed, and Deferred leaves the places where mutable state lives (`[dyn.memory]`).
- Its uses are written with a Queue:

  | With a Deferred | With a Queue |
  |---|---|
  | The first of several results (`race`) | A queue with a capacity of 1, `try_offer` of an Exit from each task, `take` |
  | A signal that a task is ready, with a value | `offer` and `take` |
  | A signal to stop, checked at each step | `close`, and `is_closed` at each step |
  | A signal to stop, awaited | `close`; the waiting `take` fails with QueueClosed |
  | One value received by several tasks | Not provided |

#### Combinators

- The combinators (`[task.combinators]`, `[api.std.task]`) lose Async. Their R is the R of the functions they are given, and the R of `timeout` adds Clock.
- `race` and `timeout` are written with a Queue:

  ```emel
  pub fn race[A, E, R](fs: List[fn() -> A fails E uses { R }]) -> A fails E uses { R } {
    ended = with first = Queue(capacity: 1), tasks = Tasks() {
      List.map(fs, |f| tasks.start(|| first.try_offer(Exit.attempt(f))))
      first.take() escape {
        QueueClosed -> panic("the queue of race is never closed")
      }
    }
    ended match {
      Success(value) -> value
      Failure(cause) -> Cause.raise(cause)
    }
  }
  ```

- The first to finish decides the result of `race`, as `[task.combinators]` says. Written with `first.try_offer(f())`, it would not: the order of tasks is fixed (`[task.basic]`), so in `Task.race([|| 42, || fail Boom])` the second task runs and fails before the body takes the 42, and its failure is the failure of the group. With `Exit.attempt`, a failure is a value like any other, and only the first one counts. `timeout` had the same fault, when the time ran out and f failed before the body took the `None`, and is written in the same way.
- A function given to them whose R is Pure gives a call whose R is Pure (`Pure` of host-side-effects, emela-lang/spec#56): `Task.map(xs, f)` with a pure f can run in an Immediate context and on another thread.

## Diagnostics

- E4409: the operation `join` of Tasks called through a capability (``call it as `task.join()` ``).
- E4303: the reasons ``the init of handler `Waits` may suspend`` and ``the release of handler `Waits` may suspend``, the second also for `Tasks` and `Background`.
- E4405: also a task whose R contains the capability of its own group or background, or the name of the effect that it provides.
- E2115: `Task.Group`, `TaskGroup` and `Group` (``renamed `Tasks` ``), `Deferred` (with the rewrite of the table above in the help), `poll` of Queue (``renamed `try_take` ``). The renames come with code actions.
- E4003: the example names `Tasks`, not `TaskGroup`.
- The defect `task group was used after it closed` becomes `tasks were used after they closed`.

## Compatibility

- Renames: `Task.Group` and `TaskGroup` become `Tasks`, `poll` of Queue becomes `try_take`. Mechanical, with code actions.
- Deferred is removed. The uses in the table have a rewrite; one value received by several tasks has none (std and the examples have no such use).
- `take` fails with QueueClosed, and `await` of a Deferred did not fail. A program that waits on a queue it never closes (the first result of `race`, a signal that a task is ready) escapes QueueClosed where it takes, as `race` above does with `panic`.
- A task that starts a sibling, in a group or in a background (also the one of `Http.serve`), or joins a Task of its own group or passes it on, is E4405. The replacements are above, and none is mechanical. std has no such task.
- Async leaves the R of `join`, groups, backgrounds, Semaphore and the combinators. A uses clause that names Async only for them still compiles (a declared R MAY be larger), and the linter can say it is no longer needed. More programs compile: a closed group in an Immediate context, and the combinators given functions whose R is Immediate.
- Async and `Io` leave the R of a with that opens TestClock, so it can be opened where Immediate is required. When nothing else is in its R, the with is Immediate, and tasks outside it no longer run while it sleeps. The code inside observes the same times, unless tasks outside use the same `State[Instant]`: two tasks that each open TestClock on one State and sleep 10 and 5 now end at 10 and 15, not at 10 and 5.
- An fn operation that opens a handler whose init or release may suspend, or a group or a background, while its R is not Immediate is E4303. Such a program compiled, and the operation returned a broken value when it had to wait. The operation is declared `suspend fn`.
- Without Async in its R, a with that waits only for what is made inside it (a group, a Queue, a call of a combinator) is Immediate when nothing else in its R may suspend. It then runs to its end before a task outside it runs (exhaustion). The order of effects, such as output or a shared State, can change: when two tasks each pass values between two tasks of their own through a Queue, their outputs were interleaved, and now all of the first comes before the second.
- `race` and `timeout` return the first result where a failure right after it used to win (`Task.race([|| 42, || fail Boom])` is 42, and failed with Boom). A defect of a later task is no longer seen either, except one in a release.
- Apart from that, Background, Semaphore and the rest of Queue do not change for programs.
- It lands in 0.30 as a breaking change, without an experimental feature, together with handler-field-capability, generator, exhaustion and concurrency-primitives, on top of host-side-effects (emela-lang/spec#56). They depend on each other, and a feature that a module enables cannot choose the runtime and the version of std, which the whole program shares. The old forms are compile errors from 0.30, with code actions where the rewrite is mechanical.

## Implementation

- std: the new declarations of `Std.Task` and `Std.Queue`, `race` and `timeout` on Queue, the removal of `Std.Deferred`.
- emela-types: Tasks with the suspend operation `join`, `t.join()` and E4409; the removal of the exception for the capability of its own group; Async removed from `[task]`; the errors and code actions of the renames.
- TestClock: the wait moves from an external function into the runtime.
- Runtime: the intrinsics of Group become those of Tasks; `join` is an operation.

## Alternatives

- Keep the names `Task.Group` and `TaskGroup`, or name the handler `TaskGroup` (the smallest change). State, Queue and Generator have one-word names, for the effect and the handler both.
- Specify Background by a definition on Tasks, and Semaphore by one on Queue. The definitions would come on top of the rules of `[task.background]` and `[task.semaphore]`, and a Semaphore made of a Queue of permits gives different values of `available` while a task waits for several permits.
- `TaskScope`, `Nursery` or `Supervisor`. Scope is used for the range of withs and of names, Nursery says nothing to a reader who does not know it, and Supervisor suggests restarting failed tasks, which Tasks does not do.
- Call `join` through the capability (`tasks.join(t)`) and require the task to record that capability. A function that receives a Tasks and a task has two independent sets, and no syntax says they are the same, so a helper that joins a task it is given could not be written. `t.join()` needs only the task.
- Keep the exception, and let a task start and join its siblings. A task that starts more tasks reads well (a crawler), but the rule has to say which group the receiver of `start` is when a value may hold two, and a group whose task uses it cannot be passed to a function that writes its R. Two siblings that join each other would also wait until the group is exhausted.
- Keep `join` as a function that requires Async. Async would again mean waiting for a task as well as for the host.
- Keep Deferred beside Queue. Two tools would do the same thing with different conventions.
- Let Background choose to close its tasks when the body ends (`on_exit`). Emela has no default arguments, and a group already does it.
- A queue without capacity. A generator passes values when the two sides meet.
- A tool that gives one value to several tasks. It can be added on Queue when a program needs it.
- A way to wait on a queue without QueueClosed, for queues that a program never closes. Whether a queue is closed is not known from its type, so this would be a second `take` whose failure becomes a defect, which an `escape` at the call already says.

## Prior art

- Concurrency tools as values created by effects (Deferred, Queue, PubSub, Semaphore), not tracked in the requirements of the effect type: Effect-TS. Its `fork` ties a child fiber to its parent; `forkDaemon` lets it outlive the parent, which Emela does not allow (`[task.group]`).
- `promise` and `channel` modules built on the `async` effect: std/async of Koka.

## Open questions

## Decision

Adopted by Allianaab2m without the approvals of two members of the Core team.
