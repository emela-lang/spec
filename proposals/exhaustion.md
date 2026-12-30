---
title: Exhaustion and the order of tasks, without the event loop of the host
authors: [Alliana]
status: implemented
issue: emela-lang/spec#46
touches: [glossary.context, glossary.terms, error.defect, task.basic, task.group, task.background, task.interrupt, task.semaphore, ext.call, ext.c-host, test.command, dyn.with, dyn.error, dyn.defect, dyn.suspend, lib.layers, lib.http-service, api.std.process, target.unspecified, target.js.host, target.js.module, target.js.outcome, target.js.start, target.js.abort, target.js.event-loop, target.native.run, target.native.event-loop, target.native.export, target.wasm.run, cmd.build, cmd.profile, cmd.test.outcome]
requires: [generator, handler-field-capability]
related: [host-side-effects]
pr: 61
decided: 2026-12-26
implementation: emela-lang/emela#1265
---

# Exhaustion and the order of tasks, without the event loop of the host

## Summary

How a program ends when nothing can run, and in which order tasks run, are defined by what waits for what, not by the event loop of the host.

- Code that is no longer needed is closed: it is interrupted (`interrupted`), as today. When nothing can run and nothing can wake what waits, it is exhaustion, a defect. A with finds it for the code inside it (local exhaustion); the runtime finds it when the host reports that it will deliver no more completions (global exhaustion). The defect lists what each task waits for.
- On one thread, a task runs until it waits, and the tasks that can run run in the order in which they became able to run. The runtime no longer switches tasks for fairness.

```emel
fn main() -> () fails QueueClosed {
  with a = Queue[Int](capacity: 1), b = Queue[Int](capacity: 1), group = Task.Group() {
    t = group.start(|| {
      x = a.take()
      b.offer(x)
    })
    _ = group.start(|| {
      y = b.take()
      a.offer(y)
    })
    t.join()
  }
}
# emela 0.29.2 (JS): `interrupted`, exit code 130
# with this proposal:
#   defect: deadlock
#   note: the body waits in `join`
#   note: a task waits in `take` of `a`
#   note: a task waits in `take` of `b`
#   exit code 101
```

Without `t.join()` the body ends at once, the group closes the two tasks, and the program ends with 0, today and with this proposal: that is closing, not exhaustion.

## Motivation

- Today a program that can no longer run ends when the event loop of the host becomes empty: every fiber is interrupted (`[dyn.suspend]`). JS learns it from `beforeExit` (`[target.js.host]`), and native keeps an event loop of the same shape for it (`[target.native.event-loop]`). The rule of the language is written in the words of one host.
- Every way of stopping without finishing ends as `interrupted`: a task that `Task.race` gave up on, a group that ended, a deadlock, a continuation that no one resumes, and an external function whose Promise never settles. A program cannot tell the normal stops from the mistakes, `Exit.attempt` cannot observe the mistakes, and the output does not say what was waiting (emela-lang/spec#46, its comments).
- A Background whose tasks wait forever after the body ends is released silently today (exit code 0). For a task that waits for a Deferred that the body forgot to complete, the mistake is lost.
- `[task.basic]` says that the order of switches is the same on every run, but the number of calls after which the runtime yields for fairness is unspecified, and `[target.unspecified]` says that the order of execution when several fibers can run is implementation-defined. The same program can give different results on different targets.

## Proposal

### Meaning

#### Closing and exhaustion

- Closing: what is no longer continued is closed (the loser of `Task.race`, the tasks of a group whose body ended or whose sibling failed, a generator left at the end of its with). It is interrupted at the point it stopped, and unwinds as interrupted (`[task.interrupt]`). Nothing changes here.
- Exhaustion: nothing can run, and nothing can wake what is waiting. It is a defect (exit code 101 in main, a failure of a test), and `Exit.attempt` observes it as one.
- Local exhaustion: the code inside a with is the inits and the releases of its items, its body, the tasks of the groups and backgrounds that it or a with inside it made, and the bodies of the generators that they made. When all of it waits, and each waits for something that this with or a with inside it made, nothing can wake it: a capability cannot leave the with that made it (`[effect.escape]`, E4405), so code outside cannot reach what it waits for. The innermost with for which this holds closes the code inside it, so the releases inside run, and ends with the defect `deadlock`.
  - It is decided on the spot, whatever runs outside the with.
  - The releases that run when the with closes can wait as any other release. When all the code inside the with waits again for what this with or a with inside it made, the releases that wait are cut off there, and `Exit.attempt` does not observe it. The release of a group, a background or a generator is not cut off: it closes the code it waits for, and waits for it to unwind.
  - The with is the unit, not its items: in `with d = Queue[Int](capacity: 1), tasks = Task.Group() { ... }`, a task that waits for `d` waits for something the with made. The order of the items does not matter, and neither does whether the with has a group.
  - The R of the with does not decide it. A with whose R has Http is exhausted when, at that moment, nothing in it waits for the host.
  - Code stopped at a `yield` waits for a `next` of the generator whose capability it used, which only the with that made that generator can bring. It can be a generator around the one that runs the code. While that generator is being closed, no `next` comes, so when a release reaches a `yield` through another effect (generator), that with is exhausted once nothing else inside it can run. It is listed in the notes as any other wait (``waits in `yield` ``).
  - A wait for the time of TestClock is not exhausted: TestClock advances its time when nothing else can run (`[effect.state]`).
- A with whose R is Immediate (`[type.effect-bound]`) runs to its end before it returns: its tasks switch among themselves, and nothing outside runs in between. Everything in it waits for something made inside, so if it stops, it is local exhaustion. This replaces the rule of `[dyn.suspend]` that, in a non-suspending context, a suspending operation that is not resumed on the spot unwinds as interrupted.
- Global exhaustion: the host reports that it will deliver no more completions (`[target.js.host]`: `beforeExit`; `[target.native.event-loop]`: the launch stalls), while calls of external functions still wait.
  - Each task that waits for an external function gets the defect `the host will not complete <function>`, with the name of the function it waits for, at the call of that function. From there it spreads by the rules that exist: a failed task closes its siblings, and the first failure is the result of the group, the others notes (`[task.group]`). `Exit.attempt` around the call observes it.
  - A host that cannot report this, such as WASI 0.3, has no global exhaustion: the program keeps waiting. It does not arise on WASM until programs can write external functions for it (`[target.wasm.external]`).
  - A call in a release ends in the same way, so the release can go on after an `Exit.attempt`. The calls end in the order in which they started to wait. Nothing else is closed: code that waits for something else goes on waiting, and may then reach local exhaustion.
- A host that drops its registration without delivering a completion makes global exhaustion. `[ext.call]` and `[ext.c-host]` say so.
- A continuation that no one will resume no longer exists as a case: a program cannot hold a continuation (generator).

#### What the defect of exhaustion shows

- After its first line, the defect lists the waiting tasks, one note each, in the order in which they started to wait (the order of `[task.queue]` and `[task.semaphore]`):
  - `note: the body waits in <operation>` for the body of the with, and `note: a task waits in <operation>` for a task. The body is the code of the body of the with, whichever task runs it (a generator whose body opened the with can be continued by another task);
  - `<operation>` is the name of the operation, followed by `of <name>` with the name of the item of the with that made the capability (`take` of `a`), or the name of the effect when the item has no name (`take` of `Queue[Int]`);
  - a task that waits for the host is `note: a task waits for <function>`, with the name of the external function, also when it is the body.
- The first line names no with: the notes say what waits where. Local exhaustion is `deadlock`: the program stopped by itself. Global exhaustion is `the host will not complete <function>`, because the cause is outside the program.
- A wait inside a function of std (a capability made inside it, such as the queue inside `Task.race`) is shown by the public function of std that the program called, not by the operation and the item inside it: ``note: the body waits in `Task.race` ``. The notes do not depend on how std is written.
- At most 10 notes are listed. When more tasks wait, the rest are counted in one note, `note: and <n> more tasks wait`.
- When a release fails while the with closes the code inside it, `deadlock` stays the result and the failure of the release is a note (`[dyn.defect]`). When the body has already ended with a defect and a release is then exhausted, that defect stays the result, and the notes of the waits follow the note of the release.
- No source position is shown, as for every other defect (`[error]`).

#### Background

- The release of a Background waits for its tasks, as today (`[task.background]`). If they reach local exhaustion while it waits, the with ends with that defect.
- A task that waits for the host after the body has ended (a server waiting for requests) is not exhausted, because it waits outside: the release keeps waiting. Work that should stop when the body ends is started in a group, whose body closes its tasks when it ends (`[task.group]`).

#### The order of tasks

- On one thread, a task runs until it waits for something that is not there yet: a suspend operation whose answer is not ready, or a completion of the host. Calls that do not wait (a suspend operation answered on the spot, a call of an external function that does not wait, a pure computation) do not switch tasks.
- The tasks that can run run in the order in which they became able to run.
  - A started task becomes able to run when the task that started it next waits or ends; several, in the order in which they were started.
  - A waiting task becomes able to run when its wait is answered. Waits answered at once (`close` of a Queue, the end of a task that several tasks join) are answered in the order in which they started.
  - A waiting task that is interrupted becomes able to run at that point. The tasks of a group or a background are interrupted in the order in which they were started, and when a task of a group fails, the body after them. The order can be observed in the output of the releases, so it is specified too.
- When it switches tasks, the runtime MAY take the completions that the host has delivered. How often it does is not specified, but a completion that the host has delivered is taken after a bounded number of switches, so tasks that keep waking each other cannot keep the host out, except inside a with whose R is Immediate, which runs to its end first.
- The runtime no longer yields for fairness after a number of calls (`[task.basic]`). A task that never waits (an endless loop, a loop that only polls with `try_take`) keeps its thread until it ends.
- A program whose tasks do not wait for the host runs in the same order and gives the same results on every target. When tasks wait for the host, the results also depend on when the host delivers its completions, which is not specified.
- `[target.unspecified]`: "The order of execution when several fibers can run" is removed.

#### The language chapters without the words of JS

- `[dyn.suspend]`, `[dyn.with]` and `[ext.call]` describe the host by three exchanges: the runtime asks it for an operation (start), asks it to stop one (cancel, when the waiting task is closed), and is told that one has finished (done). The event loop, Promises and `AbortSignal` move to `[target.js]`.
- `[dyn.with]`: "When the event loop becomes empty, releases that are running are cut off" is removed: at global exhaustion, a call that waits for the host in a release ends with the defect, as any other call. A release is cut off only inside a with that is exhausted, when it can no longer be answered.

## Diagnostics

- None are added at compile time. The defects `deadlock` and `the host will not complete <function>`, and their notes, are added to `[dyn.defect]`.

## Compatibility

- A program that ends by exhaustion ends with a defect (101) instead of `interrupted` (130). A program that only closes (group, race, timeout) is unchanged.
- A program whose Background leaves tasks waiting inside after the body ends with a defect instead of 0.
- The order of tasks: a program whose result depended on an order that differed between targets, or on the yields for fairness, now gets the specified one. A program that waited by polling in a loop no longer ends; std and the examples have none.
- It lands in 0.30 as a breaking change, without an experimental feature, together with handler-field-capability, generator, exhaustion and concurrency-primitives, on top of host-side-effects (emela-lang/spec#56). They depend on each other, and a feature that a module enables cannot choose the runtime and the version of std, which the whole program shares. The old forms are compile errors from 0.30, with code actions where the rewrite is mechanical.

## Implementation

- Runtime: record, for each waiting task, what it waits for and which with made it, to find the innermost with whose code all waits inside, and to print the notes. Remove the counter of calls for fairness. Take the completions of the host at switches, at a bounded interval.
- JS: run a with whose R is Immediate with a synchronous loop, without Promises (`[target.js.start]` already compiles functions that may suspend to generators). Native: the same, without returning to the event loop. WASM: the same, without `waitable-set.wait`; the switches outside such a with take completions with `waitable-set.poll`.

## Alternatives

- Decide local exhaustion for each group, or for each item of a with. A group cannot tell whether a wait for an item written before it can still be answered, and a rule for the order of the items would be needed.
- Decide local exhaustion only for a with whose R is Immediate. The reason nothing outside can wake the code is that capabilities do not leave the with, and it holds whatever the R is.
- Keep exhaustion as `interrupted`. Normal stops and mistakes stay indistinguishable.
- Report only one waiting task. A rule would have to choose which, and the others would be lost.
- Show source positions in the notes. No defect shows them today; that is a question for every defect, not for exhaustion.
- Let Background choose to close its tasks when the body ends. A group already does this, and Emela has no default arguments, so every Background would have to say how it ends.
- Specify the number of calls after which the runtime yields for fairness. The number would become part of the meaning, and changing it later would be a breaking change.
- Remove the yields and take the completions of the host only when no task can run. Two tasks that keep waking each other would keep the host out forever, and `Task.timeout` would never fire.
- Leave the order in which a with closes its tasks implementation-defined. The same program could then write the output of its releases in a different order on each target.
- Leave the order of tasks unspecified. Programs with races would differ between targets, and tests would fail now and then.

## Prior art

## Open questions

## Decision

Adopted by Allianaab2m without the approvals of two members of the Core team.
