---
title: A join without a value interrupts the caller
authors: [Alliana]
status: draft
issue:
touches: [task.cause, task.interrupt, task.background, dyn.with, api.std.generator]
requires: []
related: [task, exhaustion, background-never-closes, generator]
---

# A join without a value interrupts the caller

## Summary

`join` on a task that failed or was interrupted has no value to return. The interruption by the group that closed takes effect at that join: the calling task unwinds from there, and the interruption continues as any other does. The same holds for `next` of a generator whose body was interrupted in this way. Today `[task.cause]` says this only for a caller that is in a release, and says that no other caller can see such a task, which is not true.

## Motivation

`[task.cause]` says: "a task is interrupted only when its whole group unwinds, so join returns a value whenever the calling task is not itself unwinding". A task of an inner group can join a task of an outer group (`[task.group]`: "A task can use a group outside its own"), and this makes the sentence false. The shape is ordinary: one task prepares something, and the tasks of an inner group share it.

```emel
with a = Tasks() {
  token = a.start(|| fetch_token())
  with b = Tasks() {
    p1 = b.start(|| fetch_page(1, token.join()))
    p2 = b.start(|| fetch_page(2, token.join()))
    (p1.join(), p2.join())
  }
}
```

If `fetch_token` fails without waiting (a missing setting, an expired token in a cache), this happens by the order of `[task.basic]`:

1. The body waits in `p1.join()`. The tasks that can run are `token`, `p1`, `p2`.
2. `token` fails. The failure is delivered to the body, which becomes able to run after `p1` and `p2`.
3. `p1` runs and calls `token.join()`. `token` has no value. `b` is open, `p1` is not interrupted, and no release holds anything off.

No sentence says what this join does. Waiting is not an answer. If the body is in a release that joins `p1`, the release holds the failure off, `p1` waits for `token`, and the release waits for `p1`. Nothing can run, and by `[dyn.suspend]` the with ends with the defect `deadlock` in place of the error of `token`.

The compiler (0.30.0-dev) unwinds the caller as interrupted at the join, on all three targets, but does not record that it is interrupted. If an escape on the way receives an error, the task goes on, past later suspension points, although nothing will use its result. An interruption that arrives in the other ways does not allow this (`[task.interrupt]`: "it is interrupted again at the next suspension point").

`[dyn.with]` has a gap in the same place. It lists the only cases in which a release is cut off, and a release that joins a task without a value is not in the list, although `[task.cause]` makes it unwind.

A generator hides the same join. When the body of a generator joins the failed task, the body unwinds, and no sentence says what `next` does. The compiler leaves the caller of `next` waiting. With the body of the outer group in a release that joins that caller, the program stops on all three targets, and its output has the note `defect: deadlock`.

The rules for `join` were checked with a model of the tasks in Quint (branch `model/quint-tasks`, `model/quint`), over every program of up to 8 operations with 4 tasks and 3 groups. Without a rule for this join, the model finds the program that stops. With the rule below it finds none. The rule for `next` was checked in the same model, over every program of up to 8 operations with 4 tasks and 2 groups or generators, of the operations that open a with, a group or a generator, start a task, join, call `next` and fail. Without the rule the model finds a program that stops, and with it none. A `yield` in a task inside the body of a generator is not in the model.

## Proposal

### Syntax

No change.

### Meaning

`[task.cause]`. The item that begins "A task's Fail and Die go to its group" becomes:

> - A task's Fail and Die go to its group (11.2). `join` on a task that failed or was interrupted has no value to return. The group of that task, or a group around it, has then closed, and the calling task is inside the with of the closed group too, so it is no longer continued (11.5). The interruption by the closed group therefore takes effect at the join, also when it has not arrived at the calling task yet, and also while a release is running.
>   - When the with of the closed group is outside the calling task, the calling task is interrupted (11.5).
>   - When the calling task runs the body of the closed group, what takes effect is the failure delivered to that body (11.2), which goes up to the with of that group and not further.
>   - In a release, the join ends that release. The interruption then takes effect as one that was held off does (11.5).

`[task.interrupt]`:

- A task that calls `join` on a task that failed or was interrupted, or `next` of a generator whose body was interrupted, is interrupted at that call. This is an exception to the sentence that a task of a background is interrupted only when the with of the background is interrupted from outside.
- "There is no function that interrupts a task" becomes "There is no function that interrupts another task".
- "A task is not interrupted while a release is running" excepts these calls too.

`[task.background]`: `on_failure` is not called for a task that was interrupted at such a call either.

`[api.std.generator]`. The body of a generator can be the code that joins a task without a value. It unwinds, and `next` has nothing to return:

> - When the body was interrupted at a join or a `next` that has no value (`[task.cause]`), and the generator is not being closed, `next` has nothing to return. Each `next` that waits, and each later one, then interrupts its caller, by the rules of `join` in `[task.cause]`.

The caller of `next` is inside the with of the generator, and the generator is inside the with of the closed group, since its body uses the capability of that group. The reason given for `join` holds for `next` as it is.

`[dyn.with]`. To the cases in which a release is cut off:

> - A release that calls `join` on a task that failed or was interrupted (`[task.cause]`), or `next` of a generator whose body was interrupted (`[api.std.generator]`). The rest of that release does not run. The releases of the other handlers run.

### Typing rules

No change. The type of `join` has no E, as today.

## Diagnostics

- No change.

## Compatibility

Every program that compiles still compiles. The behavior changes in two cases.

- A task that was unwound at such a join, and in which an escape or an attempt then received an error of an inner group, is now interrupted again at its next suspension point. Today it runs on. The result of the program is the failure of the outer group before and after the change.
- A caller of `next` on a generator whose body was interrupted at a join waited until it was interrupted from outside, or until the program stopped with `deadlock`. It is now interrupted at the call.

## Implementation

`join` in `crates/emela-core/lib/rootstock/scheduler.emel`, which all targets share, raises an interruption when the task has no value. It also has to record the interruption on the calling fiber, for the whole fiber or for the scope of the closed group, so that `interrupting` sees it later. `next` does the same when the code of the generator ended with an interruption and the generator is not being closed. The comment on `join` repeats the sentence that this proposal corrects.

Tests: the program of the motivation; the same with an escape that receives the error of an inner group, followed by a wait; a task of a background that joins a failed task of a group outside; a release that joins a failed task; a generator whose body joins a failed task, with the caller of `next` in a task and in a release.

## Alternatives

- The caller waits until it is interrupted. This is the reading that adds the least, and it can stop a program, as the motivation shows.
- The join is a defect. An `attempt` could receive it, the caller has done nothing wrong, and the defect would be added to the failure of the outer group as a note that tells the reader nothing.
- The join fails with the error of the task. The type of `join` has no E, and the error already goes to the group.
- When a group fails, all tasks inside its with are interrupted at once, those of inner groups too. This also reaches tasks that do not depend on the failed one. A release that waits for such a task to finish its work would have that work cut off.
- Leave `next` out, and decide it separately. The program that stops would remain, written with a generator.
- `next` returns `Done`, or fails. There is no value of the body for `Done`, and the body has not failed.
- Unwind the caller without recording the interruption, as the compiler does today. The caller can then go on after an escape, which no other interruption allows.

## Prior art

## Open questions

## Decision
