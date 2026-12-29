---
title: What a release holds off, and which interruption takes effect first
authors: [Alliana]
status: draft
issue:
touches: [task.basic, task.group, task.background, task.interrupt]
requires: [join-without-value]
related: [task, background-never-closes]
---

# What a release holds off, and which interruption takes effect first

## Summary

Five sentences on interruption can be read in two ways, or leave a case open. This proposal fixes each. Four of them write down what the compiler does. One changes it: a release holds off what comes from outside it, and not the failure of a group that the release itself opened.

## Motivation

The cases were run with emela 0.30.0-dev on js, wasm and native, which agree. The third and the last case were read in the scheduler, which the targets share, and not run.

| Case | What `spec/` says | The compiler |
|---|---|---|
| A release opens a group, and a task of it fails | "A task is not interrupted while a release is running" and "the failure is delivered to the body at its next suspension point" contradict each other, since the body runs in the release | The body goes on past its suspension points, and the failure is the result when the body has ended |
| `join` on a task that has ended with a value, called after an interruption arrived | "Interruptions take effect" at the call (`[task.basic]`), or "a wait that has already been answered returns its result first" | The interruption takes effect |
| Several interruptions have arrived at one task | Nothing | The one that goes furthest out |
| A release starts a task in a group while the body unwinds from outside | The group closes "when its body ends or a task fails", so it is open. `background-never-closes` says that this start stays a defect | The start is allowed |
| "The frame that catches it (the release of a group or a background, or the top level of the program)" | It does not say which group | The group of the interrupted task |

The first case matters most. The body of a group in a release keeps working for a result that is already lost, until it ends by itself:

```emel
release {
  with tasks = Tasks() {
    tasks.start(|| flush(self.log)) # ends with a defect at once
    wait_for_peer(self.conn) # goes on to its end
  }
}
```

A background has one more open case. "When the with is interrupted from outside, its tasks are interrupted too" does not say whether this happens when the interruption arrives, or when it takes effect in the body. The scheduler does the second for the tasks that run already, and the first for a task that is started after it (read, not run).

## Proposal

### Syntax

No change.

### Meaning

`[task.interrupt]`. The item on releases becomes:

> - A release holds off what arrives from outside it: an interruption of the task, and the failure of a group whose with is around the release. It takes effect after the running release finishes. The failure of a group that the release opened is not held off, and unwinds the body of that group inside the release (11.2). Local exhaustion (`[dyn.with]`) and a join or a `next` that has no value (11.6) are not held off either. The release of a background passes the interruption on to its tasks (11.3).

The item on suspension points becomes:

> - An interruption takes effect when the target task reaches its next suspension point. A task that waits and whose wait has been answered returns the result first: a value taken from a Queue, an accepted offer and the permits of a Semaphore are not lost. A call made after the interruption arrived does not begin to wait and returns no result, also when its result is ready.
> - When several have arrived at one task (an interruption of the task, the failures of groups whose bodies it runs), the one that goes furthest out takes effect. The interruption of the whole task goes furthest.

In the last item, "the frame that catches it" becomes: "the frame that catches it: the release of the group, the background or the generator that the task belongs to, or the top level of the program. A group that the task itself opened does not catch it."

`[task.group]`. To the item on closing: "An interruption from outside does not close the group before its body has ended: a release that runs while the body unwinds MAY start a task, and join it. A task that is left when the body ends is interrupted (above)."

`[task.background]`. "When the with is interrupted from outside, its tasks are interrupted too" becomes: "When the body unwinds because of an interruption from outside, the tasks are interrupted when the body has ended. A task started after the interruption arrived is interrupted before it starts running."

`[task.basic]`. "Interruptions take effect there (11.5)" becomes "Interruptions take effect there, also when the result of the call is ready (11.5)".

### Typing rules

No change.

## Diagnostics

- No change.

## Compatibility

Every program that compiles still compiles. One behavior changes: the body of a group that a release opened unwinds at its next suspension point when a task of the group fails. Today it runs to its end first. The result of the with is the same failure.

## Implementation

`holds` of a fiber in `crates/emela-core/lib/rootstock/scheduler.emel` counts the releases that run, and holds off everything. It has to record, for each running release, how many scopes were open on the fiber when it began. An interruption is held off when its target is outside that depth. The other rules need tests only.

## Alternatives

- Keep the first case as the compiler has it: a release holds off everything. The rule is shorter. The body of the group works on for nothing, and the same group behaves in two ways depending on where it is opened.
- A call whose result is ready returns it. A task that only makes such calls would never be interrupted.
- The first interruption to arrive takes effect first. The task then unwinds twice where once is enough: to the inner with, and from there to the outer one.
- Close a group when an interruption from outside arrives, so that a start in a release is a defect. That defect replaces the interruption as the result (`[dyn.defect]`), and a task that has not reached a suspension point cannot know that it must not start.

## Prior art

## Open questions

## Decision
