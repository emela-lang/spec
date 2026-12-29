---
title: The first failure of a group or a background is reported once, and never lost
authors: [Alliana]
status: draft
issue:
touches: [task.group, task.background, task.cause, api.std.generator]
requires: [join-without-value]
related: [task, background-never-closes, generator]
---

# The first failure of a group or a background is reported once, and never lost

## Summary

`[task.group]` gives two answers to what a with ends with when its body ends with a value and a task fails, and no answer in three other cases. This proposal states one rule: the first failure in a group, of its body or of a task, is the result of the with, and the later ones are notes. For a background it states where a failure goes when the task was interrupted. The compiler follows these rules today on all three targets, so this changes the text and not the behavior.

## Motivation

These programs were run with emela 0.30.0-dev on js, wasm and native. The three agree.

| Case | What `spec/` says | The compiler |
|---|---|---|
| The last wait of the body was answered, a task fails, and the body ends with a value | "The value of the with is the value of the body", and "The with ends with that failure" | The failure |
| The body ended with a value. A task that is interrupted for that had its wait answered, and runs on to a `fail` | The same two sentences | The failure |
| The body unwinds from outside, and a task ends with an error | Only a defect is named as becoming the result | The error. An escape around the with receives it |
| The body fails by itself, and then a task fails | "When two or more tasks fail" does not count the body. `[dyn.defect]` would let a defect of the task replace an error of the body | The failure of the body, with a note |
| An `attempt` in the body, around a wait, when a task fails | "The body fails there with that cause, and unwinds" does not say whether escape or attempt receives it | Neither receives it |
| The body calls `start` after a task failed, before it learns of it | The defect goes into the notes "when it happens during the unwinding", which has not begun | An ordinary defect of the body: an attempt receives it, and otherwise it is a note |
| `on_failure` ends with a defect, and the with is interrupted | `[task.background]`: a note. `[dyn.defect]`, which it refers to: the defect is the result | The defect is the result |
| A task of a background unwinds because the with was interrupted, and a release of it ends with a defect | `on_failure` is not called, and nothing else is said | The defect is the result of the with |
| A task of a background is interrupted because the with was, and ends with an error (its wait had been answered, or a group inside it failed) | `on_failure` is not called "for a task interrupted because the with was interrupted" | `on_failure` is called with the error |

In the last case but one the text, read as written, loses a defect: nothing reports it. A model of the rules in Quint finds this execution (`model/quint`, `backgroundDefectReported`).

## Proposal

### Syntax

No change.

### Meaning

`[task.group]`. The items from "When the body ends with a value" to "If a task ends with a defect while the body is unwinding" become:

> - When the body ends, however it ends, the tasks left are interrupted, and the release of the group waits until all of them have unwound (including their releases).
> - When a task ends with a failure (Fail or Die), its siblings are interrupted, and the failure is delivered to the body at its next suspension point: the body unwinds from there up to the with of the group. Escape and `attempt` in the body do not receive it.
> - The first failure in the group, of its body or of a task, is the result of the with, however the body ended: with a value, with a later failure, or because of an interruption from outside. The later failures are added to the display as notes (`note: another task also failed: <cause>`). This rule, and not that of a defect in a release (14.4), decides between the failures of a group. When nothing failed, the with ends as its body did.
> - A failure of a task whose with was interrupted from outside can thus replace the interruption as the result of that with. The interruption continues all the same (11.5).

The item on closing ends after its defect: "A start on a closed group is a defect (`tasks were used after they closed`)." What happens to that defect follows from the rule above.

`[task.background]`:

> - A task that ends with a failure (Fail or Die) does not stop its siblings or the body. `on_failure` is called with its cause, in that task, after the task has unwound. The release waits for `on_failure` too.
> - The E of `on_failure` is empty. Its R is provided as the R of the tasks. A defect in `on_failure` is a defect in the release of the background (14.4).
> - `on_failure` is not called for a task that ends as interrupted. It is called for an error, also when the task was interrupted before it failed. When a task ends with a defect after an interruption has taken effect in it, that is a defect in the release of the background (14.4), and `on_failure` is not called either.

The clause "it becomes the result of the with if the body ended with a value or an error, and a note otherwise" is removed. `[dyn.defect]` has the rule, including that a defect replaces an interruption.

`[task.cause]`. "attempt does not receive an interruption of its own task" adds: "nor the failure of a task that is delivered to the body it is in (11.2)".

`[api.std.generator]`. To the item on closing a generator: "How the body ends while it is closed is discarded, except a defect, which is a defect in the release of the generator (`[dyn.defect]`)."

### Typing rules

No change. The E of the with contains the E of the tasks and of the body, and so every result above.

## Diagnostics

- No change.

## Compatibility

No program changes its behavior with the current compiler.

## Implementation

None in the compiler, apart from tests for the cases of the table that have none.

## Alternatives

- A value of the body wins over a failure that the body did not learn of. The result would then depend on whether the body has one more suspension point after the failure, and a failure would vanish without a note.
- An error of a task that was interrupted is dropped, and only a defect counts. The same objection: the with would end with a value although a task failed. A program that wants this wraps the task in `attempt`, as `Task.race` and `Task.timeout` do.
- A defect always wins over an error, as in `[dyn.defect]`. In a group the first failure is usually the cause of the others, so it says more. The defect is kept as a note.
- Leave `[task.background]` as it is and drop the defect of an interrupted task. A defect is a bug in the program, and hiding one makes it hard to find.

## Prior art

## Open questions

## Decision
