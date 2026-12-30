# A model of tasks, groups and interruption

A Quint model of the rules that say in which order tasks run, end and interrupt each other:
`[task.group]`, `[task.background]`, `[task.interrupt]` and the generators of
`[api.std.generator]`, with what they need of `[task.basic]`, `[task.cause]`, `[dyn.with]` and
`[dyn.defect]`. It is evidence for the review of proposals: the rules are written
as a state machine, the sentences of the specification as invariants, and a model checker looks
for an execution in which a sentence does not hold.

It is not the specification. `spec/` decides; where the two differ, the model is wrong or out of
date.

A Lean 4 model covers types, R, E, capabilities and handlers (#128). It lets an interruption
arrive from outside at any moment. This model says when one arrives, and in which task:

- An interruption for a whole task arrives when the body of its group ends or a sibling fails
  (`interruptedOnlyByGroup`). It never arrives in the main task.
- The failure of a task arrives in the body of its group. It unwinds the body up to the with of the
  group, and not the whole task.

What the two say about resources fits together as follows. The Lean model has one task, and proves
that this task uses no resource after its release. It has no other task whose release could come
first. This model has no types. It takes from them which resources a task can name: a function given
to `start` or to a generator can use what was opened outside the with of the group, the background
or the generator (`captured`). It checks, for every order of the tasks, that no release of such a
resource begins before the task has ended (`resourcesOutliveTasks`). No proof joins the two models:
that the types give what `captured` says is `[task.group]` read by hand, and not a theorem.

## Files

| File | Contents |
|---|---|
| `tasks.qnt` | The state machine, the invariants, and the switches that break a rule (`m_`) or select another reading (`r_`) |
| `scenarios.qnt` | The executions of "Findings" and of #111, step by step |
| `check.sh` | The table of what is checked, with the expected results |

## Running it

Node, and Java 17 or later. Quint is 0.35.1.

```sh
cd model/quint
./check.sh         # the invariants, the broken rules and the other readings
./check.sh find    # the sentences that do not hold
./check.sh big     # the largest sizes
for m in scenarios provide readyFirst taskFailureOverBody \
    joinInterrupts joinUnwinds others drafts; do
  npx @informalsystems/quint@0.35.1 test scenarios.qnt --main $m
done
```

## How it works

There is no fixed program. The running task chooses its next operation freely, so one check covers
every program of the given size: open a with that has a release, an escape, an attempt, a group, a
background or a generator; start a task; join; call `next` or `yield`; wait for the host; `fail`;
`panic`; end the innermost block with a value. The state is a table of tasks, each with a stack of
frames, and a table of groups.

The order of the tasks is that of `[task.basic]`: one queue, and no switch without a wait. What is
left open is when the host answers, and which interruption takes effect first when several have
arrived at one task.

`E4405` is built in (a task does not use its own group). So is the empty E of a release: `fail` is
only possible where an error can be received or can be in the E of the group. So is the rule for the R of
a group: it is fixed outside the with, so a task cannot use what the body of the group opened. The
model has no operation that uses a resource. The invariants speak of what a task can use at each
moment, whether it does or not.

## Invariants

They hold in the base model (`safe`). "The group closed" stands, for a background, for "its with was
interrupted from outside", and for a generator, for "it is being closed".

| Invariant | Sentence |
|---|---|
| `noTaskOutlivesItsWith` | `[task.group]` "There are no tasks that outlive the with that started them" |
| `tasksOfClosedGroupUnwind` | `[task.interrupt]` "A task of a group is interrupted when the body of its group ends, and when a sibling in its group fails" |
| `bodyOfFailedGroupUnwinds` | `[task.group]` "the failure is delivered to the body at its next suspension point" |
| `firstFailureIsResult` | `[task.group]` "the first failure becomes the result" |
| `resultIsBody` | `[task.group]` "The value of the with is the value of the body" (for a group in which no task failed) |
| `releaseNotInterrupted` | `[task.interrupt]` "A task is not interrupted while a release is running" (for what arrives from outside the release, F8; the join of F3 is left out) |
| `answerNotLost` | `[task.interrupt]` "A wait that has already been answered returns its result first" |
| `noStartAfterClose` | `[task.group]` "A start on a closed group is a defect" |
| `interruptionContinues` | `[task.interrupt]` "it is interrupted again at the next suspension point" |
| `interruptionNotReceived` | `[task.cause]` "attempt does not receive an interruption of its own task"; for a delivered failure see F11 |
| `interruptedBeforeRunning` | `[task.group]` "A task interrupted before it starts running ends without calling f" |
| `interruptedOnlyByGroup` | `[task.cause]` "a task is interrupted only when its whole group unwinds" |
| `everyWithReleased` | `[dyn]` "every such handler is released" |
| `backgroundStarts` | `[task.background]` "A start on a background is never a defect" |
| `backgroundPassesOn` | `[task.background]` "An interruption that arrives while the release waits ... is passed on to the tasks" |
| `lateStartDoesNotRun` | `[task.background]` "A task started after the with was interrupted from outside ... is interrupted before it starts running" |
| `interruptedNotReported` | `[task.background]` "`on_failure` is not called for a task interrupted because the with was interrupted" (not under `r_background_reports`) |
| `releaseDoesNotFail` | `[dyn.defect]` "A release cannot end with an error" |
| `tasksRunInOrder` | `[task.basic]` "The tasks that can run run in the order in which they became able to run", and started tasks "in the order in which they were started" |
| `interruptedInOrder` | `[task.basic]` "The tasks of a group or a background are interrupted in the order in which they were started. When a task of a group fails, the body is interrupted after them" |
| `joinersInOrder` | `[task.basic]` "they are answered in the order in which they started to wait" (for the end of a task that several tasks join) |
| `releaseDefectIsResult` | `[dyn.defect]` "the defect of the release is the result of the with", and "the first defect is the result" when the body ended with one |
| `taskDefectIsResult` | `[task.group]` "If a task ends with a defect while the body is unwinding because of an interruption from outside, that defect becomes the result" (when it is the first failure of the group) |
| `attemptNotInUnwinding` | `[task.cause]` "attempt during unwinding does not receive Die either" |
| `resourcesOutliveTasks` | `[effect.escape]` "A capability cannot leak", with `[task.group]` "R is provided outside the with of the group": when the release of a with begins, no task that has not ended can use what the with made |
| `groupsOutliveTasks` | `[task.group]` "A task can use a group outside its own", and `[task.background]` "no task is started while the release of the background waits": the groups that a task can use have not begun their release |
| `resultsInReach` | `[type.rules]`: what the result of a join or of `next` can hold, the task that receives it can use itself |

## What was checked

TLC visits every state that a size allows, so there is no limit on the number of steps. An
operation is any of the list above except the end of a block. "All" is every kind except background,
generator, `next` and `yield`, which have lines of their own: with them the states are too many.

| Operations | Tasks (with main) | Groups (also the deepest nesting) | Frames of a task | Kinds of operations | States |
|---|---|---|---|---|---|
| 8 | 4 | 3 | 4 | all | 4,404,692 |
| 9 | 4 | 2 | 3 | with, group, start, join, fail | 185,819 |
| 9 | 3 | 2 | 2 | escape, group, start, host, fail | 93,026 |
| 5 | 4 | 3 | 4 | all, background, generator, `next`, `yield` | 280,729 |
| 7 | 4 | 2 | 3 | background, group, start, host, fail, panic | 112,584 |
| 7 | 4 | 2 | 3 | generator, group, start, next, yield, host, fail | 39,132 |
| 6, inside a dyn handler (#111) | 3 | 2 | 4 | all | 1,111,653 |
| 7, inside a dyn handler (#111) | 4 | 2 | 4 | group, start, join, host, fail | 340,852 |

The longest shortest path in the first line has 25 steps. Beyond these sizes there is only a random
search, with every kind of operation: `quint run` found no violation in 30,000 executions of up to
100 steps, with 40 operations, 7 tasks, 5 groups and 6 frames. Half of them are of `safe`, and half
of `safeDrafts` with its three switches (seeds 1, 2 and 3 for each, 5,000 executions a seed). Many
of these executions end early, because the main task may end at any step.

Apalache (`quint verify` without `--backend tlc`) reads the model, but is too slow for it. With 3
tasks, 2 groups, 2 frames and 5 operations of the kinds group, start, fail and host, it was stopped
after 5 minutes, with no violation up to state 3. Nothing here rests on it.

## Breaking a rule

Each switch breaks one rule. The invariant on the right then fails.

| Switch | What it breaks | Fails |
|---|---|---|
| `m_no_wait` | The with of a group does not wait for its tasks | `noTaskOutlivesItsWith` |
| `m_tasks_left_run` | The end of the body does not interrupt the tasks left | `tasksOfClosedGroupUnwind` |
| `m_siblings_run` | A failure does not interrupt the siblings | `tasksOfClosedGroupUnwind` |
| `m_body_not_told` | A failure does not wake the body | `bodyOfFailedGroupUnwinds` |
| `m_last_failure` | The last failure is the result | `firstFailureIsResult` |
| `m_release_interrupted` | A release holds nothing off | `releaseNotInterrupted` |
| `m_answer_lost` | An interruption goes before an answer | `answerNotLost` |
| `m_start_on_closed` | A closed group starts tasks | `noStartAfterClose` |
| `m_interrupted_once` | An interruption takes effect only once | `interruptionContinues` |
| `m_escape_receives_delivery` | An escape in the body receives the failure of a task | `interruptionNotReceived` |
| `m_runs_f` | A task interrupted before it runs calls f | `interruptedBeforeRunning` |
| `m_skip_release` | An unwinding with does not run its release | `everyWithReleased` |
| `m_not_passed_on` | The release of a background does not pass an interruption on | `backgroundPassesOn` |
| `m_background_interrupts` | The release of a background interrupts its tasks | `interruptedOnlyByGroup` |
| `m_late_start_runs` | A task started after the interruption runs | `lateStartDoesNotRun` |
| `m_answered_first` | A task whose wait is answered runs before those that can already run | `tasksRunInOrder` |
| `m_started_first` | A started task runs before those that can already run | `tasksRunInOrder` |
| `m_body_first` | The failure of a task interrupts the body before the siblings | `interruptedInOrder` |
| `m_joiners_by_start` | The tasks that join a task are answered in the order in which they were started | `joinersInOrder` |
| `m_release_defect_lost` | A defect in a release is dropped | `releaseDefectIsResult` |
| `m_last_defect` | A defect in a release replaces that of the body | `releaseDefectIsResult` |
| `m_task_defect_lost` | The defect of a task is dropped while the body unwinds from outside | `taskDefectIsResult` |
| `m_attempt_in_unwinding` | An attempt receives a defect during unwinding | `attemptNotInUnwinding` |
| `m_captures_inside` | A task can use all that the code that starts it can use, also what was opened inside the group | `resourcesOutliveTasks` |
| `m_no_wait` | See above | `resourcesOutliveTasks`, `groupsOutliveTasks` |
| `m_any_group` | A task can use every group that was opened before its own | `groupsOutliveTasks`, `resultsInReach` |
| `m_failure_lost` | The with of a group whose body failed ends with a value | `resultIsBody` |
| `m_release_can_fail` | `fail` is possible in a release | `releaseDoesNotFail` |
| `m_background_closes` | A start on a background is a defect after a task of it has ended | `backgroundStarts` |
| `r_background_reports` | See "Rules that settle some of them" | `interruptedNotReported` |
| `r_join_unwinds` | See F1 | `interruptedOnlyByGroup` |

Every invariant in the table above fails under some switch.

## Findings

F1 to F10 have an execution in `scenarios.qnt`, under the same number; F14 and F15 name theirs.
F16 is found by `./check.sh find`.

### Sentences that do not hold

**F1. `[task.cause]`: "join returns a value whenever the calling task is not itself unwinding"**
(`joinHasValue`). A task of an inner group can join a task of an outer group. When that task fails,
the body of the outer group learns of it only when it runs again. A task of the inner group that
runs before that is neither interrupted nor unwinding, and its join has no value. No sentence says
what the join does.

```emel
with a = Tasks() {
  with b = Tasks() {
    t = a.start(|| fail Oops)
    b.start(|| t.join())      # runs after t failed, and before the body unwinds
    t.join()
  }
}
```

**F2. The rules alone can stop a program** (`noHang`). It is F1 with the body in a release that
joins the task of the inner group. The release holds the failure off, the task of the inner group
waits for a join that has no value, and the release waits for that task. By `[dyn.suspend]` the
with of the outer group ends with the defect `deadlock`, although a task of it failed with an
error.

Two rules for the join of F1 were tried. Both remove the hang in the sizes checked, and under both
"a task is interrupted only when its whole group unwinds" no longer holds.

- `r_join_unwinds`: the caller unwinds as interrupted, but is not interrupted after that. If an
  escape on the way receives the error of an inner group, the caller goes on as if nothing had
  happened (module `joinUnwinds`).
- `r_join_interrupts`: the interruption by the group that closed takes effect at the join, and
  continues as any other does (module `joinInterrupts`). When the with of that group is outside the
  caller, the whole caller is interrupted. When the caller is the body of that group, it is not: the
  failure goes up to the with of the group, and not further. `safeProposed` holds: every invariant
  above, `noHang`, and `interruptedOnlyInsideClosed` in place of `interruptedOnlyByGroup`, which says
  that a task is interrupted only when its group or a group around it has closed. Checked with 8
  operations of all kinds, 4 tasks, 3 groups and 4 frames (4,404,584 states), and with 9 operations
  of the kinds group, start, join and fail, 5 tasks and 3 groups (224,993 states).

**F3. `[dyn.with]`: "A release does not run, or is cut off, only in these cases"**
(`releaseNotCut`). `[task.cause]` has one more case. While a release holds an interruption off, a
join on a task that failed unwinds the caller as interrupted, and the caller is in the release. In
`release { self.worker.join(); close(self.fd) }`, `close` does not run when the worker has failed.

### Sentences that contradict each other, or can be read in two ways

**F4. The body ends with a value after a task failed** (`valueAfterFailure`), because its last wait
was answered before the failure. `[task.group]` has both "The value of the with is the value of the
body" and, for the failure, "The with ends with that failure". The model takes the failure.

**F5. A task that was interrupted because the body ended with a value fails with an error**
(`valueKeptFromLateFail`). Its wait had been answered, so it runs on to a `fail`. The same two
sentences apply, and the model takes the failure. `[task.combinators]` settles this only for a
defect in a release. `Task.race` and `Task.timeout` are not affected, since they start their tasks
with `attempt`.

**F6. A task fails with an error while the body of its group unwinds from outside**
(`outsideNotReplacedByFail`). `[task.group]` says only that a defect becomes the result. "The with
ends with that failure" covers an error too, and the model takes that. The difference can be seen:
an escape around the inner with receives the error and its arm runs, until the next suspension
point. With `r_fail_dropped_outside` the error is dropped. The execution also shows that when two
interruptions have arrived at one task, no sentence says which takes effect.

**F7. A start on a group that closed without the body knowing.** The body, or a task of an inner
group, starts a task after a failure and before its next suspension point. `[task.group]` puts the
defect into the notes "when it happens during the unwinding", and this is before the unwinding. An
`attempt` around the start receives the defect. The program cannot avoid it.

**F8. A group opened in a release.** "A task is not interrupted while a release is running" holds
off the failure of a task of that group from its body, since the body is in the release. "At its
next suspension point" does not. In the model a release holds off only what arrives from outside
it. Under the literal reading (`r_release_holds_all`), `bodyOfFailedGroupUnwinds` fails. If instead
a failure is not an interruption (`r_failure_enters_release`), it cuts off releases inside the
body, and `releaseNotInterrupted` fails.

**F9. A call whose result is ready, after an interruption has arrived.** `[task.basic]` makes every
call of a suspend operation a suspension point where interruptions take effect. "A wait that has
already been answered returns its result first" can be read to include a join of a task that has
ended. The model interrupts the call. Under `r_ready_first` every invariant holds too.

**F10. The body fails by itself, and then a task fails.** "When two or more tasks fail" does not
count the body. The model applies `[dyn.defect]`: the failure of the body stays, unless it is an
error and the task ends with a defect. Under `r_task_failure_over_body` the failure of the task
replaces it.

**F11. Whether an escape or an attempt in the body receives the failure of a task.** "The body
fails there with that cause, and unwinds" does not say. The model takes no. The type of join has no
E, so an error received there would not be in the type. #111 says so for escape, and not for
attempt.

**F12. Whether a group is closed while its body unwinds from outside.** By `[task.group]` it closes
when its body ends or a task fails, so a release that runs during the unwinding can start a task.
`proposals/background-never-closes.md` says that this start stays a defect. The model follows
`spec/`.

**F13. "The frame that catches it (the release of a group or a background, ...)"** in
`[task.interrupt]` does not say which group. The model takes the group of the interrupted task, and
not a group that the task opened. The next sentence, on the failure of an inner group, supports
this.

**F14. `next` of a generator whose body joined a failed task.** The body unwinds, and `next` has
nothing to return. It is F1 again, and it can stop a program as F2 does (module `others`,
`nextWithoutValueTest`). Under `r_join_interrupts` the caller of `next` is interrupted, and
`safeProposed`, which contains `noHang`, holds.

**F15. A defect of a task of a background that was interrupted is lost** (`backgroundDefectReported`).
A release of the task ends with a defect while it unwinds from outside. `on_failure` is not called
for it, and no sentence gives the defect to anyone (module `others`, `interruptedDefectTest`).

**F16. A defect in `on_failure`, when the with is interrupted from outside**
(`onFailureDefectIsResult`). `[task.background]` treats it as a defect in a release, and then says
that it is a note unless the body ended with a value or an error. By `[dyn.defect]` a defect in a
release replaces an interruption. The model follows `[task.background]`.

### Rules that settle some of them

`r_first_failure`: the first failure in a group, of its body or of a task, is the result of the with,
however the body ended (F4, F5, F6, F10). `r_background_reports`: `on_failure` is called unless the
task ends with a defect after an interruption took effect in it, and that defect, or a defect of
`on_failure`, is a defect in the release of the background (F15, F16). With these two and
`r_join_interrupts`, `safeDrafts` holds: the invariants above, with `interruptedOnlyInsideClosed`
for `interruptedOnlyByGroup` and without `interruptedNotReported`, and `noHang`,
`firstOfAllIsResult`, `backgroundDefectReported` and `onFailureDefectIsResult`. Checked with 4
tasks and 2 groups: 8 operations and 2 frames for the kinds with backgrounds, and 7 operations and 3
frames for those with generators and for those with neither.

## #111: a group that encloses a `provide`

Section 9 of `proposals/dyn-handler.md` in #111 (read at `85455c7`) needs no new rule in this
model. The frame of the group is under the frame of the provide's release, and the body of the
outer with runs above both. With `PROVIDE` the model starts there, and `safe` holds in the sizes
above. Module `provide` of `scenarios.qnt` has these executions:

- P1. As section 9 says, the failure of a task passes an escape in the outer body, the release of
  the provide runs, and the item ends with the failure.
- P2. The outer body ends with a value after a task has failed (F4). Section 4, step 6, says that the
  result of the body is the result of the with unless step 4 or 5 ends with a defect. Section 9 says
  that the failure becomes the failure of the item. For a task that ends with an error, the two
  give different results.
- P3. `release { t.join(); close(fd) }`, where `t` is a task of the group, does not reach `close`
  when `t` has failed (F3). A release that joins its worker is where a dyn handler would use this.
- P4. An operation that starts a task gives its caller the defect of a closed group after another
  task has failed (F7). The caller does not know that there is a group.

F2 is reachable in this form as well. Section 9 names escape only, not attempt (F11).

## What the model decides

Besides the readings above, where the text is silent:

- When a task ends, these become able to run in this order: the tasks it started, its siblings, the
  body, the tasks that join it, the release of its group.
- A join that has no value (F1) waits until its task is interrupted.
- After a join cuts off a release (F3), the with ends as its body did. If that was with a value, the
  interruption takes effect at the next suspension point.
- An error that passes through an unwinding can be received by escape and attempt. A defect in the
  same place is not received by attempt (`[task.cause]`). An attempt opened inside a release works
  as usual, also when the release runs because of an unwinding.
- An interruption is passed on to the tasks of a background at the end of the step in which it
  arrived. A `next` that finds a value waiting returns it at once.
- A failure that is not a defect, with which the body of a generator ends while it is closed, is
  discarded. A defect is a defect in the release.
- A task of an inner group joins only tasks of an outer group that were started before it.

## What is not modelled

- A `yield` in a task inside the body of a generator, and what a generator does with the input of
  `next`. A generator body is run as a task of its own, which can run when a `next` waits for it.
- Queue, Semaphore, TestClock, exported functions, Immediate withs.
- Exhaustion. A program in which every task waits stays there, and `noHang` finds it.
- Inits and their failures, and withs with several items. A setup is ordinary code before the with.
- The notes of a failure.
- The interruption of the whole program when standard output is closed (`[api.std.process]`).
- Types, apart from the three rules named in "How it works". What a task puts into a State or a Queue,
  or into an error, is not followed. The type of each is fixed outside the with that made what is put
  in, and the Lean model has this for State and for errors, in one task.
- A handler that keeps a function it was given and starts it in a group of its own.
