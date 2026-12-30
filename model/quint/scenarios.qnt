// -*- mode: Bluespec; -*-
/// The executions of "Findings" in README.md, one step at a time.
///
/// Task 0 is the main task. `-1` as the argument of a step that takes no interruption is unused.

module scenarios {
  import tasks(
    V = Set(), MAXT = 4, MAXG = 3, MAXD = 5, OPS = 12, PROVIDE = false,
    KINDS = Set("with", "escape", "attempt", "group", "start", "join", "host", "fail", "panic")
  ).* from "./tasks"

  def ended(t: int): bool = s.ts[t].st == "end"

  /// F1. A task of an inner group joins a failed task of the outer group. It is not unwinding,
  /// and join has no value for it.
  run joinOfFailedTaskOutsideTest =
    init
      .then(openTasks).then(openTasks)      // with a = Tasks() { with b = Tasks() {
      .then(startIn(0)).then(startIn(1))    //   t = a.start(..); u = b.start(|| t.join())
      .then(joinOf(1, -1))                  //   t.join()
      .then(turnWith(-1)).then(raiseFail).then(unwind)   // t fails
      .then(turnWith(-1)).then(joinOf(1, -1))            // u joins t before the body unwinds
      .expect(and { ended(1), not(s.ts[2].intr), s.ts[2].st == "wait", not(joinHasValue) })

  /// F2. The same join, while the body waits for `u` in a release: every task waits.
  run deadlockTest =
    init
      .then(openTasks).then(openTasks)
      .then(startIn(0)).then(startIn(1))
      .then(openWith).then(end)             // the release of a handler that holds u
      .then(joinOf(2, -1))                  //   u.join()
      .then(turnWith(-1)).then(raiseFail).then(unwind)
      .then(turnWith(-1)).then(joinOf(1, -1))
      .expect(and { still, not(noHang), s.gs[0].fails.length() == 1 })

  /// F3. A release joins a task that fails: the release is cut off at the join.
  run releaseCutTest =
    init
      .then(openTasks).then(startIn(0))
      .then(openWith).then(end)             // the release of a handler that holds t
      .then(joinOf(1, -1))                  //   t.join(); (what follows does not run)
      .then(turnWith(-1)).then(raiseFail).then(unwind)
      .then(turnWith(-1)).then(unwind)
      .expect(and { not(releaseNotCut), s.owing == 0, safe })

  /// [task.basic] Task 3 starts to wait for t before task 2 does, and is answered first.
  run joinersInOrderTest =
    init
      .then(openTasks).then(startIn(0))                          // t = task 1
      .then(openTasks).then(startIn(1)).then(startIn(1)).then(hostWith(-1))
      .then(turnWith(-1)).then(hostWith(-1))
      .then(turnWith(-1)).then(hostWith(-1))                     // task 2 waits for the host
      .then(turnWith(-1)).then(joinOf(1, -1))                    // task 3 joins t
      .then(completeOf(2)).then(turnWith(-1)).then(joinOf(1, -1))   // then task 2 does
      .then(completeOf(1)).then(turnWith(-1)).then(end)
      .expect(s.runq == List(3, 2) and safe)

  /// [task.group] The release of a task runs after the body of its group has ended. It can still use
  /// what was opened outside the group (c), and what the body opened (d) it could never use.
  run resourceOutlivesReleaseTest =
    init
      .then(openWith).then(openTasks).then(openWith)             // with c { with a = Tasks() { with d {
      .then(startIn(0)).then(hostWith(-1))
      .expect(s.ts[1].can == Set((0, 0)) and reach(s, 0) == Set((0, 0), (0, 2)))
      .then(turnWith(-1)).then(openWith).then(hostWith(-1))      // the task opens a handler, and waits
      .then(completeOf(0)).then(turnWith(-1)).then(end).then(end).then(end)   // d is released, a closes
      .then(turnWith(-1)).then(unwind).then(hostWith(-1))        // the task waits in its release
      .expect(s.gs[0].st == "closing" and s.ts[1].can == Set((0, 0)) and reach(s, 0) == Set((0, 0)))
      .then(completeOf(1)).then(turnWith(-1)).then(end).then(unwind)
      .then(turnWith(-1)).then(end)                              // the release of c begins
      .expect(and { ended(1), s.gs[0].st == "done", reach(s, 0) == Set(), safe })

  /// F4. A task fails after the last wait of the body was answered. The body ends with a value.
  run valueAfterFailureTest =
    init
      .then(openTasks).then(startIn(0))
      .then(hostWith(-1)).then(completeOf(0))
      .then(turnWith(-1)).then(raiseFail).then(unwind)
      .then(turnWith(-1)).then(end)
      .expect(and {
        s.gs[0].st == "done", s.gs[0].body.k == "val", s.gs[0].res.k == "raise",
        not(valueAfterFailure), safe,
      })

  /// F5. The body ended with a value. A task that was interrupted for that, whose wait had been
  /// answered, fails with an error before its next suspension point.
  run lateFailTest =
    init
      .then(openTasks).then(startIn(0)).then(hostWith(-1)).then(completeOf(0))
      .then(turnWith(-1)).then(hostWith(-1)).then(completeOf(1))
      .then(turnWith(-1)).then(end)
      .then(turnWith(-1)).then(raiseFail).then(unwind)
      .then(turnWith(-1))
      .expect(and {
        s.gs[0].body.k == "val", s.gs[0].early == 0, s.gs[0].res.k == "raise",
        not(s.gs[0].res.die), not(valueKeptFromLateFail), safe,
      })

  /// F6. The failures of an outer and of an inner group arrive at the same body, and the outer
  /// one takes effect. The inner with ends with an error of its own, which an escape receives.
  run bothArrivedTest =
    init
      .then(openTasks).then(openEscape).then(openTasks)
      .then(startIn(1)).then(startIn(0)).then(hostWith(-1))
      .then(turnWith(-1)).then(raiseFail).then(unwind)
      .then(turnWith(-1)).then(raiseFail).then(unwind)
      .expect(pending(s, 0) == Set(0, 2))   // frame 0 is the outer group, frame 2 the inner one
      .then(turnWith(0))
      .expect(s.ts[0].ctl == delivOut(s.gs[0].fails[0], 0))
      .then(unwind)
      .expect(s.gs[1].res.k == "raise" and not(outsideNotReplacedByFail))
      .then(unwind)
      .expect(s.ts[0].ctl.k == "go")        // the arm of the escape runs
      .then(hostWith(0))
      .expect(s.ts[0].ctl.k == "deliv" and safe)   // and is interrupted at its next wait

  /// F7. The body starts a task before it learns that the group has closed, and an attempt in the
  /// body receives the defect.
  run startOnClosedTest =
    init
      .then(openTasks).then(startIn(0)).then(openAttempt)
      .then(hostWith(-1)).then(completeOf(0))
      .then(turnWith(-1)).then(raiseFail).then(unwind)
      .then(turnWith(-1)).then(startIn(0))
      .expect(s.ts[0].ctl.k == "raise" and s.ts[0].ctl.die and s.ts.length() == 2)
      .then(unwind)
      .expect(s.ts[0].ctl.k == "go" and safe)

  /// F9. A join of a task that has ended with a value, called after an interruption arrived: the
  /// interruption takes effect. See the module `readyFirst` for the other reading.
  run interruptedFirstTest =
    init
      .then(openTasks).then(startIn(0)).then(startIn(0)).then(joinOf(1, -1))
      .then(turnWith(-1)).then(end)
      .then(turnWith(-1)).then(raiseFail).then(unwind)
      .then(turnWith(-1)).then(joinOf(1, 0))
      .expect(s.ts[0].ctl.k == "deliv" and safe)

  /// F10. The body fails by itself (1), then a task fails (2). See `taskFailureOverBody`.
  run bodyFailsFirstTest =
    init
      .then(openTasks).then(startIn(0)).then(hostWith(-1)).then(completeOf(0))
      .then(turnWith(-1)).then(hostWith(-1)).then(completeOf(1))
      .then(turnWith(-1)).then(raiseFail).then(unwind)
      .then(turnWith(-1)).then(raiseFail).then(unwind)
      .then(turnWith(-1))
      .expect(s.gs[0].res.id == 1 and safe)

  /// F8. A group opened in a release: the failure of its task takes effect in its body, although
  /// a release is running.
  run groupInReleaseTest =
    init
      .then(openWith).then(end)
      .then(openAttempt).then(openTasks).then(startIn(0)).then(hostWith(-1))
      .then(turnWith(-1)).then(raiseFail).then(unwind)
      .then(turnWith(2))
      .expect(s.ts[0].ctl.k == "deliv" and s.ts[0].fr[0].rel and safe)
}

/// `with H() { body }` in an escape, where H is a dyn handler whose setup is
/// `with tasks = Tasks() { tasks.start(worker); provide { .. release { .. } } }`.
module provide {
  import tasks(
    V = Set(), MAXT = 4, MAXG = 3, MAXD = 5, OPS = 12, PROVIDE = true,
    KINDS = Set("with", "escape", "attempt", "group", "start", "join", "host", "fail", "panic")
  ).* from "./tasks"

  /// P1. The worker fails while the body waits. No escape in the body receives it, the release of
  /// the provide runs, and the item ends with the failure.
  run workerFailsTest =
    init
      .then(openEscape).then(hostWith(-1))
      .then(turnWith(-1)).then(raiseFail).then(unwind)
      .then(turnWith(1))                    // frame 1 is the group of the handler
      .then(unwind).then(unwind)            // past the escape, into the release of the provide
      .expect(s.ts[0].fr[2].rel and s.ts[0].ctl.k == "go")
      .then(end).then(unwind)
      .expect(and { s.gs[0].res.k == "raise", s.ts[0].fr.length() == 1, safe })

  /// P2. The body ends with a value, without a wait after the worker failed. Section 4, step 6,
  /// gives the value; section 9 gives the failure.
  run valueOrFailureTest =
    init
      .then(hostWith(-1)).then(completeOf(0))
      .then(turnWith(-1)).then(raiseFail).then(unwind)
      .then(turnWith(-1)).then(end)         // the body ends with a value
      .then(end).then(end)                  // the release of the provide, the with of the setup
      .expect(s.gs[0].body.k == "val" and s.gs[0].res.k == "raise")

  /// P3. `release { t.join(); close(fd) }`: when the worker fails, close(fd) does not run.
  run releaseJoinsWorkerTest =
    init
      .then(end).then(joinOf(1, -1))
      .then(turnWith(-1)).then(raiseFail).then(unwind)
      .then(turnWith(-1)).then(unwind)
      .expect(not(releaseNotCut) and s.owing == 0)

  /// P4. An operation of the handler starts a task after the worker failed: the caller, which
  /// does not know of the group, gets the defect of a closed group.
  run operationStartsTest =
    init
      .then(openAttempt).then(hostWith(-1)).then(completeOf(0))
      .then(turnWith(-1)).then(raiseFail).then(unwind)
      .then(turnWith(-1)).then(startIn(0)).then(unwind)
      .expect(s.ts[0].ctl.k == "go" and s.ts.length() == 2)   // received by the attempt
}

/// Readings that do not change any invariant are told apart here.
module readyFirst {
  import tasks(
    V = Set("r_ready_first"), MAXT = 4, MAXG = 3, MAXD = 5, OPS = 12, PROVIDE = false,
    KINDS = Set("with", "escape", "attempt", "group", "start", "join", "host", "fail", "panic")
  ).* from "./tasks"

  /// F9. A join of a task that has ended with a value, called after an interruption arrived.
  run readyFirstTest =
    init
      .then(openTasks).then(startIn(0)).then(startIn(0)).then(joinOf(1, -1))
      .then(turnWith(-1)).then(end)
      .then(turnWith(-1)).then(raiseFail).then(unwind)
      .then(turnWith(-1)).then(joinOf(1, 0))
      .expect(s.ts[0].ctl.k == "go")
}

module taskFailureOverBody {
  import tasks(
    V = Set("r_task_failure_over_body"), MAXT = 4, MAXG = 3, MAXD = 5, OPS = 12, PROVIDE = false,
    KINDS = Set("with", "escape", "attempt", "group", "start", "join", "host", "fail", "panic")
  ).* from "./tasks"

  /// F10. The body fails by itself (1), then a task fails (2).
  run taskFailureOverBodyTest =
    init
      .then(openTasks).then(startIn(0)).then(hostWith(-1)).then(completeOf(0))
      .then(turnWith(-1)).then(hostWith(-1)).then(completeOf(1))
      .then(turnWith(-1)).then(raiseFail).then(unwind)
      .then(turnWith(-1)).then(raiseFail).then(unwind)
      .then(turnWith(-1))
      .expect(s.gs[0].res.id == 2)
}

module joinInterrupts {
  import tasks(
    V = Set("r_join_interrupts"), MAXT = 5, MAXG = 3, MAXD = 5, OPS = 20, PROVIDE = false,
    KINDS = Set("with", "escape", "attempt", "group", "start", "join", "host", "fail", "panic")
  ).* from "./tasks"

  /// F1. After a join without a value, u goes back to normal processing and is interrupted again.
  run joinThenWaitTest =
    init
      .then(openTasks).then(openTasks)
      .then(startIn(0)).then(startIn(1))                         // t = task 1, u = task 2
      .then(openWith).then(end).then(hostWith(-1))               // the body waits in a release
      .then(turnWith(-1)).then(hostWith(-1))                     // t waits
      .then(turnWith(-1)).then(openEscape).then(openTasks).then(startIn(2)).then(hostWith(-1))
      .then(turnWith(-1)).then(hostWith(-1))                     // task 3, of the group in u, waits
      .then(completeOf(1)).then(completeOf(2)).then(completeOf(3))
      .then(turnWith(-1)).then(raiseFail).then(unwind)           // t fails
      .then(turnWith(-1)).then(joinOf(1, -1))                    // u joins t
      .expect(s.ts[2].ctl.k == "intr")
      .then(unwind)                                              // and leaves its group
      .then(turnWith(-1)).then(raiseFail).then(unwind)           // whose task fails
      .then(turnWith(-1)).then(unwind)
      .expect(s.cur == 2 and s.ts[2].ctl.k == "go")              // the escape received the error
      .then(hostWith(-1))
      .expect(s.ts[2].ctl.k == "intr" and safeProposed)
}

module joinUnwinds {
  import tasks(
    V = Set("r_join_unwinds"), MAXT = 5, MAXG = 3, MAXD = 5, OPS = 20, PROVIDE = false,
    KINDS = Set("with", "escape", "attempt", "group", "start", "join", "host", "fail", "panic")
  ).* from "./tasks"

  /// F1. The same steps when the join only unwinds: u waits again, and goes on.
  run joinThenWaitTest =
    init
      .then(openTasks).then(openTasks)
      .then(startIn(0)).then(startIn(1))                         // t = task 1, u = task 2
      .then(openWith).then(end).then(hostWith(-1))               // the body waits in a release
      .then(turnWith(-1)).then(hostWith(-1))                     // t waits
      .then(turnWith(-1)).then(openEscape).then(openTasks).then(startIn(2)).then(hostWith(-1))
      .then(turnWith(-1)).then(hostWith(-1))                     // task 3, of the group in u, waits
      .then(completeOf(1)).then(completeOf(2)).then(completeOf(3))
      .then(turnWith(-1)).then(raiseFail).then(unwind)           // t fails
      .then(turnWith(-1)).then(joinOf(1, -1))                    // u joins t
      .expect(s.ts[2].ctl.k == "intr")
      .then(unwind)                                              // and leaves its group
      .then(turnWith(-1)).then(raiseFail).then(unwind)           // whose task fails
      .then(turnWith(-1)).then(unwind)
      .expect(s.cur == 2 and s.ts[2].ctl.k == "go")              // the escape received the error
      .then(hostWith(-1))
      .expect(s.ts[2].st == "wait" and not(s.ts[2].intr))
}

module others {
  import tasks(
    V = Set(), MAXT = 5, MAXG = 3, MAXD = 5, OPS = 20, PROVIDE = false,
    KINDS = Set("with", "escape", "attempt", "group", "background", "generator", "start", "join", "next",
      "yield", "host", "fail", "panic")
  ).* from "./tasks"

  /// G1. The body of a generator joins a failed task. The caller of next waits, and with
  /// the body of the group in a release, every task waits.
  run nextWithoutValueTest =
    init
      .then(openTasks).then(startIn(0)).then(openGenerator)      // t = task 1, the body = task 2
      .then(openTasks).then(startIn(2))                          // u = task 3 calls next
      .then(openWith).then(end).then(joinOf(3, -1))              // the body joins u in a release
      .then(turnWith(-1)).then(raiseFail).then(unwind)           // t fails
      .then(turnWith(-1)).then(nextOf(1, -1))                    // u calls next
      .then(turnWith(-1)).then(joinOf(1, -1))                    // the body of the generator joins t
      .expect(and { still, not(noHang) })

  /// B1. A task of a background unwinds from outside, and a release of it ends with a defect. Nothing
  /// reports it.
  run interruptedDefectTest =
    init
      .then(openTasks).then(startIn(0)).then(openBackground).then(startIn(1)).then(hostWith(-1))
      .then(turnWith(-1)).then(hostWith(-1))                     // task 1, of the group, waits
      .then(turnWith(-1)).then(openWith).then(hostWith(-1))      // task 2, of the background, waits
      .then(completeOf(1)).then(turnWith(-1)).then(raiseFail).then(unwind)
      .then(turnWith(0)).then(unwind)                            // the body unwinds, and passes on
      .then(turnWith(-1)).then(unwind).then(raiseDie).then(unwind).then(unwind)
      .expect(s.ts[2].st == "end")
      .then(turnWith(-1))
      .expect(s.gs[1].res.k == "deliv" and not(backgroundDefectReported))
}

module drafts {
  import tasks(
    V = Set("r_join_interrupts", "r_first_failure", "r_background_reports"), MAXT = 5, MAXG = 3, MAXD = 5, OPS = 20, PROVIDE = false,
    KINDS = Set("with", "escape", "attempt", "group", "background", "generator", "start", "join", "next",
      "yield", "host", "fail", "panic")
  ).* from "./tasks"

  /// G1. The body of a generator joins a failed task. The caller of next is interrupted.
  run nextWithoutValueTest =
    init
      .then(openTasks).then(startIn(0)).then(openGenerator)      // t = task 1, the body = task 2
      .then(openTasks).then(startIn(2))                          // u = task 3 calls next
      .then(openWith).then(end).then(joinOf(3, -1))              // the body joins u in a release
      .then(turnWith(-1)).then(raiseFail).then(unwind)           // t fails
      .then(turnWith(-1)).then(nextOf(1, -1))                    // u calls next
      .then(turnWith(-1)).then(joinOf(1, -1))                    // the body of the generator joins t
      .then(unwind)
      .then(turnWith(-1))
      .expect(s.ts[3].ctl.k == "intr" and s.ts[3].intr and safeDrafts)

  /// B1. A task of a background unwinds from outside, and a release of it ends with a defect. It is the
  /// result of the with.
  run interruptedDefectTest =
    init
      .then(openTasks).then(startIn(0)).then(openBackground).then(startIn(1)).then(hostWith(-1))
      .then(turnWith(-1)).then(hostWith(-1))                     // task 1, of the group, waits
      .then(turnWith(-1)).then(openWith).then(hostWith(-1))      // task 2, of the background, waits
      .then(completeOf(1)).then(turnWith(-1)).then(raiseFail).then(unwind)
      .then(turnWith(0)).then(unwind)                            // the body unwinds, and passes on
      .then(turnWith(-1)).then(unwind).then(raiseDie).then(unwind).then(unwind)
      .expect(s.ts[2].st == "end")
      .then(turnWith(-1))
      .expect(s.gs[1].res.k == "raise" and s.gs[1].res.die and safeDrafts)
}
