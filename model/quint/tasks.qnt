// -*- mode: Bluespec; -*-
/// A state machine of the rules of tasks, groups and interruption:
/// [task.basic], [task.group], [task.interrupt] and [task.cause] of
/// spec/language/11-concurrency.md, with [dyn.with] and [dyn.defect] for releases.
///
/// No program is given. The task that runs chooses its next operation without restriction, so
/// one check covers every program of up to OPS operations. README.md says which sentence each
/// invariant comes from, and what the model decides where the specification is silent.
module tasks {
  /// Switches. A name that starts with `m_` breaks one rule on purpose, and a name that starts
  /// with `r_` selects another reading of the text. The empty set is the base model.
  const V: Set[str]
  /// The most tasks (the main task included), groups and frames of one task, and the number of
  /// operations of all tasks together. The end of a block is not counted as an operation.
  const MAXT: int
  const MAXG: int
  const MAXD: int
  const OPS: int
  /// The operations that a program uses.
  const KINDS: Set[str]
  /// Start inside the setup of a dyn handler (#111): a group that encloses a `provide`.
  const PROVIDE: bool

  // ---------------------------------------------------------------------------------------------
  // State
  // ---------------------------------------------------------------------------------------------

  /// How a computation ends, or `go` while it runs normally.
  ///   go     running
  ///   val    a value
  ///   raise  a Fail or a Die (`die`) that travels outward; `id` tells the causes apart
  ///   deliv  the failure of a task, delivered to the body of the group `tg` ([task.group])
  ///   intr   an interruption from outside, for the whole task ([task.interrupt])
  /// `tg` of a raise is the unwinding that it replaced: NONE, WHOLE (an interruption) or a group.
  type Out = { k: str, die: bool, id: int, tg: int }

  /// A frame of the stack of a task, the innermost one last.
  ///   with     a with whose handler has a release
  ///   group    the with of a group `g`, on the stack of the task that runs its body
  ///   escape   receives a Fail
  ///   attempt  receives a Fail and a Die
  /// `rel`: the release runs (for a group: it waits for its tasks). `saved`: how the body ended.
  type Frame = { k: str, g: int, rel: bool, saved: Out }

  /// `st`: new (never ran), ready, run, wait, end.
  /// `w`: what it waits for, none, host, join (of `wt`) or group (`wt`).
  /// `ans`: the answer of that wait, no, ok, or none (the joined task ended without a value).
  type Task = {
    g: int, st: str, w: str, wt: int, ans: str, intr: bool, ctl: Out, fr: List[Frame]
  }

  /// `st`: open, closing (its body ended), done. `fails`: the failures of its tasks in order.
  /// `early`: how many of them came before its body ended. `mayFail`: its E can be non-empty.
  type Group = {
    owner: int, st: str, fails: List[Out], early: int, body: Out, res: Out,
    mayFail: bool, outer: Set[int]
  }

  type State = {
    ts: List[Task],
    gs: List[Group],
    cur: int,             // the task that runs, or -1 at a switch
    runq: List[int],      // the tasks that can run, in order
    fresh: List[int],     // started by `cur` since it last waited
    ops: int,             // operations left
    nf: int,              // causes made
    // Observation only. No rule reads these.
    first: Set[{ g: int, id: int, die: bool }], // the first task of each group that failed
    hit: Set[int],        // tasks in which an interruption from outside took effect
    owing: int,           // withs opened, less releases that have ended
    bad: Set[str],        // what `observe` saw
  }

  var s: State

  /// The value of KINDS for all operations.
  pure val ALL = Set("with", "escape", "attempt", "group", "start", "join", "host", "fail", "panic")

  pure val NONE = -2
  pure val WHOLE = -1
  pure val GO: Out = { k: "go", die: false, id: 0, tg: NONE }
  pure val VAL: Out = { k: "val", die: false, id: 0, tg: NONE }
  pure val INTR: Out = { k: "intr", die: false, id: 0, tg: WHOLE }
  pure def raiseOut(die: bool, id: int, tg: int): Out = { k: "raise", die: die, id: id, tg: tg }
  pure def delivOut(f: Out, g: int): Out = { k: "deliv", die: f.die, id: f.id, tg: g }

  pure def on(x: str): bool = V.contains(x)

  pure val FREE: Task = {
    g: -1, st: "run", w: "none", wt: -1, ans: "no", intr: false, ctl: GO, fr: List()
  }

  pure def top(t: Task): Frame = t.fr[t.fr.length() - 1]
  pure def pop(t: Task): Task = { ...t, fr: t.fr.slice(0, t.fr.length() - 1) }
  pure def setTop(t: Task, f: Frame): Task =
    { ...t, fr: t.fr.replaceAt(t.fr.length() - 1, f) }
  pure def setT(x: State, t: int, v: Task): State = { ...x, ts: x.ts.replaceAt(t, v) }
  pure def setG(x: State, g: int, v: Group): State = { ...x, gs: x.gs.replaceAt(g, v) }
  pure def members(x: State, g: int): Set[int] = x.ts.indices().filter(t => x.ts[t].g == g)

  // ---------------------------------------------------------------------------------------------
  // What can take effect in a task
  // ---------------------------------------------------------------------------------------------

  /// A release runs above frame `i` (-1: anywhere on the stack).
  pure def releaseAbove(fr: List[Frame], i: int): bool =
    fr.indices().exists(j => j > i and fr[j].rel)

  /// The groups whose failure has arrived at their body, as frame indices.
  pure def failedFrames(x: State, t: int): Set[int] = {
    val fr = x.ts[t].fr
    fr.indices().filter(i =>
      fr[i].k == "group" and not(fr[i].rel) and x.gs[fr[i].g].fails.length() > 0)
  }

  /// What has arrived at the task, held off or not: -1 for an interruption from outside, or the
  /// index of the frame of a failed group.
  pure def arrived(x: State, t: int): Set[int] =
    failedFrames(x, t).union(if (x.ts[t].intr) Set(-1) else Set())

  /// What takes effect at a suspension point now. A release holds off what comes from outside it.
  /// `r_release_holds_all`: it also holds off the failures of a group opened inside it.
  /// `r_failure_enters_release`: it does not hold off the failure of a group.
  /// `m_release_interrupted`: it holds off nothing.
  pure def pending(x: State, t: int): Set[int] = {
    val fr = x.ts[t].fr
    arrived(x, t).filter(i => or {
      not(releaseAbove(fr, if (on("r_release_holds_all")) -1 else i)),
      on("m_release_interrupted") and not(fr.indices().exists(j => fr[j].k == "group" and fr[j].rel)),
      on("r_failure_enters_release") and i >= 0
        and not(fr.indices().exists(j => j > i and fr[j].k == "group" and fr[j].rel)),
    })
  }

  /// How the task unwinds when `i` of `pending` takes effect.
  pure def leaveOf(x: State, t: int, i: int): Out =
    if (i < 0) INTR
    else {
      val g = x.ts[t].fr[i].g
      delivOut(x.gs[g].fails[0], g)
    }

  // ---------------------------------------------------------------------------------------------
  // Waking and ending
  // ---------------------------------------------------------------------------------------------

  /// A waiting task that is interrupted becomes able to run at that point ([task.basic]).
  pure def wake(x: State, t: int): State = {
    val k = x.ts[t]
    if (k.st == "wait" and k.ans == "no" and pending(x, t) != Set())
      { ...setT(x, t, { ...k, st: "ready" }), runq: x.runq.append(t) }
    else x
  }

  /// Interrupts the tasks of `g` that have not ended, in the order in which they were started.
  pure def interruptTasks(x: State, g: int): State =
    range(0, MAXT).foldl(x, (y, t) =>
      if (t >= y.ts.length()) y
      else if (y.ts[t].g == g and y.ts[t].st != "end")
        wake(setT(y, t, { ...y.ts[t], intr: true }), t)
      else y)

  pure def answer(x: State, t: int, a: str): State =
    { ...setT(x, t, { ...x.ts[t], st: "ready", ans: a }), runq: x.runq.append(t) }

  /// The running task gives up the processor. The tasks it started become able to run now.
  pure def switch(x: State): State =
    { ...x, cur: -1, runq: x.runq.concat(x.fresh), fresh: List() }

  pure def waitFor(x: State, t: int, w: str, wt: int): State =
    switch(setT(x, t, { ...x.ts[t], st: "wait", w: w, wt: wt, ans: "no", ctl: GO }))

  /// The task ends with `out`.
  pure def endTask(x: State, t: int, out: Out): State = {
    val x2 = switch(setT(x, t, { ...x.ts[t], st: "end", ctl: out }))
    val g = x.ts[t].g
    val x3 =
      if (g < 0 or out.k != "raise") x2
      else {
        val first = x2.gs[g].fails == List()
        val f = raiseOut(out.die, out.id, NONE)
        val fs = if (on("m_last_failure")) List(f).concat(x2.gs[g].fails)
                 else x2.gs[g].fails.append(f)
        val y = setG(x2, g, { ...x2.gs[g], fails: fs })
        if (first and y.gs[g].st == "open") {
          val z = if (on("m_siblings_run")) y else interruptTasks(y, g)
          if (on("m_body_not_told")) z else wake(z, y.gs[g].owner)
        } else y
      }
    // The tasks that join it, then the release of its group.
    val x4 = range(0, MAXT).foldl(x3, (y, u) =>
      if (u >= y.ts.length()) y
      else if (y.ts[u].st == "wait" and y.ts[u].w == "join" and y.ts[u].wt == t and y.ts[u].ans == "no")
        answer(y, u, if (out.k == "val") "ok" else "none")
      else y)
    if (g >= 0 and x4.gs[g].st == "closing"
        and members(x4, g).forall(u => x4.ts[u].st == "end"))
      answer(x4, x4.gs[g].owner, "ok")
    else x4
  }

  // ---------------------------------------------------------------------------------------------
  // The end of a with
  // ---------------------------------------------------------------------------------------------

  /// How the with of a group ends, once its body has ended with `o` and all its tasks have ended.
  pure def groupResult(gr: Group, g: int, o: Out): Out = {
    val fs = gr.fails
    val dies = fs.select(f => f.die)
    val outside = o.k == "intr" or (o.k == "deliv" and o.tg != g)
    if (fs == List()) (if (o.k == "raise" and o.tg == g) { ...o, tg: NONE } else o)
    else if (outside) {
      // A defect of a task replaces an interruption from outside. A Fail: see README.
      if (dies != List()) raiseOut(true, dies[0].id, o.tg)
      else if (on("r_fail_dropped_outside")) o
      else raiseOut(false, fs[0].id, o.tg)
    }
    else if (o.k == "raise" and gr.early == 0 and not(on("r_task_failure_over_body"))) {
      // The body failed first, by itself: the rule of a defect in a release ([dyn.defect]).
      if (not(o.die) and dies != List()) raiseOut(true, dies[0].id, o.tg) else o
    }
    else fs[0]
  }

  /// How a with ends whose body ended with `o` and whose release ended with `r` ([dyn.defect]).
  pure def releaseResult(o: Out, r: Out): Out =
    if (r.k != "raise") o
    else if ((o.k == "raise" or o.k == "deliv") and o.die) o
    else raiseOut(r.die, r.id, o.tg)

  /// All tasks of the group on top of the stack of `t` have ended.
  pure def finishGroup(x: State, t: int): State = {
    val f = top(x.ts[t])
    val res = groupResult(x.gs[f.g], f.g, f.saved)
    val y = setG(x, f.g, { ...x.gs[f.g], st: "done", res: res })
    setT(y, t, { ...pop(x.ts[t]), st: "run", w: "none", wt: -1, ans: "no",
                 ctl: if (res.k == "val") GO else res })
  }

  /// The body of the group on top of the stack ends with `o`: the group closes.
  pure def closeGroup(x: State, t: int, o: Out): State = {
    val f = top(x.ts[t])
    val y = setG(x, f.g, { ...x.gs[f.g], st: "closing", body: o, early: x.gs[f.g].fails.length() })
    val z = setT(y, t, { ...setTop(x.ts[t], { ...f, rel: true, saved: o }), ctl: GO })
    val i = if (on("m_tasks_left_run")) z else interruptTasks(z, f.g)
    if (on("m_no_wait") or members(i, f.g).forall(u => i.ts[u].st == "end")) finishGroup(i, t)
    else waitFor(i, t, "group", f.g)
  }

  /// One step outward: `o` leaves the frame on top of the stack.
  pure def leave(x: State, t: int, o: Out): State = {
    val k = x.ts[t]
    if (k.fr.length() == 0) endTask(x, t, o)
    else {
      val f = top(k)
      val out = pop(k)
      val going = setT(x, t, { ...out, ctl: GO })
      val on_ = setT(x, t, { ...out, ctl: if (o.k == "val") GO else o })
      if (f.k == "group") closeGroup(x, t, o)
      else if (f.k == "with" and not(f.rel))
        if (on("m_skip_release")) on_
        else setT(x, t, { ...setTop(k, { ...f, rel: true, saved: o }), ctl: GO })
      else if (f.k == "with") {
        val res = releaseResult(f.saved, o)
        setT(x, t, { ...out, ctl: if (res.k == "val") GO else res })
      }
      else if (o.k == "raise" and not(o.die)) going
      else if (f.k == "attempt" and o.k == "raise" and o.tg == NONE) going
      else if (on("m_escape_receives_delivery") and o.k == "deliv") going
      else on_
    }
  }

  /// An interruption takes effect. `m_interrupted_once`: it does not continue after that.
  pure def takeEffect(x: State, t: int, i: int): State = {
    val k = x.ts[t]
    setT(x, t, { ...k, st: "run", w: "none", wt: -1, ans: "no", ctl: leaveOf(x, t, i),
                 intr: k.intr and not(i < 0 and on("m_interrupted_once")) })
  }

  /// The group whose closing left task `u` without a value is on the stack of `t`: a group that has
  /// failed, and that is the group of `u` or encloses it.
  pure def closedOnStack(x: State, t: int, u: int): bool = {
    val fr = x.ts[t].fr
    val own = fr.indices().filter(k => fr[k].k == "group" and fr[k].g == x.ts[u].g)
    own.exists(k => failedFrames(x, t).exists(i => i <= k))
  }

  /// A join of a task that ended without a value. While a release holds an interruption off, the
  /// caller unwinds as interrupted ([task.cause]). Otherwise the text has no rule, and the caller
  /// waits until it is interrupted.
  /// `r_join_unwinds`: the caller unwinds as interrupted, but is not interrupted after that.
  /// `r_join_interrupts`: the interruption by the group that closed takes effect here. When the
  /// with of that group is outside the caller, the caller is interrupted as a whole.
  pure def joinNoValue(x: State, t: int, u: int): State =
    if (arrived(x, t) != Set() or on("r_join_unwinds") or on("r_join_interrupts"))
      setT(x, t, { ...x.ts[t], st: "run", w: "none", wt: -1, ans: "no", ctl: INTR,
                   intr: x.ts[t].intr or (on("r_join_interrupts") and not(closedOnStack(x, t, u))) })
    else waitFor(x, t, "join", u)

  // ---------------------------------------------------------------------------------------------
  // The operations of a program
  // ---------------------------------------------------------------------------------------------

  /// The E at this point can be non-empty: there is an escape or an attempt inside the innermost
  /// release, or no release and the group of the task may fail.
  pure def canFail(x: State, t: int): bool = {
    val fr = x.ts[t].fr
    val catches = fr.indices().filter(i => fr[i].k == "escape" or fr[i].k == "attempt")
    val rels = fr.indices().filter(i => fr[i].k == "with" and fr[i].rel)
    if (rels != Set()) rels.forall(r => catches.exists(c => c > r))
    // Not an `or`: in an action TLC evaluates both sides of it.
    else if (catches != Set() or x.ts[t].g < 0) true
    else x.gs[x.ts[t].g].mayFail
  }

  pure def openGroups(x: State, t: int): Set[int] = {
    val fr = x.ts[t].fr
    fr.indices().filter(i => fr[i].k == "group" and not(fr[i].rel)).map(i => fr[i].g)
  }

  /// The groups whose capability the task can use: those whose body it runs, and those outside its
  /// own group. Never its own group (E4405).
  pure def usable(x: State, t: int): Set[int] =
    openGroups(x, t).union(if (x.ts[t].g < 0) Set() else x.gs[x.ts[t].g].outer)

  /// The tasks it can join: of a group whose body it runs, or an earlier task of a group outside.
  pure def joinable(x: State, t: int): Set[int] =
    x.ts.indices().filter(u =>
      openGroups(x, t).contains(x.ts[u].g)
      or (usable(x, t).contains(x.ts[u].g) and u < t))

  pure def push(x: State, t: int, k: str, g: int): State =
    setT(x, t, { ...x.ts[t], fr: x.ts[t].fr.append({ k: k, g: g, rel: false, saved: VAL }) })

  pure def openGroup(x: State, t: int): State = {
    val g = x.gs.length()
    push({ ...x, gs: x.gs.append({
      owner: t, st: "open", fails: List(), early: 0, body: GO, res: GO,
      mayFail: canFail(x, t), outer: usable(x, t),
    }) }, t, "group", g)
  }

  pure def raiseIn(x: State, t: int, die: bool): State =
    { ...setT(x, t, { ...x.ts[t], ctl: raiseOut(die, x.nf + 1, NONE) }), nf: x.nf + 1 }

  pure def isClosed(x: State, g: int): bool =
    x.gs[g].st != "open" or x.gs[g].fails.length() > 0

  pure def startTask(x: State, t: int, g: int): State =
    if (isClosed(x, g) and not(on("m_start_on_closed"))) raiseIn(x, t, true)
    else {
      val n = x.ts.length()
      { ...x, ts: x.ts.append({ ...FREE, g: g, st: "new" }), fresh: x.fresh.append(n) }
    }

  /// A call of a suspend operation that waits for the host.
  pure def callHost(x: State, t: int, i: int): State =
    if (pending(x, t) != Set()) takeEffect(x, t, i) else waitFor(x, t, "host", -1)

  /// join. `r_ready_first`: a call whose result is ready returns it before an interruption.
  pure def callJoin(x: State, t: int, u: int, i: int): State = {
    val ready = x.ts[u].st == "end" and x.ts[u].ctl.k == "val"
    if (ready and on("r_ready_first")) x
    else if (pending(x, t) != Set()) takeEffect(x, t, i)
    else if (ready) x
    else if (x.ts[u].st == "end") joinNoValue(x, t, u)
    else waitFor(x, t, "join", u)
  }

  /// The first task that can run gets the processor.
  pure def dispatch(x0: State, i: int): State = {
    val t = x0.runq[0]
    val x = { ...x0, cur: t, runq: x0.runq.tail() }
    val k = x.ts[t]
    if (k.st == "new")
      // Interrupted before it starts running: it ends without calling f.
      if (k.intr and not(on("m_runs_f"))) endTask(x, t, INTR)
      else setT(x, t, { ...k, st: "run" })
    else if (k.w == "group") finishGroup(x, t)
    else if (k.ans == "ok")
      if (on("m_answer_lost") and pending(x, t) != Set()) takeEffect(x, t, i)
      else setT(x, t, { ...k, st: "run", w: "none", wt: -1, ans: "no" })
    else if (pending(x, t) != Set()) takeEffect(x, t, i)
    else joinNoValue(x, t, k.wt)
  }

  // ---------------------------------------------------------------------------------------------
  // Observation: compares the states around a step, and does not use the functions of the rules
  // that a switch changes
  // ---------------------------------------------------------------------------------------------

  pure def flag(c: bool, name: str): Set[str] = if (c) Set(name) else Set()

  pure def observe(op: str, t: int, a: State, b: State): State = {
    val ka = a.ts[t]
    val kb = b.ts[t]
    val la = ka.fr.length()
    val lb = kb.fr.length()
    // An interruption took effect in this step.
    val began = kb.ctl.k.in(Set("intr", "deliv")) and ka.ctl.k == "go" and kb.st == "run"
                and la == lb and ka.w != "group"
    val target = if (kb.ctl.k == "deliv")
                   ka.fr.indices().filter(i => ka.fr[i].k == "group" and ka.fr[i].g == kb.ctl.tg)
                 else Set(-1)
    // The step is a join of a task without a value, the case of [task.cause].
    val dead = ka.ans == "none"
               or (op == "join" and a.ts.indices().exists(u =>
                     a.ts[u].st == "end" and a.ts[u].ctl.k != "val" and joinable(a, t).contains(u)))
    val popped = lb < la
    val f = if (la > 0) ka.fr[la - 1] else { k: "none", g: -1, rel: false, saved: VAL }
    { ...b,
      hit: if (began and kb.ctl.k == "intr" and (ka.intr or arrived(a, t) == Set())) b.hit.union(Set(t)) else b.hit,
      owing: a.owing + (if (op == "with") 1 else 0)
                     - (if (popped and f.k == "with" and f.rel) 1 else 0),
      first: if (ka.st != "end" and kb.st == "end" and kb.ctl.k == "raise"
                 and not(a.first.exists(e => e.g == kb.g)))
               a.first.union(Set({ g: kb.g, id: kb.ctl.id, die: kb.ctl.die }))
             else a.first,
      bad: b.bad
        .union(flag(ka.ans == "ok" and began, "answer_lost"))
        .union(flag(began and not(dead) and target.forall(i => releaseAbove(ka.fr, i)),
                    "release_interrupted"))
        .union(flag(popped and f.k == "with" and f.rel and ka.ctl.k.in(Set("intr", "deliv")),
                    "release_cut"))
        .union(flag(popped and f.k.in(Set("escape", "attempt")) and kb.ctl.k == "go"
                      and ka.ctl.k.in(Set("intr", "deliv")), "interruption_received"))
        .union(flag(popped and f.k == "with" and f.rel and ka.ctl.k == "raise"
                      and not(ka.ctl.die), "release_failed"))
        .union(flag(op == "start" and b.ts.length() > a.ts.length()
                      and isClosed(a, b.ts[b.ts.length() - 1].g), "started_after_close"))
        .union(flag(ka.st == "new" and ka.intr and kb.st != "end", "ran_after_interrupt"))
        // The caller is not unwinding, no release holds an interruption off, and join has no value.
        .union(flag(dead and arrived(a, t) == Set()
                      and (ka.ans == "none" or b.cur < 0 or kb.ctl.k == "intr")
                      and kb.w != "host", "join_without_value")),
    }
  }

  // ---------------------------------------------------------------------------------------------
  // Steps
  // ---------------------------------------------------------------------------------------------

  pure val BLANK: State = {
    ts: List(FREE), gs: List(), cur: 0, runq: List(), fresh: List(), ops: OPS, nf: 0,
    first: Set(), hit: Set(), owing: 0, bad: Set(),
  }

  /// `with H() { body }` inside an escape, where the setup of H is
  /// `with tasks = Tasks() { tasks.start(..); provide { .. release { .. } } }` (#111, section 9).
  pure val PROVIDED: State = {
    val x = startTask(openGroup(push(BLANK, 0, "escape", -1), 0), 0, 0)
    { ...push(x, 0, "with", -1), owing: 1 }
  }

  action init = s' = if (PROVIDE) PROVIDED else BLANK

  def running = s.cur >= 0
  def me = s.ts[s.cur]
  def normal = running and me.ctl.k == "go"
  def paid(x: State): State = { ...x, ops: x.ops - 1 }

  /// Which interruption takes effect first when several have arrived is not specified.
  def choices(t: int): Set[int] =
    if (t < 0 or pending(s, t) == Set()) Set(-1) else pending(s, t)

  action operation(name: str, x: State): bool = all {
    normal, s.ops > 0, KINDS.contains(name),
    s' = observe(name, s.cur, s, paid(x)),
  }

  action openWith = all {
    normal, me.fr.length() < MAXD,
    operation("with", push(s, s.cur, "with", -1)),
  }
  action openEscape = all {
    normal, me.fr.length() < MAXD,
    operation("escape", push(s, s.cur, "escape", -1)),
  }
  action openAttempt = all {
    normal, me.fr.length() < MAXD,
    operation("attempt", push(s, s.cur, "attempt", -1)),
  }
  action openTasks = all {
    normal, me.fr.length() < MAXD, s.gs.length() < MAXG,
    operation("group", openGroup(s, s.cur)),
  }
  /// The number of tasks is limited, except where start is a defect.
  action startIn(g: int): bool = all {
    normal, usable(s, s.cur).contains(g),
    s.ts.length() < MAXT or (isClosed(s, g) and not(on("m_start_on_closed"))),
    operation("start", startTask(s, s.cur, g)),
  }
  action start = all {
    normal, usable(s, s.cur) != Set(),
    nondet g = usable(s, s.cur).oneOf()
    startIn(g),
  }
  /// `i` is the interruption that takes effect, when one does.
  action joinOf(u: int, i: int): bool = all {
    normal, joinable(s, s.cur).contains(u),
    operation("join", callJoin(s, s.cur, u, i)),
  }
  action join = all {
    normal, joinable(s, s.cur) != Set(),
    nondet u = joinable(s, s.cur).oneOf()
    nondet i = choices(s.cur).oneOf()
    joinOf(u, i),
  }
  action hostWith(i: int): bool = operation("host", callHost(s, s.cur, i))
  action host = all {
    normal,
    nondet i = choices(s.cur).oneOf()
    hostWith(i),
  }
  action raiseFail = all {
    normal, canFail(s, s.cur),
    operation("fail", raiseIn(s, s.cur, false)),
  }
  action raiseDie = all {
    normal,
    operation("panic", raiseIn(s, s.cur, true)),
  }
  /// The innermost block ends with a value.
  action end = all {
    normal,
    s' = observe("end", s.cur, s, leave(s, s.cur, VAL)),
  }
  action unwind = all {
    running, me.ctl.k != "go",
    s' = observe("unwind", s.cur, s, leave(s, s.cur, me.ctl)),
  }
  action turnWith(i: int): bool = all {
    not(running), s.runq != List(),
    s' = observe("next", s.runq[0], s, dispatch(s, i)),
  }
  action turn = all {
    not(running), s.runq != List(),
    nondet i = choices(s.runq[0]).oneOf()
    turnWith(i),
  }
  /// At a switch the runtime may take a completion of the host.
  def onHost = s.ts.indices().filter(t =>
    s.ts[t].st == "wait" and s.ts[t].w == "host" and s.ts[t].ans == "no")
  action completeOf(t: int): bool = all {
    not(running), onHost.contains(t),
    s' = answer(s, t, "ok"),
  }
  action complete = all {
    not(running), onHost != Set(),
    nondet t = onHost.oneOf()
    completeOf(t),
  }
  /// Nothing can happen any more.
  def still = not(running) and s.runq == List() and onHost == Set()
  action stop = all { still, s' = s }

  action step = any {
    openWith, openEscape, openAttempt, openTasks, start, join, host, raiseFail, raiseDie, end,
    unwind, turn, complete, stop,
  }

  // ---------------------------------------------------------------------------------------------
  // Invariants
  // ---------------------------------------------------------------------------------------------

  def waitsIn(t: int): bool = s.ts[t].st == "wait"
  def closed(g: int): bool = isClosed(s, g)
  /// The first failure of a task of `g`, as observed and not as the rules keep it.
  def failedFirst(g: int): Set[{ g: int, id: int, die: bool }] = s.first.filter(e => e.g == g)

  /// 1. No task outlives the with of its group.
  val noTaskOutlivesItsWith = s.gs.indices().forall(g =>
    s.gs[g].st == "done" implies members(s, g).forall(t => s.ts[t].st == "end"))

  /// 2a, 7. A task of a closed group does not wait, except in a release.
  val tasksOfClosedGroupUnwind = s.ts.indices().forall(t =>
    (s.ts[t].g >= 0 and closed(s.ts[t].g) and waitsIn(t)) implies releaseAbove(s.ts[t].fr, -1))

  /// 2b. The body of a failed group does not wait, except in a release inside it.
  val bodyOfFailedGroupUnwinds = s.gs.indices().forall(g => {
    val t = s.gs[g].owner
    val stack = s.ts[t].fr
    and { s.gs[g].st == "open", failedFirst(g) != Set(), waitsIn(t) } implies
      stack.indices().exists(i =>
        stack[i].k == "group" and stack[i].g == g and releaseAbove(stack, i))
  })

  /// 3. The first failure is the result, unless the body was unwinding from outside or failed
  /// by itself first.
  val firstFailureIsResult = s.gs.indices().forall(g => {
    val gr = s.gs[g]
    and { gr.st == "done", gr.body.k == "val" or gr.body.tg == g } implies
      failedFirst(g).forall(f =>
        gr.res.k == "raise" and gr.res.id == f.id and gr.res.die == f.die)
  })

  /// 4. An interruption does not take effect in a release that it did not come from inside of.
  val releaseNotInterrupted = not(s.bad.contains("release_interrupted"))

  /// 5. A wait that has been answered returns its result first.
  val answerNotLost = not(s.bad.contains("answer_lost"))

  /// 6. No task is started on a closed group.
  val noStartAfterClose = not(s.bad.contains("started_after_close"))

  /// 7. A task in which an interruption took effect does not wait again, except in a release.
  val interruptionContinues = s.hit.forall(t =>
    waitsIn(t) implies releaseAbove(s.ts[t].fr, -1))

  /// 8. Escape and attempt do not receive an interruption or a delivered failure.
  val interruptionNotReceived = not(s.bad.contains("interruption_received"))

  /// 9. A task interrupted before it starts running ends without calling f.
  val interruptedBeforeRunning = not(s.bad.contains("ran_after_interrupt"))

  /// 10. When a task has ended, every with that was opened has run its release.
  val everyWithReleased =
    s.ts.indices().forall(t => s.ts[t].st == "end") implies s.owing == 0

  /// 11. No error leaves a release.
  val releaseDoesNotFail = not(s.bad.contains("release_failed"))

  /// 12. A task is interrupted only when its group has closed, and the main task never.
  val interruptedOnlyByGroup = s.ts.indices().forall(t =>
    (s.ts[t].intr or s.ts[t].ctl.k == "intr" and s.ts[t].st == "end") implies
      (s.ts[t].g >= 0 and closed(s.ts[t].g)))

  /// 12, for `r_join_interrupts`: the group of the task, or a group outside it, has closed. The task
  /// would be interrupted in any case.
  val interruptedOnlyInsideClosed = s.ts.indices().forall(t =>
    (s.ts[t].intr or s.ts[t].ctl.k == "intr" and s.ts[t].st == "end") implies
      (s.ts[t].g >= 0 and
        (closed(s.ts[t].g) or s.gs[s.ts[t].g].outer.exists(g => closed(g)))))

  /// 13. The with of a group without failures ends as its body did.
  val resultIsBody = s.gs.indices().forall(g =>
    (s.gs[g].st == "done" and failedFirst(g) == Set()) implies
      (s.gs[g].res.k == s.gs[g].body.k and s.gs[g].res.id == s.gs[g].body.id))

  /// What holds in the base model.
  val safe = safeButInterrupted and interruptedOnlyByGroup

  /// What holds when a join of a task without a value interrupts the caller.
  val safeProposed = safeButInterrupted and interruptedOnlyInsideClosed and noHang

  val safeButInterrupted = and {
    noTaskOutlivesItsWith, tasksOfClosedGroupUnwind, bodyOfFailedGroupUnwinds,
    firstFailureIsResult, releaseNotInterrupted, answerNotLost, noStartAfterClose,
    interruptionContinues, interruptionNotReceived, interruptedBeforeRunning, everyWithReleased,
    releaseDoesNotFail, resultIsBody,
  }

  // Sentences of the specification that do not hold in the base model (README, "Findings").

  /// [task.cause] join returns a value whenever the calling task is not itself unwinding.
  val joinHasValue = not(s.bad.contains("join_without_value"))

  /// [dyn.with] A release is cut off only in the listed cases.
  val releaseNotCut = not(s.bad.contains("release_cut"))

  /// [task.group] When the body ends with a value, the value of the with is that value. Here: a
  /// task had failed before the body ended.
  val valueAfterFailure = s.gs.indices().forall(g =>
    (s.gs[g].st == "done" and s.gs[g].body.k == "val" and s.gs[g].early > 0)
      implies s.gs[g].res.k == "val")

  /// The same, for an error of a task that was interrupted because the body had ended.
  val valueKeptFromLateFail = s.gs.indices().forall(g =>
    (s.gs[g].st == "done" and s.gs[g].body.k == "val" and s.gs[g].early == 0)
      implies not(s.gs[g].res.k == "raise" and not(s.gs[g].res.die)))

  /// The rules alone do not bring a program to local exhaustion ([dyn.suspend]).
  val noHang = still implies s.ts.indices().forall(t => s.ts[t].st == "end")

  /// [task.group] While its body unwinds from outside, a group ends with a failure of a task only
  /// when that is a defect.
  val outsideNotReplacedByFail = s.gs.indices().forall(g => {
    val gr = s.gs[g]
    and { gr.st == "done", gr.body.k == "intr" or (gr.body.k == "deliv" and gr.body.tg != g) }
      implies not(gr.res.k == "raise" and not(gr.res.die))
  })
}
