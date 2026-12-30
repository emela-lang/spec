import Emela.Rule14

/-!
# Interruption (`[task.interrupt]`)

What is no longer continued is interrupted. The interruption comes from outside the code: here,
the run is given after how many suspension points it arrives. It takes effect when the code
reaches its next suspension point, which in the model is a call of an external `suspend fn`. The
code unwinds from there: no `escape` takes it, and every with on the way runs its releases. A
release is not interrupted: the interruption takes effect after it has finished, at the next
suspension point. An interruption that has arrived stays.

So a computation that does not wait is not interrupted: one that ends interrupted has Async in
its R. The theorems are in `Host`: `interrupted_waits`, and `sound_program`, by which a release
is not interrupted and every resource is released however the run ends.
-/

namespace Emela.Rule15
open Sample

/-- How the run ends when the interruption arrives after `n` suspension points. -/
def outAt (d : Decls) (e : Expr) (n : Nat) : Option (Option Stop) :=
  (outcome d Γ e 1000 (some n)).toOption
def eventsAt (d : Decls) (e : Expr) (n : Nat) : Option (List Event) :=
  (run d Γ e 1000 (some n)).toOption.map (·.1)

/-- `Clock.now()` under `SleepyClock`, whose `now` waits and then asks the host. -/
def nap : Expr := withEff "SleepyClock" now

/-! ## At a suspension point -/

-- It has arrived: the wait is where it takes effect. The host was reached, and not again.
#guard outAt decls nap 0 == some (some .interrupted)
#guard eventsAt decls nap 0 == some [.eff "Io" "host_sleep", .eff "Async" "host_sleep"]
-- It arrives after the only wait: the code ends before it.
#guard outAt decls nap 1 == some none
#guard eventsAt decls nap 1
  == some [.eff "Io" "host_sleep", .eff "Async" "host_sleep", .eff "Io" "host_now"]
-- Two waits, and it arrives after one: the second is where it takes effect.
#guard outAt decls (seq "t" nap nap) 1 == some (some .interrupted)
#guard eventsAt decls (seq "t" nap nap) 1
  == some [.eff "Io" "host_sleep", .eff "Async" "host_sleep", .eff "Io" "host_now",
           .eff "Io" "host_sleep", .eff "Async" "host_sleep"]

-- Code that does not wait is not interrupted, however early the interruption arrives.
#guard outAt decls (withEff "Fixed" now) 0 == some none
#guard outAt decls (withEff "SystemClock" now) 0 == some none
#guard outAt decls (.int 1) 0 == some none

-- No escape takes it.
#guard outAt decls (.escape none nap (.int 0)) 0 == some (some .interrupted)
-- It stays: code that goes on after an escape took an error is interrupted at its next wait.
#guard outAt decls (seq "t" (.escape none Rule9.oops (.int 0)) nap) 0 == some (some .interrupted)

/-! ## The releases run, and are not interrupted -/

/-- A file whose operation waits, and whose release waits and then logs.
    dyn handler slowClose(init: Int) -> ReadFile uses { Io, Async, Log } {
      provide {
        fn read(n) { host_sleep(n); n }
        release { host_sleep(0); Log.info(9) }
      }
    } -/
def slowClose : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile",
    uses := [.eff "Io", .eff "Async", .eff "Log"],
    body := prov [⟨"read", "n", seq "u" (.ext "host_sleep" (.var "n")) (.var "n")⟩]
      (seq "u" (.ext "host_sleep" (.int 0)) (info (.int 9))) }

/-- A file whose init waits.
    dyn handler slowOpen(init: Int) -> ReadFile uses { Io, Async } {
      t = host_sleep(0)
      provide { fn read(n) { n } }
    } -/
def slowOpen : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", uses := [.eff "Io", .eff "Async"],
    body := .let_ "t" (.ext "host_sleep" (.int 0)) (prov [⟨"read", "n", .var "n"⟩]) }

def d1 : Decls :=
  { decls with scopedFns := [("slowClose", slowClose), ("slowOpen", slowOpen)] ++ decls.scopedFns }
#guard !Rule5.rejected d1

def withC (body : Expr) : Expr := .withRes (some "r") (.fn "slowClose") (.int 0) body
def readC : Expr := read (.var "r") (.int 1)

-- The operation is interrupted at its wait. The release runs: it waits, is not interrupted, and
-- logs after its wait.
#guard outAt d1 (withC readC) 0 == some (some .interrupted)
#guard eventsAt d1 (withC readC) 0
  == some [.eff "Io" "host_sleep", .eff "Async" "host_sleep",
           .eff "Io" "host_sleep", .eff "Async" "host_sleep", .eff "Log" "info"]
#guard !Rule5.breaks d1 (withC readC)

-- The body does not wait: it ends with its value, although the interruption has arrived. The
-- release is not interrupted.
#guard outAt d1 (withC (.int 5)) 0 == some none
#guard eventsAt d1 (withC (.int 5)) 0
  == some [.eff "Io" "host_sleep", .eff "Async" "host_sleep", .eff "Log" "info"]
-- It takes effect after the release has finished, at the next wait.
#guard outAt d1 (seq "t" (withC (.int 5)) nap) 0 == some (some .interrupted)
#guard eventsAt d1 (seq "t" (withC (.int 5)) nap) 0
  == some [.eff "Io" "host_sleep", .eff "Async" "host_sleep", .eff "Log" "info",
           .eff "Io" "host_sleep", .eff "Async" "host_sleep"]
-- It arrives while the release waits: the same.
#guard outAt d1 (seq "t" (withC (.int 5)) nap) 1 == some (some .interrupted)

-- Two resources: both releases run, the inner one first.
#guard eventsAt d1 (withC (.withRes (some "q") (.fn "slowClose") (.int 0) readC)) 0
  == some [.eff "Io" "host_sleep", .eff "Async" "host_sleep",
           .eff "Io" "host_sleep", .eff "Async" "host_sleep", .eff "Log" "info",
           .eff "Io" "host_sleep", .eff "Async" "host_sleep", .eff "Log" "info"]

-- A release that ends with a defect while the with unwinds as interrupted: the result is the
-- defect (`[dyn.defect]`).
#guard outAt d1 (.withRes (some "b") (.fn "badClose") (.int 0) nap) 0 == some (some .defect)

/-- A file over a `slowClose` of its own, whose release calls an operation that waits.
    dyn handler lastRead(init: Int) -> ReadFile uses { Io, Async, Log } {
      with q = slowClose(0) { provide { fn read(n) { n }  release { q.read(0) } } }
    } -/
def lastRead : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile",
    uses := [.eff "Io", .eff "Async", .eff "Log"],
    body := .withRes "q" (.fn "slowClose") (.int 0)
      (prov [⟨"read", "n", .var "n"⟩] (read (.var "q") (.int 0))) }

/-- The same with a member of the resource: opening it waits.
    dyn handler shelf2(init: Int) -> Files { provide { dyn handler open(path) { host_sleep(0); ... } } }
    dyn handler lastOpen(init: Int) -> ReadFile {
      with q = shelf2(0) { provide { fn read(n) { n }  release { with f = q.open(1) { f.read(2) } } } }
    } -/
def shelf2 : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "Files", uses := [.eff "Io", .eff "Async"],
    body := prov [] .unit (.cons "open" "path"
      (.let_ "t" (.ext "host_sleep" (.int 0)) (prov [⟨"read", "n", .var "n"⟩])) .nil) }
def lastOpen : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", uses := [.eff "Io", .eff "Async"],
    body := .withRes "q" (.fn "shelf2") (.int 0)
      (prov [⟨"read", "n", .var "n"⟩]
        (.withRes (some "f") (.res "q" "open") (.int 1) (read (.var "f") (.int 2)))) }

def d2 : Decls :=
  { d1 with scopedFns := [("lastRead", lastRead), ("shelf2", shelf2), ("lastOpen", lastOpen)] ++ d1.scopedFns }
#guard !Rule5.rejected d2

-- What a release calls is not interrupted either: the operation of `q`, and the member of `q`,
-- wait and go on, although the interruption has arrived.
def readLast : Expr := .withRes (some "r") (.fn "lastRead") (.int 0) (.int 5)
#guard outAt d2 readLast 0 == some none
#guard eventsAt d2 readLast 0
  == some [.eff "Io" "host_sleep", .eff "Async" "host_sleep",
           .eff "Io" "host_sleep", .eff "Async" "host_sleep", .eff "Log" "info"]
#guard outAt d2 (.withRes (some "r") (.fn "lastOpen") (.int 0) (.int 5)) 0 == some none

/-! ## An init that is interrupted -/

-- The with ends interrupted, and its body does not run. What was acquired before is released.
def openC : Expr := .withRes (some "o") (.fn "slowOpen") (.int 0) (info (.int 3))
#guard outAt d1 openC 0 == some (some .interrupted)
#guard eventsAt d1 openC 0 == some [.eff "Io" "host_sleep", .eff "Async" "host_sleep"]
#guard eventsAt d1 (withC openC) 0
  == some [.eff "Io" "host_sleep", .eff "Async" "host_sleep",
           .eff "Io" "host_sleep", .eff "Async" "host_sleep", .eff "Log" "info"]
-- It arrives after the init: the body runs.
#guard outAt d1 openC 1 == some none

/-! ## Declarations that the check rejects -/

-- `pure` on a `suspend fn` (E5005): a function that waits has Async.
#guard Rule5.rejected
  { decls with
    externs := ("bad", { param := .unit, ret := .unit, pure := true, suspend := true })
      :: decls.externs }

/-! ## Every small program around them -/

/-- Whether the run of a program that checks breaks what is asked of it, when the interruption
arrives after `n` suspension points: it gets stuck or uses a released resource, something left it
that is not in its R, a resource was not released, it ended with an error that is not in its E,
or it ended interrupted without Async in its R. -/
def breaksAt (d : Decls) (e : Expr) (n : Nat) : Bool :=
  match infer d Γ e with
  | .error _ => false
  | .ok (_, r) =>
    match run d Γ e 1000 (some n), outcome d Γ e 1000 (some n) with
    | .ok (evs, store), .ok o =>
      !(evs.all (fun ev => r.contains (Event.elem ev))
        && store.all (fun c => c.given == some none || c.released)
        && (match o with
            | some (.err tag) => r.contains (.err tag)
            | some .interrupted => r.contains (.eff "Async")
            | _ => true))
    | .error (.fuel evs), _ => !evs.all fun ev => r.contains (Event.elem ev)
    | _, _ => true

def makers : List (Name × Expr) :=
  [ ("slowClose", .int 0), ("slowOpen", .int 0), ("badClose", .int 0), ("flaky", .int 0),
    ("cell", .int 5), ("buffer", .var "a"), ("broken", .var "a") ]

def usesI (x : Name) : List Expr :=
  [ .int 1
  , read (.var x) (.int 1)
  , nap
  , seq "t" nap (read (.var x) (.int 1))
  , seq "t" (read (.var x) (.int 1)) nap
  , Rule9.oops
  , .panic .int
  , .lam "p1" .int (seq "t" nap (read (.var x) (.var "p1"))) ]

def arms : List (Expr → Expr) :=
  [ id
  , fun e => .escape none e (.int 0)
  , fun e => .escape none e nap
  , fun e => seq "w" e nap
  , fun e => .app e (.int 0)
  , fun e => withEff "SleepyClock" (seq "w" e now) ]

def gen : List Expr :=
  makers.flatMap fun (m, arg) => makers.flatMap fun (m2, arg2) => arms.flatMap fun k1 =>
    arms.flatMap fun k2 => (usesI "r").map fun u =>
      k1 (.withRes (some "q") (.fn m2) arg2 (.withRes (some "r") (.fn m) arg (k2 u)))

/-- (programs, those that check, and of those, with the interruption there from the start: how
many end interrupted, and how many end with a value although they wait) -/
def ends (es : List Expr) : Nat × Nat × Nat × Nat :=
  let ok := es.filter (Rule5.checksWith d1)
  (es.length, ok.length,
    (ok.filter fun e => outAt d1 e 0 == some (some .interrupted)).length,
    (ok.filter fun e => outAt d1 e 0 == some none
      && (match Rule14.eOf d1 e, infer d1 Γ e with
          | _, .ok (_, r) => r.contains (.eff "Async")
          | _, _ => false)).length)

#eval ends gen

#guard gen.all fun e => [0, 1, 2, 3, 5].all fun n => !breaksAt d1 e n
-- Without an interruption, as before.
#guard gen.all fun e => !Rule5.breaks d1 e

end Emela.Rule15
