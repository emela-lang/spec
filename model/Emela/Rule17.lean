import Emela.Rule16

/-!
# What an operation does does not depend on where it is called (emela-lang/spec#111)

No provider that an operation needs depends on the place that calls the operation. In the model
that is so for every declaration: an operation and a member run with what was provided around the
with that opened the handler (`call_place` and `open_place` in `Host`). This file tests it from
outside, with every handler and dyn handler of the tests that a program can open: opening other
handlers at the place of the call makes no difference, neither in what leaves the program nor in
how the run ends.

It holds for an operation that uses an effect by name too, which `Decls.wf` rejects in a dyn
handler (`Rule11`): the name reaches the provider at the with that opens the handler, as it does
in the operations of a `handler` (`[effect.decl]`).
-/

namespace Emela.Rule17
open Sample

def rOf (d : Decls) (e : Expr) : Option RSet := (infer d Γ e).toOption.map (·.2)
def eventsOf (d : Decls) (e : Expr) : Option (List Event) := (run d Γ e).toOption.map (·.1)
def outOf (d : Decls) (e : Expr) : Option (Option Stop) := (outcome d Γ e).toOption

/-! ## The example of the proposal -/

/-- A handler of Log that writes to the host: where the lines go is seen in what leaves.
    handler FileLog: Log uses { Io } { fn info(n) { host_write(n) } } -/
def fileLog : ScopedDecl :=
  ({ eff := "Log", requires := [.eff "Io"],
     ops := [⟨"info", "n", .ext "host_write" (.var "n")⟩] } : Static).decl

/-- The operation uses Log by name: E4301.
    dyn handler postgres(url: Int) -> ReadFile uses { Log } {
      provide { fn read(n) { Log.info(n); n } }
    } -/
def postgresByName : ScopedDecl :=
  { param := "url", paramTy := .int, iface := "ReadFile", uses := [.eff "Log"],
    body := prov [⟨"read", "n", seq "u" (info (.var "n")) (.var "n")⟩] }

/-- The setup binds what provides Log, and the operation captures it.
    dyn handler postgres(url: Int) -> ReadFile uses { Log } {
      with log = Log {
        provide { fn read(n) { log.info(n); n } }
      }
    } -/
def postgres : ScopedDecl :=
  { param := "url", paramTy := .int, iface := "ReadFile", uses := [.eff "Log"],
    body := .withBind "log" "Log"
      (prov [⟨"read", "n", seq "u" (infoOn "log" (.var "n")) (.var "n")⟩]) }

/-- dyn handler userStore(init: Int) -> ReadFile uses { Io } {
      with FileLog {
        with db = postgres(0) {
          provide { fn read(n) { db.read(n) } }
        }
      }
    } -/
def userStore : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", uses := [.eff "Io"],
    body := Rule11.unnamed "l" "Log" (.fn "FileLog") .unit
      (.withRes "db" (.fn "postgres") (.int 0)
        (prov [⟨"read", "n", read (.var "db") (.var "n")⟩])) }

def withPg (pg : ScopedDecl) : Decls :=
  { decls with
    scopedFns := [("FileLog", fileLog), ("postgres", pg), ("userStore", userStore)]
      ++ decls.scopedFns }

/-- `with s = userStore(0) { s.read(1) }` -/
def prog : Expr := .withRes (some "s") (.fn "userStore") (.int 0) (read (.var "s") (.int 1))

#guard Rule11.byNameOnly (withPg postgresByName)
#guard !Rule5.rejected (withPg postgres)

-- `userStore` requires only what its `FileLog` requires: Log is bound where `postgres` is
-- opened, which is inside `with FileLog`.
#guard rOf (withPg postgres) prog == some [.eff "Io"]
-- The line goes to the FileLog that `userStore` opened,
#guard eventsOf (withPg postgres) prog == some [.eff "Io" "host_write"]
-- also when the place that calls the operation has a handler of Log of its own.
#guard eventsOf (withPg postgres) (withEff "Stamped" (withEff "Fixed" prog))
  == some [.eff "Io" "host_write"]

/-! ## Every handler of the tests, called at another place -/

/-- What the other files declare, and the example above. -/
def others : List (Name × ScopedDecl) :=
  [ ("OtherLog", Rule13.otherLog), ("sysDir", Rule13.sysDir),
    ("Meddler", Rule13.meddler [.eff "Io", .eff "External.other"]), ("host", Rule13.host),
    ("FileLog", fileLog), ("postgres", postgres), ("userStore", userStore),
    ("slowClose", Rule15.slowClose), ("slowOpen", Rule15.slowOpen) ]
  ++ Rule11.allDecls.scopedFns.filter fun x => (decls.scopedFns.lookup x.1).isNone

/-- The declarations of `Sample`, and those of the other files that check. -/
def allDecls : Decls := Rule13.withMod others
#guard !Rule5.rejected allDecls

/-- Handlers that the place of a call may have opened, of each effect that a handler of the tests
uses by name. Opening and closing them lets nothing out. -/
def around : List (Expr → Expr) :=
  [ withEff "Fixed", withEff "Noisy", withEff "SystemClock", withEff "FileLog",
    fun e => .withRes none (.fn "cell") (.int 9) e,
    fun e => withEff "Fixed" (withEff "Stamped" e),
    fun e => withEff "FileLog" (withEff "Loud" e) ]

/-- Uses of `r`, a resource of the interface, alone: nothing here is by name. -/
def usesOf (iface r : Name) : List Expr :=
  let opened (op : Name) (arg body : Expr) := Expr.withRes (some "m") (.res r op) arg body
  match iface with
  | "ReadFile" =>
    [ read (.var r) (.int 1)
    , seq "t" (read (.var r) (.int 1)) (read (.var r) (.int 2))
    , .escape none (read (.var r) (.int 1)) (.int 0)
    , .app (.lam "p1" .int (read (.var r) (.var "p1"))) (.int 3) ]
  | "Clock" => [nowOn r, seq "t" (nowOn r) (nowOn r)]
  | "Log" => [infoOn r (.int 1)]
  | "Stream" => [.resOp (.var r) "next" (.int 1), .resOp (.var r) "skip" (.int 1)]
  | "Dir" =>
    [ .resOp (.var r) "count" (.int 1)
    , opened "open" (.int 2) (read (.var "m") (.int 3))
    , opened "ReadOnly" .unit (read (.var "m") (.int 4)) ]
  | "Files" => [opened "open" (.int 2) (read (.var "m") (.int 3))]
  | "Wrap" => [opened "wrap" (.var "a") (read (.var "m") (.int 3))]
  | "Platform" => [opened "Time" .unit (nowOn "m")]
  | "Sandbox" =>
    [opened "create" (.int 1) (.withRes (some "f") (.res "m" "open") (.int 2)
      (read (.var "f") (.int 3)))]
  | _ => []

/-- The ways to open a declaration as `r`: with each argument of its parameter type. -/
def opensOf (m : Name) (sd : ScopedDecl) : List (Expr → Expr) :=
  let by_ (arg : Expr) := fun u => Expr.withRes (some "r") (.fn m) arg u
  match sd.paramTy with
  | .int => [by_ (.int 0), by_ (.int 1)]
  | .unit => [by_ .unit]
  | .res "ReadFile" _ => [by_ (.var "a")]
  | .res "Clock" _ => [fun u => .withRes (some "p") (.fn "Noisy") .unit (by_ (.var "p") u)]
  | .res "Stream" _ =>
    [fun u => .withRes (some "p") (.fn "stream") (.var "a") (by_ (.var "p") u)]
  | _ => []

/-- `sd` opened, and a use of what it provides. -/
def casesOf (m : Name) (sd : ScopedDecl) : List ((Expr → Expr) × Expr) :=
  (opensOf m sd).flatMap fun o => (usesOf sd.iface "r").map fun u => (o, u)

/-- The same use of the resource, at a place with other providers. The with is inside a Clock
that logs, so that what is required of Clock is seen in what leaves. The handlers of the place of
the call are opened inside the with. -/
def sameIn (d : Decls) (clock : Name) (o : Expr → Expr) (u : Expr) (w : Expr → Expr) : Bool :=
  let plain := withEff clock (o u)
  let moved := withEff clock (o (w u))
  Rule5.checksWith d plain && Rule5.checksWith d moved
    && (eventsOf d plain).isSome
    && eventsOf d plain == eventsOf d moved
    && outOf d plain == outOf d moved

-- `spin` is left out: its operation never ends, so there is no run to compare.
def tried : List (Name × ScopedDecl) := allDecls.scopedFns.filter (·.1 != "spin")

-- Every declaration is opened and used.
#guard tried.all fun (m, sd) => !(casesOf m sd).isEmpty

-- (declarations tried, the cases compared)
#eval (tried.length, (tried.flatMap fun (m, sd) => casesOf m sd).length * around.length)

-- No handler opened at the place of the call changes what happens.
#guard tried.all fun (m, sd) => (casesOf m sd).all fun (o, u) =>
  around.all fun w => sameIn allDecls "Noisy" o u w

/-! ## An effect used by name

The checker rejects these declarations. `infer` and `run` take declarations as they are, so the
programs can be run all the same. -/

def withDyns (ds : List (Name × ScopedDecl)) : Decls :=
  { allDecls with scopedFns := ds ++ allDecls.scopedFns }

/-- `with r = m(arg) { … }` -/
def openR (m : Name) (arg u : Expr) : Expr := .withRes (some "r") (.fn m) arg u
def readR : Expr := read (.var "r") (.int 1)

-- `ticker` with `Clock.now()` in its operation reads the Clock of the with, as the one that binds
-- it does: the Noisy around the with logs, and the Fixed at the place of the call is not asked.
def dByName : Decls := withDyns [("ticker", Rule11.tickerByName)]
#guard Rule11.byNameOnly dByName
def progTicker : Expr := withEff "Noisy" (openR "ticker" (.int 0) (withEff "Fixed" readR))
#guard eventsOf dByName progTicker == some [.eff "Log" "info"]
#guard eventsOf allDecls progTicker == some [.eff "Log" "info"]
#guard around.all fun w => sameIn dByName "Noisy" (openR "ticker" (.int 0)) readR w

-- So does a dyn handler that captures a resource of such a handler,
def bare : Name × ScopedDecl := ("bare", Rule11.bare [.eff "Clock"])
def dBareByName : Decls := withDyns [bare, ("ticker", Rule11.tickerByName)]
#guard Rule11.byNameOnly dBareByName && !Rule5.rejected (withDyns [bare])
#guard around.all fun w => sameIn dBareByName "Noisy" (openR "bare" (.int 0)) readR w

-- and one that binds the Clock of the with, when that Clock is a handler whose operation uses Log
-- by name: the lines go to the Log around the with that opened the Clock.
def noisyByName : ScopedDecl :=
  ({ eff := "Clock", requires := [.eff "Log"],
     ops := [⟨"now", "u", seq "t" (info (.int 0)) (.int 1)⟩] } : Static).decl
def dNoisy : Decls := withDyns [("NoisyByName", noisyByName)]
#guard Rule11.byNameOnly dNoisy
#guard around.all fun w => sameIn dNoisy "NoisyByName" (openR "ticker" (.int 0)) readR w
#guard eventsOf dNoisy (withEff "FileLog" (withEff "NoisyByName"
    (openR "ticker" (.int 0) (withEff "Stamped" readR)))) == some [.eff "Io" "host_write"]

-- What the with requires is the same for the two forms.
#guard rOf dByName (openR "ticker" (.int 0) readR) == rOf allDecls (openR "ticker" (.int 0) readR)

end Emela.Rule17
