import Emela.Rule10

/-!
# A with without a name around a `provide` (emela-lang/spec#111, as decided on 2026-12-29)

A with inside a dyn handler that encloses the `provide` and has no name provides its effect by
name to everything written inside it: the rest of the setup, and the operations, the members and
the release of the `provide`. A resource runs with what its dyn handler provided around its
`provide` in front of what the place that runs it provides. What the dyn handler does not provide
itself, an operation gets where it is called.

So what an item around the `provide` requires is not required of the dyn handler when a with
around the item provides it: the operations of the item are called from inside that with.

spec#111 as it was written gave the effect to the setup and the release only ("the same rule as a
local fn"). With that, the dyn handler `wrapped` below required nothing, and `svc.read`, called
from an operation, looked for a Clock where the operation was called: a program with an empty R
reached the host.
-/

namespace Emela.Rule11
open Sample

/-- `with acq(arg) { rest }` around a `provide`, without a name: acquired under a name that
nothing else uses, and given by name to everything inside. -/
def unnamed (x e : Name) (acq : Acq) (arg : Expr) (rest : Setup) : Setup :=
  .withRes x acq arg (.withBy e x rest)

def rOf (d : Decls) (e : Expr) : Option RSet := (infer d Γ e).toOption.map (·.2)
def eventsOf (d : Decls) (e : Expr) : Option (List Event) := (run d Γ e).toOption.map (·.1)
def withDyns (ds : List (Name × ScopedDecl)) : Decls :=
  { decls with scopedFns := ds ++ decls.scopedFns }

/-- A file whose operation uses Clock by name. It requires Clock.
    dyn handler ticker(init: Int) -> ReadFile { provide { fn read(n) { Clock.now() } } } -/
def ticker : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", uses := [.eff "Clock"],
    body := prov [⟨"read", "n", now⟩] }

/-- A file that logs when it is opened, read and released: its setup, its operation and its
release all use Log by name. -/
def chatty : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", uses := [.eff "Log"],
    body := .let_ "t" (info (.int 0)) (prov [⟨"read", "n", seq "u" (info (.int 1)) (.var "n")⟩]
      (info (.int 2))) }

/-! ## An item around the `provide`, whose requirement the dyn handler provides -/

/-- dyn handler wrapped(init: Int) -> ReadFile {
      with Fixed {                                  # provides Clock by name
        with svc = ticker(0) {                      # requires Clock: Fixed provides it
          provide { fn read(n) { svc.read(n) } }
        }
      }
    } -/
def wrapped (uses : RSet) : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", uses := uses,
    body := unnamed "c" "Clock" (.fn "Fixed") .unit
      (.withRes "svc" (.fn "ticker") (.int 0)
        (prov [⟨"read", "n", read (.var "svc") (.var "n")⟩])) }

def decls111 (uses : RSet) : Decls := withDyns [("wrapped", wrapped uses), ("ticker", ticker)]

/-- `with r = wrapped(0) { r.read(1) }` -/
def prog : Expr := .withRes (some "r") (.fn "wrapped") (.int 0) (read (.var "r") (.int 1))

-- `Decls.wf` accepts `wrapped` with nothing required, and the program requires nothing.
#guard !Rule5.rejected (decls111 [])
#guard rOf (decls111 []) prog == some []

-- Nothing reaches the host: the Clock that the dyn handler opened answers `svc.read`,
#guard eventsOf (decls111 []) prog == some []
-- also when the program has a handler of Clock of its own around it.
#guard eventsOf (decls111 []) (withEff "Noisy" prog) == some []
#guard !Rule5.breaks (decls111 []) prog
#guard !Rule5.breaks (decls111 []) (withEff "Noisy" prog)

/-- The same without the with: what `ticker` requires, the dyn handler requires. -/
def bare (uses : RSet) : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", uses := uses,
    body := .withRes "svc" (.fn "ticker") (.int 0)
      (prov [⟨"read", "n", read (.var "svc") (.var "n")⟩]) }

def declsBare (uses : RSet) : Decls := withDyns [("wrapped", bare uses), ("ticker", ticker)]

#guard Rule5.rejected (declsBare [])
#guard !Rule5.rejected (declsBare [.eff "Clock"])
#guard Rule5.breaks (declsBare []) prog
-- What it does not provide itself, the operation gets where it is called.
#guard eventsOf (declsBare [.eff "Clock"]) (withEff "Noisy" prog) == some [.eff "Log" "info"]
#guard rOf (declsBare [.eff "Clock"]) prog == some [.eff "Clock"]

/-! ## The setup and the release of the item see it too -/

/-- A Log that the dyn handler opens for what it has inside. `Stamped` requires Clock.
    dyn handler quiet(init: Int) -> ReadFile {
      with Stamped {
        with svc = chatty(0) { provide { fn read(n) { svc.read(n) } } }
      }
    } -/
def quiet : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", uses := [.eff "Clock"],
    body := unnamed "l" "Log" (.fn "Stamped") .unit
      (.withRes "svc" (.fn "chatty") (.int 0)
        (prov [⟨"read", "n", read (.var "svc") (.var "n")⟩])) }

def declsQuiet : Decls := withDyns [("quiet", quiet), ("chatty", chatty)]

/-- `with r = quiet(0) { r.read(1) }` -/
def progQuiet : Expr := .withRes (some "r") (.fn "quiet") (.int 0) (read (.var "r") (.int 1))

#guard !Rule5.rejected declsQuiet
#guard rOf declsQuiet progQuiet == some [.eff "Clock"]
-- `chatty` logs three times: when it is opened, when it is read, when it is released. Each
-- goes to the Stamped that the dyn handler opened, which asks the Clock of the program.
#guard eventsOf declsQuiet progQuiet
  == some [.eff "Clock" "now", .eff "Clock" "now", .eff "Clock" "now"]
#guard eventsOf declsQuiet (withEff "Fixed" progQuiet) == some []
#guard !Rule5.breaks declsQuiet progQuiet

/-! ## The code of the dyn handler itself -/

/-- The setup, the operation, the release and the members use the Clock that the dyn handler
opened.
    dyn handler ownClock(init: Int) -> Dir {
      with Fixed {
        t = Clock.now()
        provide {
          fn count(n) { Clock.now() }
          dyn handler open(path) { u = Clock.now(); provide { fn read(m) { Clock.now() } } }
          handler ReadOnly { fn read(m) { Clock.now() } }
          release { Clock.now() }
        }
      }
    } -/
def ownClock : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "Dir",
    body := unnamed "c" "Clock" (.fn "Fixed") .unit
      (.let_ "t" now (prov [⟨"count", "n", now⟩] now
        (.cons "open" "path" (.let_ "u" now (prov [⟨"read", "m", now⟩]))
          (.cons "ReadOnly" "u" (prov [⟨"read", "m", now⟩]) .nil)))) }

def declsOwn : Decls := withDyns [("ownClock", ownClock)]

/-- `with d = ownClock(0) { d.count(1); with f = d.open(2) { f.read(3) };
      with g = d.ReadOnly { g.read(4) } }` -/
def progOwn : Expr :=
  .withRes (some "d") (.fn "ownClock") (.int 0)
    (.let_ "k" (.resOp (.var "d") "count" (.int 1))
      (.let_ "j" (.withRes (some "f") (.res "d" "open") (.int 2) (read (.var "f") (.int 3)))
        (.withRes (some "g") (.res "d" "ReadOnly") .unit (read (.var "g") (.int 4)))))

#guard !Rule5.rejected declsOwn
#guard rOf declsOwn progOwn == some []
#guard eventsOf declsOwn progOwn == some []
#guard eventsOf declsOwn (withEff "Noisy" progOwn) == some []

/-! ## What the setup binds to a name, and a with further inside -/

/-- `with inner = Clock` inside the with binds the Clock that the dyn handler opened. -/
def bound : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile",
    body := unnamed "c" "Clock" (.fn "Fixed") .unit
      (.withBind "inner" "Clock"
        (prov [⟨"read", "n", .resOp (.var "inner") "now" .unit⟩])) }

#guard !Rule5.rejected (withDyns [("bound", bound)])
#guard eventsOf (withDyns [("bound", bound)])
  (withEff "Noisy" (.withRes (some "r") (.fn "bound") (.int 0) (read (.var "r") (.int 1))))
  == some []

/-- Two withs of Clock around the `provide`: the one further inside answers. `Noisy` requires
Log, so the dyn handler does. -/
def twoInside : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", uses := [.eff "Log"],
    body := unnamed "c" "Clock" (.fn "Fixed") .unit
      (unnamed "n" "Clock" (.fn "Noisy") .unit
        (.withRes "svc" (.fn "ticker") (.int 0)
          (prov [⟨"read", "k", read (.var "svc") (.var "k")⟩]))) }

#guard !Rule5.rejected (withDyns [("twoInside", twoInside), ("ticker", ticker)])
#guard eventsOf (withDyns [("twoInside", twoInside), ("ticker", ticker)])
  (.withRes (some "r") (.fn "twoInside") (.int 0) (read (.var "r") (.int 1)))
  == some [.eff "Log" "info"]

/-! ## A dyn handler that requires an effect and opens it too: the warning -/

/-- The setup before the with uses the Clock outside, and the operation its own.
    dyn handler mixed(init: Int) -> ReadFile {
      t = Clock.now()
      with Fixed { provide { fn read(n) { Clock.now() } } }
    } -/
def mixed : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", uses := [.eff "Clock"],
    body := .let_ "t" now
      (unnamed "c" "Clock" (.fn "Fixed") .unit (prov [⟨"read", "n", now⟩])) }

/-- `with r = mixed(0) { r.read(1) }` -/
def progMixed : Expr := .withRes (some "r") (.fn "mixed") (.int 0) (read (.var "r") (.int 1))

#guard !Rule5.rejected (withDyns [("mixed", mixed)])
-- With Noisy around, the setup logs through it and the operation does not: two Clocks.
#guard eventsOf (withDyns [("mixed", mixed)]) (withEff "Noisy" progMixed)
  == some [.eff "Log" "info"]
#guard !Rule5.breaks (withDyns [("mixed", mixed)]) (withEff "Noisy" progMixed)

/-- The effects that a body provides by name around its `provide`. -/
def providesInside : Setup → List Name
  | .provide .. => []
  | .let_ _ _ rest => providesInside rest
  | .withRes _ _ _ rest => providesInside rest
  | .withBind _ _ rest => providesInside rest
  | .fail _ => []
  | .panic => []
  | .branch _ a b => providesInside a ++ providesInside b
  | .withBy e _ rest => e :: providesInside rest

/-- Whether a dyn handler requires an effect that it also provides around its `provide`: what
the warning is for (without its exception for an effect bound to a name). -/
def usesTwo (sd : ScopedDecl) : Bool :=
  (providesInside sd.body).any fun e => sd.uses.contains (.eff e)

#guard usesTwo mixed
#guard !usesTwo (wrapped [])
#guard !usesTwo ownClock
#guard !usesTwo quiet

/-! ## Declarations that the check rejects -/

-- The resource that answers is not one that the dyn handler may use: a file given to it that it
-- does not state.
def borrowed : ScopedDecl :=
  { param := "src", paramTy := .res "ReadFile" [], iface := "ReadFile",
    body := .withBy "ReadFile" "src" (prov [⟨"read", "n", .effOp "ReadFile" "read" (.var "n")⟩]) }
#guard Rule5.rejected (withDyns [("borrowed", borrowed)])
#guard !Rule5.rejected (withDyns [("borrowed", { borrowed with uses := [.res (.bound 0)] })])

-- An effect that the with does not provide.
def wrongName : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile",
    body := unnamed "c" "Clock" (.fn "Fixed") .unit
      (prov [⟨"read", "n", seq "t" (info (.int 0)) (.var "n")⟩]) }
#guard Rule5.rejected (withDyns [("wrongName", wrongName)])

-- A resource of another interface does not answer the effect.
def wrongIface : ScopedDecl :=
  { param := "src", paramTy := .res "ReadFile" [], iface := "ReadFile", uses := [.res (.bound 0)],
    body := .withBy "Clock" "src" (prov [⟨"read", "n", now⟩]) }
#guard Rule5.rejected (withDyns [("wrongIface", wrongIface)])

-- A host effect is not provided by a with, around a `provide` as anywhere.
def hostBy : ScopedDecl :=
  { param := "src", paramTy := .res "Io" [], iface := "ReadFile", uses := [.res (.bound 0)],
    body := .withBy "Io" "src" (prov [⟨"read", "n", .var "n"⟩]) }
#guard Rule5.rejected (withDyns [("hostBy", hostBy)])

/-! ## Every small program around them -/

def allDecls : Decls :=
  withDyns [("wrapped", wrapped []), ("ticker", ticker), ("quiet", quiet), ("chatty", chatty),
    ("ownClock", ownClock), ("bound", bound), ("twoInside", { twoInside with uses := [.eff "Log"] }),
    ("mixed", mixed), ("borrowed", { borrowed with uses := [.res (.bound 0)] })]

#guard !Rule5.rejected allDecls

def makers : List (Name × Expr) :=
  [ ("wrapped", .int 0), ("quiet", .int 0), ("bound", .int 0), ("twoInside", .int 0),
    ("mixed", .int 0), ("borrowed", .var "a"), ("ticker", .int 0), ("chatty", .int 0) ]

def stacks : List (Expr → Expr) :=
  [ id, withEff "Fixed", withEff "Noisy", fun e => withEff "Fixed" (withEff "Stamped" e) ]

def gen : List Expr :=
  stacks.flatMap fun outer => makers.flatMap fun (m, arg) => stacks.flatMap fun inner =>
    Rule9.wraps.flatMap fun w => (Rule9.usesF "r").flatMap fun u =>
      [ outer (.withRes (some "r") (.fn m) arg (inner (w u)))
      , outer (.withRes none (.fn m) arg
          (inner (w (.effOp "ReadFile" "read" (.int 0))))) ]

/-- The property of `Sample.holds`, with these declarations. -/
def holdsWith (d : Decls) (e : Expr) : Bool := !Rule5.breaks d e

#eval (gen.length, (gen.filter (Rule5.checksWith allDecls)).length)
#guard gen.all (holdsWith allDecls)

end Emela.Rule11
