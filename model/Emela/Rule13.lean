import Emela.Rule12

/-!
# External (`[effect.external]`)

Every module has one effect External, which stands for the host side effects of its external
functions. A call of an external function that is not a pure fn adds the External of the module
that declares the function. The bodies of the handlers of that module remove it, and nothing else
does: no handler implements it, no with provides it, no name binds it, and the entry does not
give it. So Emela code calls an external function only while a body of a handler of its module is
running.

In the model a module is named by its External: `External` for the module of `Sample`, and
`External.other` for a second module here. The interpreter records an operation of the External
when an external function is called while no body of a handler of its module is running. The
theorems are in `Host`: `no_external`, and `sound_main`, by which a `main` records none.
-/

namespace Emela.Rule13
open Sample

def rOf (d : Decls) (e : Expr) : Option RSet := (infer d Γ e).toOption.map (·.2)
def eventsOf (d : Decls) (e : Expr) : Option (List Event) := (run d Γ e).toOption.map (·.1)

/-- A second module: its external function, and what the tests declare in either module. -/
def withMod (ds : List (Name × ScopedDecl)) : Decls :=
  { decls with
    scopedFns := ds ++ decls.scopedFns
    externs := ("other_write", { param := .int, ret := .unit, ext := "External.other" })
      :: decls.externs }

/-! ## The bodies of the handlers of the module remove it -/

-- `SystemClock` is in the module of `host_now`: it requires Io, and not External.
#guard hasR (withEff "SystemClock" now) [.eff "Io"]
#guard events (withEff "SystemClock" now) == some [.eff "Io" "host_now"]

-- Outside the handlers, the call requires External, and the run says that it was made there.
#guard hasR (.ext "host_now" .unit) [.eff "Io", .eff "External"]
#guard events (.ext "host_now" .unit) == some [.eff "Io" "host_now", .eff "External" "host_now"]

-- Under a with of a handler of the module, too: the body of the with is not a body of the
-- handler.
#guard hasR (withEff "SystemClock" (.ext "host_now" .unit)) [.eff "Io", .eff "External"]
#guard events (withEff "SystemClock" (.ext "host_now" .unit))
  == some [.eff "Io" "host_now", .eff "External" "host_now"]

-- A pure fn has no External.
#guard hasR (.ext "len" (.int 1)) []

/-- A handler of the second module that calls its external function.
    # module other
    handler OtherLog: Log uses { Io } { fn info(n) { other_write(n) } } -/
def otherLog : ScopedDecl :=
  { ({ eff := "Log", requires := [.eff "Io"],
       ops := [⟨"info", "n", .ext "other_write" (.var "n")⟩] } : Static).decl with
    ext := "External.other" }

#guard !Rule5.rejected (withMod [("OtherLog", otherLog)])
#guard rOf (withMod [("OtherLog", otherLog)]) (withEff "OtherLog" (info (.int 1)))
  == some [.eff "Io"]
#guard eventsOf (withMod [("OtherLog", otherLog)]) (withEff "OtherLog" (info (.int 1)))
  == some [.eff "Io" "other_write"]

/-! ## The setup, the release and the members of a dyn handler -/

/-- All the bodies of a dyn handler of the module call the external function: the setup, an
operation, a member, and the release. A function made in the setup has External in its type, and
is called in an operation.
    dyn handler sysDir(init: Int) -> Dir uses { Io } {
      t = host_now()
      f = fn(n: Int) { host_write(n) }
      provide {
        fn count(n) { f(n); host_now() }
        dyn handler open(path) { provide { fn read(m) { host_now() } } }
        handler ReadOnly { fn read(m) { host_now() } }
        release { host_write(0) }
      }
    } -/
def sysDir : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "Dir", uses := [.eff "Io"],
    body := .let_ "t" (.ext "host_now" .unit)
      (.let_ "f" (.lam "n" .int (.ext "host_write" (.var "n")))
        (prov [⟨"count", "n", seq "u" (.app (.var "f") (.var "n")) (.ext "host_now" .unit)⟩]
          (.ext "host_write" (.int 0))
          (.cons "open" "path" (prov [⟨"read", "m", .ext "host_now" .unit⟩])
            (.cons "ReadOnly" "u" (prov [⟨"read", "m", .ext "host_now" .unit⟩]) .nil)))) }

/-- `with d = sysDir(0) { d.count(1); with f = d.open(2) { f.read(3) };
      with g = d.ReadOnly { g.read(4) } }` -/
def progDir : Expr :=
  .withRes (some "d") (.fn "sysDir") (.int 0)
    (.let_ "k" (.resOp (.var "d") "count" (.int 1))
      (.let_ "j" (.withRes (some "f") (.res "d" "open") (.int 2) (read (.var "f") (.int 3)))
        (.withRes (some "g") (.res "d" "ReadOnly") .unit (read (.var "g") (.int 4)))))

#guard !Rule5.rejected (withMod [("sysDir", sysDir)])
#guard rOf (withMod [("sysDir", sysDir)]) progDir == some [.eff "Io"]
-- Six calls, each inside a body of the handler: no operation of External is recorded.
#guard eventsOf (withMod [("sysDir", sysDir)]) progDir
  == some [.eff "Io" "host_now", .eff "Io" "host_write", .eff "Io" "host_now",
           .eff "Io" "host_now", .eff "Io" "host_now", .eff "Io" "host_write"]

/-! ## A handler of another module -/

/-- A handler of the first module that calls the external function of the second. The External of
the second module is not removed in its bodies.
    handler Meddler: Log uses { Io } { fn info(n) { other_write(n) } } -/
def meddler (uses : RSet) : ScopedDecl :=
  ({ eff := "Log", requires := uses,
     ops := [⟨"info", "n", .ext "other_write" (.var "n")⟩] } : Static).decl

#guard Rule5.rejected (withMod [("Meddler", meddler [.eff "Io"])])
#guard Rule5.breaks (withMod [("Meddler", meddler [.eff "Io"])]) (withEff "Meddler" (info (.int 1)))

-- It can state that it requires it. Then the with that opens it requires it,
def declsMeddler : Decls := withMod [("Meddler", meddler [.eff "Io", .eff "External.other"])]
#guard !Rule5.rejected declsMeddler
#guard rOf declsMeddler (withEff "Meddler" (info (.int 1)))
  == some [.eff "Io", .eff "External.other"]
#guard eventsOf declsMeddler (withEff "Meddler" (info (.int 1)))
  == some [.eff "Io" "other_write", .eff "External.other" "other_write"]

/-- and it is opened where a body of a handler of the second module is running.
    # module other
    dyn handler host(init: Int) -> ReadFile uses { Io } {
      with m = Meddler { provide { fn read(n) { m.info(n); n } } }
    } -/
def host : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", uses := [.eff "Io"],
    ext := "External.other",
    body := .withRes "m" (.fn "Meddler") .unit
      (prov [⟨"read", "n", seq "u" (infoOn "m" (.var "n")) (.var "n")⟩]) }

def declsHost : Decls :=
  withMod [("Meddler", meddler [.eff "Io", .eff "External.other"]), ("host", host)]

/-- `with r = host(0) { r.read(1) }` -/
def progHost : Expr := .withRes (some "r") (.fn "host") (.int 0) (read (.var "r") (.int 1))

#guard !Rule5.rejected declsHost
#guard rOf declsHost progHost == some [.eff "Io"]
#guard eventsOf declsHost progHost == some [.eff "Io" "other_write"]

-- The same dyn handler declared in the first module does not check.
#guard Rule5.rejected (withMod [("Meddler", meddler [.eff "Io", .eff "External.other"]),
  ("host", { host with ext := "External" })])

/-! ## What the check rejects -/

-- A handler for External (E4003).
#guard Rule5.rejected (withMod [("MyExt",
  { param := "_", paramTy := .unit, iface := "External", body := .panic })])

-- An effect declared with its name, and a member that provides it.
#guard Rule5.rejected
  { decls with effects := ("External.mine", { ops := [⟨"x", .unit, .unit⟩] }) :: decls.effects }
#guard Rule5.rejected
  { decls with
    effects := ("Maker", { opens := [⟨"make", .unit, "External", false⟩] }) :: decls.effects }

-- `with x = External` and `with x = Io` (E4402).
#guard rOf decls (.withBind "x" "External" (.int 1)) == none
#guard rOf decls (.withBind "x" "Io" (.int 1)) == none
#guard Rule5.rejected (withMod [("binder",
  { param := "init", paramTy := .int, iface := "ReadFile", uses := [.eff "Io"],
    body := .withBind "x" "External" (prov [⟨"read", "n", .var "n"⟩]) })])

-- `with External by s` and `with Io by s` (E2106).
#guard rOf decls (.lam "s" (.res "External" []) (.withBy "External" "s" (.int 1))) == none
#guard rOf decls (.lam "s" (.res "Io" []) (.withBy "Io" "s" (.int 1))) == none
-- The same with an effect that a with provides checks.
#guard rOf decls (.lam "s" (.res "Clock" []) (.withBy "Clock" "s" (.int 1))) != none

-- A handler or an external function whose module has no External of its own.
#guard Rule5.rejected (withMod [("OtherLog", { otherLog with ext := "Io" })])
#guard Rule5.rejected (withMod [("OtherLog", { otherLog with ext := "Log" })])
#guard Rule5.rejected
  { decls with externs := ("bad", { param := .unit, ret := .unit, ext := "Clock" }) :: decls.externs }

/-! ## Every small program around them -/

def allDecls : Decls :=
  withMod [("OtherLog", otherLog), ("sysDir", sysDir),
    ("Meddler", meddler [.eff "Io", .eff "External.other"]), ("host", host)]

#guard !Rule5.rejected allDecls

def stacks : List (Expr → Expr) :=
  [ id, withEff "Fixed", withEff "SystemClock", withEff "OtherLog", withEff "Meddler",
    fun e => .withRes (some "h") (.fn "host") (.int 0) (seq "z" (read (.var "h") (.int 1)) e),
    fun e => withEff "OtherLog" (withEff "Stamped" e) ]

def usesX : List Expr :=
  [ now
  , info (.int 1)
  , .ext "host_write" (.int 1)
  , .ext "other_write" (.int 1)
  , .ext "len" (.int 1)
  , .let_ "t" now (.ext "other_write" (.var "t"))
  , .lam "p1" .int (.ext "other_write" (.var "p1"))
  , .lam "p1" .int (info (.var "p1"))
  , progDir
  , progHost
  , .escape none (.let_ "q" (info (.int 1)) Rule9.oops) (.ext "host_now" .unit) ]

def aroundX : List (Expr → Expr) :=
  [ id
  , fun e => .app e (.int 0)
  , fun e => .let_ "y" e (.app (.var "y") (.int 0))
  , fun e => info e ]

def gen : List Expr :=
  stacks.flatMap fun outer => aroundX.flatMap fun k1 => stacks.flatMap fun inner =>
    aroundX.flatMap fun k2 => usesX.map fun u => outer (k1 (inner (k2 u)))

/-- Whether the R of `e` has only what the host gives: `e` can be the body of `main`. -/
def entryOk (e : Expr) : Bool :=
  match infer allDecls [] e with
  | .ok (_, r) => r.all fun el =>
      match el with
      | .eff x => isMain x
      | .res _ => false
      -- The E of `main` may have errors (`[dyn.error]`).
      | .err _ => true
      | .carry .. => true
  | .error _ => false

/-- Whether an external function of the module of `ext` was called outside its handlers. -/
def outside (ext : Name) (e : Expr) : Bool :=
  match eventsOf allDecls e with
  | some evs => evs.any fun ev =>
      match ev with
      | .eff x _ => x == ext
      | .res _ _ => false
  | none => false

#eval (gen.length, (gen.filter (Rule5.checksWith allDecls)).length, (gen.filter entryOk).length,
  ((gen.filter (Rule5.checksWith allDecls)).filter (outside "External.other")).length)

#guard gen.all fun e => !Rule5.breaks allDecls e
-- What does not have the External of a module in its R calls no external function of the module
-- outside its handlers.
#guard gen.all fun e =>
  match rOf allDecls e with
  | some r => (r.contains (.eff "External.other") || !outside "External.other" e)
      && (r.contains (.eff "External") || !outside "External" e)
  | none => true
-- A `main` calls none outside the handlers of its module.
#guard (gen.filter entryOk).all fun e => !outside "External.other" e && !outside "External" e

end Emela.Rule13
