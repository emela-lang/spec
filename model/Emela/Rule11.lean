import Emela.Rule10

/-!
# Effects used by name in a dyn handler (emela-lang/spec#111, "Effects used by name in operations")

An operation inside a `provide` uses no effect by name, and neither does a member implementation:
its setup, its operations, its release. What they need of the program is bound in the setup of
the top-level dyn handler and captured (`with clock = Clock { provide { ... } }`). `Decls.wf`
rejects the rest (E4301).

The setup and the release of a top-level dyn handler use effects by name. They run at the with
that opens the dyn handler, with what the withs around them in the body provide by name in front.
So what an item around the `provide` requires is not required of the dyn handler when a with
around the item provides it.

The first version of the proposal let an operation use an effect by name, and looked for it where
the operation was called. With that, a dyn handler that opened `Fixed` around an item that used
Clock in an operation required nothing, and the operation looked for a Clock at the place of the
call: a program with an empty R reached the host. An operation that captures cannot do that.
-/

namespace Emela.Rule11
open Sample

/-- `with acq(arg) { rest }` around a `provide`, without a name: acquired under a name that
nothing else uses, and given by name to what is inside. -/
def unnamed (x e : Name) (acq : Acq) (arg : Expr) (rest : Setup) : Setup :=
  .withRes x acq arg (.withBy e x rest)

def rOf (d : Decls) (e : Expr) : Option RSet := (infer d Γ e).toOption.map (·.2)
def eventsOf (d : Decls) (e : Expr) : Option (List Event) := (run d Γ e).toOption.map (·.1)
def withDyns (ds : List (Name × ScopedDecl)) : Decls :=
  { decls with scopedFns := ds ++ decls.scopedFns }

/-- Whether the declarations are rejected for a name in an operation or in a member, and for
nothing else. -/
def byNameOnly (d : Decls) : Bool :=
  Rule5.rejected d && (match d.wfBase with | .ok _ => true | .error _ => false)

/-! ## An operation captures -/

/-- An operation that uses Clock by name: E4301.
    dyn handler ticker(init: Int) -> ReadFile { provide { fn read(n) { Clock.now() } } } -/
def tickerByName : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", uses := [.eff "Clock"],
    body := prov [⟨"read", "n", now⟩] }

/-- The setup binds what provides Clock where the dyn handler is opened.
    dyn handler ticker(init: Int) -> ReadFile {
      with clock = Clock { provide { fn read(n) { clock.now() } } }
    } -/
def ticker : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", uses := [.eff "Clock"],
    body := .withBind "clock" "Clock" (prov [⟨"read", "n", nowOn "clock"⟩]) }

#guard byNameOnly (withDyns [("ticker", tickerByName)])
#guard !Rule5.rejected (withDyns [("ticker", ticker)])

/-- A file that logs when it is opened, read and released. The setup and the release use Log by
name, the operation captures it.
    dyn handler chatty(init: Int) -> ReadFile {
      Log.info(0)
      with log = Log { provide { fn read(n) { log.info(1); n }  release { Log.info(2) } } }
    } -/
def chatty : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", uses := [.eff "Log"],
    body := .let_ "t" (info (.int 0)) (.withBind "log" "Log"
      (prov [⟨"read", "n", seq "u" (infoOn "log" (.int 1)) (.var "n")⟩] (info (.int 2)))) }

/-- The same with `Log.info(1)` in the operation: E4301. -/
def chattyByName : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", uses := [.eff "Log"],
    body := .let_ "t" (info (.int 0)) (prov [⟨"read", "n", seq "u" (info (.int 1)) (.var "n")⟩]
      (info (.int 2))) }

#guard byNameOnly (withDyns [("chatty", chattyByName)])
#guard !Rule5.rejected (withDyns [("chatty", chatty)])

-- A function that uses the effect in its body is no way around: its type has the effect, and
-- calling it puts the effect in the R of the operation.
def viaFunction : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", uses := [.eff "Clock"],
    body := prov [⟨"read", "n", .app (.lam "k" .int now) (.var "n")⟩] }
#guard byNameOnly (withDyns [("viaFunction", viaFunction)])

-- Nor is opening a handler that requires it.
def viaHandler : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", uses := [.eff "Clock"],
    body := prov [⟨"read", "n", .withRes (some "t") (.fn "ticker") (.int 0)
      (read (.var "t") (.var "n"))⟩] }
#guard byNameOnly (withDyns [("viaHandler", viaHandler), ("ticker", ticker)])

-- A with inside the body of the operation provides to what is inside it.
def localWith : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile",
    body := prov [⟨"read", "n", withEff "Fixed" now⟩] }
#guard !Rule5.rejected (withDyns [("localWith", localWith)])

-- A captured capability is provided to a call that uses the effect by name (`with Clock by c`).
def givenBy : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", uses := [.eff "Clock"],
    body := .withBind "c" "Clock" (prov [⟨"read", "n", .withBy "Clock" "c" now⟩]) }
#guard !Rule5.rejected (withDyns [("givenBy", givenBy)])

-- The host effects are bound without being written: an operation calls an external function,
-- and the dyn handler requires `Io`.
def hostOp : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", uses := [.eff "Io"],
    body := prov [⟨"read", "n", .ext "host_now" .unit⟩] }
#guard !Rule5.rejected (withDyns [("hostOp", hostOp)])
#guard rOf (withDyns [("hostOp", hostOp)])
  (.withRes (some "r") (.fn "hostOp") (.int 0) (read (.var "r") (.int 1))) == some [.eff "Io"]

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

-- Nothing reaches the host: `ticker` bound the Clock that the dyn handler opened,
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
-- What it does not provide itself, it requires of the with that opens it: there, Noisy.
#guard eventsOf (declsBare [.eff "Clock"]) (withEff "Noisy" prog) == some [.eff "Log" "info"]
#guard rOf (declsBare [.eff "Clock"]) prog == some [.eff "Clock"]
-- A Clock opened around the call of the operation changes nothing: the operation captured.
#guard eventsOf (declsBare [.eff "Clock"])
  (withEff "Noisy" (.withRes (some "r") (.fn "wrapped") (.int 0)
    (withEff "Fixed" (read (.var "r") (.int 1))))) == some [.eff "Log" "info"]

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

/-- The setup and the release use the Clock that the dyn handler opened by name. The operation
and the members capture it: the with has a name.
    dyn handler ownClock(init: Int) -> Dir {
      with c = Fixed, Clock by c {
        t = Clock.now()
        provide {
          fn count(n) { c.now() }
          dyn handler open(path) { u = c.now(); provide { fn read(m) { c.now() } } }
          handler ReadOnly { fn read(m) { c.now() } }
          release { Clock.now() }
        }
      }
    } -/
def ownClock : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "Dir",
    body := unnamed "c" "Clock" (.fn "Fixed") .unit
      (.let_ "t" now (prov [⟨"count", "n", nowOn "c"⟩] now
        (.cons "open" "path" (.let_ "u" (nowOn "c") (prov [⟨"read", "m", nowOn "c"⟩]))
          (.cons "ReadOnly" "u" (prov [⟨"read", "m", nowOn "c"⟩]) .nil)))) }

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

-- The with gives its effect by name to the setup and to the release, not to the operations and
-- not to the members: each of these is E4301.
/-- A dyn handler of Dir with `Fixed` around this `provide`. -/
def ownWith (p : Setup) : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "Dir", body := unnamed "c" "Clock" (.fn "Fixed") .unit p }

def ownOp : ScopedDecl :=
  ownWith
      (prov [⟨"count", "n", now⟩] .unit
        (.cons "open" "path" (prov [⟨"read", "m", nowOn "c"⟩])
          (.cons "ReadOnly" "u" (prov [⟨"read", "m", nowOn "c"⟩]) .nil)))
def ownMemberSetup : ScopedDecl :=
  ownWith
      (prov [⟨"count", "n", nowOn "c"⟩] .unit
        (.cons "open" "path" (.let_ "u" now (prov [⟨"read", "m", nowOn "c"⟩]))
          (.cons "ReadOnly" "u" (prov [⟨"read", "m", nowOn "c"⟩]) .nil)))
def ownMemberOp : ScopedDecl :=
  ownWith
      (prov [⟨"count", "n", nowOn "c"⟩] .unit
        (.cons "open" "path" (prov [⟨"read", "m", nowOn "c"⟩])
          (.cons "ReadOnly" "u" (prov [⟨"read", "m", now⟩]) .nil)))
def ownMemberRelease : ScopedDecl :=
  ownWith
      (prov [⟨"count", "n", nowOn "c"⟩] .unit
        (.cons "open" "path" (prov [⟨"read", "m", nowOn "c"⟩] now)
          (.cons "ReadOnly" "u" (prov [⟨"read", "m", nowOn "c"⟩]) .nil)))
#guard byNameOnly (withDyns [("ownClock", ownOp)])
#guard byNameOnly (withDyns [("ownClock", ownMemberSetup)])
#guard byNameOnly (withDyns [("ownClock", ownMemberOp)])
#guard byNameOnly (withDyns [("ownClock", ownMemberRelease)])

-- A member cannot bind the effect in its own setup either: `with x = Clock` there uses Clock by
-- name.
def ownMemberBind : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "Dir", uses := [.eff "Clock"],
    body := prov [⟨"count", "n", .var "n"⟩] .unit
      (.cons "open" "path" (.withBind "x" "Clock" (prov [⟨"read", "m", nowOn "x"⟩]))
        (.cons "ReadOnly" "u" (prov [⟨"read", "m", .var "m"⟩]) .nil)) }
#guard byNameOnly (withDyns [("ownClock", ownMemberBind)])

/-! ## A static handler -/

-- The operations of a static handler, and of a static member of it, use effects by name: `Noisy`
-- and `Sys` of `Sample`. The with that opens the handler requires them.
#guard ["Noisy", "Stamped", "Loud", "Sys"].all fun h =>
  (decls.scopedFns.lookup h).any fun sd => sd.static && strictDecl decls sd
#guard rOf decls (withEff "Noisy" now) == some [.eff "Log"]
-- The Log is that of the with that opens the handler, and not that of the place of the call:
-- in `with SystemClock { with Noisy { with Stamped { Clock.now() } } }` the line goes to the Log
-- outside, and not to `Stamped`, which would ask a Clock.
def atOpen : Expr := withEff "SystemClock" (withEff "Noisy" (withEff "Stamped" now))
#guard eventsOf decls atOpen == some [.eff "Log" "info"]
-- An effect that the declaration does not state is still an error, and not E4301.
def unstated : ScopedDecl :=
  ({ eff := "Clock", ops := [⟨"now", "u", seq "t" (info (.int 0)) (.int 1)⟩] } : Static).decl
#guard Rule5.rejected (withDyns [("Unstated", unstated)])
#guard !byNameOnly (withDyns [("Unstated", unstated)])
-- The same operation in a dyn handler is E4301.
#guard byNameOnly (withDyns [("DynNoisy",
  ({ eff := "Clock", isDyn := true, requires := [.eff "Log"],
     ops := [⟨"now", "u", seq "t" (info (.int 0)) (.int 1)⟩] } : Static).decl)])

/-! ## The members written directly in a static handler -/

/-- A static handler of Files whose dyn handler member uses Log by name: E4301.
    handler LoggedFiles: Files { dyn handler open(path) { provide { fn read(n) { Log.info(n); n } } } } -/
def loggedStatic (member : Setup) : ScopedDecl :=
  ({ eff := "Files", requires := [.eff "Log"],
     opens := .cons "open" "path" member .nil } : Static).decl
def logOp : Setup := prov [⟨"read", "n", seq "u" (info (.var "n")) (.var "n")⟩]
#guard byNameOnly (withDyns [("LoggedFiles", loggedStatic logOp)])
-- In the setup and in the release of the member, too,
#guard byNameOnly (withDyns [("LoggedFiles",
  loggedStatic (.let_ "t" (info (.int 0)) (prov [⟨"read", "n", .var "n"⟩])))])
#guard byNameOnly (withDyns [("LoggedFiles",
  loggedStatic (prov [⟨"read", "n", .var "n"⟩] (info (.int 0))))])
-- and when the operation or the setup binds it.
#guard byNameOnly (withDyns [("LoggedFiles", loggedStatic (prov
  [⟨"read", "n", .withBind "log" "Log" (seq "u" (infoOn "log" (.var "n")) (.var "n"))⟩]))])
#guard byNameOnly (withDyns [("LoggedFiles", loggedStatic
  (.withBind "log" "Log" (prov [⟨"read", "n", seq "u" (infoOn "log" (.var "n")) (.var "n")⟩])))])
-- As a dyn handler that binds Log, it checks: dyn handler LoggedFiles() -> Files.
#guard !Rule5.rejected (withDyns [("LoggedFiles",
  ({ eff := "Files", isDyn := true, requires := [.eff "Log"], binds := [("log", "Log")],
     opens := .cons "open" "path"
       (prov [⟨"read", "n", seq "u" (infoOn "log" (.var "n")) (.var "n")⟩]) .nil } : Static).decl)])
-- A member that uses no effect by name can be in a static handler.
#guard !Rule5.rejected (withDyns [("LoggedFiles", loggedStatic (prov [⟨"read", "n", .var "path"⟩]))])
-- The host effects are bound without being written, in such a member as anywhere.
#guard !Rule5.rejected (withDyns [("HostFiles",
  ({ eff := "Files", requires := [.eff "Io"],
     opens := .cons "open" "path" (prov [⟨"read", "n", .ext "host_now" .unit⟩]) .nil } : Static).decl)])

/-- An effect with a static member that has a dyn member: `effect Outer { handler Inner: Files }`. -/
def nested (member : Setup) : Decls :=
  let inner : Setup := prov [] .unit (.cons "open" "path" member .nil)
  let h : Static :=
    { eff := "Outer", requires := [.eff "Log"], opens := .cons "Inner" "u" inner .nil }
  let d := withDyns [("Nest", h.decl)]
  { d with effects := ("Outer", { opens := [⟨"Inner", .unit, "Files", true⟩] }) :: d.effects }
-- A dyn member of a static member is written directly in a handler as well.
#guard byNameOnly (nested logOp)
#guard !Rule5.rejected (nested (prov [⟨"read", "n", .var "path"⟩]))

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

/-- The setup before the with uses the Clock outside, and the operation the one that the dyn
handler opened: each is written with the Clock it means.
    dyn handler mixed(init: Int) -> ReadFile {
      t = Clock.now()
      with c = Fixed { provide { fn read(n) { c.now() } } }
    } -/
def mixed : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", uses := [.eff "Clock"],
    body := .let_ "t" now
      (.withRes "c" (.fn "Fixed") .unit (prov [⟨"read", "n", nowOn "c"⟩])) }

/-- `with r = mixed(0) { r.read(1) }` -/
def progMixed : Expr := .withRes (some "r") (.fn "mixed") (.int 0) (read (.var "r") (.int 1))

#guard !Rule5.rejected (withDyns [("mixed", mixed)])
-- With Noisy around, the setup logs through it and the operation does not.
#guard eventsOf (withDyns [("mixed", mixed)]) (withEff "Noisy" progMixed)
  == some [.eff "Log" "info"]
#guard !Rule5.breaks (withDyns [("mixed", mixed)]) (withEff "Noisy" progMixed)

/-! ## Declarations that the check rejects -/

-- The resource that answers is not one that the dyn handler may use: a file given to it that it
-- does not state.
def borrowed : ScopedDecl :=
  { param := "src", paramTy := .res "ReadFile" [], iface := "ReadFile",
    body := .withBy "ReadFile" "src"
      (prov [⟨"read", "n", .var "n"⟩] (.effOp "ReadFile" "read" (.int 0))) }
#guard Rule5.rejected (withDyns [("borrowed", borrowed)])
#guard !Rule5.rejected (withDyns [("borrowed", { borrowed with uses := [.res (.bound 0)] })])

-- An effect that the with does not provide.
def wrongName : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile",
    body := unnamed "c" "Clock" (.fn "Fixed") .unit
      (.let_ "t" (info (.int 0)) (prov [⟨"read", "n", .var "n"⟩])) }
#guard Rule5.rejected (withDyns [("wrongName", wrongName)])
#guard !byNameOnly (withDyns [("wrongName", wrongName)])

-- A resource of another interface does not answer the effect.
def wrongIface : ScopedDecl :=
  { param := "src", paramTy := .res "ReadFile" [], iface := "ReadFile", uses := [.res (.bound 0)],
    body := .withBy "Clock" "src" (.let_ "t" now (prov [⟨"read", "n", .var "n"⟩])) }
#guard Rule5.rejected (withDyns [("wrongIface", wrongIface)])
#guard !byNameOnly (withDyns [("wrongIface", wrongIface)])

-- A host effect is not provided by a with, around a `provide` as anywhere.
def hostBy : ScopedDecl :=
  { param := "src", paramTy := .res "Io" [], iface := "ReadFile", uses := [.res (.bound 0)],
    body := .withBy "Io" "src" (prov [⟨"read", "n", .var "n"⟩]) }
#guard Rule5.rejected (withDyns [("hostBy", hostBy)])

/-! ## Every small program around them -/

def allDecls : Decls :=
  withDyns [("wrapped", wrapped []), ("ticker", ticker), ("quiet", quiet), ("chatty", chatty),
    ("ownClock", ownClock), ("bound", bound), ("twoInside", { twoInside with uses := [.eff "Log"] }),
    ("mixed", mixed), ("borrowed", { borrowed with uses := [.res (.bound 0)] }),
    ("localWith", localWith), ("givenBy", givenBy), ("hostOp", hostOp)]

#guard !Rule5.rejected allDecls

def makers : List (Name × Expr) :=
  [ ("wrapped", .int 0), ("quiet", .int 0), ("bound", .int 0), ("twoInside", .int 0),
    ("mixed", .int 0), ("borrowed", .var "a"), ("ticker", .int 0), ("chatty", .int 0),
    ("localWith", .int 0), ("givenBy", .int 0), ("hostOp", .int 0) ]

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
