import Emela.Rule16
import Emela.WfLemmas

/-!
# An operation uses no effect by name (emela-lang/spec#111, as revised on 2026-12-29)

The revised proposal does not let the body of an operation inside a `provide` use an effect by
name, nor a member implementation as a whole (its setup, its operations and its release). What
they need of the program is bound in the setup of the top-level dyn handler and captured
(`with log = Logger { provide { ... } }`). The host effects, the host kinds and the External of
the module are bound without being written. The setup and the release of a top-level dyn handler
may still use effects by name.

This is a restriction of what the model checks: `strict` accepts a set of declarations that
`Decls.wf` accepts and whose operations and members have nothing by name in their R but what the
host gives. So the theorems of `Host` hold for it. What the restriction buys is tested here: what
an operation does no longer depends on the providers of the place that calls it.
-/

namespace Emela.Rule17
open Sample

def rOf (d : Decls) (e : Expr) : Option RSet := (infer d Γ e).toOption.map (·.2)
def eventsOf (d : Decls) (e : Expr) : Option (List Event) := (run d Γ e).toOption.map (·.1)
def outOf (d : Decls) (e : Expr) : Option (Option Stop) := (outcome d Γ e).toOption

/-- What the R of an operation or of a member may have: a capability, an error, and by name only
what the host gives, with the External of a module. -/
def okElem : Elem → Bool
  | .eff x => isHost x || isExternal x
  | _ => true

def okR (r : RSet) : Bool := r.all okElem

/-- Whether every operation of `iface` that `ops` implements has only that in its R, where `Γ` is
what is bound around the `provide`. -/
def opsOk (d : Decls) (iface : Name) (Γ : Ctx) (ops : List OpImpl) : Bool :=
  match d.effects.lookup iface with
  | none => false
  | some ed => ed.ops.all fun sig =>
      match ops.find? (·.op == sig.name) with
      | none => false
      | some oi =>
        match infer d ((oi.param, sig.param) :: ("self", .res iface [.free Γ.length]) :: Γ)
            oi.body with
        | .ok (_, r) => okR r
        | .error _ => false

/-- The same for a release block. -/
def finOk (d : Decls) (iface : Name) (Γ : Ctx) (fin : Expr) : Bool :=
  match infer d (("self", .res iface [.free Γ.length]) :: Γ) fin with
  | .ok (_, r) => okR r
  | .error _ => false

mutual

/-- The body of a member: its setup, its operations, its release and its own members use nothing
by name. `with x = E` in it uses E by name. -/
def memOk (d : Decls) (iface : Name) : Ctx → Setup → Bool
  | Γ, .provide ops fin opens =>
    opsOk d iface Γ ops && finOk d iface Γ fin &&
      opensOk d ((d.effects.lookup iface).map (·.opens) |>.getD []) Γ opens
  | Γ, .let_ x e rest =>
    match infer d Γ e with
    | .ok (t, r) => okR r && memOk d iface ((x, t) :: Γ) rest
    | .error _ => false
  | Γ, .withRes x acq arg rest =>
    match infer d Γ arg with
    | .ok (ta, ra) =>
      match acquired d Γ acq ta with
      | .ok (ifc, racq) =>
        okR ra && okR racq && memOk d iface ((x, .res ifc [.free Γ.length]) :: Γ) rest
      | .error _ => false
    | .error _ => false
  | _, .fail _ => true
  | _, .panic => true
  | Γ, .branch c a b =>
    match infer d Γ c with
    | .ok (_, r) => okR r && memOk d iface Γ a && memOk d iface Γ b
    | .error _ => false
  | Γ, .withBy _ _ rest => memOk d iface Γ rest
  | _, .withBind _ _ _ => false

/-- Every member of a `provide`. -/
def opensOk (d : Decls) (sigs : List OpenSig) : Ctx → Opens → Bool
  | _, .nil => true
  | Γ, .cons op p body rest =>
    (match sigs.find? (·.name == op) with
      | some sig => memOk d sig.iface ((p, paramTy Γ.length sig.param) :: Γ) body
      | none => false) && opensOk d sigs Γ rest

end

/-- The body of a top-level dyn handler: its setup and its release are free, and the operations
and the members of its `provide` use nothing by name. -/
def topOk (d : Decls) (iface : Name) : Ctx → Setup → Bool
  | Γ, .provide ops _ opens =>
    opsOk d iface Γ ops && opensOk d ((d.effects.lookup iface).map (·.opens) |>.getD []) Γ opens
  | Γ, .let_ x e rest =>
    match infer d Γ e with
    | .ok (t, _) => topOk d iface ((x, t) :: Γ) rest
    | .error _ => false
  | Γ, .withRes x acq arg rest =>
    match infer d Γ arg with
    | .ok (ta, _) =>
      match acquired d Γ acq ta with
      | .ok (ifc, _) => topOk d iface ((x, .res ifc [.free Γ.length]) :: Γ) rest
      | .error _ => false
    | .error _ => false
  | _, .fail _ => true
  | _, .panic => true
  | Γ, .branch _ a b => topOk d iface Γ a && topOk d iface Γ b
  | Γ, .withBy _ _ rest => topOk d iface Γ rest
  | Γ, .withBind x e rest => topOk d iface ((x, .res e [.free Γ.length]) :: Γ) rest

def strictDecl (d : Decls) (sd : ScopedDecl) : Bool :=
  topOk d sd.iface [(sd.param, paramTy 0 sd.paramTy)] sd.body

/-- The declarations check, and those named in `names` follow the revised rule. -/
def strict (d : Decls) (names : List Name) : Bool :=
  !Rule5.rejected d && names.all fun n =>
    match d.scopedFns.lookup n with
    | some sd => strictDecl d sd
    | none => false

/-- Declarations under the revised rule are declarations that the model checks, so what is
proved of the model holds for them. -/
theorem strict_wf {d : Decls} {names : List Name} (h : strict d names = true) : d.wf = .ok () := by
  unfold strict Rule5.rejected at h
  cases hw : d.wf with
  | ok u => rfl
  | error e => simp [hw] at h

/-- A program over declarations under the revised rule does not stop for want of a provider, uses
no resource after its release, lets out only what its R has, and releases everything. -/
theorem strict_sound {d : Decls} {names : List Name} (hs : strict d names = true)
    {e : Expr} {t : Ty} {r : RSet} (h : infer d [] e = .ok (t, r)) (fuel : Nat) (k : Option Nat) :
    match run d [] e fuel k with
    | .error .fuel => True
    | .error _ => False
    | .ok (evs, store) =>
      (∀ ev, ev ∈ evs → ∃ f op, ev = .eff f op ∧ Elem.eff f ∈ r) ∧
      ∀ (id : Nat) (c : Cell), store[id]? = some c → c.released = true :=
  sound_program (strict_wf hs) h fuel k

/-! ## The example of the proposal -/

/-- A handler of Log that writes to the host: where the lines go is seen in what leaves.
    handler FileLog: Log uses { Io } { fn info(n) { host_write(n) } } -/
def fileLog : ScopedDecl :=
  ({ eff := "Log", requires := [.eff "Io"],
     ops := [⟨"info", "n", .ext "host_write" (.var "n")⟩] } : Static).decl

/-- As in the first version of the proposal: the operation uses Log by name.
    dyn handler postgres(url: Int) -> ReadFile uses { Log } {
      provide { fn read(n) { Log.info(n); n } }
    } -/
def postgresOld : ScopedDecl :=
  { param := "url", paramTy := .int, iface := "ReadFile", uses := [.eff "Log"],
    body := prov [⟨"read", "n", seq "u" (info (.var "n")) (.var "n")⟩] }

/-- As revised: the setup binds what provides Log, and the operation captures it.
    dyn handler postgres(url: Int) -> ReadFile uses { Log } {
      with log = Log {
        provide { fn read(n) { log.info(n); n } }
      }
    } -/
def postgresNew : ScopedDecl :=
  { param := "url", paramTy := .int, iface := "ReadFile", uses := [.eff "Log"],
    body := .withBind "log" "Log"
      (prov [⟨"read", "n", seq "u" (.resOp (.var "log") "info" (.var "n")) (.var "n")⟩]) }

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

-- The first version is not accepted by the revised rule, and the revised one is.
#guard !strictDecl (withPg postgresOld) postgresOld
#guard strict (withPg postgresNew) ["postgres", "userStore", "FileLog"]

-- `userStore` requires only what its `FileLog` requires: Log is bound where `postgres` is
-- opened, which is inside `with FileLog`.
#guard rOf (withPg postgresNew) prog == some [.eff "Io"]
-- The line goes to the FileLog that `userStore` opened,
#guard eventsOf (withPg postgresNew) prog == some [.eff "Io" "host_write"]
-- also when the place that calls the operation has a handler of Log of its own.
#guard eventsOf (withPg postgresNew) (withEff "Stamped" (withEff "Fixed" prog))
  == some [.eff "Io" "host_write"]

/-! ## What an operation does does not depend on where it is called -/

/-- Handlers that the place of a call may have opened. Opening and closing them lets nothing
out. -/
def around : List (Expr → Expr) :=
  [ withEff "Fixed", withEff "Noisy", withEff "FileLog",
    fun e => withEff "Fixed" (withEff "Stamped" e),
    fun e => withEff "FileLog" (withEff "Noisy" e) ]

/-- Uses of the resource `r` alone: nothing here is by name. -/
def usesR : List Expr :=
  [ read (.var "r") (.int 1)
  , seq "t" (read (.var "r") (.int 1)) (read (.var "r") (.int 2))
  , .escape none (read (.var "r") (.int 1)) (.int 0)
  , .app (.lam "p1" .int (read (.var "r") (.var "p1"))) (.int 3)
  , .int 0 ]

/-- `ticker`, with what provides Clock bound in the setup.
    dyn handler tickerB(init: Int) -> ReadFile uses { Clock } {
      with clk = Clock { provide { fn read(n) { clk.now() } } }
    } -/
def tickerB : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", uses := [.eff "Clock"],
    body := .withBind "clk" "Clock" (prov [⟨"read", "n", .resOp (.var "clk") "now" .unit⟩]) }

/-- `chatty`: the setup and the release still use Log by name, the operation captures it. -/
def chattyB : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", uses := [.eff "Log"],
    body := .let_ "t" (info (.int 0)) (.withBind "log" "Log"
      (prov [⟨"read", "n", seq "u" (.resOp (.var "log") "info" (.int 1)) (.var "n")⟩]
        (info (.int 2)))) }

/-- `buffer` of `Sample`, with Clock bound in the setup. -/
def bufferB : ScopedDecl :=
  { param := "src", paramTy := .res "ReadFile" [], iface := "ReadFile",
    uses := [.res (.bound 0), .eff "Clock"],
    body := .withBind "clk" "Clock"
      (prov [⟨"read", "n", read (.var "src") (.resOp (.var "clk") "now" .unit)⟩]
        (read (.var "src") (.int 0))) }

/-- A file over a `bufferB` of its own, whose release is a defect. -/
def badInnerB : ScopedDecl :=
  { param := "src", paramTy := .res "ReadFile" [], iface := "ReadFile",
    uses := [.res (.bound 0), .eff "Clock"],
    body := .withRes "inner" (.fn "bufferB") (.var "src")
      (prov [⟨"read", "n", read (.var "inner") (.var "n")⟩] (.panic .unit)) }

/-- A Clock that logs, under the rule: the Log is the one where the handler is opened.
    dyn handler NoisyB() -> Clock uses { Log } {
      with log = Log { provide { fn now() { log.info(0); 1 } } }
    } -/
def noisyB : ScopedDecl :=
  { param := "_", paramTy := .unit, iface := "Clock", uses := [.eff "Log"],
    body := .withBind "log" "Log"
      (prov [⟨"now", "u", seq "t" (.resOp (.var "log") "info" (.int 0)) (.int 1)⟩]) }

def allDecls : Decls :=
  { decls with
    scopedFns := [("FileLog", fileLog), ("postgres", postgresNew), ("userStore", userStore),
      ("ticker", Rule11.ticker), ("slowClose", Rule15.slowClose), ("slowOpen", Rule15.slowOpen),
      ("NoisyB", noisyB), ("tickerB", tickerB), ("chattyB", chattyB), ("bufferB", bufferB), ("badInnerB", badInnerB)]
      ++ decls.scopedFns }
#guard !Rule5.rejected allDecls

/-- The declarations that follow the revised rule, and open only such declarations: one that
opens another that does not follow it is dropped in the next round, since it no longer checks. -/
def prune (d : Decls) : Nat → Decls
  | 0 => d
  | n + 1 => prune { d with scopedFns := d.scopedFns.filter fun x => strictDecl d x.2 } n

def strictNames : List Name := (prune allDecls 8).scopedFns.map (·.1)
#guard (prune allDecls 9).scopedFns.length == strictNames.length

def isStrict (m : Name) : Bool := strictNames.contains m

/-- The dyn handlers of ReadFile to try, with an argument. -/
def makers : List (Name × Expr) :=
  [ ("cell", .int 5), ("postgres", .int 0), ("userStore", .int 0), ("slowClose", .int 0),
    ("slowOpen", .int 0), ("flaky", .int 0), ("badClose", .int 0), ("broken", .var "a"),
    ("halfway", .var "a"), ("twice", .var "a"), ("badInner", .var "a"), ("buffer", .var "a"),
    ("ticker", .int 0), ("timed", .int 0), ("either", .int 0), ("either", .int 1),
    ("tickerB", .int 0), ("chattyB", .int 0), ("bufferB", .var "a"), ("badInnerB", .var "a") ]

def strictMakers : List (Name × Expr) := makers.filter fun x => isStrict x.1

-- (dyn handlers tried, those under the revised rule, the cases compared)
#eval (makers.length, strictMakers.map (·.1),
  strictMakers.length * usesR.length * around.length)

-- A declaration that opens one outside the rule is outside it: `badInner` holds a `buffer`,
-- whose operation uses Clock by name.
#guard !isStrict "badInner" && !isStrict "buffer" && !isStrict "ticker"
#guard isStrict "badInnerB" && isStrict "bufferB" && isStrict "tickerB" && isStrict "chattyB"

/-- The same use of the resource, at a place with other providers. The with is inside a Clock
that logs, so what the dyn handler requires is there, and the lines of the log are seen in what
leaves. The handlers of the place of the call are opened inside the with. -/
def sameIn (clock m : Name) (arg u : Expr) (w : Expr → Expr) : Bool :=
  let plain := withEff clock (.withRes (some "r") (.fn m) arg u)
  let moved := withEff clock (.withRes (some "r") (.fn m) arg (w u))
  (eventsOf allDecls plain).isSome
    && eventsOf allDecls plain == eventsOf allDecls moved
    && outOf allDecls plain == outOf allDecls moved

def same := sameIn "NoisyB"

-- Under the revised rule, no handler opened at the place of the call changes what happens.
#guard strictMakers.all fun (m, arg) => usesR.all fun u => around.all fun w => same m arg u w

-- The model resolves a name in an operation at the place of the call (the first version of the
-- proposal). There, one does: `ticker` reads the Clock of the place that calls it, and so does
-- `badInner` through its `buffer`.
#guard !same "ticker" (.int 0) (read (.var "r") (.int 1)) (withEff "Fixed")
#guard !same "badInner" (.var "a") (read (.var "r") (.int 1)) (withEff "Fixed")
-- Bound in the setup, they do not.
#guard same "tickerB" (.int 0) (read (.var "r") (.int 1)) (withEff "Fixed")
#guard same "badInnerB" (.var "a") (read (.var "r") (.int 1)) (withEff "Fixed")
-- The rule is needed of every handler on the way. `tickerB` binds the Clock of the place of the
-- with. When that Clock is `Noisy`, whose operation uses Log by name, the lines of the log go to
-- the Log of the place that calls `read`.
#guard isStrict "NoisyB" && !isStrict "Noisy"
#guard !sameIn "Noisy" "tickerB" (.int 0) (read (.var "r") (.int 1)) (withEff "FileLog")

-- What `with` requires is the same for the two forms.
#guard rOf allDecls (.withRes (some "r") (.fn "ticker") (.int 0) (read (.var "r") (.int 1)))
  == rOf allDecls (.withRes (some "r") (.fn "tickerB") (.int 0) (read (.var "r") (.int 1)))

/-! ## The declarations of the model that the revised rule accepts -/

-- (dyn handlers and handlers of `Sample`, those that follow the revised rule)
#eval (decls.scopedFns.length, (decls.scopedFns.filter fun x => strictDecl decls x.2).length)

end Emela.Rule17
