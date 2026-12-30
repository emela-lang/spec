import Emela.Items
import Emela.Rule17

/-!
# Labels (`[effect.label]`, emela-lang/spec#74)

`effect L of E` declares a label: an effect of its own in R, with the operations and the handler
members of E. A handler is provided under a label with `L by S`. This file has the label alone;
the forms of `by` and the withs of several items are in `Rule19`.
-/

namespace Emela.Rule18
open Sample

/-- `effect AuditLog of Log`, `effect DebugLog of Log`, `effect TempFiles of Files`. -/
def decls18 : Decls :=
  { decls with labels := [("AuditLog", "Log"), ("DebugLog", "Log"), ("TempFiles", "Files")] }
#guard !Rule5.rejected decls18

def rOf (e : Expr) : Option RSet := (infer decls18 Γ e).toOption.map (·.2)
def hasL (e : Expr) (r : RSet) : Bool :=
  match rOf e with
  | some r' => rsame r' r
  | none => false
def eventsL (e : Expr) : Option (List Event) := (run decls18 Γ e).toOption.map (·.1)

/-- `x <- L; x.info(0)` -/
def infoAs (l : Name) : Expr := .effOp l "info" (.int 0)
def fileLog : Expr → Expr := .withRes (some "l") (.fn "Stamped") .unit

/-! ## A label is an effect of its own -/

#guard hasL (infoAs "AuditLog") [.eff "AuditLog"]
#guard hasL (seq "t" (infoAs "AuditLog") (info (.int 0))) [.eff "AuditLog", .eff "Log"]
-- A handler of the underlying effect does not provide the label, and one label not another.
#guard hasL (withEff "Stamped" (infoAs "AuditLog")) [.eff "Clock", .eff "AuditLog"]
#guard eventsL (withEff "Stamped" (infoAs "AuditLog")) == some [.eff "AuditLog" "info"]
#guard hasL (fileLog (.withBy "DebugLog" "l" (infoAs "AuditLog"))) [.eff "Clock", .eff "AuditLog"]

/-! ## `L by c`, `E by L`, and `x = L` -/

#guard hasL (fileLog (.withBy "AuditLog" "l" (infoAs "AuditLog"))) [.eff "Clock"]
#guard eventsL (fileLog (.withBy "AuditLog" "l" (infoAs "AuditLog"))) == some [.eff "Clock" "now"]
-- It provides the label, and not the underlying effect.
#guard hasL (fileLog (.withBy "AuditLog" "l" (info (.int 0)))) [.eff "Clock", .eff "Log"]
-- `x = L` is a capability of the underlying effect, and requires the label.
#guard hasL (.withBind "x" "AuditLog" (infoOn "x" (.int 0))) [.eff "AuditLog"]
#guard eventsL (.withBind "x" "AuditLog" (infoOn "x" (.int 0))) == some [.eff "AuditLog" "info"]
#guard hasL (.withBind "x" "AuditLog" (.withBy "Log" "x" (info (.int 0)))) [.eff "AuditLog"]
-- It does not leave the with (E4405).
#guard rOf (.withBind "x" "AuditLog" (.var "x")) == none
#guard rOf (.withBind "x" "AuditLog" (.lam "n" .int (infoOn "x" (.var "n")))) == none
-- A capability of another effect.
#guard rOf (.withRes (some "c") (.fn "Fixed") .unit (.withBy "AuditLog" "c" (infoAs "AuditLog")))
  == none

/-! ## The handler members of a label -/

-- `L.M(arg)` opens the member of what provides the label, and requires the label.
def openTemp (body : Expr) : Expr := .withRes (some "f") (.eff "TempFiles" "open") (.int 1) body
def readF : Expr := read (.var "f") (.int 0)
#guard hasL (openTemp readF) [.eff "TempFiles"]
#guard eventsL (openTemp readF) == some [.eff "TempFiles" "open"]
#guard hasL (.withRes (some "m") (.fn "MemFiles") .unit (.withBy "TempFiles" "m" (openTemp readF)))
  [.eff "Log"]
#guard eventsL (.withRes (some "m") (.fn "MemFiles") .unit (.withBy "TempFiles" "m" (openTemp readF)))
  == some [.eff "Log" "info", .eff "Log" "info"]
-- The effect itself is not provided by a handler that is given to the label.
#guard hasL (.withRes (some "m") (.fn "MemFiles") .unit (.withBy "TempFiles" "m"
    (.withRes (some "f") (.eff "Files" "open") (.int 1) readF)))
  [.eff "Log", .eff "Files"]

/-! ## Functions: the side that calls provides the label -/

def audit : Expr := .lam "n" .int (.effOp "AuditLog" "info" (.var "n"))
#guard hasL (.let_ "f" (fileLog (.withBy "AuditLog" "l" audit)) (.app (.var "f") (.int 1)))
  [.eff "Clock", .eff "AuditLog"]

/-! ## Declarations that the check rejects -/

def withLabel (l e : Name) : Decls := { decls18 with labels := (l, e) :: decls18.labels }
#guard !Rule5.rejected (withLabel "Third" "Clock")
-- E4201: the underlying effect is a label, a host effect, or an effect that is not there.
#guard Rule5.rejected (withLabel "Third" "AuditLog")
#guard Rule5.rejected (withLabel "Third" "Io")
#guard Rule5.rejected (withLabel "Third" "Nowhere")
#guard Rule5.rejected { withLabel "Third" "Bare" with
  effects := ("Bare", {}) :: decls.effects }
-- A name of the host, or one that an effect has.
#guard Rule5.rejected (withLabel "Io" "Log")
#guard Rule5.rejected (withLabel "Clock" "Log")
-- E4003: a handler of a label, and a handler member that provides one.
def withDyn (sd : ScopedDecl) : Decls :=
  { decls18 with scopedFns := ("new", sd) :: decls18.scopedFns }
#guard !Rule5.rejected (withDyn ({ eff := "Log", ops := [⟨"info", "n", .unit⟩] } : Static).decl)
#guard Rule5.rejected (withDyn ({ eff := "AuditLog", ops := [⟨"info", "n", .unit⟩] } : Static).decl)
#guard Rule5.rejected { decls18 with
  effects := ("Maker", { opens := [⟨"make", .unit, "AuditLog", false⟩] }) :: decls18.effects }
-- E2106: `use L` is not a type.
#guard rOf (.lam "x" (.res "AuditLog" []) .unit) == none
def takesLabel (i : Name) : ScopedDecl :=
  { param := "x", paramTy := .res i [], iface := "Log", body := prov [⟨"info", "n", .unit⟩] }
#guard !Rule5.rejected (withDyn (takesLabel "Log"))
#guard Rule5.rejected (withDyn (takesLabel "AuditLog"))

-- A handler that requires a label, and one whose operation uses it by name without stating it.
def viaAudit (req : RSet) : ScopedDecl :=
  ({ eff := "Clock", requires := req, ops := [⟨"now", "u", seq "t" (infoAs "AuditLog") (.int 1)⟩] }
    : Static).decl
#guard !Rule5.rejected (withDyn (viaAudit [.eff "AuditLog"]))
#guard Rule5.rejected (withDyn (viaAudit [.eff "Log"]))
-- An operation of a dyn handler does not use a label by name (E4301): it binds it.
#guard Rule5.rejected (withDyn ({ viaAudit [.eff "AuditLog"] with static := false } : ScopedDecl))
#guard !Rule5.rejected (withDyn
  ({ eff := "Clock", requires := [.eff "AuditLog"], isDyn := true, binds := [("log", "AuditLog")],
     ops := [⟨"now", "u", seq "t" (infoOn "log" (.int 0)) (.int 1)⟩] } : Static).decl)

/-! ## Every small program -/

def stacks : List (Expr → Expr) :=
  [ id, withEff "Stamped", withEff "Fixed", withEff "MemFiles"
  , fun e => fileLog (.withBy "AuditLog" "l" e), fun e => fileLog (.withBy "DebugLog" "l" e)
  , fun e => .withBind "l" "AuditLog" (.withBy "Log" "l" e)
  , fun e => .withBind "l" "Log" (.withBy "AuditLog" "l" e)
  , fun e => .withBind "l" "AuditLog" (.withBy "DebugLog" "l" e)
  , fun e => .withRes (some "m") (.fn "MemFiles") .unit (.withBy "TempFiles" "m" e)
  , fun e => .withBind "l" "AuditLog" e ]

def uses18 : List Expr :=
  [ infoAs "AuditLog", infoAs "DebugLog", info (.int 0), openTemp readF, openTemp (.var "f")
  , infoOn "l" (.int 0), .var "l", audit, .app audit (.int 1)
  , .escape none (openTemp Rule9.oops) (.int 0)
  , .app (.lam "x" (.res "Log" []) (infoOn "x" (.int 0))) (.var "l") ]

def gen : List Expr :=
  stacks.flatMap fun a => stacks.flatMap fun b => stacks.flatMap fun c => uses18.map fun u => a (b (c u))

#eval (gen.length, (gen.filter (Rule5.checksWith decls18)).length)
#guard gen.all fun e => !Rule5.breaks decls18 e

end Emela.Rule18
