import Emela.Rule6

/-!
# `self` and static handler members (emela-lang/spec#111)

`self` is the resource that a `provide` provides. The operations and the release block of the
`provide` see it. The setup before the `provide` does not, and neither do the members: in a
member, `self` is what the member provides.

A static handler member, `handler M: E` in an effect, is a member with no parameter, no setup and
no release: its implementation is a `provide` alone.

The release block runs while the resource lives, and the resource ends after it.
-/

namespace Emela.Rule7
open Sample

def stream (src body : Expr) : Expr := .withRes (some "s") (.fn "stream") src body
def relay (src body : Expr) : Expr := .withRes (some "s") (.fn "relay") src body
def next (r n : Expr) : Expr := .resOp r "next" n
def skip (r n : Expr) : Expr := .resOp r "skip" n
def dir (body : Expr) : Expr := .withRes (some "d") (.fn "dir") (.var "a") body
def vault (body : Expr) : Expr := .withRes (some "d") (.fn "vault") (.int 5) body
def count (n : Expr) : Expr := .resOp (.var "d") "count" n

/-- `with f = d.open(2) { body }` -/
def openOf (body : Expr) : Expr := .withRes (some "f") (.res "d" "open") (.int 2) body
/-- `with f = d.ReadOnly { body }` -/
def readOnly (body : Expr) : Expr := .withRes (some "f") (.res "d" "ReadOnly") .unit body
/-- `with d.ReadOnly { body }` -/
def readOnlyN (body : Expr) : Expr := .withRes none (.res "d" "ReadOnly") .unit body

def readF : Expr := read (.var "f") (.int 3)
def readByName : Expr := .effOp "ReadFile" "read" (.int 3)

/-! ## `self` -/

-- An operation calls another operation of the same resource. The release does too.
#guard hasR (stream (.var "a") (skip (.var "s") (.int 1))) [ra]
#guard events (stream (.var "a") (skip (.var "s") (.int 1)))
  == some [.res 0 "read",      -- s.skip -> self.next -> a.read
           .res 0 "read"]      -- release -> self.next -> a.read

-- The release block runs while the resource lives.
#guard events (stream (.var "a") (.int 1)) == some [.res 0 "read"]

-- Acquired without a name: the operation is reached by the name, `self` is the same resource.
#guard events (.withRes none (.fn "stream") (.var "a") (.effOp "Stream" "skip" (.int 1)))
  == some [.res 0 "read", .res 0 "read"]

-- An operation that calls itself through `self` checks, and never ends.
#guard checks (.withRes (some "s") (.fn "spin") (.int 0) (next (.var "s") (.int 1)))
#guard runsOut (.withRes (some "s") (.fn "spin") (.int 0) (next (.var "s") (.int 1)))

-- `self` given to a dyn handler inside an operation.
#guard hasR (relay (.var "a") (skip (.var "s") (.int 1))) [ra]
#guard events (relay (.var "a") (skip (.var "s") (.int 1))) == some [.res 0 "read"]

-- `self` opens its own member, in an operation and in the release.
#guard hasR (dir (count (.int 1))) [ra]
#guard events (dir (count (.int 1))) == some [.res 0 "read", .res 0 "read"]
#guard events (vault (count (.int 1))) == some []

/-! ## Static handler members -/

-- Opened without an argument, with a name or without one.
#guard hasR (dir (readOnly readF)) [ra]
#guard events (dir (readOnly readF)) == some [.res 0 "read", .res 0 "read"]
#guard hasR (dir (readOnlyN readByName)) [ra]
#guard events (dir (readOnlyN readByName)) == some [.res 0 "read", .res 0 "read"]

-- Opening one and leaving its with run no code: only the release of `d` reaches `a`.
#guard events (dir (readOnly (.int 1))) == some [.res 0 "read"]

-- What it provides is still a capability of its with (rule 3).
#guard rejects (dir (readOnly (.var "f")))
#guard rejects (dir (.app (readOnly (.lam "n" .int (read (.var "f") (.var "n")))) (.int 1)))
#guard usesAfterRelease
  (dir (.app (readOnly (.lam "n" .int (read (.var "f") (.var "n")))) (.int 1)))

-- Opening it uses the resource it is a member of.
#guard rejects (.app (dir (.lam "n" .int (readOnly (read (.var "f") (.var "n"))))) (.int 1))
#guard usesAfterRelease
  (.app (dir (.lam "n" .int (readOnly (read (.var "f") (.var "n"))))) (.int 1))

-- A static handler member of a handler, opened through the name of the effect.
#guard hasR (withEff "Sys" (.withRes none (.eff "Platform" "Time") .unit now)) [.eff "Log"]
#guard events (withEff "Sys" (.withRes none (.eff "Platform" "Time") .unit now))
  == some [.eff "Log" "info"]
#guard events (withEff "Sys" (.withRes (some "t") (.eff "Platform" "Time") .unit
  (.resOp (.var "t") "now" .unit))) == some [.eff "Log" "info"]

/-! ## Declarations that the check rejects -/

def streamOps : List OpImpl :=
  [⟨"next", "n", .var "n"⟩, ⟨"skip", "n", .var "n"⟩]

-- `self` before the `provide`: the resource is not there yet.
def early : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "Stream",
    body := .let_ "x" (.var "self") (prov streamOps) }
#guard Rule5.rejected (Rule5.withDyn "early" early)

-- In a member, `self` is what the member provides: `count` is not an operation of it.
def outerSelf : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "Dir",
    body := prov [⟨"count", "n", .var "n"⟩] .unit
      (.cons "open" "path" (prov [⟨"read", "n", .resOp (.var "self") "count" (.var "n")⟩])
        (.cons "ReadOnly" "u" (prov [⟨"read", "n", .var "n"⟩]) .nil)) }
#guard Rule5.rejected (Rule5.withDyn "outerSelf" outerSelf)

-- The setup of a member has no `self` either.
def memberSetup : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "Dir",
    body := prov [⟨"count", "n", .var "n"⟩] .unit
      (.cons "open" "path" (.let_ "x" (.var "self") (prov [⟨"read", "n", .var "n"⟩]))
        (.cons "ReadOnly" "u" (prov [⟨"read", "n", .var "n"⟩]) .nil)) }
#guard Rule5.rejected (Rule5.withDyn "memberSetup" memberSetup)

-- A static handler member with a setup, or with a release.
def busy : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "Dir",
    body := prov [⟨"count", "n", .var "n"⟩] .unit
      (.cons "open" "path" (prov [⟨"read", "n", .var "n"⟩])
        (.cons "ReadOnly" "u" (.let_ "t" (.int 0) (prov [⟨"read", "n", .var "t"⟩])) .nil)) }
#guard Rule5.rejected (Rule5.withDyn "busy" busy)

def closing : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "Dir",
    body := prov [⟨"count", "n", .var "n"⟩] .unit
      (.cons "open" "path" (prov [⟨"read", "n", .var "n"⟩])
        (.cons "ReadOnly" "u" (prov [⟨"read", "n", .var "n"⟩] (.int 0)) .nil)) }
#guard Rule5.rejected (Rule5.withDyn "closing" closing)

-- With the member as it should be, the same declaration is accepted.
def plain : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "Dir",
    body := prov [⟨"count", "n", .var "n"⟩] .unit
      (.cons "open" "path" (prov [⟨"read", "n", .var "n"⟩])
        (.cons "ReadOnly" "u" (prov [⟨"read", "n", .var "n"⟩]) .nil)) }
#guard !Rule5.rejected (Rule5.withDyn "plain" plain)

-- A static handler member of a static handler, with a setup.
def sysBusy : Static :=
  { eff := "Platform",
    opens := .cons "Time" "u" (.let_ "t" (.int 7) (prov [⟨"now", "v", .var "t"⟩])) .nil }
#guard Rule5.rejected (Rule5.withDyn "SysBusy" sysBusy.decl)

-- A static handler with a setup, with a release, or with a parameter.
#guard Rule5.rejected (Rule5.withDyn "Slow"
  { param := "_", paramTy := .unit, iface := "Clock", static := true,
    body := .let_ "t" (.int 7) (prov [⟨"now", "v", .var "t"⟩]) })
#guard Rule5.rejected (Rule5.withDyn "Closing"
  { param := "_", paramTy := .unit, iface := "Clock", static := true,
    body := prov [⟨"now", "v", .int 7⟩] (.int 0) })
#guard Rule5.rejected (Rule5.withDyn "Binding"
  { param := "_", paramTy := .unit, iface := "Clock", static := true, uses := [.eff "Log"],
    body := .withBind "log" "Log" (prov [⟨"now", "v", .int 7⟩]) })
#guard Rule5.rejected (Rule5.withDyn "Odd"
  { param := "n", paramTy := .int, iface := "Clock", static := true,
    body := prov [⟨"now", "v", .var "n"⟩] })

-- A static handler member declared with a parameter.
#guard Rule5.rejected
  { decls with effects := ("Odd", { opens := [⟨"M", .int, "Clock", true⟩] }) :: decls.effects }

/-! ## Every small program around them -/

def usesS : List Expr :=
  [ next (.var "s") (.int 0)
  , skip (.var "s") (.int 0)
  , .var "s"
  , .lam "p1" .int (skip (.var "s") (.var "p1"))
  , .let_ "k" (.var "s") (skip (.var "k") (.int 0))
  , .int 1 ]

def aroundS : List (Expr → Expr) :=
  [ id
  , fun e => .app e (.int 0)
  , fun e => skip e (.int 0)
  , fun e => .let_ "y" e (.app (.var "y") (.int 0))
  , fun e => .let_ "y" e (skip (.var "y") (.int 0)) ]

/-- A resource whose operations and release use `self`, over a given file and over a file of the
program. -/
def genSelf : List Expr :=
  [stream, relay].flatMap fun mk => aroundS.flatMap fun k1 => aroundS.flatMap fun k2 =>
    usesS.flatMap fun u =>
      [ k1 (mk (.var "a") (k2 u))
      , Rule6.cellC (k1 (mk (.var "c") (k2 u)))
      , k1 (Rule6.cellC (mk (.var "c") (k2 u))) ]

/-- What a body does with what a member of `d` provided, and with `d`. -/
def usesD : List Expr :=
  Rule3.uses "f" ++
  [ count (.int 0)
  , .var "d"
  , .lam "p1" .int (readOnly (read (.var "f") (.var "p1")))
  , .lam "p1" .int (count (.var "p1")) ]

/-- A resource with a dyn handler member and a static handler member. -/
def genMembers : List Expr :=
  [dir, vault].flatMap fun mk => Rule3.around.flatMap fun k1 => Rule3.around.flatMap fun k2 =>
    usesD.flatMap fun u =>
      [ k1 (mk (k2 (openOf u)))
      , k1 (mk (k2 (readOnly u)))
      , k1 (mk (openOf (k2 (readOnly u)))) ] ++
    [ k1 (mk (k2 (readOnlyN readByName)))
    , k1 (mk (k2 (readOnlyN (.lam "p1" .int readByName)))) ]

#eval stats genSelf
#eval stats genMembers
#eval Rule3.rejected (genSelf ++ genMembers)

#guard genSelf.all holds
#guard genMembers.all holds

end Emela.Rule7
