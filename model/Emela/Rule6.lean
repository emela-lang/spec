import Emela.Rule5

/-!
# Dyn handlers inside a `provide` (emela-lang/spec#111)

A `provide` may have members: dyn handlers that the resource provided can open. A member sees
what the `provide` sees. It is opened through the resource, `with f = fs.open(p) { ... }`, or,
when the resource was acquired without a name, through the name of its effect.

What is tested, with the property of `Sample.holds`: a program that checks never uses a resource
after its release, also not to open a member of it, and releases every resource it acquired.
-/

namespace Emela.Rule6
open Sample

def tree (x : Name) (body : Expr) : Expr := .withRes (some x) (.fn "tree") (.int 0) body
def treeN (body : Expr) : Expr := .withRes none (.fn "tree") (.int 0) body
def shelf (x : Name) (src body : Expr) : Expr := .withRes (some x) (.fn "shelf") src body
def shelfN (src body : Expr) : Expr := .withRes none (.fn "shelf") src body
def create (x : Name) (body : Expr) : Expr := .withRes (some x) (.eff "Sandbox" "create") (.int 1) body
def createN (body : Expr) : Expr := .withRes none (.eff "Sandbox" "create") (.int 1) body

/-- `with f = fs.open(2) { body }` -/
def openOf (fs f : Name) (body : Expr) : Expr := .withRes (some f) (.res fs "open") (.int 2) body

/-- `with f = Files.open(2) { body }` -/
def openByName (f : Name) (body : Expr) : Expr :=
  .withRes (some f) (.eff "Files" "open") (.int 2) body

def readF : Expr := read (.var "f") (.int 3)

/-! ## Examples -/

-- A member that uses the resource of the with around the outer `provide`.
#guard hasR (tree "fs" (openOf "fs" "f" readF)) []
#guard events (tree "fs" (openOf "fs" "f" readF)) == some []

-- A member with a with of its own. The resource that with acquired is released after the file.
#guard hasR (shelf "fs" (.var "a") (openOf "fs" "f" readF)) [ra, .eff "Clock"]
#guard events (shelf "fs" (.var "a") (openOf "fs" "f" readF))
  == some [.eff "Clock" "now", .res 0 "read", .res 0 "read"]

-- Two levels through a handler: the sandbox, then a file in it. The file sees the bindings of the
-- sandbox. Releases run from the inside out.
#guard hasR (withEff "MemSandbox" (create "sb" (openOf "sb" "f" readF)))
  [.eff "Clock", .eff "Log"]
#guard events (withEff "MemSandbox" (create "sb" (openOf "sb" "f" readF)))
  == some [.eff "Clock" "now",     -- setup of the sandbox
           .eff "Log" "info",      -- f.read
           .eff "Log" "info",      -- release of f
           .eff "Log" "info"]      -- release of the sandbox

-- Acquired without a name, the resource answers the scoped operation of its effect.
#guard hasR (treeN (openByName "f" readF)) []
#guard events (treeN (openByName "f" readF)) == some []
#guard events (withEff "MemSandbox" (createN (openByName "f" readF)))
  == some [.eff "Clock" "now", .eff "Log" "info", .eff "Log" "info", .eff "Log" "info"]

-- With a name it does not: Files is not provided, and the host is asked.
#guard hasR (tree "fs" (openByName "f" readF)) [.eff "Files"]

-- Rule 3, for both levels.
#guard rejects (tree "fs" (.var "fs"))
#guard rejects (tree "fs" (openOf "fs" "f" (.var "f")))
#guard rejects (tree "fs" (.app (openOf "fs" "f" (.lam "n" .int (read (.var "f") (.var "n")))) (.int 1)))

-- A function that would open a member later holds the resource: it cannot leave.
#guard rejects (tree "fs" (.lam "n" .int (openOf "fs" "g" (read (.var "g") (.var "n")))))
-- Without the rule, calling it outside opens a member of a released resource.
#guard usesAfterRelease
  (.app (tree "fs" (.lam "n" .int (openOf "fs" "g" (read (.var "g") (.var "n"))))) (.int 1))

-- Such a function may leave the with of a file, and be called while the outer resource lives.
#guard hasR (tree "fs" (.app (openOf "fs" "f"
  (.lam "n" .int (openOf "fs" "g" (read (.var "g") (.var "n"))))) (.int 1))) []

/-! ## A member that takes a resource -/

def wrapper (x : Name) (body : Expr) : Expr := .withRes (some x) (.fn "wrapper") (.int 0) body
def cellC (body : Expr) : Expr := .withRes (some "c") (.fn "cell") (.int 0) body

/-- `with f = w.wrap(src) { body }` -/
def wrapOf (src body : Expr) : Expr := .withRes (some "f") (.res "w" "wrap") src body

-- What the member makes uses the resource it was given: R has it.
#guard hasR (wrapper "w" (wrapOf (.var "a") readF)) [ra]
#guard events (wrapper "w" (wrapOf (.var "a") readF)) == some [.res 0 "read", .res 0 "read"]
#guard hasR (wrapper "w" (cellC (wrapOf (.var "c") readF))) []

-- A function that would give a resource to a member later holds that resource.
def later : Expr := .lam "n" .int (wrapOf (.var "c") (read (.var "f") (.var "n")))
#guard rejects (wrapper "w" (.app (cellC later) (.int 1)))
#guard usesAfterRelease (wrapper "w" (.app (cellC later) (.int 1)))
#guard hasR (wrapper "w" (cellC (.app later (.int 1)))) []

/-- Every small program around a member that takes a resource. -/
def genWrap : List Expr :=
  Rule3.around.flatMap fun k1 => [(.var "a" : Expr), .var "b", .var "c"].flatMap fun src =>
    Rule3.around.flatMap fun k2 => (Rule3.uses "f").flatMap fun u =>
      [ wrapper "w" (k1 (cellC (k2 (wrapOf src u))))
      , wrapper "w" (cellC (k1 (wrapOf src (k2 u))))
      , cellC (k1 (wrapper "w" (k2 (wrapOf src u)))) ]

#eval stats genWrap
#guard genWrap.all holds

/-! ## Declarations that the check rejects -/

-- A member uses an effect that the dyn handler does not state.
def leaky : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "Files",
    body := prov [] .unit (.cons "open" "path" (prov [⟨"read", "n", now⟩]) .nil) }
#guard Rule5.rejected (Rule5.withDyn "leaky" leaky)
#guard Rule5.breaks (Rule5.withDyn "leaky" leaky)
  (.withRes (some "fs") (.fn "leaky") (.int 0) (openOf "fs" "f" readF))

-- A `provide` of an effect with a scoped operation does not implement it.
def empty : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "Files", body := prov [] }
#guard Rule5.rejected (Rule5.withDyn "empty" empty)

/-! ## Every small program around two levels -/

def outers : List (Expr → Expr) :=
  [tree "fs", shelf "fs" (.var "a"), create "fs"]

def outersN : List (Expr → Expr) :=
  [treeN, shelfN (.var "a"), createN]

/-- What a body does with the file `f`, and with the resource `fs` that made it. -/
def uses : List Expr :=
  Rule3.uses "f" ++
  [ .var "fs"
  , .lam "p1" .int (openOf "fs" "g" (read (.var "g") (.var "p1")))    -- opens a member later
  , openOf "fs" "g" (read (.var "g") (.int 0)) ]

/-- What a body does with the file, when the resource that made it has no name. -/
def usesN : List Expr :=
  Rule3.uses "f" ++
  [ .lam "p1" .int (openByName "g" (read (.var "g") (.var "p1")))
  , openByName "g" (read (.var "g") (.int 0)) ]

def handlerStacks : List (Expr → Expr) :=
  [ id
  , withEff "MemSandbox"
  , fun e => withEff "Fixed" (withEff "Stamped" (withEff "MemSandbox" e)) ]

/-- A file opened through a resource with a name. -/
def genBound : List Expr :=
  handlerStacks.flatMap fun hs => Rule3.around.flatMap fun k1 => outers.flatMap fun w =>
    Rule3.around.flatMap fun k2 => uses.map fun u => hs (k1 (w (k2 (openOf "fs" "f" u))))

/-- A file opened through the name of the effect, the resource that makes it having no name. -/
def genNamed : List Expr :=
  handlerStacks.flatMap fun hs => Rule3.around.flatMap fun k1 => outersN.flatMap fun w =>
    Rule3.around.flatMap fun k2 => usesN.map fun u => hs (k1 (w (k2 (openByName "f" u))))

#eval stats genBound
#eval stats genNamed
#eval Rule3.rejected (genBound ++ genNamed)

#guard genBound.all holds
#guard genNamed.all holds

end Emela.Rule6
