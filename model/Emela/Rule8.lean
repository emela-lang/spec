import Emela.Rule7

/-!
# `with x = E` (emela-lang/spec#37) and an effect alias as an argument (emela-lang/spec#100)

`with x = E { body }` binds `x` to what provides the effect `E` by name at the item, under an
identity that this with makes. It acquires nothing and releases nothing. The identity ends with
the with: `x` cannot leave it, although what it names lives longer. The with requires `E`.

spec#100, as its pull request says it will be rewritten: an effect alias written as an argument,
`f(x)` for `x <- E`, is `with h = E { f(h) }` for a new name `h`. It has no rule of its own.
-/

namespace Emela.Rule8
open Sample

/-- `with x = E { body }` -/
def bind (x e : Name) (body : Expr) : Expr := .withBind x e body

/-- spec#100: `f(x)` for an alias `x <- E`. -/
def passAlias (e : Name) (f : Expr) : Expr := .withBind "h'" e (.app f (.var "h'"))

def nowOf (c : Expr) : Expr := .resOp c "now" .unit

/-- `with cell(5) { body }`: a ReadFile by name, made by the program. -/
def cellN (body : Expr) : Expr := .withRes none (.fn "cell") (.int 5) body
/-- `with buffer(a) { body }`: a ReadFile by name, over the file `a`. -/
def bufferN (body : Expr) : Expr := .withRes none (.fn "buffer") (.var "a") body

/-- `|p: use ReadFile| p.read(0)`: a function that takes a capability. -/
def audit : Expr := .lam "p" (.res "ReadFile" []) (read (.var "p") (.int 0))
/-- `|p: use ReadFile| |n| p.read(n)`: a function whose result holds the capability. -/
def hold : Expr := .lam "p" (.res "ReadFile" []) (.lam "n" .int (read (.var "p") (.var "n")))

/-! ## What the identity names -/

-- A handler provides the effect by name: operations through `x` reach that handler.
#guard hasR (withEff "Stamped" (bind "log" "Log" (.resOp (.var "log") "info" (.int 1))))
  [.eff "Clock"]
#guard events (withEff "Stamped" (bind "log" "Log" (.resOp (.var "log") "info" (.int 1))))
  == some [.eff "Clock" "now"]

-- The with requires the effect.
#guard hasR (bind "c" "Clock" (nowOf (.var "c"))) [.eff "Clock"]
#guard hasR (bind "c" "Clock" (.int 1)) [.eff "Clock"]

-- No handler provides it: the host does, and `x` is the effect of the host.
#guard events (bind "c" "Clock" (nowOf (.var "c"))) == some [.eff "Clock" "now"]

-- `x` keeps naming what provided the effect at the item, also when a with inside the body
-- provides the effect again. By name, the inner one answers.
#guard events (withEff "Fixed" (bind "c" "Clock" (withEff "Noisy" (nowOf (.var "c")))))
  == some []
#guard events (withEff "Fixed" (bind "c" "Clock" (withEff "Noisy" now)))
  == some [.eff "Log" "info"]
#guard events (bind "c" "Clock" (withEff "Fixed" (nowOf (.var "c"))))
  == some [.eff "Clock" "now"]
#guard hasR (bind "c" "Clock" (withEff "Fixed" (nowOf (.var "c")))) [.eff "Clock"]

-- A capability is given to a function that takes one (the case that spec#37 is for).
#guard hasR (cellN (bind "r" "ReadFile" (.app audit (.var "r")))) []
#guard events (bufferN (bind "r" "ReadFile" (.app audit (.var "r"))))
  == some [.eff "Clock" "now", .res 0 "read", .res 0 "read"]

-- A member is opened through the identity.
#guard hasR (Rule6.treeN (bind "fs" "Files" (Rule6.openOf "fs" "f" Rule6.readF))) []
#guard events (bind "fs" "Files" (Rule6.openOf "fs" "f" Rule6.readF))
  == some [.eff "Files" "open"]

-- A handler that wraps the one outside: the caller binds the provider and gives it. `Loud`,
-- which uses its own effect by name, reaches the same provider: the one of the with that opens
-- it.
#guard events (withEff "Fixed" (bind "c" "Clock"
  (.withRes none (.fn "loudOver") (.var "c") now))) == some [.eff "Log" "info"]
#guard events (withEff "Fixed" (withEff "Loud" now)) == some [.eff "Log" "info"]

/-! ## The identity ends with the with -/

#guard rejects (withEff "Fixed" (bind "c" "Clock" (.var "c")))
#guard rejects (withEff "Fixed" (.app (bind "c" "Clock" (.lam "n" .int (nowOf (.var "c"))))
  (.int 1)))

-- Without that, a function leaves with the identity, then leaves the with of what it names:
-- calling it uses a released resource. (The leak that spec#37 gives for `x = use E`.)
def late : Expr :=
  .app (cellN (bind "r" "ReadFile" (.lam "n" .int (read (.var "r") (.var "n"))))) (.int 1)
#guard rejects late
#guard usesAfterRelease late

/-! ## An effect alias as an argument (spec#100) -/

-- `audit(x)`: the capability is passed for the call.
#guard hasR (cellN (passAlias "ReadFile" audit)) []
#guard hasR (passAlias "ReadFile" audit) [.eff "ReadFile"]
#guard events (bufferN (passAlias "ReadFile" audit))
  == some [.eff "Clock" "now", .res 0 "read", .res 0 "read"]

-- The result of the call cannot hold it (E4405 in spec#100): it follows from rule 3 of the with.
#guard rejects (cellN (passAlias "ReadFile" hold))
#guard usesAfterRelease (.app (cellN (passAlias "ReadFile" hold)) (.int 1))

/-! ## In the setup of a dyn handler -/

def loudIn (body : Expr) : Expr := .withRes none (.fn "loudIn") .unit body
def mirror (x : Option Name) (body : Expr) : Expr := .withRes x (.fn "mirror") .unit body

-- A handler that wraps the one outside binds it in its setup, and does not answer itself.
#guard hasR (withEff "Fixed" (loudIn now)) [.eff "Log"]
#guard events (withEff "Fixed" (loudIn now)) == some [.eff "Log" "info"]

-- It requires the effect it wraps. With no handler outside, the host is the one outside.
#guard hasR (loudIn now) [.eff "Clock", .eff "Log"]
#guard events (loudIn now) == some [.eff "Log" "info", .eff "Clock" "now"]

-- Two of them, one in front of the other.
#guard events (withEff "Fixed" (loudIn (loudIn now)))
  == some [.eff "Log" "info", .eff "Log" "info"]

-- What it bound is the provider at the with that opened it, also when the operation is called
-- under another provider of the effect.
#guard events (withEff "Fixed" (.withRes (some "l") (.fn "loudIn") .unit
  (withEff "Noisy" (nowOf (.var "l"))))) == some [.eff "Log" "info"]

-- The release uses what the setup bound: it is still there.
#guard events (bufferN (mirror (some "m") (read (.var "m") (.int 1))))
  == some [.eff "Clock" "now", .res 0 "read", .eff "Clock" "now", .res 0 "read", .res 0 "read"]
#guard hasR (bufferN (mirror (some "m") (read (.var "m") (.int 1)))) [ra, .eff "Clock"]

-- A dyn handler that binds an effect in its setup without stating it.
def greedy : ScopedDecl :=
  { param := "_", paramTy := .unit, iface := "Clock", uses := [.eff "Log"],
    body := .withBind "inner" "Clock"
      (prov [⟨"now", "u", seq "t" (info (.int 0)) (.resOp (.var "inner") "now" .unit)⟩]) }
#guard Rule5.rejected (Rule5.withDyn "greedy" greedy)
#guard Rule5.breaks (Rule5.withDyn "greedy" greedy) (.withRes none (.fn "greedy") .unit now)

/-! ## Every small program around them -/

def clocks : List (Expr → Expr) :=
  [ id, withEff "Fixed", withEff "Noisy", fun e => withEff "Fixed" (withEff "Loud" e), loudIn,
    fun e => withEff "Fixed" (loudIn e) ]

def usesC : List Expr :=
  [ nowOf (.var "c")
  , now
  , .var "c"
  , .lam "p1" .int (nowOf (.var "c"))
  , .let_ "k" (.var "c") (nowOf (.var "k"))
  , .withRes none (.fn "loudOver") (.var "c") now
  , .withRes (some "l") (.fn "loudOver") (.var "c") (.var "l")
  , passAlias "Clock" (.lam "p" (.res "Clock" []) (nowOf (.var "p")))
  , passAlias "Clock" (.lam "p" (.res "Clock" []) (.lam "n" .int (nowOf (.var "p"))))
  , .int 1 ]

def aroundC : List (Expr → Expr) :=
  [ id
  , fun e => .app e (.int 0)
  , fun e => nowOf e
  , fun e => .let_ "y" e (.app (.var "y") (.int 0))
  , fun e => .let_ "y" e (nowOf (.var "y")) ]

/-- An identity of what provides Clock: a handler, or the host. -/
def genClock : List Expr :=
  clocks.flatMap fun outer => aroundC.flatMap fun k1 => clocks.flatMap fun inner =>
    aroundC.flatMap fun k2 => usesC.map fun u =>
      outer (k1 (bind "c" "Clock" (inner (k2 u))))

def files : List (Expr → Expr) :=
  [ id, Rule6.treeN, withEff "MemFiles", Rule6.shelfN (.var "a") ]

/-- An identity of what provides Files, and a member opened through it. -/
def genFiles : List Expr :=
  files.flatMap fun outer => Rule3.around.flatMap fun k1 => Rule3.around.flatMap fun k2 =>
    Rule6.uses.map fun u =>
      outer (k1 (bind "fs" "Files" (k2 (Rule6.openOf "fs" "f" u))))

def readers : List (Expr → Expr) :=
  [ id, cellN, bufferN, mirror none, fun e => cellN (mirror none e),
    fun e => bufferN (mirror none e) ]

/-- A resource that bound its source in its setup, held as a value. -/
def genMirror : List Expr :=
  [id, cellN, bufferN].flatMap fun outer => Rule3.around.flatMap fun k1 =>
    Rule3.around.flatMap fun k2 => (Rule3.uses "m").map fun u =>
      outer (k1 (mirror (some "m") (k2 u)))

/-- An identity of what provides ReadFile, and an alias passed as an argument. -/
def genRead : List Expr :=
  readers.flatMap fun outer => Rule3.around.flatMap fun k1 => Rule3.around.flatMap fun k2 =>
    (Rule3.uses "r").map (fun u => outer (k1 (bind "r" "ReadFile" (k2 u)))) ++
    [ outer (k1 (k2 (passAlias "ReadFile" audit)))
    , outer (k1 (k2 (passAlias "ReadFile" hold))) ]

#eval stats genClock
#eval stats genFiles
#eval stats genRead
#eval stats genMirror
#eval Rule3.rejected (genClock ++ genFiles ++ genRead ++ genMirror)

#guard genClock.all holds
#guard genFiles.all holds
#guard genRead.all holds
#guard genMirror.all holds

end Emela.Rule8
