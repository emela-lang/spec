import Emela.Rule3

/-!
# A resource acquired without a name

`with acq(arg) { body }` gives the body the effect that the resource implements, under its name.
Nothing holds the resource, so a function that leaves the with cannot reach it: it asks the place
that calls it for the effect, as for a handler.

What is tested, with the property of `Sample.holds`: a program that checks never calls an
operation of a resource after its release, and releases every resource it acquired.
-/

namespace Emela.Rule4
open Sample

/-- `ReadFile.read(e)`: an operation of the effect, reached through its name. -/
def readByName (e : Expr) : Expr := .effOp "ReadFile" "read" e

def cellN (n : Int) (body : Expr) : Expr := .withRes none (.fn "cell") (.int n) body
def bufferN (src : Expr) (body : Expr) : Expr := .withRes none (.fn "buffer") src body
def openN (body : Expr) : Expr := .withRes none (.eff "Files" "open") (.int 7) body
def wrapN (src : Expr) (body : Expr) : Expr := .withRes none (.eff "Wrap" "wrap") src body

/-! ## Examples -/

-- Without a provider, the effect stays in R, and its operation reaches the host.
#guard hasR (readByName (.int 1)) [.eff "ReadFile"]
#guard events (readByName (.int 1)) == some [.eff "ReadFile" "read"]

-- A resource acquired without a name answers, and the effect is gone from R.
#guard hasR (cellN 0 (readByName (.int 1))) []
#guard events (cellN 0 (readByName (.int 1))) == some []

-- A function may leave such a with: it reaches the effect through its name, not the resource.
-- Called outside, it asks the place that calls it, and the released resource is not used.
#guard hasR (.app (cellN 0 (.lam "n" .int (readByName (.var "n")))) (.int 1)) [.eff "ReadFile"]
#guard events (.app (cellN 0 (.lam "n" .int (readByName (.var "n")))) (.int 1))
  == some [.eff "ReadFile" "read"]
#guard !usesAfterRelease (.app (cellN 0 (.lam "n" .int (readByName (.var "n")))) (.int 1))

-- What the resource uses enters R where it is acquired, as with a name.
#guard hasR (bufferN (.var "a") (readByName (.int 1))) [ra, .eff "Clock"]
#guard events (bufferN (.var "a") (readByName (.int 1)))
  == some [.eff "Clock" "now", .res 0 "read", .res 0 "read"]

-- The innermost provider answers.
#guard events (bufferN (.var "a") (cellN 0 (readByName (.int 1)))) == some [.res 0 "read"]
#guard events (cellN 0 (bufferN (.var "a") (readByName (.int 1))))
  == some [.eff "Clock" "now", .res 0 "read", .res 0 "read"]

-- Acquired through a handler, without a name.
#guard hasR (withEff "MemFiles" (openN (readByName (.int 1)))) [.eff "Log"]
#guard events (withEff "MemFiles" (openN (readByName (.int 1))))
  == some [.eff "Log" "info", .eff "Log" "info"]

-- A resource with a name does not answer the effect: the two do not mix.
#guard hasR (Rule3.cell "x" 0 (readByName (.int 1))) [.eff "ReadFile"]

-- A resource with a name, in front of one without: it runs with the providers of the place that
-- acquired it.
#guard events (cellN 5 (Rule3.wrap "x" (.var "a") (withEff "Plain" (readByName (.int 1)))))
  == some [.eff "Wrap" "wrap"]

/-! ## Every small program around a with without a name -/

def acquireN (src : Expr) : List (Expr → Expr) :=
  [cellN 0, bufferN src, openN, wrapN src,
   .withRes none (.fn "stamped") (.int 0), .withRes none (.fn "cached") src,
   .withRes none (.fn "memo") (.int 0)]

/-- What a body does with the effect. -/
def uses : List Expr :=
  [ readByName (.int 0)
  , .lam "p1" .int (readByName (.var "p1"))                 -- a function that reaches the effect
  , .app (.lam "p1" .int (readByName (.var "p1"))) (.int 0)
  , .int 1 ]

def around : List (Expr → Expr) :=
  [ id
  , fun e => .app e (.int 0)
  , fun e => .let_ "y" e (.app (.var "y") (.int 0)) ]

def handlerStacks : List (Expr → Expr) :=
  [ id
  , withEff "MemFiles"
  , withEff "Plain"
  , fun e => withEff "Fixed" (withEff "Stamped" (withEff "MemFiles" (withEff "Plain" e))) ]

/-- One with without a name. -/
def genOne : List Expr :=
  handlerStacks.flatMap fun hs => around.flatMap fun k => (acquireN (.var "a")).flatMap fun w =>
    uses.flatMap fun u => [hs (k (w u)), k (hs (w u))]

/-- A with without a name and a with with one, either inside the other. The resource with a name
may be in front of the given file or, inside, used through the effect. -/
def genTwo : List Expr :=
  handlerStacks.flatMap fun hs => around.flatMap fun k1 => around.flatMap fun k2 =>
    (acquireN (.var "a")).flatMap fun wn => (Rule3.acquire "x" (.var "a")).flatMap fun wx =>
      (uses ++ Rule3.uses "x").flatMap fun u =>
        [hs (k1 (wn (k2 (wx u)))), hs (k1 (wx (k2 (wn u))))]

/-- Two withs without a name. -/
def genNested : List Expr :=
  handlerStacks.flatMap fun hs => around.flatMap fun k1 => around.flatMap fun k2 =>
    (acquireN (.var "a")).flatMap fun w1 => (acquireN (.var "a")).flatMap fun w2 =>
      uses.map fun u => hs (k1 (w1 (k2 (w2 u))))

#eval stats genOne
#eval stats genTwo
#eval stats genNested

#guard genOne.all holds
#guard genTwo.all holds
#guard genNested.all holds

end Emela.Rule4
