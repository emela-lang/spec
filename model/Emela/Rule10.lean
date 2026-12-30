import Emela.Rule9

/-!
# `with E by x` (emela-lang/spec#74), and a `provide` in each branch (emela-lang/spec#111)

`with E by x { body }` gives the body the effect `E` under its name, answered by the resource
that `x` holds. It acquires nothing. The effect leaves the R of the body, and the resource
enters. It is the counterpart of `with x = E` (spec#37).

A dyn handler can end with a different `provide` in each branch. What it requires is what all of
its branches use, and the release block that runs is that of the `provide` that was reached.
-/

namespace Emela.Rule10
open Sample

/-- `with E by x { body }` -/
def by_ (e x : Name) (body : Expr) : Expr := .withBy e x body

def readN : Expr := .effOp "ReadFile" "read" (.int 1)

/-! ## `with E by x` -/

-- A resource held as a value answers the effect by name.
#guard hasR (Rule9.withR "buffer" (.var "a") (by_ "ReadFile" "r" readN)) [ra, .eff "Clock"]
#guard events (Rule9.withR "buffer" (.var "a") (by_ "ReadFile" "r" readN))
  == some [.eff "Clock" "now", .res 0 "read", .res 0 "read"]

-- A resource given from outside does too: the operation leaves the program through it.
#guard hasR (by_ "ReadFile" "a" readN) [ra]
#guard events (by_ "ReadFile" "a" readN) == some [.res 0 "read"]

-- There and back (spec#37, then spec#74): the provider outside is bound, another one is opened
-- inside, and the one that was bound is given by name again.
#guard events (withEff "Fixed" (Rule8.bind "c" "Clock" (withEff "Noisy" (by_ "Clock" "c" now))))
  == some []
#guard hasR (withEff "Fixed" (Rule8.bind "c" "Clock" (withEff "Noisy" (by_ "Clock" "c" now))))
  [.eff "Log"]

-- The same with the effect of the host.
#guard events (Rule8.bind "c" "Clock" (withEff "Fixed" (by_ "Clock" "c" now)))
  == some [.eff "Clock" "now"]

-- A handler that uses its own effect by name reaches the provider of the with that opens it,
-- bound to a name or given by name afterwards: it does not answer itself.
#guard events (withEff "Fixed" (.withRes (some "p") (.fn "Loud") .unit (Rule8.nowOf (.var "p"))))
  == some [.eff "Log" "info"]
#guard events (withEff "Fixed" (.withRes (some "p") (.fn "Loud") .unit (by_ "Clock" "p" now)))
  == some [.eff "Log" "info"]

-- The resource is in R: a function that would give it by name later holds it.
def lateBy : Expr :=
  .app (Rule6.cellC (.lam "n" .int (by_ "ReadFile" "c" (.effOp "ReadFile" "read" (.var "n")))))
    (.int 1)
#guard rejects lateBy
#guard usesAfterRelease lateBy

-- A resource of another effect.
#guard rejects (by_ "Clock" "a" now)

/-! ## A with around the `provide`: by name for the setup and the release, not for the operations -/

-- The operation uses the Clock of the place that opens the dyn handler, which it binds. The setup
-- and the release use the Clock that the dyn handler opened.
#guard hasR (Rule9.withR "timed" (.int 0) Rule9.readR) [.eff "Clock"]
#guard events (Rule9.withR "timed" (.int 0) Rule9.readR) == some [.eff "Clock" "now"]
#guard events (withEff "Noisy" (Rule9.withR "timed" (.int 0) Rule9.readR))
  == some [.eff "Log" "info"]

-- Without an operation that uses it, the dyn handler requires nothing.
#guard hasR (Rule9.withR "timedQuiet" (.int 0) Rule9.readR) []
#guard events (Rule9.withR "timedQuiet" (.int 0) Rule9.readR) == some []

/-! ## A `provide` in each branch -/

def either (n : Int) (body : Expr) : Expr := .withRes (some "r") (.fn "either") (.int n) body

-- The release block that runs is that of the branch taken: the first one logs.
#guard events (either 0 Rule9.readR) == some [.eff "Log" "info"]
#guard events (either 3 Rule9.readR) == some []

-- What the dyn handler requires is what all its branches use.
#guard hasR (either 0 Rule9.readR) [.eff "Log"]
#guard hasR (either 3 Rule9.readR) [.eff "Log"]

-- A branch uses an effect that the dyn handler does not state.
def lopsided : ScopedDecl :=
  { param := "n", paramTy := .int, iface := "ReadFile",
    body := .branch (.var "n")
      (prov [⟨"read", "m", .var "n"⟩])
      (prov [⟨"read", "m", .var "n"⟩] (info (.int 0))) }
#guard Rule5.rejected (Rule5.withDyn "lopsided" lopsided)
#guard Rule5.breaks (Rule5.withDyn "lopsided" lopsided)
  (.withRes (some "r") (.fn "lopsided") (.int 1) (.int 0))

/-! ## Every small program around `by` -/

def usesN : List Expr :=
  [ readN
  , .let_ "q" readN Rule9.oops
  , .lam "p1" .int (.effOp "ReadFile" "read" (.var "p1"))
  , .escape none Rule9.oops readN ]

/-- A resource given by name, by the with that made it or by one outside it. -/
def genBy : List Expr :=
  Rule9.makers.flatMap fun (m, arg) => Rule9.wraps.flatMap fun w1 =>
    Rule9.wraps.flatMap fun w2 => usesN.flatMap fun u =>
      [ w1 (.withRes (some "r") (.fn m) arg (w2 (by_ "ReadFile" "r" u)))
      , w1 (.withRes (some "r") (.fn m) arg (by_ "ReadFile" "r" (w2 u)))
      , w1 (by_ "ReadFile" "a" (.withRes (some "r") (.fn m) arg (w2 u))) ]

/-- An identity (spec#37) given by name again (spec#74), around the providers of Clock. -/
def genRound : List Expr :=
  Rule8.clocks.flatMap fun outer => Rule8.aroundC.flatMap fun k1 =>
    Rule8.clocks.flatMap fun inner => Rule8.aroundC.flatMap fun k2 =>
      [ outer (k1 (Rule8.bind "c" "Clock" (inner (by_ "Clock" "c" (k2 now)))))
      , outer (k1 (Rule8.bind "c" "Clock" (inner (k2 (by_ "Clock" "c" now)))))
      , outer (k1 (Rule8.bind "c" "Clock"
          (inner (k2 (.lam "p1" .int (by_ "Clock" "c" now)))))) ]

#eval stats genBy
#eval stats genRound

#guard genBy.all holds
#guard genRound.all holds

end Emela.Rule10
