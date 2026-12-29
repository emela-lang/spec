import Emela.Rule8

/-!
# Failure and release (emela-lang/spec#111)

Code can fail (`fail`), and an `escape` takes the failure. The model has one failure, without a
value, and does not say statically which code can fail: what is tested and proved is what happens
to resources when code fails.

- When the body of a with fails, the resource is released all the same: its release block runs,
  then the resources of the withs around its `provide` are released. The with fails.
- When a dyn handler fails before its `provide`, nothing is provided: the body of the with does
  not run, no release block of that `provide` runs, and what the dyn handler had acquired is
  released. The with fails.
- When a release block fails, the rest is released all the same, and the with fails.

The property of `Sample.holds` is asked of every run that ends, with a value or with a failure.
-/

namespace Emela.Rule9
open Sample

def withR (m : Name) (arg body : Expr) : Expr := .withRes (some "r") (.fn m) arg body
def oops : Expr := .fail "Boom" .int
def readR : Expr := read (.var "r") (.int 1)

/-! ## The body fails -/

-- The release block runs: `stream` reads `a` in it.
#guard failed (Rule7.stream (.var "a") oops) == some true
#guard events (Rule7.stream (.var "a") oops) == some [.res 0 "read"]

-- What follows a failure does not run.
#guard events (.let_ "x" oops now) == some []
#guard failed (.let_ "x" oops now) == some true

-- An escape takes the failure. The resource was released before the arm runs.
#guard failed (.escape none (Rule7.stream (.var "a") oops) now) == some false
#guard events (.escape none (Rule7.stream (.var "a") oops) now)
  == some [.res 0 "read", .eff "Clock" "now"]

-- An operation fails: the call fails, and the resource is released.
#guard failed (withR "flaky" (.int 0) readR) == some true
#guard events (withR "flaky" (.int 0) readR) == some [.eff "Log" "info"]
#guard hasR (withR "flaky" (.int 0) readR) [.eff "Log"]
-- The operation ends with a defect, which no escape takes (`[error.defect]`).
#guard failed (withR "flaky" (.int 0) (.escape none readR (.int 7))) == some true

-- Two resources: both are released, the inner one first.
#guard events (withR "flaky" (.int 0) (Rule7.stream (.var "a") readR))
  == some [.res 0 "read", .eff "Log" "info"]

/-! ## The dyn handler fails before its `provide` -/

-- Nothing is provided and the body does not run. What the dyn handler had acquired is released:
-- `buffer` reads `a` in its release.
#guard failed (withR "broken" (.var "a") now) == some true
#guard events (withR "broken" (.var "a") now) == some [.res 0 "read"]

-- The release block of the `provide` that was not reached does not run (it would log).
#guard events (withR "halfway" (.var "a") now) == some [.res 0 "read"]
#guard hasR (withR "halfway" (.var "a") now) [ra, .eff "Clock", .eff "Log"]

-- A dyn handler that it opens in its setup fails: both it and the one it opened release what
-- they had acquired, the inner one first.
#guard failed (withR "twice" (.var "a") now) == some true
#guard events (withR "twice" (.var "a") now)
  == some [.eff "Clock" "now", .res 0 "read", .res 0 "read"]

-- The argument fails: nothing is acquired.
#guard events (withR "buffer" (.let_ "z" oops (.var "a")) now) == some []
#guard failed (withR "buffer" (.let_ "z" oops (.var "a")) now) == some true

/-! ## A release block fails -/

-- The body gave a value, and the with fails all the same. This is what E4007 excludes: with a
-- release that can fail, a with fails although nothing in its body can.
#guard failed (withR "badClose" (.int 0) (.int 1)) == some true

-- The rest is released all the same: `stream` reads `a` in its release.
#guard events (Rule7.stream (.var "a") (withR "badClose" (.int 0) (.int 1)))
  == some [.res 0 "read"]
#guard events (withR "badClose" (.int 0) (Rule7.stream (.var "a") (.int 1)))
  == some [.res 0 "read"]

-- A release block fails in a resource that holds another: the other is released all the same.
#guard failed (withR "badInner" (.var "a") (.int 1)) == some true
#guard events (withR "badInner" (.var "a") (.int 1)) == some [.res 0 "read"]

-- What the arm of an escape uses is in R.
#guard hasR (.escape none oops now) [.eff "Clock"]
#guard events (.escape none oops now) == some [.eff "Clock" "now"]

-- The body failed and the release failed: one failure.
#guard failed (withR "badClose" (.int 0) oops) == some true

/-! ## Every small program around them -/

/-- A resource that implements ReadFile, by the dyn handler that makes it and its argument. -/
def makers : List (Name × Expr) :=
  [ ("buffer", .var "a"), ("flaky", .int 0), ("badClose", .int 0), ("broken", .var "a"),
    ("halfway", .var "a"), ("twice", .var "a"), ("cell", .int 5), ("cell", oops),
    ("badInner", .var "a"), ("either", .int 0), ("either", .int 3), ("timed", .int 0) ]

/-- What a body does with the file `x`, where code fails. -/
def usesF (x : Name) : List Expr :=
  [ read (.var x) (.int 0)
  , oops
  , .let_ "q" (read (.var x) (.int 0)) oops
  , .let_ "q" oops (read (.var x) (.int 0))
  , .escape none (read (.var x) (.int 0)) (.int 5)
  , .escape none oops (read (.var x) (.int 0))
  , .lam "p1" .int (.let_ "q" oops (read (.var x) (.var "p1")))
  , .escape none oops now
  , .var x ]

def wraps : List (Expr → Expr) :=
  [ id
  , fun e => .escape none (.let_ "w" e (.int 0)) (.int 1)
  , fun e => .let_ "w" e oops
  , fun e => .app e (.int 0) ]

/-- One resource, held as a value or given by name. -/
def genOne : List Expr :=
  makers.flatMap fun (m, arg) => wraps.flatMap fun w1 => wraps.flatMap fun w2 =>
    (usesF "r").map (fun u => w1 (.withRes (some "r") (.fn m) arg (w2 u))) ++
    [ w1 (.withRes none (.fn m) arg (w2 (.effOp "ReadFile" "read" (.int 0))))
    , w1 (.withRes none (.fn m) arg (w2 (.let_ "q" (.effOp "ReadFile" "read" (.int 0)) oops))) ]

/-- Two resources, one inside the other. -/
def genTwo : List Expr :=
  makers.flatMap fun (m1, a1) => makers.flatMap fun (m2, a2) => wraps.flatMap fun w1 =>
    wraps.flatMap fun w2 => (usesF "r" ++ usesF "q").map fun u =>
      w1 (.withRes (some "r") (.fn m1) a1 (.withRes (some "q") (.fn m2) a2 (w2 u)))

/-- A resource with members, `self` and a static handler member, where code fails. -/
def genDir : List Expr :=
  [Rule7.dir, Rule7.vault].flatMap fun mk => wraps.flatMap fun w1 => wraps.flatMap fun w2 =>
    (usesF "f").flatMap fun u =>
      [ w1 (mk (Rule7.openOf (w2 u)))
      , w1 (mk (Rule7.readOnly (w2 u)))
      , w1 (mk (.let_ "z" (Rule7.count (.int 0)) (Rule7.openOf (w2 u)))) ]

#eval stats genOne
#eval stats genTwo
#eval stats genDir
#eval ((genOne ++ genTwo ++ genDir).filter checks |>.filter (fun e => failed e == some true)).length

#guard genOne.all holds
#guard genTwo.all holds
#guard genDir.all holds

end Emela.Rule9
