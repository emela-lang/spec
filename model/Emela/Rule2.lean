import Emela.Sample

/-!
# Rule 2: a with of an effect takes the name out, and puts in what the handler requires

What is tested, with the property of `Sample.holds`: a program that checks runs to the end, and
every operation that no handler answered is in its R. So a program whose R has only what the entry
gives never calls an operation that nobody answers.
-/

namespace Emela.Rule2
open Sample

def withs (hs : List Name) (e : Expr) : Expr := hs.foldr withEff e

/-! ## Examples -/

-- A handler that answers on the spot: nothing is left.
#guard hasR (withs ["Fixed"] now) []
#guard events (withs ["Fixed"] now) == some []

-- Stamped requires Clock: Log goes, Clock comes.
#guard hasR (withs ["Stamped"] (info (.int 1))) [.eff "Clock"]
#guard events (withs ["Stamped"] (info (.int 1))) == some [.eff "Clock" "now"]

-- A handler outside gives what a handler inside requires.
#guard hasR (withs ["Fixed", "Stamped"] (info (.int 1))) []
#guard events (withs ["Fixed", "Stamped"] (info (.int 1))) == some []

-- So does a handler inside, when the operation is called inside it: the operation of Stamped runs
-- with the providers of the place that called it (spec#111). The checker does not see this, and
-- keeps Clock in R: what Stamped requires is counted where Stamped is opened.
#guard hasR (withs ["Stamped", "Fixed"] (info (.int 1))) [.eff "Clock"]
#guard events (withs ["Stamped", "Fixed"] (info (.int 1))) == some []

-- A handler that uses its own effect by name answers itself, and the run does not end.
#guard hasR (withs ["Loud"] now) [.eff "Clock", .eff "Log"]
#guard runsOut (withs ["Loud"] now)
#guard runsOut (withs ["Fixed", "Loud"] now)
-- Unless another provider of that effect is opened inside it.
#guard events (withs ["Loud", "Fixed"] now) == some []

-- A with of an effect that the body does not use still requires what its handler requires.
#guard hasR (withs ["Stamped"] (.int 1)) [.eff "Clock"]

-- A handler does not travel with a function: the place that calls gives the effects.
-- `(with Fixed { |n: Int| Clock.now() })(0)`
#guard hasR (.app (withs ["Fixed"] (.lam "n" .int now)) (.int 0)) [.eff "Clock"]
#guard events (.app (withs ["Fixed"] (.lam "n" .int now)) (.int 0)) == some [.eff "Clock" "now"]
-- `f = |n: Int| Clock.now(); with Fixed { f(0) }`
#guard hasR (.let_ "f" (.lam "n" .int now) (withs ["Fixed"] (.app (.var "f") (.int 0)))) []

/-! ## Every nesting of handlers -/

def handlers : List Name := ["Fixed", "Stamped", "Loud"]

/-- Every list of handlers of length exactly `n`. -/
def nest : Nat → List (List Name)
  | 0 => [[]]
  | n + 1 => (nest n).flatMap fun hs => handlers.map (· :: hs)

def upTo (n : Nat) : List (List Name) := (List.range (n + 1)).flatMap nest

def bodies : List Expr :=
  [now, info (.int 0), seq "s" now (info (.int 0)), seq "s" (info (.int 0)) now, .int 1]

def gen : List Expr :=
  -- A body under up to four handlers.
  let plain := (upTo 4).flatMap fun hs => bodies.map (withs hs)
  -- A function made under some handlers and called under others.
  let moved := (upTo 2).flatMap fun outer => (upTo 2).flatMap fun inner => bodies.map fun b =>
    withs outer (.app (withs inner (.lam "p1" .int b)) (.int 0))
  -- A function made outside and called under handlers.
  let kept := (upTo 3).flatMap fun hs => bodies.map fun b =>
    .let_ "f" (.lam "p1" .int b) (withs hs (.app (.var "f") (.int 0)))
  plain ++ moved ++ kept

#eval stats gen

#guard gen.all holds

end Emela.Rule2
