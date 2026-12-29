import Emela.Tail.Position

/-!
# Tail calls: what the tests use
-/

namespace Emela.Tail.Tests

def n : Expr := .var "n"
def n1 : Expr := .bin .sub n (.int 1)
def isZero : Expr := .bin .eq n (.int 0)
def quiet (body : Expr) : Expr := .wth false "Q" "s" (.int 0) "x" (.var "x") (.int 0) body
/-- Its release writes 9. -/
def loud (body : Expr) : Expr := .wth true "Q" "s" (.int 0) "x" (.var "x") (.un .emit (.int 9)) body
def onStop (t b : Expr) : Expr := .esc t (arm (.con cStop) "e" b .nil)

/-- `fn f(n) { if n == 0 { 0 } else { b } }` -/
def rec0 (b : Expr) : Fn := ⟨"n", ifE isZero (.int 0) b⟩
def prog (π : Policy) (d : Fn) : Prog := markProg π [("f", d)]
def runF (c : Cfg) (π : Policy) (d : Fn) (k : Int) : Option Report :=
  report c (prog π d) (app "f" (.int k))
def depthOf (c : Cfg) (π : Policy) (d : Fn) (k : Int) : Option Nat := (runF c π d k).map (·.depth)
/-- The stack is as deep after 40 calls as after 20. -/
def flat (c : Cfg) (π : Policy) (d : Fn) : Bool :=
  (depthOf c π d 20).isSome && depthOf c π d 20 == depthOf c π d 40
/-- Every call leaves at least one frame. -/
def grows (c : Cfg) (π : Policy) (d : Fn) : Bool :=
  match depthOf c π d 20, depthOf c π d 40 with
  | some a, some b => a + 20 ≤ b
  | _, _ => false
def means (r : Option Report) : Option (Ctl × List Val) := r.map fun r => (r.ctl, r.out)
/-- What each self call of the fn is. -/
def kinds (d : Fn) : List Cls := (selfCalls "f" d.param d.body).map (·.2)

def self1 : Expr := app "f" n1

/-- What the self calls of `fn f(n) { e }` are. -/
def k (e : Expr) : List Cls := kinds ⟨"n", e⟩
def isLint : Cls → Bool
  | .lint _ => true
  | _ => false
/-- In `fn f(n) { e }`, a self call jumps when the table says that it is a tail call, and no other
does. -/
def marksTail (e : Expr) : Bool :=
  (selfCalls "f" "n" e).all fun (p, c) =>
    match subE (markFn {} "f" ⟨"n", e⟩).body p with
    | some (.call m _ _) => (m == .jump) == (c == .tail)
    | _ => false

end Emela.Tail.Tests
