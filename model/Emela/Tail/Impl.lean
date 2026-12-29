import Emela.Tail.Depth
import Emela.Tail.Same
import Emela.Tail.Sample

/-!
# Tail calls: functions of an impl and operations of a handler (emela-lang/spec#133)

`[fn.loop]` does not say whether the guarantee covers a function of an impl, or an operation of a
handler, that calls what it implements. This file does not decide it. It says what holds for each
choice. A choice is a `Policy`: it says which calls in tail position jump.

What holds for every choice is proved elsewhere, for any policy: a call that jumps leaves nothing
on the stack (`tail_call_depth`, `depth_bound`), and the choice does not change what a program
does (`mark_same`). What is left is which recursions stay flat, below.

A function of an impl is a top-level fn whose name stands for the type and the trait. A dictionary
is that function as a value, passed as an argument.
-/

namespace Emela.Tail.Impl
open Tests

def flatOn (P : Prog) (e : Int → Expr) : Bool :=
  let d := fun k => (report .spec P (e k)).map (·.depth)
  (d 20).isSome && d 20 == d 40
def growsOn (P : Prog) (e : Int → Expr) : Bool :=
  match (report .spec P (e 20)).map (·.depth), (report .spec P (e 40)).map (·.depth) with
  | some a, some b => a + 20 ≤ b
  | _, _ => false
/-- `mark` with a policy for each function. -/
def markEach (π : Name → Policy) (P : Prog) : Prog := P.map fun (f, d) => (f, markFn (π f) f d)

/-! ## 1. The call is known to be to the same impl

    impl Node: Walk { fn walk(self, n) { if n == 0 { 0 } else { self.walk(n - 1) } } }

The callee is known when the program is compiled, as that of a top-level fn is. -/

def node : Prog := [("Node.walk", ⟨"n", ifE isZero (.int 0) (app "Node.walk" n1)⟩)]
def callNode (k : Int) : Expr := app "Node.walk" (.int k)

-- Covered: flat. Not covered: it grows, as #133 reports for JS.
#guard flatOn (markProg {} node) callNode
#guard growsOn node callNode

/-- Covered: at most 2 frames, for every `n` and every number of steps. -/
theorem node_bound (k : Int) (H : HEnv) (hH : HOk ⟨false, 2, true⟩ H) (o) (m : Nat) :
    (run .spec (markProg {} node) m
      ⟨.ev (markFn {} "Node.walk" ⟨"n", ifE isZero (.int 0) (app "Node.walk" n1)⟩).body
        (.cons "n" (.int k) .nil) H, [], o⟩).k.length ≤ 2 := by
  refine only_tail_bound (M := 2) rfl ?_ ?_ m
  · intro f d hf
    simp only [markProg, node, List.map_cons, List.map_nil, findFn] at hf
    split at hf
    · cases hf
      simp [markFn, mark, markA, ifE, arm, isZero, n, n1, app, okE, okA, hide, ht, htA]
    · cases hf
  · simp [SOk, CtlOk, KOk, EOk, VOk, seg, markFn, mark, markA, ifE, arm, isZero, n, n1, app, okE,
      okA, hide, ht, htA, hH, Cfg.spec]

/-- An impl with a bound: `impl Box[A: Walk]: Walk`. The dictionary of `A` is an argument, and a
call at `Box[Box[A]]` passes another. The function is the same, and so the stack stays flat. The
dictionaries grow, on the heap. An implementation that makes a copy for each type has no function
that is the same here, so for it the guarantee would have to say "at the same type". -/
def box : Prog :=
  [("Box.walk", ⟨"p", ifE (.bin .eq (.un .snd (.var "p")) (.int 0)) (.int 0)
    (app "Box.walk" (.bin .pair (.un (.con 9) (.un .fst (.var "p")))
      (.bin .sub (.un .snd (.var "p")) (.int 1))))⟩)]
#guard flatOn (markProg {} box) fun k => app "Box.walk" (.bin .pair (.int 0) (.int k))

/-! ## 2. The callee is found in a dictionary

    trait Walk { fn walk[B: Walk](self, other: B, n: Int) -> Int }
    impl Ping: Walk { fn walk(self, other, n) { if n == 0 { 0 } else { other.walk(self, n - 1) } } }
    impl Pong: Walk { .. the same .. }

`other` is a Ping or a Pong, and only the dictionary says which. -/

def viaDict (own : Name) : Fn :=
  ⟨"p", ifE (.bin .eq (.un .snd (.var "p")) (.int 0)) (.int 0)
    (.letE "d" (.un .fst (.var "p"))
      (app "d" (.bin .pair (.var own) (.bin .sub (.un .snd (.var "p")) (.int 1)))))⟩
def ping : Prog := [("Ping.walk", viaDict "Ping.walk"), ("Pong.walk", viaDict "Pong.walk")]
/-- `Ping.walk(Ping, k)` and `Ping.walk(Pong, k)` -/
def pingPing (k : Int) : Expr := app "Ping.walk" (.bin .pair (.var "Ping.walk") (.int k))
def pingPong (k : Int) : Expr := app "Ping.walk" (.bin .pair (.var "Pong.walk") (.int k))

-- Outside the guarantee: both grow, also when the dictionary is that of the same impl.
#guard growsOn (markProg {} ping) pingPing
#guard growsOn (markProg {} ping) pingPong
/-- Covered when the function turns out to be the same at run time: the callee is compared before
the call. -/
def ifSame : Prog := markEach (fun f => { other := .jumpIf f }) ping
#guard flatOn ifSame pingPing
#guard growsOn ifSame pingPong
/-- Covered always. The callee can be any function, so this is the guarantee for every call in
tail position whose callee is a value, and mutual recursion is in it. -/
def allTail : Prog := markProg { other := .jump } ping
#guard flatOn allTail pingPing
#guard flatOn allTail pingPong
-- W3102 looks at names, and sees no self call here.
#guard selfCalls "Ping.walk" "p" (viaDict "Ping.walk").body == []

/-! ## 3. `self.op(..)` in the operation `op` (#118)

    handler Down: Q { fn op(x) { if x == 0 { 0 } else { self.op(x - 1) } } }
-/

def selfOpBody : Expr :=
  ifE (.bin .eq (.var "x") (.int 0)) (.int 0) (app "self" (.bin .sub (.var "x") (.int 1)))
def withQ (op body : Expr) : Expr := .wth false "Q" "s" (.int 0) "x" op (.int 0) body
def askQ (op : Expr) (k : Int) : Expr := withQ op (opE "Q" (.int k))
def markE (π : Policy) (e : Int → Expr) (k : Int) : Expr := mark π none true (e k)

-- Not covered: it grows. Covered: flat.
#guard growsOn [] (markE {} (askQ selfOpBody))
#guard flatOn [] (markE { selfOp := true } (askQ selfOpBody))

/-- The callee is known although a handler is a value: `self` is the operation that runs, with the
same captured variables and the same handlers outside. The handlers of the place of the call
(`H`) are not looked at. -/
theorem self_op_same (P : Prog) (x : Name) (b : Expr) (ρ : Env) (H₀ H : HEnv) (v w : Val) :
    enter P (.cap x b ρ H₀) v H = .ev b (.cons x v (.cons "self" (.cap x b ρ H₀) ρ)) H₀
      ∧ ((x == "self") = false →
        look P (.cons x v (.cons "self" (.cap x b ρ H₀) ρ)) "self" = some (.cap x b ρ H₀))
      ∧ enter P (.cap x b ρ H₀) w H = enter P (.cap x b ρ H₀) w H₀ := by
  refine ⟨rfl, fun h => ?_, rfl⟩
  have : ¬ x = "self" := by simpa using h
  simp [look, Env.find, this]

-- In a with or the target of an escape it is no tail call, as in a function.
#guard growsOn [] (markE { selfOp := true } (askQ
  (ifE (.bin .eq (.var "x") (.int 0)) (.int 0)
    (.wth false "R" "s" (.int 0) "y" (.var "y") (.int 0) (app "self" (.bin .sub (.var "x") (.int 1)))))))
-- `self` in an anonymous function, or in the operation of a handler inside, is not this one:
-- the call there does not jump.
#guard mark { selfOp := true } (some "self") true (.lam "y" (app "self" (.var "y")))
  == .lam "y" (app "self" (.var "y"))

/-- What can be written without #118: the operation passes `self` to a function that calls it.

    fn step(c: use Q, n: Int) { c.op(n - 1) }
    handler Down: Q { fn op(x) { if x == 0 { 0 } else { step(self, x) } } }

This is mutual recursion, and grows also when `self.op` is covered. -/
def stepFn : Prog :=
  [("step", ⟨"p", .letE "c" (.un .fst (.var "p"))
    (app "c" (.bin .sub (.un .snd (.var "p")) (.int 1)))⟩)]
def viaStep : Expr :=
  ifE (.bin .eq (.var "x") (.int 0)) (.int 0) (app "step" (.bin .pair (.var "self") (.var "x")))
#guard growsOn (markProg { selfOp := true } stepFn) (markE { selfOp := true } (askQ viaStep))

/-- An operation that opens its own handler again and calls the effect by name:

    handler Again: Q { fn op(x) { if x == 0 { 0 } else { with Again { Q.op(x - 1) } } } }

It calls another instance of the handler, and does so in the body of a with, so it grows for both
choices. The handler is written in place in the model, as deep as the test needs. -/
def reopen : Nat → Expr
  | 0 => .int 0
  | k + 1 => ifE (.bin .eq (.var "x") (.int 0)) (.int 0)
      (withQ (reopen k) (opE "Q" (.bin .sub (.var "x") (.int 1))))
#guard growsOn [] (markE { selfOp := true } fun k => askQ (reopen 45) k)

/-! ## 4. W3102 for these calls

The help says to write the with outside. For a function of an impl that is not covered, the
recursion that is left still grows. For one that is covered, the help is right. -/

def nodeIn : Expr := ifE isZero (.int 0) (quiet (app "Node.walk" n1))
def nodeOut : Prog :=
  [("Node.walk", ⟨"n", quiet (app "Node.go" n)⟩),
    ("Node.go", ⟨"n", ifE isZero (.int 0) (app "Node.go" n1)⟩)]
-- The table applies as it is to the name of the function of the impl.
#guard (w3102 "Node.walk" "n" nodeIn).length == 1
#guard growsOn nodeOut callNode
#guard flatOn (markProg {} nodeOut) callNode

/-! ## The choices do not change the meaning -/

def ends (P : Prog) (e : Expr) : Option (Ctl × List Val) := means (report .spec P e)
#guard ends ifSame (pingPong 7) == some (.ret (.int 0), [])
#guard ends allTail (pingPong 7) == some (.ret (.int 0), [])
#guard ends (markProg {} ping) (pingPong 7) == some (.ret (.int 0), [])

/-- Any two choices, also one for each function. -/
theorem choice_same (π π' : Name → Policy) (P : Prog) (e : Expr) (r) :
    Ends .spec (markEach π P) e r ↔ Ends .spec (markEach π' P) e r := by
  refine same_meaning ?_ rfl r
  simp [stripP, markEach, markFn, strip_mark, Function.comp_def]

end Emela.Tail.Impl
