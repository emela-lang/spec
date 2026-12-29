import Emela.Tail.Depth
import Emela.Tail.Sample

/-!
# Tail calls: what stays on the stack

For the functions of #121, for every number of calls:

- `count_grows`, `walkR_grows`, `walk_grows`: each call in the target of an escape, or in the body
  of a with, leaves the frame of the escape or the with, and one for the return
- `walk_elided`: on a machine that leaves no frame for a with without a release, and takes its
  body for a tail position, the stack stays as it was. The list of handlers grows by one in each
  call instead

`Turns c P b d e` says: a call of `f` with the body `b` leaves `d` frames and `e` handlers, and
`turns_all` adds them up.
-/

namespace Emela.Tail.Tests

/-- `n == 0` in `fn f(n) { if n == 0 { 0 } else { b } }` takes the other branch. -/
theorem to_else {c P b H k o} (j : Nat) :
    run c P 10 ⟨.ev (ifE isZero (.int 0) b) (.cons "n" (.int (j + 1)) .nil) H, k, o⟩
      = ⟨.ev b (.cons "_" (.int 0) (.cons "n" (.int (j + 1)) .nil)) H, k, o⟩ := by
  have h : ((j : Int) + 1 == 0) = false := by simp; omega
  simp [run, step, evStep, retStep, selStep, ifE, arm, isZero, n, look, Env.find, binop, ofBool,
    Pat.bind, h]

/-- The body `b` of `f` calls `f` once, on a stack with `d` more frames and with `e` more
handlers. -/
def Turns (c : Cfg) (P : Prog) (b : Expr) (d e : Nat) : Prop :=
  ∀ (j : Nat) H k o, ∃ m k' H', k <:+ k' ∧ k'.length = k.length + d ∧ H'.length = H.length + e ∧
    run c P m ⟨.ev b (.cons "n" (.int (j + 1)) .nil) H, k, o⟩
      = ⟨.ev b (.cons "n" (.int j) .nil) H', k', o⟩

theorem run_plus {c P} : ∀ a b s, run c P (a + b) s = run c P b (run c P a s)
  | 0, b, s => by rw [Nat.zero_add]; rfl
  | a + 1, b, s => by rw [Nat.succ_add]; exact run_plus a b _

/-- After `N` calls. -/
theorem turns_all {c P b d e} (ht : Turns c P b d e) : ∀ (N : Nat) H k o, ∃ m k' H',
    k <:+ k' ∧ k'.length = k.length + d * N ∧ H'.length = H.length + e * N ∧
    run c P m ⟨.ev b (.cons "n" (.int N) .nil) H, k, o⟩
      = ⟨.ev b (.cons "n" (.int 0) .nil) H', k', o⟩
  | 0, H, k, _ => ⟨0, k, H, List.suffix_refl _, rfl, rfl, rfl⟩
  | N + 1, H, k, o => by
    obtain ⟨m, k1, H1, s1, l1, h1, r1⟩ := ht N H k o
    obtain ⟨m', k2, H2, s2, l2, h2, r2⟩ := turns_all ht N H1 k1 o
    refine ⟨m + m', k2, H2, s1.trans s2, ?_, ?_, ?_⟩
    · rw [l2, l1, Nat.mul_succ]; omega
    · rw [h2, h1, Nat.mul_succ]; omega
    · rw [run_plus, ← r2, ← r1]; rfl

/-- The body `if n == 0 { 0 } else { b }`, from the two halves of a turn. -/
theorem turns_of {c P b d e} (m : Nat)
    (h : ∀ (j : Nat) H k o, ∃ k' H', k <:+ k' ∧ k'.length = k.length + d
      ∧ H'.length = H.length + e ∧
      run c P m ⟨.ev b (.cons "_" (.int 0) (.cons "n" (.int (j + 1)) .nil)) H, k, o⟩
        = ⟨.ev (ifE isZero (.int 0) b) (.cons "n" (.int j) .nil) H', k', o⟩) :
    Turns c P (ifE isZero (.int 0) b) d e := by
  intro j H k o
  obtain ⟨k', H', a1, a2, a3, a4⟩ := h j H k o
  exact ⟨10 + m, k', H', a1, a2, a3, by rw [run_plus, to_else, a4]⟩

theorem suffix2 (F G : Frame) (k : List Frame) : k <:+ F :: G :: k := ⟨[F, G], rfl⟩

/-- The variables at the call. -/
def ρc (j : Nat) : Env := .cons "_" (.int 0) (.cons "n" (.int (j + 1)) .nil)
/-- The handlers in the body of the with. -/
def Hq (j : Nat) (H : HEnv) : HEnv := .cons "Q" (.cap "x" (.var "x") (.cons "s" (.int 0) (ρc j)) H) H

/-- `count`, without its first line. -/
def countB : Expr := ifE isZero (.int 0) (onStop self1 (.int 0))
def walkB : Expr := ifE isZero (.int 0) (quiet self1)
def walkRB : Expr := ifE isZero (.int 0) (loud self1)
/-- `walk` with its call taken for a tail call. -/
def walkJ : Expr := ifE isZero (.int 0) (quiet (.call .jump "f" n1))

-- They are what `mark` makes of the functions of the tests.
#guard mark {} (some "f") true (rec0 (quiet self1)).body == walkB
#guard mark {} (some "f") true (rec0 (loud self1)).body == walkRB
#guard mark {} (some "f") true countB == countB
#guard mark { elide := true } (some "f") true (rec0 (quiet self1)).body == walkJ

theorem count_grows {P} (hP : findFn P "f" = some ⟨"n", countB⟩) : Turns .spec P countB 2 0 := by
  refine turns_of 8 fun j H k o => ?_
  refine ⟨.retF :: .escF (arm (.con cStop) "e" (.int 0) .nil) (ρc j) H :: k, H, suffix2 _ _ k, rfl, rfl, ?_⟩
  simp [run, step, evStep, retStep, onStop, self1, app, n1, n, look, Env.find, binop, hP, enter,
    jumps, ρc, pushRet, Cfg.spec, countB]

theorem walk_grows {P} (hP : findFn P "f" = some ⟨"n", walkB⟩) : Turns .spec P walkB 2 1 := by
  refine turns_of 10 fun j H k o => ?_
  refine ⟨.retF :: .withF :: k, Hq j H, suffix2 _ _ k, rfl, rfl, ?_⟩
  simp [run, step, evStep, retStep, quiet, self1, app, n1, n, look, Env.find, binop, hP, enter,
    jumps, ρc, Hq, pushRet, Cfg.spec, walkB]

theorem walkR_grows {P} (hP : findFn P "f" = some ⟨"n", walkRB⟩) : Turns .spec P walkRB 2 1 := by
  refine turns_of 10 fun j H k o => ?_
  refine ⟨.retF :: .relF (.un .emit (.int 9)) (.cons "s" (.int 0) (ρc j)) H :: k, Hq j H, suffix2 _ _ k,
    rfl, rfl, ?_⟩
  simp [run, step, evStep, retStep, loud, self1, app, n1, n, look, Env.find, binop, hP, enter,
    jumps, ρc, Hq, pushRet, Cfg.spec, walkRB]

theorem walk_elided {P} (hP : findFn P "f" = some ⟨"n", walkJ⟩) : Turns .elide P walkJ 0 1 := by
  refine turns_of 10 fun j H k o => ?_
  refine ⟨k, Hq j H, List.suffix_refl _, rfl, rfl, ?_⟩
  simp [run, step, evStep, retStep, quiet, n1, n, look, Env.find, binop, hP, enter,
    jumps, ρc, Hq, Cfg.elide, walkJ]

end Emela.Tail.Tests
