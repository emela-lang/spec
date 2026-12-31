import Emela.Tail.Stack

/-!
# Tail calls: what the invariant gives

For the calls that `mark` lets jump, which are the self calls in tail position
(`jump_iff_tail`):

- `reenter` (`tail_call_depth`): when the call runs the body again, the stack is the one with which the
  function was entered
- `depth_bound`: the stack has at most `M` frames for each activation that waits, and one more
  for the activation that runs; `M` is a number that the text of the program gives
- `only_tail_bound`: when a function makes no other call, its stack has at most `M` frames,
  however often it repeats
- `frame_stays`: the frame of an escape or a with is on the stack for as long as its target or
  body runs, a call in it included
-/

namespace Emela.Tail

/-! ## Programs whose calls are marked satisfy the invariant -/

mutual
def sizeE : Expr → Nat
  | .int _ | .var _ | .useE _ => 1
  | .un _ a => sizeE a + 1
  | .bin _ a b => sizeE a + sizeE b + 1
  | .letE _ s b => sizeE s + sizeE b + 1
  | .mtch s as => sizeE s + sizeA as + 1
  | .call _ _ a => sizeE a + 1
  | .esc t as => sizeE t + sizeA as + 1
  | .wth _ _ _ a _ o r b => sizeE a + sizeE o + sizeE r + sizeE b + 1
  | .lam _ b => sizeE b + 1
  | .fnE _ _ b r => sizeE b + sizeE r + 1
  | .loopE _ _ i b => sizeE i + sizeE b + 1
def sizeA : Arms → Nat
  | .nil => 1
  | .cons _ _ g b r => sizeE g + sizeE b + sizeA r + 1
end

mutual
theorem ht_mark (π : Policy) : ∀ e cur t, ht (mark π cur t e) ≤ sizeE e
  | .int _, _, _ | .var _, _, _ | .useE _, _, _ | .lam _ _, _, _ => by simp [mark, ht]
  | .un _ a, cur, _ => by have := ht_mark π a cur false; simp only [mark, ht, sizeE]; omega
  | .bin _ a b, cur, _ => by
    have := ht_mark π a cur false; have := ht_mark π b cur false
    simp only [mark, ht, sizeE]; omega
  | .letE x a b, cur, t => by
    have := ht_mark π a cur false; have := ht_mark π b (hide cur x) t
    simp only [mark, ht, sizeE]; omega
  | .mtch a as, cur, t => by
    have := ht_mark π a cur false; have := ht_markA π as cur t
    simp only [mark, ht, sizeE]; omega
  | .call _ _ a, cur, _ => by have := ht_mark π a cur false; simp only [mark, ht, sizeE]; omega
  | .esc a as, cur, t => by
    have := ht_mark π a cur false; have := ht_markA π as cur t
    simp only [mark, ht, sizeE]; omega
  | .wth hr _ _ a _ _ r b, cur, t => by
    have := ht_mark π a cur false; have := ht_mark π r none false
    have := ht_mark π b cur (t && π.elide && !hr)
    simp only [mark, ht, sizeE]; omega
  | .fnE f _ _ r, cur, t => by
    have := ht_mark π r (hide cur f) t; simp only [mark, ht, sizeE]; omega
  | .loopE _ _ a _, cur, _ => by have := ht_mark π a cur false; simp only [mark, ht, sizeE]; omega
theorem ht_markA (π : Policy) : ∀ as cur t, htA (markA π cur t as) ≤ sizeA as
  | .nil, _, _ => by simp [markA, htA]
  | .cons _ x g b r, cur, t => by
    have := ht_mark π g (hide cur x) false; have := ht_mark π b (hide cur x) t
    have := ht_markA π r cur t
    simp only [markA, htA, sizeA]; omega
end

/-- The limits for programs marked with `π`. -/
def Policy.lim (π : Policy) (M : Nat) : Lim := ⟨π.elide, M, false⟩

mutual
theorem ok_mark (π : Policy) (M : Nat) : ∀ e cur t, sizeE e ≤ M → okE (π.lim M) t (mark π cur t e)
  | .int _, _, _, _ | .var _, _, _, _ | .useE _, _, _, _ => by simp [mark, okE]
  | .un _ a, cur, _, h => by
    simp only [sizeE] at h; simp only [mark, okE]; exact ok_mark π M a cur false (by omega)
  | .bin _ a b, cur, _, h => by
    simp only [sizeE] at h; simp only [mark, okE]
    exact ⟨ok_mark π M a cur false (by omega), ok_mark π M b cur false (by omega)⟩
  | .letE x a b, cur, t, h => by
    simp only [sizeE] at h; simp only [mark, okE]
    exact ⟨ok_mark π M a cur false (by omega), ok_mark π M b (hide cur x) t (by omega)⟩
  | .mtch a as, cur, t, h => by
    simp only [sizeE] at h; simp only [mark, okE]
    exact ⟨ok_mark π M a cur false (by omega), ok_markA π M as cur t (by omega)⟩
  | .call _ _ a, cur, t, h => by
    simp only [sizeE] at h; simp only [mark, okE]
    exact ⟨by cases t <;> simp, by simp [Policy.lim], ok_mark π M a cur false (by omega)⟩
  | .esc a as, cur, t, h => by
    simp only [sizeE] at h; simp only [mark, okE]
    exact ⟨ok_mark π M a cur false (by omega), ok_markA π M as cur t (by omega)⟩
  | .wth hr _ _ a x o r b, cur, t, h => by
    simp only [sizeE] at h; simp only [mark, okE]
    exact ⟨ok_mark π M a cur false (by omega),
      ⟨ok_mark π M o _ true (by omega), Nat.le_trans (ht_mark π o _ true) (by simp only [Policy.lim]; omega)⟩,
      ok_mark π M r none false (by omega), ok_mark π M b cur _ (by omega)⟩
  | .lam _ b, _, _, h => by
    simp only [sizeE] at h; simp only [mark, okE]
    exact ⟨ok_mark π M b none true (by omega),
      Nat.le_trans (ht_mark π b _ true) (by simp only [Policy.lim]; omega)⟩
  | .fnE f x b r, cur, t, h => by
    simp only [sizeE] at h; simp only [mark, okE]
    exact ⟨⟨ok_mark π M b _ true (by omega),
      Nat.le_trans (ht_mark π b _ true) (by simp only [Policy.lim]; omega)⟩,
      ok_mark π M r _ t (by omega)⟩
  | .loopE f x a b, cur, _, h => by
    simp only [sizeE] at h; simp only [mark, okE]
    exact ⟨rfl, ok_mark π M a cur false (by omega), ok_mark π M b _ true (by omega),
      Nat.le_trans (ht_mark π b _ true) (by simp only [Policy.lim]; omega)⟩
theorem ok_markA (π : Policy) (M : Nat) : ∀ as cur t, sizeA as ≤ M →
    okA (π.lim M) t (markA π cur t as)
  | .nil, _, _, _ => by simp [markA, okA]
  | .cons _ x g b r, cur, t, h => by
    simp only [sizeA] at h; simp only [markA, okA]
    exact ⟨ok_mark π M g _ false (by omega), ok_mark π M b _ t (by omega),
      ok_markA π M r cur t (by omega)⟩
end

/-- The size of the text of a program. -/
def sizeP : Prog → Nat
  | [] => 0
  | (_, d) :: P => sizeE d.body + sizeP P

theorem ok_markProg (π : Policy) : ∀ P M, sizeP P ≤ M → PrOk (π.lim M) (markProg π P)
  | [], _, _ => by intro f d h; simp [markProg, findFn] at h
  | (g, d') :: P, M, h => by
    intro f d hf
    simp only [sizeP] at h
    simp only [markProg, List.map_cons, findFn] at hf
    split at hf
    · cases hf
      exact ⟨ok_mark π M _ _ true (by omega), Nat.le_trans (ht_mark π _ _ true) (by simp only [Policy.lim]; omega)⟩
    · exact ok_markProg π P M (by omega) f d hf

/-- The machine that goes with a policy: a with without a release has no frame exactly when its
body is taken for a tail position. -/
def Policy.cfg (π : Policy) : Cfg := ⟨true, !π.elide⟩

/-- The size of the program bounds the frames of an activation. -/
theorem marked_ok (π : Policy) (P : Prog) (e : Expr) (n : Nat) :
    SOk (π.lim (sizeP P + sizeE e))
      (run π.cfg (markProg π P) n (start (mark π none true e))) := by
  refine run_ok rfl (by simp [Policy.lim, Policy.cfg]) (ok_markProg π P _ (by omega)) n ?_
  exact ⟨⟨ok_mark π _ e none true (by omega), by
    have := ht_mark π e none true
    show _ + 0 ≤ _
    simp only [Policy.lim]; omega, trivial, trivial⟩, trivial⟩

/-! ## The depth -/

theorem depth_le {L} : ∀ {k}, KOk L k → k.length ≤ rets k * (L.M + 1) + seg k
  | [], _ => Nat.zero_le _
  | F :: k, h => by
    have ih := depth_le h.2.2
    have hs : seg k ≤ L.M := by
      cases k with
      | nil => exact Nat.zero_le _
      | cons G k => exact h.2.2.2.1
    cases F <;> simp only [List.length_cons, rets, seg, Nat.add_mul] at ih ⊢ <;> omega

theorem seg_le {L} : ∀ {k}, KOk L k → seg k ≤ L.M
  | [], _ => Nat.zero_le _
  | _ :: _, h => h.2.1

/-- The stack has at most `M` frames in each activation: `M` for the one that runs, and `M` and
its `retF` for each that waits. The number of self calls in tail position is not in the bound. -/
theorem depth_bound (π : Policy) (P : Prog) (e : Expr) (n : Nat) :
    let M := sizeP P + sizeE e
    let s := run π.cfg (markProg π P) n (start (mark π none true e))
    s.k.length ≤ rets s.k * (M + 1) + M := by
  intro M s
  have h := (marked_ok π P e n).2
  exact Nat.le_trans (depth_le h) (Nat.add_le_add_left (seg_le h) _)

theorem seg_append_zero : ∀ {top base : List Frame}, seg (top ++ base) = 0 → rets top = 0 →
    top = []
  | [], _, _, _ => rfl
  | F :: k, base, h, hr => by cases F <;> simp [seg, rets] at h hr

/-- A function was entered with the stack `base`, and is still running: no activation that it
started waits (`rets top = 0`). When a call in it jumps, nothing is left above `base`, so the body
runs again with the stack with which the function was entered. -/
theorem tail_call_depth {L c P v m f H top base o} (h : SOk L ⟨.ret v, .callF m f H :: (top ++ base), o⟩)
    (hj : jumps m f = true) (hr : rets top = 0) :
    top = [] ∧ (step c P ⟨.ret v, .callF m f H :: (top ++ base), o⟩).k = base := by
  have h0 : seg (top ++ base) = 0 := h.2.1.1.resolve_left (by rintro rfl; simp [jumps] at hj)
  have := seg_append_zero h0 hr
  subst this
  exact ⟨rfl, by simp [step, retStep, hj]⟩

/-! ## A function that makes no other call -/

theorem rets_step {L c P s} (hL : L.only = true) (h : SOk L s) : rets (step c P s).k ≤ rets s.k := by
  obtain ⟨ctl, k, out⟩ := s
  obtain ⟨h1, h2⟩ := h
  cases ctl with
  | ev e ρ H =>
    cases e <;> simp only [step, evStep, rets] <;> first | exact Nat.le_refl _ | (split <;> simp [rets])
  | sel i v as ρ H =>
    cases as <;> simp only [step, selStep] <;> first | exact Nat.le_refl _ | (split <;> simp [rets])
  | ret v =>
    cases k with
    | nil => exact Nat.le_refl _
    | cons F k =>
      cases F with
      | callF m f H =>
        obtain rfl := h2.1.2.1 hL
        simp [step, retStep, jumps, rets]
      | loopF f x b ρ H => have := h2.1.1; simp [hL] at this
      | argF hr eff s x op rel body ρ H =>
        cases hr <;> simp only [step, retStep] <;> cases c.withFrame <;> simp [rets]
      | guardF i w b ρ' r ρ H => simp only [step, retStep]; split <;> simp [rets]
      | aftF p => cases p <;> simp [step, retStep, rets]
      | _ => simp [step, retStep, rets]
  | thr d v =>
    cases k with
    | nil => exact Nat.le_refl _
    | cons F k =>
      cases F with
      | aftF p =>
        cases p with
        | ret _ => simp [step, thrStep, rets]
        | thr d' _ => cases d' <;> simp [step, thrStep, rets]
      | escF as ρ H => cases d <;> simp [step, thrStep, rets]
      | _ => simp [step, thrStep, rets]

theorem rets_run {L c P} (hc : c.retFrame = true) (he : L.elide = !c.withFrame) (hP : PrOk L P)
    (hL : L.only = true) : ∀ n {s}, SOk L s → rets (run c P n s).k ≤ rets s.k
  | 0, _, _ => Nat.le_refl _
  | n + 1, _, h =>
    Nat.le_trans (rets_run hc he hP hL n (step_ok hc he hP h)) (rets_step hL h)

/-- The body of a function (or of a loop expression) whose every call is a self call in tail
position (`only`): however many times it runs, the stack never has more than `M` frames. -/
theorem only_tail_bound {c P M} (hc : c.retFrame = true)
    (hP : PrOk ⟨!c.withFrame, M, true⟩ P) {b ρ H o}
    (h : SOk ⟨!c.withFrame, M, true⟩ ⟨.ev b ρ H, [], o⟩) (n : Nat) :
    (run c P n ⟨.ev b ρ H, [], o⟩).k.length ≤ M := by
  have h1 := (run_ok hc rfl hP n h).2
  have h2 := rets_run hc rfl hP rfl n h
  have h3 := depth_le h1
  have h4 := seg_le h1
  have h0 : rets (run c P n ⟨.ev b ρ H, [], o⟩).k = 0 := Nat.le_zero.1 h2
  rw [h0, Nat.zero_mul, Nat.zero_add] at h3
  exact Nat.le_trans h3 h4

/-! ## The frame of an escape or a with stays -/

/-- What was on the stack stays there until the expression above it has ended. -/
def Left (base : List Frame) (s : State) : Prop :=
  s.k = base ∧ ((∃ v, s.ctl = .ret v) ∨ ∃ d v, s.ctl = .thr d v)

theorem suffix_step {c P s base} (h : base <:+ s.k) (hl : ¬ Left base s) :
    base <:+ (step c P s).k := by
  obtain ⟨ctl, k, out⟩ := s
  have up : ∀ F, base <:+ F :: k := fun F => List.IsSuffix.trans h (List.suffix_cons F k)
  cases ctl with
  | ev e ρ H =>
    cases e <;> simp only [step, evStep] <;> first
      | exact h | exact up _ | (split <;> first | exact h | exact up _)
  | sel i v as ρ H =>
    cases as <;> simp only [step, selStep] <;> first
      | exact h | (split <;> first | exact h | exact up _)
  | ret v =>
    cases k with
    | nil => exact h
    | cons F k =>
      have h' : base <:+ k := by
        rcases List.suffix_cons_iff.1 h with rfl | h'
        · exact absurd ⟨rfl, .inl ⟨v, rfl⟩⟩ hl
        · exact h'
      have up' : ∀ F, base <:+ F :: k := fun F => List.IsSuffix.trans h' (List.suffix_cons F k)
      have upr : base <:+ pushRet c k := by unfold pushRet; split <;> first | exact h' | exact up' _
      cases F <;> simp only [step, retStep] <;> first
        | exact h' | exact up' _ | exact upr
        | (split <;> first
            | exact h' | exact up' _ | exact upr | (split <;> first | exact h' | exact up' _))
        | (rename_i p; cases p <;> exact h')
  | thr d v =>
    cases k with
    | nil => exact h
    | cons F k =>
      have h' : base <:+ k := by
        rcases List.suffix_cons_iff.1 h with rfl | h'
        · exact absurd ⟨rfl, .inr ⟨d, v, rfl⟩⟩ hl
        · exact h'
      have up' : ∀ F, base <:+ F :: k := fun F => List.IsSuffix.trans h' (List.suffix_cons F k)
      cases F with
      | aftF p =>
        cases p with
        | ret _ => exact h'
        | thr d' _ => cases d' <;> exact h'
      | escF as ρ H => cases d <;> exact h'
      | relF rel ρ H => exact up' _
      | _ => exact h'

theorem suffix_run {c P base} : ∀ n {s}, base <:+ s.k →
    (∀ m, m < n → ¬ Left base (run c P m s)) → base <:+ (run c P n s).k
  | 0, _, h, _ => h
  | n + 1, _, h, hl =>
    suffix_run n (suffix_step h (hl 0 (Nat.succ_pos _)))
      (fun m hm => hl (m + 1) (Nat.succ_lt_succ hm))

/-- While the target of an escape runs, the frame of the escape is on the stack: whatever the
target calls is run on a stack that is deeper than the one of the escape. -/
theorem frame_stays {c P F k} {e ρ H o} (n : Nat)
    (hl : ∀ m, m < n → ¬ Left (F :: k) (run c P m ⟨.ev e ρ H, F :: k, o⟩)) :
    k.length < (run c P n ⟨.ev e ρ H, F :: k, o⟩).k.length := by
  have := (suffix_run n (List.suffix_refl _) hl : F :: k <:+ _).length_le
  simpa [Nat.succ_le_iff] using this

theorem rets_append : ∀ (t b : List Frame), rets (t ++ b) = rets t + rets b
  | [], b => by simp [rets]
  | F :: t, b => by cases F <;> simp only [List.cons_append, rets, rets_append t b] <;> omega

/-- The first claim of `[fn.loop]`. A function is entered: its body is about to run on the stack
`base`, which is empty or ends an activation (`seg base = 0`). It has not returned, and a call in
it jumps, at a moment when no activation that it started waits. Then the body that runs next runs
on `base` again, however long the function has run. -/
theorem reenter {L c P} (hc : c.retFrame = true) (he : L.elide = !c.withFrame) (hP : PrOk L P)
    {body ρ H base o} (h : SOk L ⟨.ev body ρ H, base, o⟩) (hb : seg base = 0) (n : Nat)
    (hl : ∀ m, m < n → ¬ Left base (run c P m ⟨.ev body ρ H, base, o⟩)) {v m f H' k o'}
    (hs : run c P n ⟨.ev body ρ H, base, o⟩ = ⟨.ret v, .callF m f H' :: k, o'⟩)
    (hj : jumps m f = true) (hr : rets k = rets base) :
    (step c P (run c P n ⟨.ev body ρ H, base, o⟩)).k = base := by
  have hok := run_ok hc he hP n h
  have hsuf := suffix_run n (List.suffix_refl base) hl
  rw [hs] at hok hsuf ⊢
  rcases List.suffix_cons_iff.1 hsuf with rfl | ⟨t, rfl⟩
  · simp [seg] at hb
  · rw [rets_append] at hr
    exact (tail_call_depth hok hj (by omega)).2

/-- An escape puts its frame under its target, and a with whose handler has a release under its
body. So does a with without one, on the machine of the specification. -/
theorem esc_pushes {c P t as ρ H k o} :
    step c P ⟨.ev (.esc t as) ρ H, k, o⟩ = ⟨.ev t ρ H, .escF as ρ H :: k, o⟩ := rfl

theorem with_pushes {c P hr eff s x op rel body ρ H v k o} (h : hr = true ∨ c.withFrame = true) :
    ∃ F H', step c P ⟨.ret v, .argF hr eff s x op rel body ρ H :: k, o⟩
      = ⟨.ev body ρ H', F :: k, o⟩ := by
  cases hr
  · simp only [Bool.false_eq_true, false_or] at h
    exact ⟨.withF, _, by simp [step, retStep, h]; rfl⟩
  · exact ⟨.relF rel (.cons s v ρ) H, _, by simp [step, retStep]; rfl⟩

end Emela.Tail
