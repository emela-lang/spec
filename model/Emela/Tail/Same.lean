import Emela.Tail.Position

/-!
# Tail calls: what does not change the meaning

`same_meaning`: a program ends in the same way, with the same writes in the same order, or never
ends, whatever the modes of its calls are, whether a call that does not jump leaves a frame,
whether a with without a release does, and whether the result of a call is bound to a name before
it is returned.

The proof takes away the frames that do nothing (`retF`, `withF`, and that of `r = e`, then `r`).
What is left is a run of the machine `Cfg.bare`.
-/

namespace Emela.Tail

def isVar (x : Name) : Expr → Bool
  | .var y => y == x
  | _ => false

mutual
/-- Without modes, and with `e` for `r = e`, then `r`. -/
def stripE : Expr → Expr
  | .int n => .int n
  | .var x => .var x
  | .useE e => .useE e
  | .un o a => .un o (stripE a)
  | .bin o a b => .bin o (stripE a) (stripE b)
  | .letE x s b => if isVar x b then stripE s else .letE x (stripE s) (stripE b)
  | .mtch s as => .mtch (stripE s) (stripA as)
  | .call _ f a => .call .push f (stripE a)
  | .esc t as => .esc (stripE t) (stripA as)
  | .wth hr eff s a x op rel body =>
    .wth hr eff s (stripE a) x (stripE op) (stripE rel) (stripE body)
  | .lam x b => .lam x (stripE b)
  | .fnE f x b r => .fnE f x (stripE b) (stripE r)
  | .loopE f x i b => .loopE f x (stripE i) (stripE b)
def stripA : Arms → Arms
  | .nil => .nil
  | .cons p x g b r => .cons p x (stripE g) (stripE b) (stripA r)
end

def stripP (P : Prog) : Prog := P.map fun (f, d) => (f, ⟨d.param, stripE d.body⟩)

mutual
def stripV : Val → Val
  | .int n => .int n
  | .con c v => .con c (stripV v)
  | .pair a b => .pair (stripV a) (stripV b)
  | .glob f => .glob f
  | .clo s x b ρ => .clo s x (stripE b) (stripR ρ)
  | .cap x b ρ H => .cap x (stripE b) (stripR ρ) (stripH H)
def stripR : Env → Env
  | .nil => .nil
  | .cons x v ρ => .cons x (stripV v) (stripR ρ)
def stripH : HEnv → HEnv
  | .nil => .nil
  | .cons x v H => .cons x (stripV v) (stripH H)
end

def stripC : Ctl → Ctl
  | .ev e ρ H => .ev (stripE e) (stripR ρ) (stripH H)
  | .ret v => .ret (stripV v)
  | .thr d v => .thr d (stripV v)
  | .sel i v as ρ H => .sel i (stripV v) (stripA as) (stripR ρ) (stripH H)

def stripPend : Pend → Pend
  | .ret v => .ret (stripV v)
  | .thr d v => .thr d (stripV v)

/-- The frames, without those that do nothing. -/
def stripK : List Frame → List Frame
  | [] => []
  | .retF :: k => stripK k
  | .withF :: k => stripK k
  | .letF x b ρ H :: k =>
    if isVar x b then stripK k else .letF x (stripE b) (stripR ρ) (stripH H) :: stripK k
  | .unF o :: k => .unF o :: stripK k
  | .binL o b ρ H :: k => .binL o (stripE b) (stripR ρ) (stripH H) :: stripK k
  | .binR o v :: k => .binR o (stripV v) :: stripK k
  | .mtchF as ρ H :: k => .mtchF (stripA as) (stripR ρ) (stripH H) :: stripK k
  | .guardF i v b ρ' r ρ H :: k =>
    .guardF i (stripV v) (stripE b) (stripR ρ') (stripA r) (stripR ρ) (stripH H) :: stripK k
  | .callF _ f H :: k => .callF .push (stripV f) (stripH H) :: stripK k
  | .escF as ρ H :: k => .escF (stripA as) (stripR ρ) (stripH H) :: stripK k
  | .argF hr eff s x op rel body ρ H :: k =>
    .argF hr eff s x (stripE op) (stripE rel) (stripE body) (stripR ρ) (stripH H) :: stripK k
  | .relF rel ρ H :: k => .relF (stripE rel) (stripR ρ) (stripH H) :: stripK k
  | .aftF p :: k => .aftF (stripPend p) :: stripK k
  | .loopF f x b ρ H :: k => .loopF f x (stripE b) (stripR ρ) (stripH H) :: stripK k

def stripS (s : State) : State := ⟨stripC s.ctl, stripK s.k, s.out.map stripV⟩

/-! ## Looking things up -/

theorem find_strip : ∀ ρ x, (stripR ρ).find x = (Env.find ρ x).map stripV
  | .nil, _ => rfl
  | .cons y v ρ, x => by
    simp only [stripR, Env.find]; split
    · rfl
    · exact find_strip ρ x

theorem hfind_strip : ∀ H x, (stripH H).find x = (HEnv.find H x).map stripV
  | .nil, _ => rfl
  | .cons y v H, x => by
    simp only [stripH, HEnv.find]; split
    · rfl
    · exact hfind_strip H x

theorem findFn_strip : ∀ P f, findFn (stripP P) f
    = (findFn P f).map fun d => ⟨d.param, stripE d.body⟩
  | [], _ => rfl
  | (g, d) :: P, f => by
    simp only [stripP, List.map_cons, findFn]; split
    · rfl
    · exact findFn_strip P f

theorem look_strip (P ρ x) : look (stripP P) (stripR ρ) x = (look P ρ x).map stripV := by
  unfold look
  rw [find_strip, findFn_strip]
  cases Env.find ρ x with
  | some v => rfl
  | none => cases findFn P x <;> rfl

theorem bind_strip (p : Pat) (v) : p.bind (stripV v) = (p.bind v).map stripV := by
  cases p <;> cases v <;> simp only [Pat.bind, stripV, Option.map] <;> split <;> simp_all [stripV]

theorem unop_strip (o v) : unop o (stripV v) = (stripC (unop o v).1, (unop o v).2.map stripV) := by
  cases o <;> cases v <;> rfl

theorem binop_strip (o a b) : binop o (stripV a) (stripV b) = stripC (binop o a b) := by
  cases o <;> cases a <;> cases b <;> rfl

theorem enter_strip (P f v H) :
    enter (stripP P) (stripV f) (stripV v) (stripH H) = stripC (enter P f v H) := by
  cases f with
  | glob g => simp only [stripV, enter, findFn_strip]; cases findFn P g <;> rfl
  | clo s x b ρ => cases s <;> rfl
  | _ => rfl

theorem zero_strip (v) : stripV v = .int 0 ↔ v = .int 0 := by cases v <;> simp [stripV]

@[simp] theorem stripK_pushRet (c k) : stripK (pushRet c k) = stripK k := by
  unfold pushRet; split <;> rfl

@[simp] theorem pushRet_bare (k) : pushRet .bare k = k := rfl

/-! ## One step of a program is no step or one step of what it means -/

/-- How far the machine is from its next step that does something. -/
def wt : Expr → Nat
  | .letE x s b => if isVar x b then wt s + 2 else 0
  | _ => 0

def dist (s : State) : Nat :=
  (match s.ctl with
    | .ev e _ _ => wt e
    | _ => 0) + s.k.length

/-- The run takes some steps that change nothing, or one step that `Cfg.bare` takes too. -/
def Moves (c : Cfg) (P : Prog) (s : State) : Prop :=
  (∃ n, stripS (run c P (n + 1) s) = stripS s ∧ dist (run c P (n + 1) s) < dist s) ∨
  (stripS (step c P s) = step .bare (stripP P) (stripS s)
    ∧ (s.final = true ∨ (stripS s).final = false))

theorem isVar_iff {x e} : isVar x e = true ↔ e = .var x := by
  cases e <;> simp [isVar]

theorem moves (c P) : ∀ s, Moves c P s := by
  rintro ⟨ctl, k, out⟩
  cases ctl with
  | ev e ρ H =>
    cases e with
    | letE x s b =>
      cases hx : isVar x b with
      | true =>
        refine .inl ⟨0, ?_, ?_⟩
        · simp [run, step, evStep, stripS, stripC, stripK, stripE, hx]
        · simp [run, step, evStep, dist, wt, hx]; omega
      | false =>
        exact .inr ⟨by simp [step, evStep, stripS, stripC, stripK, stripE, hx], .inr (by
          simp [State.final, stripS, stripC, stripE, hx])⟩
    | var x =>
      refine .inr ⟨?_, .inr (by simp [State.final, stripS, stripC])⟩
      simp only [step, evStep, stripS, stripC, stripE, look_strip]
      cases look P ρ x <;> rfl
    | call m f a =>
      refine .inr ⟨?_, .inr (by simp [State.final, stripS, stripC])⟩
      simp only [step, evStep, stripS, stripC, stripE, look_strip]
      cases look P ρ f <;> rfl
    | useE x =>
      refine .inr ⟨?_, .inr (by simp [State.final, stripS, stripC])⟩
      simp only [step, evStep, stripS, stripC, stripE, hfind_strip]
      cases HEnv.find H x <;> rfl
    | _ =>
      exact .inr ⟨by simp [step, evStep, stripS, stripC, stripK, stripE, stripV, stripR],
        .inr (by simp [State.final, stripS, stripC])⟩
  | sel i v as ρ H =>
    refine .inr ⟨?_, .inr (by simp [State.final, stripS, stripC])⟩
    cases as with
    | nil => cases i <;> rfl
    | cons p x g b r =>
      simp only [step, selStep, stripS, stripC, stripA, bind_strip]
      cases p.bind v <;> rfl
  | ret v =>
    cases k with
    | nil => exact .inr ⟨rfl, .inl rfl⟩
    | cons F k =>
      cases F with
      | retF | withF =>
        refine .inl ⟨0, ?_, ?_⟩ <;> simp [run, step, retStep, stripS, stripK, dist]
      | letF x b ρ H =>
        cases hx : isVar x b with
        | true =>
          obtain rfl := isVar_iff.1 hx
          refine .inl ⟨1, ?_, ?_⟩ <;>
            simp [run, step, retStep, evStep, look, Env.find, stripS, stripK, dist, isVar, stripC]
        | false =>
          exact .inr ⟨by simp [step, retStep, stripS, stripC, stripK, stripR, hx],
            .inr (by simp [State.final, stripS, stripC, stripK, hx])⟩
      | unF o =>
        exact .inr ⟨by simp [step, retStep, stripS, stripC, stripK, unop_strip],
          .inr (by simp [State.final, stripS, stripC, stripK])⟩
      | binR o a =>
        exact .inr ⟨by simp [step, retStep, stripS, stripC, stripK, binop_strip],
          .inr (by simp [State.final, stripS, stripC, stripK])⟩
      | guardF i w b ρ' r ρ H =>
        refine .inr ⟨?_, .inr (by simp [State.final, stripS, stripC, stripK])⟩
        by_cases h : v = .int 0 <;>
          simp [step, retStep, stripS, stripC, stripK, zero_strip, h]
      | callF m f H =>
        refine .inr ⟨?_, .inr (by simp [State.final, stripS, stripC, stripK])⟩
        have hp : jumps .push (stripV f) = false := rfl
        cases hj : jumps m f <;>
          simp [step, retStep, stripS, stripC, stripK, enter_strip, hj, hp]
      | argF hr eff s x op rel body ρ H =>
        refine .inr ⟨?_, .inr (by simp [State.final, stripS, stripC, stripK])⟩
        cases hr <;> cases hw : c.withFrame <;>
          simp [step, retStep, stripS, stripC, stripK, stripR, stripH, stripV, hw, Cfg.bare]
      | aftF p =>
        refine .inr ⟨?_, .inr (by simp [State.final, stripS, stripC, stripK])⟩
        cases p <;> simp [step, retStep, stripS, stripC, stripK, stripPend]
      | _ =>
        exact .inr ⟨by simp [step, retStep, stripS, stripC, stripK, stripR, stripV, stripPend],
          .inr (by simp [State.final, stripS, stripC, stripK])⟩
  | thr d v =>
    cases k with
    | nil => exact .inr ⟨rfl, .inl rfl⟩
    | cons F k =>
      cases F with
      | retF | withF =>
        refine .inl ⟨0, ?_, ?_⟩ <;> simp [run, step, thrStep, stripS, stripK, dist]
      | letF x b ρ H =>
        cases hx : isVar x b with
        | true =>
          refine .inl ⟨0, ?_, ?_⟩ <;> simp [run, step, thrStep, stripS, stripK, dist, hx]
        | false =>
          exact .inr ⟨by simp [step, thrStep, stripS, stripC, stripK, hx],
            .inr (by simp [State.final, stripS, stripC, stripK, hx])⟩
      | escF as ρ H =>
        refine .inr ⟨?_, .inr (by simp [State.final, stripS, stripC, stripK])⟩
        cases d <;> simp [step, thrStep, stripS, stripC, stripK]
      | aftF p =>
        refine .inr ⟨?_, .inr (by simp [State.final, stripS, stripC, stripK])⟩
        cases p with
        | ret _ => simp [step, thrStep, stripS, stripC, stripK, stripPend]
        | thr d' _ => cases d' <;> simp [step, thrStep, stripS, stripC, stripK, stripPend]
      | _ =>
        exact .inr ⟨by simp [step, thrStep, stripS, stripC, stripK, stripPend],
          .inr (by simp [State.final, stripS, stripC, stripK])⟩

/-! ## Whole runs -/

theorem step_final {c P s} (h : State.final s = true) : step c P s = s := by
  obtain ⟨ctl, k, out⟩ := s
  cases ctl <;> cases k <;> simp [State.final] at h <;> rfl

theorem run_final {c P s} (h : State.final s = true) : ∀ n, run c P n s = s
  | 0 => rfl
  | n + 1 => by rw [run, step_final h, run_final h n]

theorem run_add {c P} : ∀ a b s, run c P (a + b) s = run c P b (run c P a s)
  | 0, b, s => by rw [Nat.zero_add]; rfl
  | a + 1, b, s => by rw [Nat.succ_add]; exact run_add a b _

theorem final_strip {s : State} (h : s.final = true) : (stripS s).final = true := by
  obtain ⟨ctl, k, out⟩ := s
  cases ctl <;> cases k <;> simp [State.final] at h <;> rfl

theorem to_bare {c P} : ∀ N s, (run c P N s).final = true →
    ∃ M, run .bare (stripP P) M (stripS s) = stripS (run c P N s) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro s h
    match N with
    | 0 => exact ⟨0, rfl⟩
    | N + 1 =>
      rcases moves c P s with ⟨n, h1, _⟩ | ⟨h1, _⟩
      · by_cases hn : n ≤ N
        · have e : run c P (N + 1) s = run c P (N - n) (run c P (n + 1) s) := by
            rw [← run_add]; congr 1; omega
          rw [e] at h ⊢
          obtain ⟨M, hM⟩ := ih (N - n) (by omega) _ h
          exact ⟨M, by rw [← hM, h1]⟩
        · have e : run c P (n + 1) s = run c P (N + 1) s := by
            have : n + 1 = (N + 1) + (n - N) := by omega
            rw [this, run_add, run_final h]
          exact ⟨0, by rw [← e, h1]; rfl⟩
      · obtain ⟨M, hM⟩ := ih N (by omega) (step c P s) h
        exact ⟨M + 1, by rw [run, ← h1]; exact hM⟩

theorem of_bare {c P} : ∀ M D s, dist s ≤ D → (run .bare (stripP P) M (stripS s)).final = true →
    ∃ N, (run c P N s).final = true
      ∧ stripS (run c P N s) = run .bare (stripP P) M (stripS s) := by
  intro M
  induction M with
  | zero =>
    intro D
    induction D with
    | zero =>
      intro s hd h
      rcases moves c P s with ⟨n, _, h2⟩ | ⟨_, h2 | h2⟩
      · omega
      · exact ⟨0, h2, rfl⟩
      · rw [run, h2] at h; cases h
    | succ D ih =>
      intro s hd h
      rcases moves c P s with ⟨n, h1, h2⟩ | ⟨_, h2 | h2⟩
      · obtain ⟨N, a, b⟩ := ih (run c P (n + 1) s) (by omega) (by rw [h1]; exact h)
        exact ⟨n + 1 + N, by rw [run_add]; exact a, by rw [run_add, b, h1]⟩
      · exact ⟨0, h2, rfl⟩
      · rw [run, h2] at h; cases h
  | succ M ihM =>
    intro D
    induction D with
    | zero =>
      intro s hd h
      rcases moves c P s with ⟨n, _, h2⟩ | ⟨h1, _⟩
      · omega
      · rw [run, ← h1] at h ⊢
        obtain ⟨N, a, b⟩ := ihM _ _ (Nat.le_refl _) h
        exact ⟨N + 1, a, b⟩
    | succ D ih =>
      intro s hd h
      rcases moves c P s with ⟨n, h1, h2⟩ | ⟨h1, _⟩
      · obtain ⟨N, a, b⟩ := ih (run c P (n + 1) s) (by omega) (by rw [h1]; exact h)
        exact ⟨n + 1 + N, by rw [run_add]; exact a, by rw [run_add, b, h1]⟩
      · rw [run, ← h1] at h ⊢
        obtain ⟨N, a, b⟩ := ihM _ _ (Nat.le_refl _) h
        exact ⟨N + 1, a, b⟩

/-- The program ends, with the result and the writes of `r`. Functions in them are compared
without modes. -/
def Ends (c : Cfg) (P : Prog) (e : Expr) (r : State) : Prop :=
  ∃ n, (run c P n (start e)).final = true ∧ stripS (run c P n (start e)) = r

theorem ends_bare {c P e r} : Ends c P e r ↔
    ∃ M, (run .bare (stripP P) M (stripS (start e))).final = true
      ∧ run .bare (stripP P) M (stripS (start e)) = r := by
  constructor
  · rintro ⟨n, h, rfl⟩
    obtain ⟨M, hM⟩ := to_bare n _ h
    exact ⟨M, by rw [hM]; exact final_strip h, hM⟩
  · rintro ⟨M, h, rfl⟩
    obtain ⟨N, a, b⟩ := of_bare M _ _ (Nat.le_refl _) h
    exact ⟨N, a, b⟩

/-- Two programs that differ only in modes and in results that are bound before they are
returned end in the same way, on any two of the machines. -/
theorem same_meaning {c c' P P' e e'} (hP : stripP P = stripP P') (he : stripE e = stripE e') (r) :
    Ends c P e r ↔ Ends c' P' e' r := by
  have : stripS (start e) = stripS (start e') := by simp [start, stripS, stripC, he]
  rw [ends_bare, ends_bare, hP, this]

/-! ## Marking, and binding a result -/

theorem isVar_mark (π cur t x) (e : Expr) : isVar x (mark π cur t e) = isVar x e := by
  cases e <;> simp [mark, isVar]

mutual
theorem strip_mark (π : Policy) : ∀ e cur t, stripE (mark π cur t e) = stripE e
  | .int _, _, _ | .var _, _, _ | .useE _, _, _ => by simp only [mark]
  | .un _ a, _, _ | .lam _ a, _, _ => by simp only [mark, stripE, strip_mark π a]
  | .call _ _ a, _, _ => by simp only [mark, stripE, strip_mark π a]
  | .bin _ a b, _, _ | .fnE _ _ a b, _, _ | .loopE _ _ a b, _, _ => by
    simp only [mark, stripE, strip_mark π a, strip_mark π b]
  | .letE _ a b, _, _ => by simp only [mark, stripE, isVar_mark, strip_mark π a, strip_mark π b]
  | .mtch a as, _, _ | .esc a as, _, _ => by
    simp only [mark, stripE, strip_mark π a, strip_markA π as]
  | .wth _ _ _ a _ o r b, _, _ => by
    simp only [mark, stripE, strip_mark π a, strip_mark π o, strip_mark π r, strip_mark π b]
theorem strip_markA (π : Policy) : ∀ as cur t, stripA (markA π cur t as) = stripA as
  | .nil, _, _ => by simp only [markA]
  | .cons _ _ g b r, _, _ => by
    simp only [markA, stripA, strip_mark π g, strip_mark π b, strip_markA π r]
end

theorem strip_markProg (π P) : stripP (markProg π P) = stripP P := by
  simp [stripP, markProg, markFn, strip_mark, Function.comp_def]

/-- Which calls jump, and which of the frames that do nothing are there, changes nothing. -/
theorem mark_same (π : Policy) (c c' : Cfg) (P : Prog) (e : Expr) (r) :
    Ends c (markProg π P) e r ↔ Ends c' P e r := same_meaning (strip_markProg π P) rfl r

mutual
/-- Writes `r = f(..)`, then `r`, for the call at a path that looks like a tail call. -/
def bindE (r : Name) : Path → Expr → Expr
  | [], .call m f a => .letE r (.call m f a) (.var r)
  | .letB :: p, .letE x s b => .letE x s (bindE r p b)
  | .fnR :: p, .fnE f x b e => .fnE f x b (bindE r p e)
  | .arms :: p, .mtch s as => .mtch s (bindA r p as)
  | .arms :: p, .esc t as => .esc t (bindA r p as)
  | .target :: p, .esc t as => .esc (bindE r p t) as
  | .wbody :: p, .wth hr eff s a x o l b => .wth hr eff s a x o l (bindE r p b)
  | _, e => e
def bindA (r : Name) : Path → Arms → Arms
  | .body :: p, .cons q x g b s => .cons q x g (bindE r p b) s
  | .next :: p, .cons q x g b s => .cons q x g b (bindA r p s)
  | _, as => as
end

theorem isVar_bind (r x p) (e : Expr) : isVar x (bindE r p e) = isVar x e := by
  cases p with
  | nil => cases e <;> simp [bindE, isVar]
  | cons d p => cases d <;> cases e <;> simp [bindE, isVar]

mutual
theorem strip_bind (r : Name) : ∀ p e, stripE (bindE r p e) = stripE e
  | [], e => by cases e <;> simp [bindE, stripE, isVar]
  | d :: p, e => by
    have ih := strip_bind r p
    have ihA := strip_bindA r p
    cases d <;> cases e <;> simp only [bindE, stripE, isVar_bind, ih, ihA]
theorem strip_bindA (r : Name) : ∀ p as, stripA (bindA r p as) = stripA as
  | [], as => by cases as <;> simp only [bindA]
  | d :: p, as => by
    have ih := strip_bind r p
    have ihA := strip_bindA r p
    cases d <;> cases as <;> simp only [bindA, stripA, ih, ihA]
end

/-- The first rewrite of the help keeps the meaning: the fn `f(x) { b }` with the call at `p`
bound to `r` first, in place of the fn as it was. -/
theorem bind_same (c : Cfg) (P Q : Prog) (f x r : Name) (b : Expr) (p : Path) (e : Expr) (s) :
    Ends c (P ++ (f, ⟨x, b⟩) :: Q) e s ↔ Ends c (P ++ (f, ⟨x, bindE r p b⟩) :: Q) e s :=
  same_meaning (by simp [stripP, strip_bind]) rfl s

end Emela.Tail
