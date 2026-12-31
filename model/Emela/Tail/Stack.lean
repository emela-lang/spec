import Emela.Tail.Position

/-!
# Tail calls: the depth of the stack

The stack of a running program is cut into activations by `retF`. The invariant `SOk` says that
an activation never has more frames than a number that the text of the program gives, and that a
call that jumps does so when the activation has no frame left. `step_ok` keeps it.
-/

namespace Emela.Tail

/-- What the invariant is about: whether a with without a release leaves no frame, the bound on
the frames of an activation, and whether every call jumps (then there are no loops either). -/
structure Lim where
  elide : Bool
  M : Nat
  only : Bool

mutual
/-- The most frames that evaluating the expression puts on the stack, without those of the
functions that it calls. -/
def ht : Expr → Nat
  | .int _ | .var _ | .useE _ | .lam _ _ => 0
  | .un _ a => ht a + 1
  | .bin _ a b => max (ht a + 1) (ht b + 1)
  | .letE _ s b => max (ht s + 1) (ht b)
  | .mtch s as => max (ht s + 1) (htA as)
  | .call _ _ a => ht a + 1
  | .esc t as => max (ht t + 1) (htA as)
  | .wth _ _ _ a _ _ r b => max (ht a + 1) (max (ht r + 1) (ht b + 1))
  | .fnE _ _ _ r => ht r
  | .loopE _ _ i _ => ht i + 1
def htA : Arms → Nat
  | .nil => 0
  | .cons _ _ g b r => max (ht g + 1) (max (ht b) (htA r))
end

mutual
/-- `t`: the expression is evaluated when its activation has no frame. Only there a call may
jump. The bodies of the functions inside are activations of their own. -/
def okE (L : Lim) : Bool → Expr → Prop
  | _, .int _ | _, .var _ | _, .useE _ => True
  | _, .un _ a => okE L false a
  | _, .bin _ a b => okE L false a ∧ okE L false b
  | t, .letE _ s b => okE L false s ∧ okE L t b
  | t, .mtch s as => okE L false s ∧ okA L t as
  | t, .call m _ a => (m = .push ∨ t = true) ∧ (L.only = true → m = .jump) ∧ okE L false a
  | t, .esc e as => okE L false e ∧ okA L t as
  | t, .wth hr _ _ a _ op rel body =>
    okE L false a ∧ (okE L true op ∧ ht op ≤ L.M) ∧ okE L false rel
      ∧ okE L (t && L.elide && !hr) body
  | _, .lam _ b => okE L true b ∧ ht b ≤ L.M
  | t, .fnE _ _ b r => (okE L true b ∧ ht b ≤ L.M) ∧ okE L t r
  | _, .loopE _ _ i b => L.only = false ∧ okE L false i ∧ okE L true b ∧ ht b ≤ L.M
def okA (L : Lim) : Bool → Arms → Prop
  | _, .nil => True
  | t, .cons _ _ g b r => okE L false g ∧ okE L t b ∧ okA L t r
end

mutual
theorem okE_mono {L} : ∀ {e} (t), okE L false e → okE L t e
  | .int _, _, _ | .var _, _, _ | .useE _, _, _ => by simp only [okE]
  | .un _ _, _, h | .bin _ _ _, _, h
  | .lam _ _, _, h | .loopE _ _ _ _, _, h => by simp only [okE] at h ⊢; exact h
  | .letE _ _ _, t, h => by simp only [okE] at h ⊢; exact ⟨h.1, okE_mono t h.2⟩
  | .mtch _ _, t, h => by simp only [okE] at h ⊢; exact ⟨h.1, okA_mono t h.2⟩
  | .call _ _ _, _, h => by
    simp only [okE] at h ⊢; exact ⟨.inl (h.1.resolve_right (by simp)), h.2⟩
  | .esc _ _, t, h => by simp only [okE] at h ⊢; exact ⟨h.1, okA_mono t h.2⟩
  | .wth _ _ _ _ _ _ _ _, _, h => by
    simp only [okE, Bool.false_and] at h ⊢; exact ⟨h.1, h.2.1, h.2.2.1, okE_mono _ h.2.2.2⟩
  | .fnE _ _ _ _, t, h => by simp only [okE] at h ⊢; exact ⟨h.1, okE_mono t h.2⟩
theorem okA_mono {L} : ∀ {as} (t), okA L false as → okA L t as
  | .nil, _, _ => trivial
  | .cons _ _ _ _ _, t, h => by
    simp only [okA] at h ⊢; exact ⟨h.1, okE_mono t h.2.1, okA_mono t h.2.2⟩
end

mutual
def VOk (L : Lim) : Val → Prop
  | .int _ | .glob _ => True
  | .con _ v => VOk L v
  | .pair a b => VOk L a ∧ VOk L b
  | .clo _ _ b ρ => (okE L true b ∧ ht b ≤ L.M) ∧ EOk L ρ
  | .cap _ b ρ H => (okE L true b ∧ ht b ≤ L.M) ∧ EOk L ρ ∧ HOk L H
def EOk (L : Lim) : Env → Prop
  | .nil => True
  | .cons _ v ρ => VOk L v ∧ EOk L ρ
def HOk (L : Lim) : HEnv → Prop
  | .nil => True
  | .cons _ v H => VOk L v ∧ HOk L H
end

/-- The frames since the last `retF`. -/
def seg : List Frame → Nat
  | [] => 0
  | .retF :: _ => 0
  | _ :: k => seg k + 1

/-- The activations that wait. -/
def rets : List Frame → Nat
  | [] => 0
  | .retF :: k => rets k + 1
  | _ :: k => rets k

def PendOk (L : Lim) : Pend → Prop
  | .ret v | .thr _ v => VOk L v

/-- The frame, on a stack whose activation has `n` frames. -/
def FrOk (L : Lim) (F : Frame) (n : Nat) : Prop :=
  match F with
  | .unF _ | .withF | .retF => True
  | .binL _ b ρ H => okE L false b ∧ ht b + 1 + n ≤ L.M ∧ EOk L ρ ∧ HOk L H
  | .binR _ v => VOk L v
  | .letF _ b ρ H => okE L (n == 0) b ∧ ht b + n ≤ L.M ∧ EOk L ρ ∧ HOk L H
  | .mtchF as ρ H | .escF as ρ H => okA L (n == 0) as ∧ htA as + n ≤ L.M ∧ EOk L ρ ∧ HOk L H
  | .guardF _ v b ρ' rest ρ H => VOk L v ∧ (okE L (n == 0) b ∧ ht b + n ≤ L.M) ∧ EOk L ρ'
      ∧ (okA L (n == 0) rest ∧ htA rest + n ≤ L.M) ∧ EOk L ρ ∧ HOk L H
  | .callF m f H => (m = .push ∨ n = 0) ∧ (L.only = true → m = .jump) ∧ VOk L f ∧ HOk L H
  | .argF hr _ _ _ op rel body ρ H => (okE L true op ∧ ht op ≤ L.M)
      ∧ (okE L false rel ∧ ht rel + 1 + n ≤ L.M)
      ∧ (okE L ((n == 0) && L.elide && !hr) body ∧ ht body + 1 + n ≤ L.M) ∧ EOk L ρ ∧ HOk L H
  | .relF rel ρ H => okE L false rel ∧ ht rel + 1 + n ≤ L.M ∧ EOk L ρ ∧ HOk L H
  | .aftF p => PendOk L p
  | .loopF _ _ b ρ H => L.only = false ∧ (okE L true b ∧ ht b ≤ L.M) ∧ EOk L ρ ∧ HOk L H

def KOk (L : Lim) : List Frame → Prop
  | [] => True
  | F :: k => FrOk L F (seg k) ∧ seg (F :: k) ≤ L.M ∧ KOk L k

def CtlOk (L : Lim) (c : Ctl) (n : Nat) : Prop :=
  match c with
  | .ev e ρ H => okE L (n == 0) e ∧ ht e + n ≤ L.M ∧ EOk L ρ ∧ HOk L H
  | .ret v | .thr _ v => VOk L v
  | .sel _ v as ρ H => VOk L v ∧ okA L (n == 0) as ∧ htA as + n ≤ L.M ∧ EOk L ρ ∧ HOk L H

def SOk (L : Lim) (s : State) : Prop := CtlOk L s.ctl (seg s.k) ∧ KOk L s.k

def PrOk (L : Lim) (P : Prog) : Prop :=
  ∀ f d, findFn P f = some d → okE L true d.body ∧ ht d.body ≤ L.M

/-! ## A step keeps it -/

theorem find_ok {L} : ∀ {ρ x v}, EOk L ρ → Env.find ρ x = some v → VOk L v
  | .cons y w ρ, x, v, h, hf => by
    simp only [Env.find] at hf
    split at hf
    · cases hf; exact h.1
    · exact find_ok h.2 hf

theorem hfind_ok {L} : ∀ {H : HEnv} {x v}, HOk L H → H.find x = some v → VOk L v
  | .cons y w H, x, v, h, hf => by
    simp only [HEnv.find] at hf
    split at hf
    · cases hf; exact h.1
    · exact hfind_ok h.2 hf

theorem look_ok {L P ρ x v} (h : EOk L ρ) (hf : look P ρ x = some v) : VOk L v := by
  unfold look at hf
  split at hf
  · cases hf; exact find_ok h ‹_›
  · simp only [Option.map_eq_some_iff] at hf
    obtain ⟨_, _, rfl⟩ := hf
    trivial

theorem bind_ok {L} {p : Pat} {v w} (h : VOk L v) (hb : p.bind v = some w) : VOk L w := by
  cases p <;> cases v <;> simp only [Pat.bind] at hb <;>
    first
      | (cases hb; exact h)
      | (split at hb <;> cases hb; exact h)
      | cases hb

theorem wrong_ok {L n} : CtlOk L wrong n := trivial

theorem unop_ok {L o v n} (h : VOk L v) : CtlOk L (unop o v).1 n := by
  cases o <;> cases v <;> first | exact h | exact h.1 | exact h.2 | trivial

theorem binop_ok {L o a b n} (ha : VOk L a) (hb : VOk L b) : CtlOk L (binop o a b) n := by
  cases o <;> cases a <;> cases b <;> first | trivial | exact ⟨ha, hb⟩

theorem ok_at {L e} (n : Nat) (h : okE L false e) : okE L (n == 0) e := okE_mono _ h

theorem ev_ok {L P e ρ H k} (h : CtlOk L (.ev e ρ H) (seg k)) (hk : KOk L k) :
    CtlOk L (evStep P e ρ H k).1 (seg (evStep P e ρ H k).2) ∧ KOk L (evStep P e ρ H k).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases e with
  | int n => exact ⟨trivial, hk⟩
  | var x =>
    simp only [evStep]
    split
    · exact ⟨look_ok h3 ‹_›, hk⟩
    · exact ⟨wrong_ok, hk⟩
  | useE x =>
    simp only [evStep]
    split
    · exact ⟨hfind_ok h4 ‹_›, hk⟩
    · exact ⟨wrong_ok, hk⟩
  | un o a =>
    simp only [okE, ht] at h1 h2
    exact ⟨⟨h1, by change _ + (seg k + 1) ≤ _; omega, h3, h4⟩, trivial, by simp only [seg]; omega, hk⟩
  | bin o a b =>
    simp only [okE, ht] at h1 h2
    exact ⟨⟨h1.1, by change _ + (seg k + 1) ≤ _; omega, h3, h4⟩, ⟨h1.2, by omega, h3, h4⟩,
      by simp only [seg]; omega, hk⟩
  | letE x s b =>
    simp only [okE, ht] at h1 h2
    exact ⟨⟨h1.1, by change _ + (seg k + 1) ≤ _; omega, h3, h4⟩, ⟨h1.2, by omega, h3, h4⟩,
      by simp only [seg]; omega, hk⟩
  | mtch s as =>
    simp only [okE, ht] at h1 h2
    exact ⟨⟨h1.1, by change _ + (seg k + 1) ≤ _; omega, h3, h4⟩, ⟨h1.2, by omega, h3, h4⟩,
      by simp only [seg]; omega, hk⟩
  | call m f a =>
    simp only [okE, ht] at h1 h2
    simp only [evStep]
    split
    · refine ⟨⟨h1.2.2, by change _ + (seg k + 1) ≤ _; omega, h3, h4⟩,
        ⟨h1.1.imp_right (by simp), h1.2.1, look_ok h3 ‹_›, h4⟩, by simp only [seg]; omega, hk⟩
    · exact ⟨wrong_ok, hk⟩
  | esc t as =>
    simp only [okE, ht] at h1 h2
    exact ⟨⟨h1.1, by change _ + (seg k + 1) ≤ _; omega, h3, h4⟩, ⟨h1.2, by omega, h3, h4⟩,
      by simp only [seg]; omega, hk⟩
  | wth hr eff s a x op rel body =>
    simp only [okE, ht] at h1 h2
    exact ⟨⟨h1.1, by change _ + (seg k + 1) ≤ _; omega, h3, h4⟩,
      ⟨h1.2.1, ⟨h1.2.2.1, by omega⟩, ⟨h1.2.2.2, by omega⟩, h3, h4⟩, by simp only [seg]; omega, hk⟩
  | lam x b => simp only [okE] at h1; exact ⟨⟨h1, h3⟩, hk⟩
  | fnE f x b r =>
    simp only [okE, ht] at h1 h2
    exact ⟨⟨h1.2, h2, ⟨⟨h1.1, h3⟩, h3⟩, h4⟩, hk⟩
  | loopE f x i b =>
    simp only [okE, ht] at h1 h2
    exact ⟨⟨h1.2.1, by change _ + (seg k + 1) ≤ _; omega, h3, h4⟩, ⟨h1.1, h1.2.2, h3, h4⟩,
      by simp only [seg]; omega, hk⟩

theorem sel_ok {L i v as ρ H k} (h : CtlOk L (.sel i v as ρ H) (seg k)) (hk : KOk L k) :
    CtlOk L (selStep i v as ρ H k).1 (seg (selStep i v as ρ H k).2)
      ∧ KOk L (selStep i v as ρ H k).2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases as with
  | nil => cases i <;> first | exact ⟨h1, hk⟩ | exact ⟨trivial, hk⟩
  | cons p x g b r =>
    simp only [okA, htA] at h2 h3
    simp only [selStep]
    split
    · have hw := bind_ok h1 ‹_›
      exact ⟨⟨h2.1, by change _ + (seg k + 1) ≤ _; omega, ⟨hw, h4⟩, h5⟩,
        ⟨h1, ⟨h2.2.1, by omega⟩, ⟨hw, h4⟩, ⟨h2.2.2, by omega⟩, h4, h5⟩, by simp only [seg]; omega, hk⟩
    · exact ⟨⟨h1, h2.2.2, by change _ + seg k ≤ _; omega, h4, h5⟩, hk⟩

theorem enter_ok {L P f v H} {k : List Frame} (hP : PrOk L P) (hf : VOk L f) (hv : VOk L v)
    (hH : HOk L H) (hk : seg k = 0) : CtlOk L (enter P f v H) (seg k) := by
  cases f with
  | glob g =>
    simp only [enter]
    split
    · have := hP _ _ ‹_›
      exact ⟨by simpa [hk] using this.1, by omega, ⟨hv, trivial⟩, hH⟩
    · trivial
  | clo s x b ρ =>
    refine ⟨by simpa [hk] using hf.1.1, by have := hf.1.2; omega, ⟨hv, ?_⟩, hH⟩
    cases s with
    | none => exact hf.2
    | some f => exact ⟨hf, hf.2⟩
  | cap x b ρ H' =>
    exact ⟨by simpa [hk] using hf.1.1, by have := hf.1.2; omega, ⟨hv, hf, hf.2.1⟩, hf.2.2⟩
  | int _ | con _ _ | pair _ _ => trivial

theorem ret_ok {L c P v F k} (hc : c.retFrame = true) (he : L.elide = !c.withFrame)
    (hP : PrOk L P) (hv : VOk L v) (hF : FrOk L F (seg k)) (hs : seg (F :: k) ≤ L.M)
    (hk : KOk L k) :
    CtlOk L (retStep c P v F k).1 (seg (retStep c P v F k).2.1) ∧ KOk L (retStep c P v F k).2.1 := by
  cases F with
  | unF o => exact ⟨unop_ok hv, hk⟩
  | binL o b ρ H =>
    exact ⟨⟨hF.1, by have := hF.2.1; change _ + (seg k + 1) ≤ _; omega, hF.2.2⟩, hv, hs, hk⟩
  | binR o a => exact ⟨binop_ok hF hv, hk⟩
  | letF x b ρ H => exact ⟨⟨hF.1, hF.2.1, ⟨hv, hF.2.2.1⟩, hF.2.2.2⟩, hk⟩
  | mtchF as ρ H => exact ⟨⟨hv, hF⟩, hk⟩
  | guardF i w b ρ' rest ρ H =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hF
    simp only [retStep]
    split
    · exact ⟨⟨h1, h4.1, h4.2, h5, h6⟩, hk⟩
    · exact ⟨⟨h2.1, h2.2, h3, h6⟩, hk⟩
  | callF m f H =>
    obtain ⟨h1, _, h3, h4⟩ := hF
    simp only [retStep]
    split
    · have : seg k = 0 := h1.resolve_left (by rintro rfl; simp [jumps] at *)
      exact ⟨enter_ok hP h3 hv h4 this, hk⟩
    · simp only [pushRet, hc, ite_true]
      exact ⟨enter_ok hP h3 hv h4 rfl, trivial, Nat.zero_le _, hk⟩
  | escF as ρ H => exact ⟨hv, hk⟩
  | argF hr eff s x op rel body ρ H =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hF
    have hH : HOk L (.cons eff (.cap x op (.cons s v ρ) H) H) := ⟨⟨h1, ⟨hv, h4⟩, h5⟩, h5⟩
    cases hr with
    | true =>
      simp only [Bool.not_true, Bool.and_false] at h3
      exact ⟨⟨h3.1, by change _ + (seg k + 1) ≤ _; omega, h4, hH⟩, ⟨h2.1, h2.2, ⟨hv, h4⟩, h5⟩, hs, hk⟩
    | false =>
      cases hw : c.withFrame with
      | true =>
        simp only [he, hw, Bool.not_true, Bool.and_false, Bool.false_and] at h3
        simp only [retStep, hw, ite_true]
        exact ⟨⟨h3.1, by change _ + (seg k + 1) ≤ _; omega, h4, hH⟩, trivial, hs, hk⟩
      | false =>
        simp only [he, hw, Bool.not_false, Bool.and_true] at h3
        simp only [retStep, hw]
        exact ⟨⟨h3.1, by change _ + seg k ≤ _; omega, h4, hH⟩, hk⟩
  | withF => exact ⟨hv, hk⟩
  | relF rel ρ H =>
    exact ⟨⟨hF.1, by have := hF.2.1; change _ + (seg k + 1) ≤ _; omega, hF.2.2⟩, hv, hs, hk⟩
  | aftF p => cases p <;> exact ⟨hF, hk⟩
  | loopF f x b ρ H =>
    obtain ⟨_, h1, h2, h3⟩ := hF
    simp only [retStep, pushRet, hc, ite_true]
    exact ⟨⟨h1.1, h1.2, ⟨hv, ⟨h1, h2⟩, h2⟩, h3⟩, trivial, Nat.zero_le _, hk⟩
  | retF => exact ⟨hv, hk⟩

theorem thr_ok {L d v F k} (hv : VOk L v) (hF : FrOk L F (seg k)) (hs : seg (F :: k) ≤ L.M)
    (hk : KOk L k) :
    CtlOk L (thrStep d v F k).1 (seg (thrStep d v F k).2) ∧ KOk L (thrStep d v F k).2 := by
  cases F with
  | escF as ρ H => cases d <;> first | exact ⟨hv, hk⟩ | exact ⟨⟨hv, hF⟩, hk⟩
  | relF rel ρ H =>
    exact ⟨⟨hF.1, by have := hF.2.1; change _ + (seg k + 1) ≤ _; omega, hF.2.2⟩, hv, hs, hk⟩
  | aftF p =>
    cases p with
    | ret _ => exact ⟨hv, hk⟩
    | thr d' w => cases d' <;> first | exact ⟨hv, hk⟩ | exact ⟨hF, hk⟩
  | _ => exact ⟨hv, hk⟩

theorem step_ok {L c P s} (hc : c.retFrame = true) (he : L.elide = !c.withFrame) (hP : PrOk L P)
    (h : SOk L s) : SOk L (step c P s) := by
  obtain ⟨ctl, k, out⟩ := s
  obtain ⟨h1, h2⟩ := h
  cases ctl with
  | ev e ρ H => exact ev_ok h1 h2
  | sel i v as ρ H => exact sel_ok h1 h2
  | ret v =>
    cases k with
    | nil => exact ⟨h1, h2⟩
    | cons F k => exact ret_ok hc he hP h1 h2.1 h2.2.1 h2.2.2
  | thr d v =>
    cases k with
    | nil => exact ⟨h1, h2⟩
    | cons F k => exact thr_ok h1 h2.1 h2.2.1 h2.2.2

theorem run_ok {L c P} (hc : c.retFrame = true) (he : L.elide = !c.withFrame) (hP : PrOk L P) :
    ∀ n {s}, SOk L s → SOk L (run c P n s)
  | 0, _, h => h
  | n + 1, _, h => run_ok hc he hP n (step_ok hc he hP h)

end Emela.Tail
