import Emela.Tail.Position

/-!
# Tail calls: the definition and the table agree

- `cls_tail`: the table says "a tail call" exactly at the tail positions of `[fn.loop]`
- `cls_looks`: a call looks like a tail call exactly when the table says tail or W3102, so W3102
  is reported exactly where #121 defines it (`w3102_iff`)
- `one_of_three`: a position is exactly one of the three
- `label_innermost`, `innermost_unique`: the label is at the innermost escape or with, and there
  is one

`PathsMark.lean` has what the calls that jump have to do with it.
-/

namespace Emela.Tail

@[simp] theorem Cls.under_tail {d c} : Cls.under d c = .tail ↔ c = .tail := by cases c <;> simp [under]
@[simp] theorem Cls.under_neither {d c} : Cls.under d c = .neither ↔ c = .neither := by
  cases c <;> simp [under]
@[simp] theorem Cls.cross_tail {d c} : Cls.cross d c ≠ .tail := by cases c <;> simp [cross]
@[simp] theorem Cls.cross_neither {d c} : Cls.cross d c = .neither ↔ c = .neither := by
  cases c <;> simp [cross]

/-! ## Tail positions -/

mutual
theorem tail_cls : ∀ {e p}, TailE e p → cls e p = .tail
  | _, _, .here e => by cases e <;> simp [cls]
  | _, _, .letB h => by simp [cls, tail_cls h]
  | _, _, .fnR h => by simp [cls, tail_cls h]
  | _, _, .mtch h => by simp [cls, tail_clsA h]
  | _, _, .esc h => by simp [cls, tail_clsA h]
theorem tail_clsA : ∀ {as p}, TailA as p → clsA as p = .tail
  | _, _, .body h => by simp [clsA, tail_cls h]
  | _, _, .next h => by simp [clsA, tail_clsA h]
end

mutual
theorem cls_tailE : ∀ p e, cls e p = .tail → TailE e p
  | [], e, _ => .here e
  | d :: p, e, h => by
    have ih := cls_tailE p
    have ihA := cls_tailA p
    cases d <;> cases e <;> first
      | (simp [cls] at h; done)
      | (simp only [cls, Cls.under_tail] at h
         first
           | exact .letB (ih _ h) | exact .fnR (ih _ h)
           | exact .mtch (ihA _ h) | exact .esc (ihA _ h))
theorem cls_tailA : ∀ p as, clsA as p = .tail → TailA as p
  | [], as, h => by cases as <;> simp [clsA] at h
  | d :: p, as, h => by
    have ih := cls_tailE p
    have ihA := cls_tailA p
    cases d <;> cases as <;> first
      | (simp [clsA] at h; done)
      | (simp only [clsA, Cls.under_tail] at h
         first | exact .body (ih _ h) | exact .next (ihA _ h))
end

theorem cls_tail (e : Expr) (p : Path) : cls e p = .tail ↔ TailE e p := ⟨cls_tailE p e, tail_cls⟩

/-! ## "Looks like a tail call" -/

mutual
theorem hoist_cls : ∀ p e, cls (hoistE e p).1 (hoistE e p).2 = .tail ↔ cls e p ≠ .neither
  | [], e => by cases e <;> simp [cls, hoistE]
  | d :: p, e => by
    have ih := hoist_cls p
    have ihA := hoist_clsA p
    cases d <;> cases e <;> simp [cls, hoistE, ih, ihA]
theorem hoist_clsA : ∀ p as, clsA (hoistA as p).1 (hoistA as p).2 = .tail ↔ clsA as p ≠ .neither
  | [], as => by cases as <;> simp [clsA, hoistA]
  | d :: p, as => by
    have ih := hoist_cls p
    have ihA := hoist_clsA p
    cases d <;> cases as <;> simp [clsA, hoistA, ih, ihA]
end

theorem cls_looks (e : Expr) (p : Path) : Looks e p ↔ cls e p ≠ .neither :=
  (cls_tail _ _).symm.trans (hoist_cls p e)

/-- W3102 is reported exactly at the calls that look like a tail call and are not in tail
position. -/
theorem w3102_iff (e : Expr) (p : Path) : (∃ q, cls e p = .lint q) ↔ Looks e p ∧ ¬ TailE e p := by
  rw [cls_looks, ← cls_tail]
  cases cls e p <;> simp

/-- Every position is exactly one of: a tail call, W3102, neither (it does not look like one). -/
theorem one_of_three (e : Expr) (p : Path) :
    (TailE e p ∧ ¬ (Looks e p ∧ ¬ TailE e p) ∧ Looks e p) ∨
    (¬ TailE e p ∧ (Looks e p ∧ ¬ TailE e p)) ∨
    (¬ TailE e p ∧ ¬ (Looks e p ∧ ¬ TailE e p) ∧ ¬ Looks e p) := by
  rw [cls_looks, ← cls_tail]
  cases cls e p <;> simp

/-! ## The label -/

/-- The path goes through the target of the escape, or the body of the with, at `q`. -/
def Crosses (p q : Path) : Prop := ∃ r, p = q ++ .target :: r ∨ p = q ++ .wbody :: r

/-- No escape or with that the path goes through is further in. -/
def Innermost (p q : Path) : Prop := Crosses p q ∧ ∀ q', Crosses p q' → q'.length ≤ q.length

theorem crosses_prefix {p q} (h : Crosses p q) : q <+: p := by
  obtain ⟨r, h | h⟩ := h <;> exact ⟨_, h.symm⟩

theorem innermost_unique {p q q'} (h : Innermost p q) (h' : Innermost p q') : q = q' := by
  have hl : q.length = q'.length := Nat.le_antisymm (h'.2 _ h.1) (h.2 _ h'.1)
  exact (List.prefix_of_prefix_length_le (crosses_prefix h.1) (crosses_prefix h'.1)
    (Nat.le_of_eq hl)).eq_of_length hl

theorem not_crosses_nil {q} : ¬ Crosses [] q := by
  rintro ⟨r, h | h⟩ <;> simp at h

theorem crosses_cons {d p q} : Crosses (d :: p) q ↔
    (q = [] ∧ (d = .target ∨ d = .wbody)) ∨ ∃ q', q = d :: q' ∧ Crosses p q' := by
  constructor
  · rintro ⟨r, h | h⟩ <;> cases q <;> simp_all [Crosses]
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨q', rfl, r, h | h⟩)
    · exact ⟨p, .inl rfl⟩
    · exact ⟨p, .inr rfl⟩
    · exact ⟨r, .inl (by simp [h])⟩
    · exact ⟨r, .inr (by simp [h])⟩

/-- What a class says about the escapes and withs on the path. -/
def Cls.Labels (c : Cls) (p : Path) : Prop :=
  match c with
  | .tail => ∀ q, ¬ Crosses p q
  | .lint q => Innermost p q
  | .neither => True

theorem labels_under {d c p} (hd : d ≠ .target ∧ d ≠ .wbody) (h : Cls.Labels c p) :
    Cls.Labels (c.under d) (d :: p) := by
  cases c with
  | tail =>
    intro q hq
    rcases crosses_cons.1 hq with ⟨_, h1 | h1⟩ | ⟨q', _, h1⟩
    · exact hd.1 h1
    · exact hd.2 h1
    · exact h q' h1
  | lint q =>
    refine ⟨crosses_cons.2 (.inr ⟨q, rfl, h.1⟩), fun q' hq => ?_⟩
    rcases crosses_cons.1 hq with ⟨rfl, _⟩ | ⟨q'', rfl, h1⟩
    · simp
    · simpa using h.2 q'' h1
  | neither => trivial

theorem labels_cross {d c p} (hd : d = .target ∨ d = .wbody) (h : Cls.Labels c p) :
    Cls.Labels (c.cross d) (d :: p) := by
  cases c with
  | tail =>
    refine ⟨crosses_cons.2 (.inl ⟨rfl, hd⟩), fun q' hq => ?_⟩
    rcases crosses_cons.1 hq with ⟨rfl, _⟩ | ⟨q'', _, h1⟩
    · simp
    · exact absurd h1 (h q'')
  | lint q =>
    refine ⟨crosses_cons.2 (.inr ⟨q, rfl, h.1⟩), fun q' hq => ?_⟩
    rcases crosses_cons.1 hq with ⟨rfl, _⟩ | ⟨q'', rfl, h1⟩
    · simp
    · simpa using h.2 q'' h1
  | neither => trivial

mutual
theorem cls_labels : ∀ p e, (cls e p).Labels p
  | [], e => by cases e <;> simp [cls, Cls.Labels, not_crosses_nil]
  | d :: p, e => by
    have ih := cls_labels p
    have ihA := clsA_labels p
    cases d <;> cases e <;> first
      | exact trivial
      | exact labels_under (by simp) (ih _)
      | exact labels_under (by simp) (ihA _)
      | exact labels_cross (by simp) (ih _)
theorem clsA_labels : ∀ p as, (clsA as p).Labels p
  | [], as => by cases as <;> exact trivial
  | d :: p, as => by
    have ih := cls_labels p
    have ihA := clsA_labels p
    cases d <;> cases as <;> first
      | exact trivial
      | exact labels_under (by simp) (ih _)
      | exact labels_under (by simp) (ihA _)
end

/-- The label of W3102 is at the innermost of the escapes and withs around the call. -/
theorem label_innermost {e p q} (h : cls e p = .lint q) : Innermost p q := by
  simpa [h, Cls.Labels] using cls_labels p e

end Emela.Tail
