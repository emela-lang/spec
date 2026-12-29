import Emela.Tail.Paths

/-!
# Tail calls: positions, and the calls that jump

- `jump_iff_tail`: a self call jumps exactly when it is in tail position
- `bound_not_reported`: a call whose result is bound is not reported
-/

namespace Emela.Tail

/-! ## Which calls jump -/

mutual
theorem mark_call (π : Policy) (hπ : π.elide = false) : ∀ p cur t e f m a,
    selfE cur e p = true → subE e p = some (.call m f a) →
    ∃ a', subE (mark π cur t e) p
      = some (.call (if t = true ∧ cls e p = .tail then .jump else .push) f a')
  | [], cur, t, e, f, m, a, hs, h => by
    cases e <;> simp only [subE, Option.some.injEq, Expr.call.injEq, reduceCtorEq] at h
    obtain ⟨_, rfl, _⟩ := h
    simp only [selfE, beq_iff_eq] at hs
    cases t <;> exact ⟨_, by simp [mark, subE, cls, hs]; rfl⟩
  | d :: p, cur, t, e, f, m, a, hs, h => by
    have ih := mark_call π hπ p
    have ihA := mark_callA π hπ p
    cases d <;> cases e <;> first
      | (simp only [selfE, Bool.false_eq_true] at hs; done)
      | (simp only [selfE, subE] at hs h
         simp only [mark, subE, cls, hπ, Cls.under_tail, Cls.cross_tail, Bool.and_false,
           Bool.false_and, reduceCtorEq, and_false]
         first
           | exact ih _ _ _ _ _ _ hs h
           | exact ihA _ _ _ _ _ _ hs h
           | (obtain ⟨a', h'⟩ := ih _ false _ _ _ _ hs h; exact ⟨a', by simpa using h'⟩))
theorem mark_callA (π : Policy) (hπ : π.elide = false) : ∀ p cur t as f m a,
    selfA cur as p = true → subA as p = some (.call m f a) →
    ∃ a', subA (markA π cur t as) p
      = some (.call (if t = true ∧ clsA as p = .tail then .jump else .push) f a')
  | [], cur, t, as, f, m, a, hs, h => by cases as <;> simp [selfA] at hs
  | d :: p, cur, t, as, f, m, a, hs, h => by
    have ih := mark_call π hπ p
    have ihA := mark_callA π hπ p
    cases d <;> cases as <;> first
      | (simp only [selfA, Bool.false_eq_true] at hs; done)
      | (simp only [selfA, subA] at hs h
         simp only [markA, subA, clsA, Cls.under_tail, reduceCtorEq, and_false]
         first
           | exact ih _ _ _ _ _ _ hs h
           | exact ihA _ _ _ _ _ _ hs h
           | (obtain ⟨a', h'⟩ := ih _ false _ _ _ _ hs h; exact ⟨a', by simpa using h'⟩))
end

/-- In a function that calls itself by the name `f`, a self call jumps exactly when it is in tail
position. -/
theorem jump_iff_tail {f : Name} {e : Expr} {p : Path} {m a}
    (hs : selfE (some f) e p = true) (h : subE e p = some (.call m f a)) :
    (∃ a', subE (mark {} (some f) true e) p = some (.call .jump f a')) ↔ TailE e p := by
  obtain ⟨a', ha⟩ := mark_call {} rfl p (some f) true e f m a hs h
  rw [ha, ← cls_tail]
  by_cases hc : cls e p = .tail <;> simp [hc]

mutual
/-- The first rewrite of the help: in `r = f(..)`, then `r`, the call does not look like a tail
call, wherever the block is written. -/
theorem bound_not_reported (r : Name) (c : Expr) : ∀ p e,
    subE e p = some (.letE r c (.var r)) → cls e (p ++ [.letS]) = .neither
  | [], e, h => by
    simp only [subE, Option.some.injEq] at h
    subst h
    simp [cls]
  | d :: p, e, h => by
    have ih := bound_not_reported r c p
    have ihA := bound_not_reportedA r c p
    cases d <;> cases e <;> first
      | (simp only [List.cons_append, cls]; done)
      | (simp only [subE] at h
         simp only [List.cons_append, cls, Cls.under_neither, Cls.cross_neither]
         first | exact ih _ h | exact ihA _ h)
theorem bound_not_reportedA (r : Name) (c : Expr) : ∀ p as,
    subA as p = some (.letE r c (.var r)) → clsA as (p ++ [.letS]) = .neither
  | [], as, h => by cases as <;> simp [subA] at h
  | d :: p, as, h => by
    have ih := bound_not_reported r c p
    have ihA := bound_not_reportedA r c p
    cases d <;> cases as <;> first
      | (simp only [List.cons_append, clsA]; done)
      | (simp only [subA] at h
         simp only [List.cons_append, clsA, Cls.under_neither]
         first | exact ih _ h | exact ihA _ h)
end

end Emela.Tail
