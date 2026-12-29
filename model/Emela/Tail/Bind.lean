import Emela.Tail.PathsMark
import Emela.Tail.Same

/-!
# Tail calls: the first rewrite of the help

`bind_works`: writing `r = f(..)`, then `r`, for a call that W3102 reports takes the report away.
`bind_same` (`Same.lean`) says that the function goes on to do the same.
-/

namespace Emela.Tail

mutual
theorem sub_bind (r : Name) {m f a} : ∀ p e, cls e p ≠ .neither → subE e p = some (.call m f a) →
    subE (bindE r p e) p = some (.letE r (.call m f a) (.var r))
  | [], e, _, h => by simp only [subE, Option.some.injEq] at h; subst h; rfl
  | d :: p, e, hc, h => by
    have ih := sub_bind r (m := m) (f := f) (a := a) p
    have ihA := sub_bindA r (m := m) (f := f) (a := a) p
    cases d <;> cases e <;> first
      | (exact absurd rfl hc)
      | (simp only [cls, ne_eq, Cls.under_neither, Cls.cross_neither] at hc
         simp only [subE] at h
         simp only [bindE, subE]
         first | exact ih _ hc h | exact ihA _ hc h)
theorem sub_bindA (r : Name) {m f a} : ∀ p as, clsA as p ≠ .neither →
    subA as p = some (.call m f a) →
    subA (bindA r p as) p = some (.letE r (.call m f a) (.var r))
  | [], as, _, h => by cases as <;> simp [subA] at h
  | d :: p, as, hc, h => by
    have ih := sub_bind r (m := m) (f := f) (a := a) p
    have ihA := sub_bindA r (m := m) (f := f) (a := a) p
    cases d <;> cases as <;> first
      | (exact absurd rfl hc)
      | (simp only [clsA, ne_eq, Cls.under_neither] at hc
         simp only [subA] at h
         simp only [bindA, subA]
         first | exact ih _ hc h | exact ihA _ hc h)
end

/-- The call is now at `p`, then the right side of the binding, and is not reported there. -/
theorem bind_works (r : Name) {e p q m f a} (hc : cls e p = .lint q)
    (h : subE e p = some (.call m f a)) :
    subE (bindE r p e) p = some (.letE r (.call m f a) (.var r))
      ∧ cls (bindE r p e) (p ++ [.letS]) = .neither :=
  have h' := sub_bind r p e (by simp [hc]) h
  ⟨h', bound_not_reported r _ p _ h'⟩

end Emela.Tail
