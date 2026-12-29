import Emela.SoundDefs

/-!
# Lemmas on sets of resources and effects
-/

namespace Emela

theorem mem_runion {el : Elem} {a b : RSet} : el ∈ runion a b ↔ el ∈ a ∨ el ∈ b := by
  simp [runion]

theorem mem_rremove {el x : Elem} {r : RSet} : el ∈ rremove x r ↔ el ∈ r ∧ el ≠ x := by
  simp [rremove]

theorem rsubset_iff {a b : RSet} : rsubset a b = true ↔ ∀ el, el ∈ a → el ∈ b := by
  simp [rsubset]

theorem rsubset_refl (a : RSet) : rsubset a a = true := rsubset_iff.mpr fun _ h => h

theorem rsubset_trans {a b c : RSet} (h1 : rsubset a b = true) (h2 : rsubset b c = true) :
    rsubset a c = true :=
  rsubset_iff.mpr fun el h => rsubset_iff.mp h2 el (rsubset_iff.mp h1 el h)

/-! ## `rplaced` -/

theorem eff_mem_rplaced {η : Place} {r : RSet} {e : Name} :
    Elem.eff e ∈ rplaced η r ↔ Elem.eff e ∈ r := by
  simp only [rplaced, List.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    cases a with
    | eff e' => simp at h; subst h; exact ha
    | res g => simp at h
    | err tag0 => simp at h
  · intro h; exact ⟨.eff e, h, rfl⟩

theorem res_mem_rplaced {η : Place} {r : RSet} {g : Reg} :
    Elem.res g ∈ rplaced η r ↔ ∃ g', Elem.res g' ∈ r ∧ g'.placed η = g := by
  simp only [rplaced, List.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    cases a with
    | eff e' => simp at h
    | res g' => simp at h; exact ⟨g', ha, h⟩
    | err tag0 => simp at h
  · rintro ⟨g', hg, rfl⟩; exact ⟨.res g', hg, rfl⟩

theorem free_mem_rplaced {η : Place} {r : RSet} {id : Nat} :
    Elem.res (.free id) ∈ rplaced η r ↔ ∃ l, Elem.res (.free l) ∈ r ∧ η l = id := by
  rw [res_mem_rplaced]
  constructor
  · rintro ⟨g', hg, h⟩
    cases g' with
    | free l => simp [Reg.placed] at h; exact ⟨l, hg, h⟩
    | bound k => simp [Reg.placed] at h
  · rintro ⟨l, hl, rfl⟩; exact ⟨.free l, hl, rfl⟩

theorem err_mem_rplaced {η : Place} {r : RSet} {tag : Name} :
    Elem.err tag ∈ rplaced η r ↔ Elem.err tag ∈ r := by
  simp only [rplaced, List.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    cases a with
    | eff e' => simp at h
    | res g => simp at h
    | err t => simp at h; subst h; exact ha
  · intro h; exact ⟨.err tag, h, rfl⟩

/-- An element that is an error is the same wherever the resources are. -/
theorem isErr_mem_rplaced {η : Place} {r : RSet} {el : Elem} (h : el.isErr = true) :
    el ∈ rplaced η r ↔ el ∈ r := by
  cases el with
  | eff e => cases h
  | res g => cases h
  | err tag => exact err_mem_rplaced

theorem mem_rplain {r : RSet} {el : Elem} : el ∈ rplain r ↔ el ∈ r ∧ el.isErr = false := by
  simp [rplain]

theorem err_not_mem_rplain {r : RSet} {tag : Name} : Elem.err tag ∉ rplain r := by
  simp [rplain, Elem.isErr]

theorem rsubset_rplaced {η : Place} {a b : RSet} (h : rsubset a b = true) :
    rsubset (rplaced η a) (rplaced η b) = true := by
  rw [rsubset_iff] at h ⊢
  intro el hel
  simp only [rplaced, List.mem_map] at hel ⊢
  obtain ⟨x, hx, rfl⟩ := hel
  exact ⟨x, h x hx, rfl⟩

theorem rplaced_congr {η η' : Place} {r : RSet}
    (h : ∀ l, Elem.res (.free l) ∈ r → η l = η' l) : rplaced η r = rplaced η' r := by
  apply List.map_congr_left
  intro el hel
  cases el with
  | eff e => rfl
  | res g =>
    cases g with
    | free l => simp [Reg.placed, h l hel]
    | bound k => rfl

  | err tag0 => rfl
/-- What an `escape` leaves was there before it. -/
theorem mem_rcatch_sub {tag : Option Name} {r : RSet} {el : Elem} (h : el ∈ rcatch tag r) :
    el ∈ r := by
  cases tag with
  | some t => simp only [rcatch, rremove, List.mem_filter] at h; exact h.1
  | none => exact (mem_rplain.mp h).1

/-- An `escape` takes nothing out of R. -/
theorem mem_rcatch_of_not_err {tag : Option Name} {r : RSet} {el : Elem} (h : el ∈ r)
    (he : el.isErr = false) : el ∈ rcatch tag r := by
  cases tag with
  | some t =>
    simp only [rcatch, rremove, List.mem_filter]
    refine ⟨h, ?_⟩
    cases el with
    | eff e => simp
    | res g => simp
    | err t' => cases he
  | none => exact mem_rplain.mpr ⟨h, he⟩

/-! ## `ropen` and `regsOpen` -/

theorem mem_regsOpen {k : Nat} {s set : List Reg} {g : Reg} :
    g ∈ regsOpen k s set ↔ (g ∈ set ∧ g ≠ .bound k) ∨ (Reg.bound k ∈ set ∧ g ∈ s) := by
  simp only [regsOpen, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, h⟩
    cases a with
    | free l => simp at h; subst h; exact .inl ⟨ha, by simp⟩
    | bound j =>
      by_cases hj : j = k
      · subst hj; simp at h; exact .inr ⟨ha, h⟩
      · simp [hj] at h; subst h; exact .inl ⟨ha, by simp [hj]⟩
  · rintro (⟨hg, hne⟩ | ⟨hb, hs⟩)
    · refine ⟨g, hg, ?_⟩
      cases g with
      | free l => simp
      | bound j =>
        have : j ≠ k := fun h => hne (by rw [h])
        simp [this]
    · exact ⟨.bound k, hb, by simp [hs]⟩

theorem eff_mem_ropen {k : Nat} {s : List Reg} {r : RSet} {e : Name} :
    Elem.eff e ∈ ropen k s r ↔ Elem.eff e ∈ r := by
  simp only [ropen, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, h⟩
    cases a with
    | eff e' => simp at h; subst h; exact ha
    | res g' =>
      cases g' with
      | free l => simp at h
      | bound j => by_cases hj : j = k <;> simp [hj] at h
    | err tag0 => simp at h
  · intro h; exact ⟨.eff e, h, by simp⟩

theorem res_mem_ropen {k : Nat} {s : List Reg} {r : RSet} {g : Reg} :
    Elem.res g ∈ ropen k s r ↔
      (Elem.res g ∈ r ∧ g ≠ .bound k) ∨ (Elem.res (.bound k) ∈ r ∧ g ∈ s) := by
  simp only [ropen, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, h⟩
    cases a with
    | eff e => simp at h
    | res g' =>
      cases g' with
      | free l => simp at h; subst h; exact .inl ⟨ha, by simp⟩
      | bound j =>
        by_cases hj : j = k
        · subst hj; simp at h; exact .inr ⟨ha, h⟩
        · simp [hj] at h; subst h; exact .inl ⟨ha, by simp [hj]⟩
    | err tag0 => simp at h
  · rintro (⟨hg, hne⟩ | ⟨hb, hs⟩)
    · refine ⟨.res g, hg, ?_⟩
      cases g with
      | free l => simp
      | bound j =>
        have : j ≠ k := fun h => hne (by rw [h])
        simp [this]
    · exact ⟨.res (.bound k), hb, by simp [hs]⟩

theorem err_mem_ropen {k : Nat} {s : List Reg} {r : RSet} {tag : Name} :
    Elem.err tag ∈ ropen k s r ↔ Elem.err tag ∈ r := by
  simp only [ropen, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, h⟩
    cases a with
    | eff e' => simp at h
    | res g' =>
      cases g' with
      | free l => simp at h
      | bound j => by_cases hj : j = k <;> simp [hj] at h
    | err t => simp at h; subst h; exact ha
  · intro h; exact ⟨.err tag, h, by simp⟩

theorem rsubset_ropen {k : Nat} {s s' : List Reg} {a b : RSet} (h : rsubset a b = true)
    (hs : ∀ g, g ∈ s → g ∈ s') : rsubset (ropen k s a) (ropen k s' b) = true := by
  rw [rsubset_iff] at h ⊢
  intro el hel
  cases el with
  | eff e => exact eff_mem_ropen.mpr (h _ (eff_mem_ropen.mp hel))
  | res g =>
    rcases res_mem_ropen.mp hel with ⟨hg, hne⟩ | ⟨hb, hgs⟩
    · exact res_mem_ropen.mpr (.inl ⟨h _ hg, hne⟩)
    · exact res_mem_ropen.mpr (.inr ⟨h _ hb, hs _ hgs⟩)

  | err tag0 => exact err_mem_ropen.mpr (h _ (err_mem_ropen.mp hel))
/-! ## `rclose` -/

theorem Reg.close_eq_free {n k l : Nat} {g : Reg} (h : g.close n k = .free l) :
    g = .free l ∧ l ≠ n := by
  cases g with
  | free l' =>
    by_cases hl : l' = n
    · simp [Reg.close, hl] at h
    · simp [Reg.close, hl] at h; subst h; exact ⟨rfl, hl⟩
  | bound j => simp [Reg.close] at h

theorem Reg.close_eq_bound {n k j : Nat} {g : Reg} (h : g.close n k = .bound j) :
    (g = .free n ∧ j = k) ∨ g = .bound j := by
  cases g with
  | free l' =>
    by_cases hl : l' = n
    · simp [Reg.close, hl] at h; exact .inl ⟨by rw [hl], h.symm⟩
    · simp [Reg.close, hl] at h
  | bound j' => simp [Reg.close] at h; exact .inr (by rw [h])

theorem eff_mem_rclose {n k : Nat} {r : RSet} {e : Name} :
    Elem.eff e ∈ rclose n k r ↔ Elem.eff e ∈ r := by
  simp only [rclose, List.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    cases a with
    | eff e' => simp at h; subst h; exact ha
    | res g => simp at h
    | err tag0 => simp at h
  · intro h; exact ⟨.eff e, h, rfl⟩

theorem err_mem_rclose {n k : Nat} {r : RSet} {tag : Name} :
    Elem.err tag ∈ rclose n k r ↔ Elem.err tag ∈ r := by
  simp only [rclose, List.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    cases a with
    | eff e' => simp at h
    | res g => simp at h
    | err t => simp at h; subst h; exact ha
  · intro h; exact ⟨.err tag, h, rfl⟩

theorem res_mem_rclose {n k : Nat} {r : RSet} {g : Reg} :
    Elem.res g ∈ rclose n k r ↔ ∃ g', Elem.res g' ∈ r ∧ g'.close n k = g := by
  simp only [rclose, List.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    cases a with
    | eff e' => simp at h
    | res g' => simp at h; exact ⟨g', ha, h⟩
    | err tag0 => simp at h
  · rintro ⟨g', hg, rfl⟩; exact ⟨.res g', hg, rfl⟩

end Emela
