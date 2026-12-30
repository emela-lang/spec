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

/-! ## Which resources a set names -/

theorem rnames_iff {g : Reg} {r : RSet} :
    rnames g r = true ↔ Elem.res g ∈ r ∨ ∃ t, Elem.carry t g ∈ r := by
  simp only [rnames, List.any_eq_true]
  constructor
  · rintro ⟨el, hel, h⟩
    cases el with
    | eff e => cases h
    | res g' => simp at h; subst h; exact .inl hel
    | err t => cases h
    | carry t g' => simp at h; subst h; exact .inr ⟨t, hel⟩
  · rintro (h | ⟨t, h⟩)
    · exact ⟨_, h, by simp⟩
    · exact ⟨_, h, by simp⟩

theorem rnames_mono {g : Reg} {a b : RSet} (h : ∀ el, el ∈ a → el ∈ b)
    (hg : rnames g a = true) : rnames g b = true := by
  rcases rnames_iff.mp hg with hg | ⟨t, hg⟩
  · exact rnames_iff.mpr (.inl (h _ hg))
  · exact rnames_iff.mpr (.inr ⟨t, h _ hg⟩)

theorem rnames_runion {g : Reg} {a b : RSet} :
    rnames g (runion a b) = true ↔ rnames g a = true ∨ rnames g b = true := by
  simp [rnames, runion]

theorem rnames_append {g : Reg} {a b : RSet} :
    rnames g (a ++ b) = true ↔ rnames g a = true ∨ rnames g b = true := by
  simp [rnames]

theorem rnames_map_res {g : Reg} {s : List Reg} : rnames g (s.map .res) = true ↔ g ∈ s := by
  simp [rnames]

theorem rnames_map_carry {g : Reg} {t : Name} {s : List Reg} :
    rnames g (s.map (.carry t)) = true ↔ g ∈ s := by
  simp [rnames]

theorem rnames_map_err {g : Reg} {l : List Name} : rnames g (l.map .err) = false := by
  simp [rnames]

theorem rcarries_false {g : Reg} {r : RSet} (h : rcarries g r = false) :
    ∀ t, Elem.carry t g ∉ r := by
  intro t ht
  have : rcarries g r = true := List.any_eq_true.mpr ⟨_, ht, by simp⟩
  rw [h] at this
  cases this

/-- What a with leaves of the R and the E of its body does not name what it made. -/
theorem rnames_out {g x : Reg} {r : RSet} (hc : rcarries x r = false)
    (h : rnames g (rremove (.res x) r) = true) : rnames g r = true ∧ g ≠ x := by
  rcases rnames_iff.mp h with h | ⟨t, h⟩
  · obtain ⟨h, hne⟩ := mem_rremove.mp h
    exact ⟨rnames_iff.mpr (.inl h), fun e => hne (by rw [e])⟩
  · have h' := (mem_rremove.mp h).1
    refine ⟨rnames_iff.mpr (.inr ⟨t, h'⟩), fun e => ?_⟩
    subst e
    exact rcarries_false hc t h'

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
    | carry t0 g0 => simp at h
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
    | carry t0 g0 => simp at h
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
    | carry t0 g0 => simp at h
  · intro h; exact ⟨.err tag, h, rfl⟩

theorem mem_rplain {r : RSet} {el : Elem} : el ∈ rplain r ↔ el ∈ r ∧ el.isErr = false := by
  simp [rplain]

theorem err_not_mem_rplain {r : RSet} {tag : Name} : Elem.err tag ∉ rplain r := by
  simp [rplain, Elem.isErr]

theorem carry_mem_rplaced {η : Place} {r : RSet} {t : Name} {g : Reg} :
    Elem.carry t g ∈ rplaced η r ↔ ∃ g', Elem.carry t g' ∈ r ∧ g'.placed η = g := by
  simp only [rplaced, List.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    cases a with
    | carry t' g' => simp at h; obtain ⟨rfl, h⟩ := h; exact ⟨g', ha, h⟩
    | _ => simp at h
  · rintro ⟨g', hg, rfl⟩; exact ⟨.carry t g', hg, rfl⟩

theorem rnames_rplaced {η : Place} {r : RSet} {g : Reg} :
    rnames g (rplaced η r) = true ↔ ∃ g', rnames g' r = true ∧ g'.placed η = g := by
  simp only [rnames_iff, res_mem_rplaced, carry_mem_rplaced]
  constructor
  · rintro (⟨g', h, hg⟩ | ⟨t, g', h, hg⟩)
    · exact ⟨g', .inl h, hg⟩
    · exact ⟨g', .inr ⟨t, h⟩, hg⟩
  · rintro ⟨g', h | ⟨t, h⟩, hg⟩
    · exact .inl ⟨g', h, hg⟩
    · exact .inr ⟨t, g', h, hg⟩

/-- An element of E is placed as the resource it carries is. -/
theorem err_rplaced_congr {η η' : Place} {a b : RSet} {el : Elem} (he : el.isErr = true)
    (hη : ∀ t l, Elem.carry t (.free l) ∈ a → η l = η' l)
    (hsub : ∀ x, x ∈ a → x.isErr = true → x ∈ b) (h : el ∈ rplaced η a) : el ∈ rplaced η' b := by
  cases el with
  | eff e => cases he
  | res g => cases he
  | err t => exact err_mem_rplaced.mpr (hsub _ (err_mem_rplaced.mp h) rfl)
  | carry t g =>
    obtain ⟨g', hg', rfl⟩ := carry_mem_rplaced.mp h
    refine carry_mem_rplaced.mpr ⟨g', hsub _ hg' rfl, ?_⟩
    cases g' with
    | free l => simp [Reg.placed, hη t l hg']
    | bound k => rfl

/-- The E of the body of a with, seen from outside it. -/
theorem err_out {η : Place} {n id : Nat} {rb : RSet} {el : Elem}
    (hc : rcarries (.free n) rb = false) (h : el ∈ rplaced (η.set n id) rb)
    (he : el.isErr = true) : el ∈ rplaced η (rremove (.res (.free n)) rb) := by
  refine err_rplaced_congr he (fun t l hl => ?_) (fun x hx hx' => ?_) h
  · have : l ≠ n := fun e => rcarries_false hc t (by rw [← e]; exact hl)
    simp [Place.set, this]
  · refine mem_rremove.mpr ⟨hx, fun e => ?_⟩
    rw [e] at hx'
    cases hx'

theorem rsubset_rplaced {η : Place} {a b : RSet} (h : rsubset a b = true) :
    rsubset (rplaced η a) (rplaced η b) = true := by
  rw [rsubset_iff] at h ⊢
  intro el hel
  simp only [rplaced, List.mem_map] at hel ⊢
  obtain ⟨x, hx, rfl⟩ := hel
  exact ⟨x, h x hx, rfl⟩

theorem rplaced_congr {η η' : Place} {r : RSet}
    (h : ∀ l, rnames (.free l) r = true → η l = η' l) : rplaced η r = rplaced η' r := by
  apply List.map_congr_left
  intro el hel
  cases el with
  | eff e => rfl
  | res g =>
    cases g with
    | free l => simp [Reg.placed, h l (rnames_iff.mpr (.inl hel))]
    | bound k => rfl
  | err tag0 => rfl
  | carry t0 g0 =>
    cases g0 with
    | free l => simp [Reg.placed, h l (rnames_iff.mpr (.inr ⟨t0, hel⟩))]
    | bound k => rfl

/-- What an `escape` leaves was there before it. -/
theorem mem_rcatch_sub {tag : Option Name} {r : RSet} {el : Elem} (h : el ∈ rcatch tag r) :
    el ∈ r := by
  cases tag with
  | some t => simp only [rcatch, List.mem_filter] at h; exact h.1
  | none => exact (mem_rplain.mp h).1

/-- An `escape` takes nothing out of R, and of E only what is of its tag. -/
theorem mem_rcatch_some {t : Name} {r : RSet} {el : Elem} (h : el ∈ r)
    (he : el.tag? ≠ some t) : el ∈ rcatch (some t) r := by
  simp only [rcatch, List.mem_filter]
  exact ⟨h, by simpa using he⟩

theorem mem_rcatch_of_not_err {tag : Option Name} {r : RSet} {el : Elem} (h : el ∈ r)
    (he : el.isErr = false) : el ∈ rcatch tag r := by
  cases tag with
  | some t =>
    refine mem_rcatch_some h ?_
    cases el <;> simp [Elem.isErr] at he <;> simp [Elem.tag?]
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
    | carry t0 g0 =>
      cases g0 with
      | free l => simp at h
      | bound j => by_cases hj : j = k <;> simp [hj] at h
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
    | carry t0 g0 =>
      cases g0 with
      | free l => simp at h
      | bound j => by_cases hj : j = k <;> simp [hj] at h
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
    | carry t0 g0 =>
      cases g0 with
      | free l => simp at h
      | bound j => by_cases hj : j = k <;> simp [hj] at h
  · intro h; exact ⟨.err tag, h, by simp⟩

theorem carry_mem_ropen {k : Nat} {s : List Reg} {r : RSet} {t : Name} {g : Reg} :
    Elem.carry t g ∈ ropen k s r ↔
      (Elem.carry t g ∈ r ∧ g ≠ .bound k) ∨ (Elem.carry t (.bound k) ∈ r ∧ g ∈ s) := by
  simp only [ropen, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, h⟩
    cases a with
    | eff e => simp at h
    | err t => simp at h
    | res g' =>
      cases g' with
      | free l => simp at h
      | bound j => by_cases hj : j = k <;> simp [hj] at h
    | carry t' g' =>
      cases g' with
      | free l => simp at h; obtain ⟨rfl, rfl⟩ := h; exact .inl ⟨ha, by simp⟩
      | bound j =>
        by_cases hj : j = k
        · subst hj; simp at h; obtain ⟨h, rfl⟩ := h; exact .inr ⟨ha, h⟩
        · simp [hj] at h; obtain ⟨rfl, rfl⟩ := h; exact .inl ⟨ha, by simp [hj]⟩
  · rintro (⟨hg, hne⟩ | ⟨hb, hs⟩)
    · refine ⟨.carry t g, hg, ?_⟩
      cases g with
      | free l => simp
      | bound j =>
        have : j ≠ k := fun h => hne (by rw [h])
        simp [this]
    · exact ⟨.carry t (.bound k), hb, by simp [hs]⟩

theorem rnames_ropen {k : Nat} {s : List Reg} {r : RSet} {g : Reg} :
    rnames g (ropen k s r) = true ↔
      (rnames g r = true ∧ g ≠ .bound k) ∨ (rnames (.bound k) r = true ∧ g ∈ s) := by
  simp only [rnames_iff, res_mem_ropen, carry_mem_ropen]
  constructor
  · rintro ((⟨h, hn⟩ | ⟨h, hs⟩) | ⟨t, ⟨h, hn⟩ | ⟨h, hs⟩⟩)
    · exact .inl ⟨.inl h, hn⟩
    · exact .inr ⟨.inl h, hs⟩
    · exact .inl ⟨.inr ⟨t, h⟩, hn⟩
    · exact .inr ⟨.inr ⟨t, h⟩, hs⟩
  · rintro (⟨h | ⟨t, h⟩, hn⟩ | ⟨h | ⟨t, h⟩, hs⟩)
    · exact .inl (.inl ⟨h, hn⟩)
    · exact .inr ⟨t, .inl ⟨h, hn⟩⟩
    · exact .inl (.inr ⟨h, hs⟩)
    · exact .inr ⟨t, .inr ⟨h, hs⟩⟩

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
  | carry t g =>
    rcases carry_mem_ropen.mp hel with ⟨hg, hne⟩ | ⟨hb, hgs⟩
    · exact carry_mem_ropen.mpr (.inl ⟨h _ hg, hne⟩)
    · exact carry_mem_ropen.mpr (.inr ⟨h _ hb, hs _ hgs⟩)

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
    | carry t0 g0 => simp at h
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
    | carry t0 g0 => simp at h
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
    | carry t0 g0 => simp at h
  · rintro ⟨g', hg, rfl⟩; exact ⟨.res g', hg, rfl⟩

theorem carry_mem_rclose {n k : Nat} {r : RSet} {t : Name} {g : Reg} :
    Elem.carry t g ∈ rclose n k r ↔ ∃ g', Elem.carry t g' ∈ r ∧ g'.close n k = g := by
  simp only [rclose, List.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    cases a with
    | carry t' g' => simp at h; obtain ⟨rfl, h⟩ := h; exact ⟨g', ha, h⟩
    | _ => simp at h
  · rintro ⟨g', hg, rfl⟩; exact ⟨.carry t g', hg, rfl⟩

theorem rnames_rclose {n k : Nat} {r : RSet} {g : Reg} :
    rnames g (rclose n k r) = true ↔ ∃ g', rnames g' r = true ∧ g'.close n k = g := by
  simp only [rnames_iff, res_mem_rclose, carry_mem_rclose]
  constructor
  · rintro (⟨g', h, hg⟩ | ⟨t, g', h, hg⟩)
    · exact ⟨g', .inl h, hg⟩
    · exact ⟨g', .inr ⟨t, h⟩, hg⟩
  · rintro ⟨g', h | ⟨t, h⟩, hg⟩
    · exact .inl ⟨g', h, hg⟩
    · exact .inr ⟨t, g', h, hg⟩

end Emela
