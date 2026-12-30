import Emela.SetLemmas

/-!
# Lemmas on types
-/

namespace Emela

/-! ## `sub` -/

theorem Ty.sub_refl (t : Ty) : t.sub t = true := by
  induction t with
  | unit => simp [Ty.sub]
  | int => simp [Ty.sub]
  | res iface set => simp [Ty.sub]
  | state a set _ => simp [Ty.sub]
  | fn p ret uses _ ihr => simp [Ty.sub, ihr, rsubset_refl]

theorem Ty.sub_res_inv {a : Ty} {j : Name} {t : List Reg} (h : a.sub (.res j t) = true) :
    ∃ s, a = .res j s ∧ ∀ g, g ∈ s → g ∈ t := by
  cases a with
  | res i s => simp [Ty.sub] at h; obtain ⟨rfl, hs⟩ := h; exact ⟨s, rfl, hs⟩
  | _ => simp [Ty.sub] at h

theorem Ty.sub_fn_inv {a q v : Ty} {s : RSet} (h : a.sub (.fn q v s) = true) :
    ∃ u r, a = .fn q u r ∧ u.sub v = true ∧ rsubset r s = true := by
  cases a with
  | fn p u r => simp [Ty.sub] at h; obtain ⟨⟨rfl, hu⟩, hr⟩ := h; exact ⟨u, r, rfl, hu, hr⟩
  | _ => simp [Ty.sub] at h

theorem Ty.sub_of_simple {a b : Ty} (hb : b.simple = true) (h : a.sub b = true) : a = b := by
  cases b <;> simp [Ty.simple] at hb <;> cases a <;> simp [Ty.sub] at h <;> rfl

theorem Ty.sub_trans {a b c : Ty} (h1 : a.sub b = true) (h2 : b.sub c = true) :
    a.sub c = true := by
  induction a generalizing b c with
  | unit =>
    cases b <;> simp [Ty.sub] at h1
    exact h2
  | int =>
    cases b <;> simp [Ty.sub] at h1
    exact h2
  | res i s =>
    cases b <;> simp [Ty.sub] at h1
    cases c <;> simp [Ty.sub] at h2
    obtain ⟨rfl, hs⟩ := h1
    obtain ⟨rfl, ht⟩ := h2
    simp only [Ty.sub, beq_self_eq_true, Bool.true_and, List.all_eq_true, List.contains_iff_mem]
    intro g hg
    exact ht g (hs g hg)
  | state a s _ =>
    cases b <;> simp [Ty.sub] at h1
    cases c <;> simp [Ty.sub] at h2
    obtain ⟨rfl, hs⟩ := h1
    obtain ⟨rfl, ht⟩ := h2
    simp only [Ty.sub, beq_self_eq_true, Bool.true_and, List.all_eq_true, List.contains_iff_mem]
    intro g hg
    exact ht g (hs g hg)
  | fn p u r _ ihu =>
    cases b <;> simp [Ty.sub] at h1
    cases c <;> simp [Ty.sub] at h2
    obtain ⟨⟨rfl, hu⟩, hr⟩ := h1
    obtain ⟨⟨rfl, hv⟩, hs⟩ := h2
    simp [Ty.sub, ihu hu hv, rsubset_trans hr hs]

/-! ## Simple types -/

theorem Ty.simple_placed {t : Ty} {η : Place} (h : t.simple = true) : t.placed η = t := by
  cases t <;> simp [Ty.simple] at h <;> rfl

theorem Ty.simple_wf {t : Ty} {k : Nat} (h : t.simple = true) : t.wf k := by
  cases t <;> simp [Ty.simple] at h <;> simp [Ty.wf]

theorem Ty.simple_mentions {t : Ty} {g : Reg} (h : t.simple = true) : t.mentions g = false := by
  cases t <;> simp [Ty.simple] at h <;> simp [Ty.mentions]

/-! ## Types without resources of the context -/

theorem regs_placed_id {η : Place} {set : List Reg} (h : ∀ l, Reg.free l ∉ set) :
    set.map (Reg.placed η) = set := by
  have : set.map (Reg.placed η) = set.map id := by
    apply List.map_congr_left
    intro g hg
    cases g with
    | free l => exact absurd hg (h l)
    | bound k => rfl
  simpa using this

theorem rplaced_id {η : Place} {r : RSet} (h : ∀ l, Elem.res (.free l) ∉ r) : rplaced η r = r := by
  have : rplaced η r = r.map id := by
    apply List.map_congr_left
    intro el hel
    cases el with
    | eff e => rfl
    | res g =>
      cases g with
      | free l => exact absurd hel (h l)
      | bound k => rfl
    | err tag0 => simp
  simpa using this

theorem Ty.written_no_free {l : Nat} : ∀ {t : Ty} {k : Nat}, t.written k = true →
    t.mentions (.free l) = false := by
  intro t
  induction t with
  | unit => intro k _; simp [Ty.mentions]
  | int => intro k _; simp [Ty.mentions]
  | res i set =>
    intro k h
    simp only [Ty.written, List.all_eq_true] at h
    simp only [Ty.mentions, List.contains_eq_mem, decide_eq_false_iff_not]
    intro hmem
    have := h _ hmem
    simp at this
  | state a set iha =>
    intro k h
    simp only [Ty.written, Bool.and_eq_true, List.all_eq_true] at h
    have hmem : Reg.free l ∉ set := by
      intro hmem
      have := h.2 _ hmem
      simp at this
    simp [Ty.mentions, iha h.1, hmem]
  | fn p ret uses ihp ihr =>
    intro k h
    simp only [Ty.written, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hp, hr⟩, hu⟩ := h
    have hmem : Elem.res (.free l) ∉ uses := by
      intro hmem
      have := hu _ hmem
      simp at this
    simp [Ty.mentions, ihp hp, ihr hr, hmem]

theorem Ty.placed_of_no_free {η : Place} : ∀ {t : Ty}, (∀ l, t.mentions (.free l) = false) →
    t.placed η = t := by
  intro t
  induction t with
  | unit => intro _; rfl
  | int => intro _; rfl
  | res i set =>
    intro h
    simp only [Ty.placed]
    rw [regs_placed_id]
    intro l hl
    have := h l
    simp [Ty.mentions, hl] at this
  | state a set iha =>
    intro h
    have ha : ∀ l, a.mentions (.free l) = false := fun l => by
      have := h l; simp [Ty.mentions] at this; exact this.1
    have hs : ∀ l, Reg.free l ∉ set := fun l => by
      have := h l; simp [Ty.mentions] at this; exact this.2
    simp only [Ty.placed, iha ha, regs_placed_id hs]
  | fn p ret uses ihp ihr =>
    intro h
    have hp : ∀ l, p.mentions (.free l) = false := fun l => by
      have := h l; simp [Ty.mentions] at this; exact this.1.1
    have hr : ∀ l, ret.mentions (.free l) = false := fun l => by
      have := h l; simp [Ty.mentions] at this; exact this.1.2
    have hu : ∀ l, Elem.res (.free l) ∉ uses := fun l => by
      have := h l; simp [Ty.mentions] at this; exact this.2
    simp only [Ty.placed, ihp hp, ihr hr, rplaced_id hu]

theorem Ty.written_placed {η : Place} {t : Ty} {k : Nat} (h : t.written k = true) :
    t.placed η = t :=
  Ty.placed_of_no_free fun _ => Ty.written_no_free h

theorem Ty.written_wf : ∀ {t : Ty} {k : Nat}, t.written k = true → t.wf k := by
  intro t
  induction t with
  | unit => intro k _; simp [Ty.wf]
  | int => intro k _; simp [Ty.wf]
  | res i set =>
    intro k h
    simp only [Ty.written, List.all_eq_true] at h
    intro j hj
    have := h _ hj
    simpa using this
  | state a set iha =>
    intro k h
    simp only [Ty.written, Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨iha h.1, ?_⟩
    intro j hj
    have := h.2 _ hj
    simpa using this
  | fn p ret uses _ ihr =>
    intro k h
    simp only [Ty.written, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hp, hr⟩, hu⟩ := h
    refine ⟨hp, ihr hr, ?_⟩
    intro j hj
    have := hu _ hj
    simpa using this

/-! ## `placed` -/

theorem Ty.placed_congr {η η' : Place} : ∀ {t : Ty},
    (∀ l, t.mentions (.free l) = true → η l = η' l) → t.placed η = t.placed η' := by
  intro t
  induction t with
  | unit => intro _; rfl
  | int => intro _; rfl
  | res i set =>
    intro h
    simp only [Ty.placed]
    congr 1
    apply List.map_congr_left
    intro g hg
    cases g with
    | free l => simp [Reg.placed, h l (by simp [Ty.mentions, hg])]
    | bound k => rfl
  | state a set iha =>
    intro h
    simp only [Ty.placed]
    rw [iha (fun l hl => h l (by simp [Ty.mentions, hl]))]
    congr 1
    apply List.map_congr_left
    intro g hg
    cases g with
    | free l => simp [Reg.placed, h l (by simp [Ty.mentions, hg])]
    | bound k => rfl
  | fn p ret uses ihp ihr =>
    intro h
    simp only [Ty.placed]
    rw [ihp (fun l hl => h l (by simp [Ty.mentions, hl])),
      ihr (fun l hl => h l (by simp [Ty.mentions, hl])),
      rplaced_congr (fun l hl => h l (by simp [Ty.mentions, hl]))]

theorem Ty.mentions_under {n l : Nat} : ∀ {t : Ty}, t.under n → t.mentions (.free l) = true →
    l < n := by
  intro t
  induction t with
  | unit => intro _ h; simp [Ty.mentions] at h
  | int => intro _ h; simp [Ty.mentions] at h
  | res i set =>
    intro hu h
    simp [Ty.mentions] at h
    exact hu l h
  | state a set iha =>
    intro hu h
    simp [Ty.mentions] at h
    rcases h with h | h
    · exact iha hu.1 h
    · exact hu.2 l h
  | fn p ret uses ihp ihr =>
    intro hu h
    obtain ⟨hp, hr, huses⟩ := hu
    simp [Ty.mentions] at h
    rcases h with (h | h) | h
    · exact ihp hp h
    · exact ihr hr h
    · exact huses l h

theorem Ty.under_of_mentions {n : Nat} : ∀ {t : Ty},
    (∀ l, t.mentions (.free l) = true → l < n) → t.under n := by
  intro t
  induction t with
  | unit => intro _; trivial
  | int => intro _; trivial
  | res i set =>
    intro h l hl
    exact h l (by simp [Ty.mentions, hl])
  | state a set iha =>
    intro h
    exact ⟨iha fun l hl => h l (by simp [Ty.mentions, hl]),
      fun l hl => h l (by simp [Ty.mentions, hl])⟩
  | fn p ret uses ihp ihr =>
    intro h
    exact ⟨ihp fun l hl => h l (by simp [Ty.mentions, hl]),
      ihr fun l hl => h l (by simp [Ty.mentions, hl]),
      fun l hl => h l (by simp [Ty.mentions, hl])⟩

theorem Ty.placed_congr_under {η η' : Place} {n : Nat} {t : Ty} (hu : t.under n)
    (h : ∀ l, l < n → η l = η' l) : t.placed η = t.placed η' :=
  Ty.placed_congr fun l hl => h l (Ty.mentions_under hu hl)

theorem Ty.sub_placed {η : Place} : ∀ {a b : Ty}, a.sub b = true →
    (a.placed η).sub (b.placed η) = true := by
  intro a
  induction a with
  | unit => intro b h; cases b <;> simp [Ty.sub] at h; simp [Ty.placed, Ty.sub]
  | int => intro b h; cases b <;> simp [Ty.sub] at h; simp [Ty.placed, Ty.sub]
  | res i s =>
    intro b h
    cases b <;> simp [Ty.sub] at h
    obtain ⟨rfl, hs⟩ := h
    simp only [Ty.placed, Ty.sub, beq_self_eq_true, Bool.true_and, List.all_eq_true,
      List.contains_iff_mem, List.mem_map]
    rintro g ⟨g', hg', rfl⟩
    exact ⟨g', hs g' hg', rfl⟩
  | state a s _ =>
    intro b h
    cases b <;> simp [Ty.sub] at h
    obtain ⟨rfl, hs⟩ := h
    simp only [Ty.placed, Ty.sub, beq_self_eq_true, Bool.true_and, List.all_eq_true,
      List.contains_iff_mem, List.mem_map]
    rintro g ⟨g', hg', rfl⟩
    exact ⟨g', hs g' hg', rfl⟩
  | fn p u r _ ihu =>
    intro b h
    cases b <;> simp [Ty.sub] at h
    obtain ⟨⟨rfl, hu⟩, hr⟩ := h
    simp [Ty.placed, Ty.sub, ihu hu, rsubset_rplaced hr]

/-! ## `open` -/

theorem regsOpen_placed {η : Place} {k : Nat} {s : List Reg} : ∀ {set : List Reg},
    (regsOpen k s set).map (Reg.placed η)
      = regsOpen k (s.map (Reg.placed η)) (set.map (Reg.placed η)) := by
  intro set
  induction set with
  | nil => simp [regsOpen]
  | cons g rest ih =>
    simp only [regsOpen] at ih ⊢
    simp only [List.flatMap_cons, List.map_append, List.map_cons, ih]
    cases g with
    | free l => simp [Reg.placed]
    | bound j => by_cases hj : j = k <;> simp [Reg.placed, hj]

theorem ropen_placed {η : Place} {k : Nat} {s : List Reg} : ∀ {r : RSet},
    rplaced η (ropen k s r) = ropen k (s.map (Reg.placed η)) (rplaced η r) := by
  intro r
  induction r with
  | nil => simp [ropen, rplaced]
  | cons el rest ih =>
    simp only [ropen, rplaced] at ih ⊢
    simp only [List.flatMap_cons, List.map_append, List.map_cons, ih]
    cases el with
    | eff e => simp
    | res g =>
      cases g with
      | free l => simp [Reg.placed]
      | bound j => by_cases hj : j = k <;> simp [Reg.placed, hj]

    | err tag0 => simp
theorem Ty.placed_open {η : Place} {s : List Reg} : ∀ {t : Ty} {k : Nat},
    (t.open s k).placed η = (t.placed η).open (s.map (Reg.placed η)) k := by
  intro t
  induction t with
  | unit => intro k; rfl
  | int => intro k; rfl
  | res i set => intro k; simp [Ty.open, Ty.placed, regsOpen_placed]
  | state a set _ => intro k; simp [Ty.open, Ty.placed, regsOpen_placed]
  | fn p ret uses _ ihr => intro k; simp [Ty.open, Ty.placed, ihr, ropen_placed]

theorem Ty.sub_open {S S' : List Reg} (hS : ∀ g, g ∈ S → g ∈ S') : ∀ {a b : Ty} {k : Nat},
    a.sub b = true → (a.open S k).sub (b.open S' k) = true := by
  intro a
  induction a with
  | unit => intro b k h; cases b <;> simp [Ty.sub] at h; simp [Ty.open, Ty.sub]
  | int => intro b k h; cases b <;> simp [Ty.sub] at h; simp [Ty.open, Ty.sub]
  | res i s =>
    intro b k h
    cases b <;> simp [Ty.sub] at h
    obtain ⟨rfl, hs⟩ := h
    simp only [Ty.open, Ty.sub, beq_self_eq_true, Bool.true_and, List.all_eq_true,
      List.contains_iff_mem]
    intro g hg
    rcases mem_regsOpen.mp hg with ⟨hg, hne⟩ | ⟨hb, hgs⟩
    · exact mem_regsOpen.mpr (.inl ⟨hs g hg, hne⟩)
    · exact mem_regsOpen.mpr (.inr ⟨hs _ hb, hS g hgs⟩)
  | state a s _ =>
    intro b k h
    cases b <;> simp [Ty.sub] at h
    obtain ⟨rfl, hs⟩ := h
    simp only [Ty.open, Ty.sub, beq_self_eq_true, Bool.true_and, List.all_eq_true,
      List.contains_iff_mem]
    intro g hg
    rcases mem_regsOpen.mp hg with ⟨hg, hne⟩ | ⟨hb, hgs⟩
    · exact mem_regsOpen.mpr (.inl ⟨hs g hg, hne⟩)
    · exact mem_regsOpen.mpr (.inr ⟨hs _ hb, hS g hgs⟩)
  | fn p u r _ ihu =>
    intro b k h
    cases b <;> simp [Ty.sub] at h
    obtain ⟨⟨rfl, hu⟩, hr⟩ := h
    simp [Ty.open, Ty.sub, ihu hu, rsubset_ropen hr hS]

/-! ## Well-formed types -/

theorem regsOpen_id {k : Nat} {S : List Reg} : ∀ {set : List Reg}, Reg.bound k ∉ set →
    regsOpen k S set = set := by
  intro set
  induction set with
  | nil => intro _; simp [regsOpen]
  | cons g rest ih =>
    intro h
    simp only [List.mem_cons, not_or] at h
    simp only [regsOpen] at ih ⊢
    simp only [List.flatMap_cons, ih h.2]
    cases g with
    | free l => simp
    | bound j =>
      have : j ≠ k := fun hj => h.1 (by rw [hj])
      simp [this]

theorem ropen_id {k : Nat} {S : List Reg} : ∀ {r : RSet}, Elem.res (.bound k) ∉ r →
    ropen k S r = r := by
  intro r
  induction r with
  | nil => intro _; simp [ropen]
  | cons el rest ih =>
    intro h
    simp only [List.mem_cons, not_or] at h
    simp only [ropen] at ih ⊢
    simp only [List.flatMap_cons, ih h.2]
    cases el with
    | eff e => simp
    | res g =>
      cases g with
      | free l => simp
      | bound j =>
        have : j ≠ k := fun hj => h.1 (by rw [hj])
        simp [this]

    | err tag0 => simp
theorem Ty.open_wf_id {S : List Reg} : ∀ {t : Ty} {k : Nat}, t.wf k → t.open S k = t := by
  intro t
  induction t with
  | unit => intro k _; rfl
  | int => intro k _; rfl
  | res i set =>
    intro k h
    simp only [Ty.open]
    rw [regsOpen_id]
    intro hk
    exact Nat.lt_irrefl _ (h k hk)
  | state a set _ =>
    intro k h
    simp only [Ty.open]
    rw [regsOpen_id]
    intro hk
    exact Nat.lt_irrefl _ (h.2 k hk)
  | fn p ret uses _ ihr =>
    intro k h
    obtain ⟨_, hr, hu⟩ := h
    simp only [Ty.open, ihr hr]
    rw [ropen_id]
    intro hk
    exact Nat.lt_irrefl _ (hu (k + 1) hk)

theorem Ty.close_wf {n : Nat} : ∀ {t : Ty} {k : Nat}, t.wf k → (t.close n k).wf (k + 1) := by
  intro t
  induction t with
  | unit => intro k _; trivial
  | int => intro k _; trivial
  | res i set =>
    intro k h j hj
    simp only [List.mem_map] at hj
    obtain ⟨g, hg, hgj⟩ := hj
    rcases Reg.close_eq_bound hgj with ⟨_, rfl⟩ | rfl
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h j hg)
  | state a set _ =>
    intro k h
    refine ⟨h.1, fun j hj => ?_⟩
    simp only [List.mem_map] at hj
    obtain ⟨g, hg, hgj⟩ := hj
    rcases Reg.close_eq_bound hgj with ⟨_, rfl⟩ | rfl
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h.2 j hg)
  | fn p ret uses _ ihr =>
    intro k h
    obtain ⟨hp, hr, hu⟩ := h
    refine ⟨hp, ihr hr, ?_⟩
    intro j hj
    obtain ⟨g, hg, hgj⟩ := res_mem_rclose.mp hj
    rcases Reg.close_eq_bound hgj with ⟨_, rfl⟩ | rfl
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hu j hg)

theorem Ty.open_wf {S : List Reg} (hS : ∀ g, g ∈ S → ∃ l, g = .free l) : ∀ {t : Ty} {k : Nat},
    t.wf (k + 1) → (t.open S k).wf k := by
  intro t
  induction t with
  | unit => intro k _; trivial
  | int => intro k _; trivial
  | res i set =>
    intro k h j hj
    rcases mem_regsOpen.mp hj with ⟨hg, hne⟩ | ⟨_, hgs⟩
    · have hlt := h j hg
      have hjk : j ≠ k := fun e => hne (by rw [e])
      omega
    · obtain ⟨l, hl⟩ := hS _ hgs
      cases hl
  | state a set _ =>
    intro k h
    refine ⟨h.1, fun j hj => ?_⟩
    rcases mem_regsOpen.mp hj with ⟨hg, hne⟩ | ⟨_, hgs⟩
    · have hlt := h.2 j hg
      have hjk : j ≠ k := fun e => hne (by rw [e])
      omega
    · obtain ⟨l, hl⟩ := hS _ hgs
      cases hl
  | fn p ret uses _ ihr =>
    intro k h
    obtain ⟨hp, hr, hu⟩ := h
    refine ⟨hp, ihr hr, ?_⟩
    intro j hj
    rcases res_mem_ropen.mp hj with ⟨hg, hne⟩ | ⟨_, hgs⟩
    · have hlt := hu j hg
      have hjk : j ≠ k + 1 := fun e => hne (by rw [e])
      omega
    · obtain ⟨l, hl⟩ := hS _ hgs
      cases hl

theorem Ty.resSet_free {t : Ty} (h : t.wf 0) : ∀ g, g ∈ t.resSet → ∃ l, g = .free l := by
  intro g hg
  cases t with
  | res i set =>
    cases g with
    | free l => exact ⟨l, rfl⟩
    | bound j => exact absurd (h j hg) (Nat.not_lt_zero _)
  | state a set =>
    cases g with
    | free l => exact ⟨l, rfl⟩
    | bound j => exact absurd (h.2 j hg) (Nat.not_lt_zero _)
  | _ => simp [Ty.resSet] at hg

/-! ## Closing, placing and opening -/

theorem regs_close_open {η : Place} {n id k : Nat} : ∀ {set : List Reg},
    (∀ j, Reg.bound j ∈ set → j < k) →
    regsOpen k [.free id] ((set.map (Reg.close n k)).map (Reg.placed η))
      = set.map (Reg.placed (η.set n id)) := by
  intro set
  induction set with
  | nil => intro _; simp [regsOpen]
  | cons g rest ih =>
    intro h
    have ih' := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    simp only [regsOpen] at ih' ⊢
    simp only [List.map_cons, List.flatMap_cons, ih']
    cases g with
    | free l =>
      by_cases hl : l = n
      · simp [Reg.close, Reg.placed, Place.set, hl]
      · simp [Reg.close, Reg.placed, Place.set, hl]
    | bound j =>
      have : j ≠ k := Nat.ne_of_lt (h j (List.mem_cons_self ..))
      simp [Reg.close, Reg.placed, this]

theorem rclose_cons_err {n k : Nat} {t : Name} {r : RSet} :
    rclose n k (.err t :: r) = .err t :: rclose n k r := rfl

theorem rplaced_cons_err {η : Place} {t : Name} {r : RSet} :
    rplaced η (.err t :: r) = .err t :: rplaced η r := rfl

theorem ropen_cons_err {k : Nat} {s : List Reg} {t : Name} {r : RSet} :
    ropen k s (.err t :: r) = .err t :: ropen k s r := by simp [ropen]

theorem rclose_cons_eff {n k : Nat} {e : Name} {r : RSet} :
    rclose n k (.eff e :: r) = .eff e :: rclose n k r := rfl

theorem rclose_cons_res {n k : Nat} {g : Reg} {r : RSet} :
    rclose n k (.res g :: r) = .res (g.close n k) :: rclose n k r := rfl

theorem rplaced_cons_eff {η : Place} {e : Name} {r : RSet} :
    rplaced η (.eff e :: r) = .eff e :: rplaced η r := rfl

theorem rplaced_cons_res {η : Place} {g : Reg} {r : RSet} :
    rplaced η (.res g :: r) = .res (g.placed η) :: rplaced η r := rfl

theorem ropen_cons_eff {k : Nat} {s : List Reg} {e : Name} {r : RSet} :
    ropen k s (.eff e :: r) = .eff e :: ropen k s r := by simp [ropen]

theorem ropen_cons_free {k l : Nat} {s : List Reg} {r : RSet} :
    ropen k s (.res (.free l) :: r) = .res (.free l) :: ropen k s r := by simp [ropen]

theorem ropen_cons_bound {k j : Nat} {s : List Reg} {r : RSet} :
    ropen k s (.res (.bound j) :: r)
      = (if j = k then s.map .res else [.res (.bound j)]) ++ ropen k s r := by simp [ropen]

theorem r_close_open {η : Place} {n id k : Nat} : ∀ {r : RSet},
    (∀ j, Elem.res (.bound j) ∈ r → j < k) →
    ropen k [.free id] (rplaced η (rclose n k r)) = rplaced (η.set n id) r := by
  intro r
  induction r with
  | nil => intro _; simp [ropen, rplaced, rclose]
  | cons el rest ih =>
    intro h
    have ih' := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    cases el with
    | eff e => simp [rclose_cons_eff, rplaced_cons_eff, ropen_cons_eff, ih']
    | res g =>
      cases g with
      | free l =>
        by_cases hl : l = n
        · simp [rclose_cons_res, rplaced_cons_res, ropen_cons_bound, ih', Reg.close, Reg.placed,
            Place.set, hl]
        · simp [rclose_cons_res, rplaced_cons_res, ropen_cons_free, ih', Reg.close, Reg.placed,
            Place.set, hl]
      | bound j =>
        have : j ≠ k := Nat.ne_of_lt (h j (List.mem_cons_self ..))
        simp [rclose_cons_res, rplaced_cons_res, ropen_cons_bound, ih', Reg.close, Reg.placed, this]

    | err tag0 => simp [rclose_cons_err, rplaced_cons_err, ropen_cons_err, ih']
/-- Closing the resource of a parameter, then putting the place of the argument back, is placing
with that place. -/
theorem Ty.placed_close_open {η : Place} {n id : Nat} : ∀ {t : Ty} {k : Nat}, t.wf k →
    t.holds (.free n) = false →
    ((t.close n k).placed η).open [.free id] k = t.placed (η.set n id) := by
  intro t
  induction t with
  | unit => intro k _ _; rfl
  | int => intro k _ _; rfl
  | res i set =>
    intro k h hh
    simp only [Ty.close, Ty.placed, Ty.open, regs_close_open h]
  | state a set _ =>
    intro k h hh
    have ha : a.placed η = a.placed (η.set n id) := Ty.placed_congr fun l hl => by
      have hne : l ≠ n := by
        intro e
        subst e
        simp only [Ty.holds] at hh
        rw [hh] at hl
        cases hl
      simp [Place.set, hne]
    simp only [Ty.close, Ty.placed, Ty.open, regs_close_open h.2, ha]
  | fn p ret uses _ ihr =>
    intro k h hh
    obtain ⟨hp, hr, hu⟩ := h
    simp only [Ty.close, Ty.placed, Ty.open, ihr hr hh, r_close_open hu, Ty.written_placed hp]

/-! ## Which resources a type names -/

theorem Ty.mentions_close {n l : Nat} : ∀ {t : Ty} {k m : Nat}, t.wf m →
    t.holds (.free n) = false →
    (t.close n k).mentions (.free l) = true → t.mentions (.free l) = true ∧ l ≠ n := by
  intro t
  induction t with
  | unit => intro k m _ _ h; simp [Ty.close, Ty.mentions] at h
  | int => intro k m _ _ h; simp [Ty.close, Ty.mentions] at h
  | res i set =>
    intro k m _ _ h
    simp only [Ty.close, Ty.mentions, List.contains_iff_mem, List.mem_map] at h
    obtain ⟨g, hg, hgl⟩ := h
    obtain ⟨rfl, hne⟩ := Reg.close_eq_free hgl
    exact ⟨by simp [Ty.mentions, hg], hne⟩
  | state a set _ =>
    intro k m _ hh h
    simp only [Ty.close, Ty.mentions, Bool.or_eq_true, List.contains_iff_mem, List.mem_map] at h
    rcases h with h | ⟨g, hg, hgl⟩
    · refine ⟨by simp [Ty.mentions, h], ?_⟩
      intro e
      subst e
      simp only [Ty.holds] at hh
      rw [hh] at h
      cases h
    · obtain ⟨rfl, hne⟩ := Reg.close_eq_free hgl
      exact ⟨by simp [Ty.mentions, hg], hne⟩
  | fn p ret uses _ ihr =>
    intro k m hwf hh h
    obtain ⟨hp, hr, _⟩ := hwf
    simp only [Ty.close, Ty.mentions, Bool.or_eq_true, List.contains_iff_mem] at h
    rcases h with (h | h) | h
    · rw [Ty.written_no_free hp] at h; cases h
    · obtain ⟨hm, hne⟩ := ihr hr hh h
      exact ⟨by simp [Ty.mentions, hm], hne⟩
    · obtain ⟨g, hg, hgl⟩ := res_mem_rclose.mp h
      obtain ⟨rfl, hne⟩ := Reg.close_eq_free hgl
      exact ⟨by simp [Ty.mentions, hg], hne⟩

theorem Ty.mentions_open {S : List Reg} {l : Nat} : ∀ {t : Ty} {k : Nat},
    (t.open S k).mentions (.free l) = true → t.mentions (.free l) = true ∨ Reg.free l ∈ S := by
  intro t
  induction t with
  | unit => intro k h; simp [Ty.open, Ty.mentions] at h
  | int => intro k h; simp [Ty.open, Ty.mentions] at h
  | res i set =>
    intro k h
    simp only [Ty.open, Ty.mentions, List.contains_iff_mem] at h
    rcases mem_regsOpen.mp h with ⟨hg, _⟩ | ⟨_, hs⟩
    · exact .inl (by simp [Ty.mentions, hg])
    · exact .inr hs
  | state a set _ =>
    intro k h
    simp only [Ty.open, Ty.mentions, Bool.or_eq_true, List.contains_iff_mem] at h
    rcases h with h | h
    · exact .inl (by simp [Ty.mentions, h])
    · rcases mem_regsOpen.mp h with ⟨hg, _⟩ | ⟨_, hs⟩
      · exact .inl (by simp [Ty.mentions, hg])
      · exact .inr hs
  | fn p ret uses _ ihr =>
    intro k h
    simp only [Ty.open, Ty.mentions, Bool.or_eq_true, List.contains_iff_mem] at h
    rcases h with (h | h) | h
    · exact .inl (by simp [Ty.mentions, h])
    · rcases ihr h with hm | hs
      · exact .inl (by simp [Ty.mentions, hm])
      · exact .inr hs
    · rcases res_mem_ropen.mp h with ⟨hg, _⟩ | ⟨_, hs⟩
      · exact .inl (by simp [Ty.mentions, hg])
      · exact .inr hs

/-! ## The content of a state -/

theorem Ty.scoped_ok {ok : Nat → Bool} : ∀ {t : Ty} {k : Nat}, t.scoped ok k = true →
    t.wf k ∧ ∀ l, t.mentions (.free l) = true → ok l = true := by
  intro t
  induction t with
  | unit => intro k _; exact ⟨trivial, fun l h => by simp [Ty.mentions] at h⟩
  | int => intro k _; exact ⟨trivial, fun l h => by simp [Ty.mentions] at h⟩
  | res i set =>
    intro k h
    simp only [Ty.scoped, List.all_eq_true] at h
    refine ⟨fun j hj => by simpa using h _ hj, fun l hl => ?_⟩
    simp only [Ty.mentions, List.contains_iff_mem] at hl
    simpa using h _ hl
  | state a set iha =>
    intro k h
    simp only [Ty.scoped, Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨⟨(iha h.1).1, fun j hj => by simpa using h.2 _ hj⟩, fun l hl => ?_⟩
    simp only [Ty.mentions, Bool.or_eq_true, List.contains_iff_mem] at hl
    rcases hl with hl | hl
    · exact (iha h.1).2 l hl
    · simpa using h.2 _ hl
  | fn p ret uses _ ihr =>
    intro k h
    simp only [Ty.scoped, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hp, hr⟩, hu⟩ := h
    refine ⟨⟨hp, (ihr hr).1, fun j hj => by simpa using hu _ hj⟩, fun l hl => ?_⟩
    simp only [Ty.mentions, Bool.or_eq_true, List.contains_iff_mem] at hl
    rcases hl with (hl | hl) | hl
    · rw [Ty.written_no_free hp] at hl; cases hl
    · exact (ihr hr).2 l hl
    · simpa using hu _ hl

end Emela
