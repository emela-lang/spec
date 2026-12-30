import Emela.RunLemmas

/-!
# Lemmas for calling a function and for acquiring a resource
-/

namespace Emela

variable {M : List Name}

/-! ## Small steps -/

theorem sub_l {a b : RSet} : ∀ el, el ∈ a → el ∈ runion a b := fun _ h => mem_runion.mpr (.inl h)

theorem sub_r {a b : RSet} : ∀ el, el ∈ b → el ∈ runion a b := fun _ h => mem_runion.mpr (.inr h)

theorem rplaced_sub {η : Place} {a b : RSet} (h : ∀ el, el ∈ a → el ∈ b) :
    ∀ el, el ∈ rplaced η a → el ∈ rplaced η b := by
  intro el hel
  simp only [rplaced, List.mem_map] at hel ⊢
  obtain ⟨x, hx, rfl⟩ := hel
  exact ⟨x, h x hx, rfl⟩

theorem res_set_mem_rplaced {η : Place} {set : List Reg} {g : Reg}
    (h : g ∈ set.map (Reg.placed η)) : Elem.res g ∈ rplaced η (set.map .res) := by
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp h
  exact res_mem_rplaced.mpr ⟨g', List.mem_map.mpr ⟨g', hg', rfl⟩, rfl⟩

/-! ## Types that do not name a position -/

theorem regs_close_id {n k : Nat} {set : List Reg} (h : Reg.free n ∉ set) :
    set.map (Reg.close n k) = set := by
  have : set.map (Reg.close n k) = set.map id := by
    apply List.map_congr_left
    intro g hg
    cases g with
    | free l =>
      have : l ≠ n := fun e => h (by rw [← e]; exact hg)
      simp [Reg.close, this]
    | bound j => rfl
  simpa using this

theorem rclose_id {n k : Nat} {r : RSet} (h : Elem.res (.free n) ∉ r) : rclose n k r = r := by
  have : rclose n k r = r.map id := by
    apply List.map_congr_left
    intro el hel
    cases el with
    | eff e => rfl
    | res g =>
      cases g with
      | free l =>
        have : l ≠ n := fun e => h (by rw [← e]; exact hel)
        simp [Reg.close, this]
      | bound j => rfl
    | err tag0 => rfl
  simpa using this

theorem Ty.close_id {n : Nat} : ∀ {t : Ty} {k : Nat}, t.mentions (.free n) = false →
    t.close n k = t := by
  intro t
  induction t with
  | unit => intro k _; rfl
  | int => intro k _; rfl
  | res i set =>
    intro k h
    simp only [Ty.close]
    rw [regs_close_id]
    intro hm
    simp [Ty.mentions, hm] at h
  | state a set _ =>
    intro k h
    simp only [Ty.mentions, Bool.or_eq_false_iff] at h
    simp only [Ty.close]
    rw [regs_close_id]
    intro hm
    simp [hm] at h
  | fn p ret uses _ ihr =>
    intro k h
    simp only [Ty.mentions, Bool.or_eq_false_iff] at h
    obtain ⟨⟨_, hr⟩, hu⟩ := h
    simp only [Ty.close, ihr hr]
    rw [rclose_id]
    simpa using hu

theorem Ty.placed_wf {η : Place} : ∀ {t : Ty} {k : Nat}, t.wf k → (t.placed η).wf k := by
  intro t
  induction t with
  | unit => intro k _; trivial
  | int => intro k _; trivial
  | res i set =>
    intro k h j hj
    obtain ⟨g, hg, hgj⟩ := List.mem_map.mp hj
    cases g with
    | free l => simp [Reg.placed] at hgj
    | bound j' =>
      simp [Reg.placed] at hgj
      subst hgj
      exact h _ hg
  | state a set iha =>
    intro k h
    refine ⟨iha h.1, fun j hj => ?_⟩
    obtain ⟨g, hg, hgj⟩ := List.mem_map.mp hj
    cases g with
    | free l => simp [Reg.placed] at hgj
    | bound j' =>
      simp [Reg.placed] at hgj
      subst hgj
      exact h.2 _ hg
  | fn p ret uses _ ihr =>
    intro k h
    obtain ⟨hp, hr, hu⟩ := h
    refine ⟨by rw [Ty.written_placed hp]; exact hp, ihr hr, ?_⟩
    intro j hj
    obtain ⟨g, hg, hgj⟩ := res_mem_rplaced.mp hj
    cases g with
    | free l => simp [Reg.placed] at hgj
    | bound j' =>
      simp [Reg.placed] at hgj
      subst hgj
      exact hu _ hg

/-! ## Parameters -/

theorem Ty.simple_not_res {t : Ty} (h : t.simple = true) : t.isRes = false := by
  cases t <;> simp [Ty.simple] at h <;> rfl

theorem paramTy_under {n : Nat} {t0 : Ty} (h : t0.written 0 = true) :
    (paramTy n t0).under (n + 1) :=
  Ty.under_of_mentions fun l hl => by
    have := paramTy_mentions h hl
    omega

theorem paramTy_not_res {n : Nat} {p : Ty} (h : p.isRes = false) : paramTy n p = p := by
  cases p <;> simp [Ty.isRes] at h <;> rfl

/-- An argument for a parameter that is not a resource has a type below the parameter's, and is
not a resource. -/
theorem accepts_not_res {p ta : Ty} (h : p.isRes = false) (hacc : p.accepts ta = true) :
    ta.sub p = true ∧ ta.resSet = [] := by
  have hsub : ta.sub p = true := by
    cases p <;> simp [Ty.isRes] at h <;> simpa [Ty.accepts] using hacc
  refine ⟨hsub, ?_⟩
  cases ta with
  | res j s => cases p <;> simp [Ty.isRes] at h <;> simp [Ty.sub] at hsub
  | state a s => cases p <;> simp [Ty.isRes] at h <;> simp [Ty.sub] at hsub
  | _ => rfl

theorem Ty.simple_under {t : Ty} {n : Nat} (h : t.simple = true) : t.under n :=
  Ty.under_of_mentions fun l hl => by rw [Ty.simple_mentions h] at hl; cases hl

theorem paramTy_ok {n : Nat} {pt : Ty}
    (h : pt.simple = true ∨ pt.isRes = true ∧ pt.written 0 = true) :
    (paramTy n pt).under (n + 1) ∧ (paramTy n pt).wf 0 := by
  have hw : pt.written 0 = true := by
    rcases h with h | h
    · cases pt <;> simp [Ty.simple] at h <;> rfl
    · exact h.2
  exact ⟨paramTy_under hw, paramTy_wf hw⟩

/-- A capability given to a parameter that takes one is in the store, is one of those its type
names, and has the type of the parameter as the body sees it. -/
theorem arg_cap {d : Decls} {Δ : StoreTy} {va : Val} {p ta : Ty} {η : Place}
    (hr : p.isRes = true) (hw : p.written 0 = true) (hacc : p.accepts ta = true)
    (hva : HasTy d Δ va (ta.placed η)) :
    ∃ ida, va = .res ida ∧ Reg.free ida ∈ ta.resSet.map (Reg.placed η) ∧
      ∀ (n : Nat) (π : Place), HasTy d Δ va ((paramTy n p).placed (π.set n ida)) := by
  cases p with
  | res i set0 =>
    cases ta with
    | res j s' =>
      have hij : i = j := by simpa [Ty.accepts] using hacc
      subst hij
      simp only [Ty.placed] at hva
      obtain ⟨ida, cta, rfl, hcta, hcti, hmem⟩ := hva.res_inv
      refine ⟨ida, rfl, by simpa [Ty.resSet] using hmem, fun n π => ?_⟩
      have : (paramTy n (Ty.res i set0)).placed (π.set n ida) = .res i [.free ida] := by
        simp [paramTy, Ty.placed, Reg.placed, Place.set]
      rw [this]
      exact .res hcta hcti (by simp)
    | _ => simp [Ty.accepts, Ty.sub] at hacc
  | state a set0 =>
    cases ta with
    | state b s' =>
      have hab : a = b := by simpa [Ty.accepts] using hacc
      subst hab
      simp only [Ty.written, Bool.and_eq_true] at hw
      simp only [Ty.placed, Ty.written_placed hw.1] at hva
      obtain ⟨ida, cta, rfl, hcta, hcti, hmem⟩ := hva.state_inv
      refine ⟨ida, rfl, by simpa [Ty.resSet] using hmem, fun n π => ?_⟩
      have : (paramTy n (Ty.state a set0)).placed (π.set n ida) = .state a [.free ida] := by
        simp [paramTy, Ty.placed, Reg.placed, Place.set, Ty.written_placed hw.1]
      rw [this]
      exact .state hcta hcti (by simp)
    | _ => simp [Ty.accepts, Ty.sub] at hacc
  | _ => simp [Ty.isRes] at hr

/-- The place of a value, when it is a resource. -/
def Val.place (v : Val) : Place := fun _ =>
  match v with
  | .res id => id
  | _ => 0

theorem HasTy.res_lt {d : Decls} {Δ : StoreTy} {id : Nat} {t : Ty} (h : HasTy d Δ (.res id) t) :
    id < Δ.length := by
  cases h with
  | res hc _ _ => exact (List.getElem?_eq_some_iff.mp hc).1
  | state hc _ _ => exact (List.getElem?_eq_some_iff.mp hc).1

/-! ## Stores -/

theorem Live.push {σ : Array Cell} {c : Cell} {id : Nat} (h : Live σ id) : Live (σ.push c) id := by
  have hid := h.lt
  obtain ⟨c', hc', hr⟩ := h
  exact ⟨c', by rw [get_push_lt hid]; exact hc', hr⟩

theorem StackLive.push {σ : Array Cell} {hs : Stack} {c : Cell} (h : StackLive σ hs) :
    StackLive (σ.push c) hs :=
  fun e id hm => (h e id hm).push

/-- A store that agrees still agrees with one more cell that agrees. When the cell is a state, it
holds a value of its type; what the other states hold is as it was. -/
theorem StoreOk.pushMem {d : Decls} {Δ : StoreTy} {σ : Array Cell} {μ μ' : Nat → Option Val}
    (h : StoreOk d M Δ σ μ) {c : Cell} {ct : CellTy}
    (hc : CellOk d M (Δ ++ [ct]) (σ.push c) σ.size c ct) (hμ : ∀ id, id < σ.size → μ' id = μ id)
    (hnew : ∀ a, ct.content = some a → ∃ v, μ' σ.size = some v ∧ HasTy d (Δ ++ [ct]) v a) :
    StoreOk d M (Δ ++ [ct]) (σ.push c) μ' := by
  have hlast : ∀ {id : Nat} {ct' : CellTy}, (Δ ++ [ct])[id]? = some ct' → ¬ id < σ.size →
      id = σ.size ∧ ct' = ct := by
    intro id ct' hct' hid
    have hlt := (List.getElem?_eq_some_iff.mp hct').1
    have hid' : id = σ.size := by
      have := h.size
      simp at hlt
      omega
    subst hid'
    rw [h.size] at hct'
    exact ⟨rfl, by simpa using hct'.symm⟩
  refine ⟨by simp [h.size], ?_, ?_⟩
  · intro id c' ct' hc' hct'
    by_cases hid : id < σ.size
    · rw [get_push_lt hid] at hc'
      rw [List.getElem?_append_left (by rw [← h.size]; exact hid)] at hct'
      exact (h.cells id c' ct' hc' hct').weaken [ct] (fun _ hl => hl.push)
    · obtain ⟨rfl, rfl⟩ := hlast hct' hid
      rw [get_push_size] at hc'
      cases hc'
      exact hc
  · intro id ct' a hct' ha
    by_cases hid : id < σ.size
    · rw [List.getElem?_append_left (by rw [← h.size]; exact hid)] at hct'
      obtain ⟨v, hv, hvt⟩ := h.mem id ct' a hct' ha
      exact ⟨v, by rw [hμ id hid]; exact hv, hvt.weaken _⟩
    · obtain ⟨rfl, rfl⟩ := hlast hct' hid
      exact hnew a ha

/-- One more cell that is not a state. -/
theorem StoreOk.push {d : Decls} {Δ : StoreTy} {σ : Array Cell} {μ : Nat → Option Val}
    (h : StoreOk d M Δ σ μ) {c : Cell} {ct : CellTy}
    (hc : CellOk d M (Δ ++ [ct]) (σ.push c) σ.size c ct) (hn : ct.content = none := by rfl) :
    StoreOk d M (Δ ++ [ct]) (σ.push c) μ :=
  h.pushMem hc (fun _ _ => rfl) (fun a ha => by rw [hn] at ha; cases ha)

/-- Putting a value of its type in a state. -/
theorem StoreOk.put {d : Decls} {Δ : StoreTy} {s : St} (h : StoreOk d M Δ s.store s.mem)
    {id : Nat} {ct : CellTy} {a : Ty} {v : Val} (hct : Δ[id]? = some ct)
    (ha : ct.content = some a) (hv : HasTy d Δ v a) :
    StoreOk d M Δ (s.put id v).store (s.put id v).mem := by
  refine ⟨h.size, h.cells, fun j ct' a' hct' ha' => ?_⟩
  by_cases hj : j = id
  · subst hj
    rw [hct] at hct'
    cases hct'
    rw [ha] at ha'
    cases ha'
    exact ⟨v, by simp [St.put], hv⟩
  · obtain ⟨v', hv', hvt⟩ := h.mem j ct' a' hct' ha'
    exact ⟨v', by simp [St.put, hj, hv'], hvt⟩

/-- A state that lives, read: what it holds has its type. -/
theorem stateOf_ok {d : Decls} {Δ : StoreTy} {s : St} (h : StoreOk d M Δ s.store s.mem)
    {id : Nat} {ct : CellTy} {a : Ty} (hct : Δ[id]? = some ct) (ha : ct.content = some a)
    (hl : Live s.store id) (op : Name) :
    ∃ v, stateOf s op (.res id) = .ok (id, v) ∧ HasTy d Δ v a := by
  obtain ⟨c, hc, hr⟩ := hl
  obtain ⟨v, hv, hvt⟩ := h.mem id ct a hct ha
  exact ⟨v, by simp [stateOf, hc, hr, hv, pure, Except.pure], hvt⟩

/-- Releasing the first of what is left to release. -/
theorem Pending.release_head {σ0 σ : Array Cell} {cid : Nat} {rest : List Nat}
    (h : Pending σ0 σ (cid :: rest)) :
    Pending σ0 (σ.modify cid fun c => { c with released := true }) rest := by
  obtain ⟨hlo, c, hc, _⟩ := h.live cid (by simp)
  have hsorted := List.pairwise_cons.mp h.sorted
  refine { kept := ?_, grew := by simpa using h.grew, rest := ?_, live := ?_, sorted := hsorted.2 }
  · intro id hid
    rw [get_modify_ne (by omega)]
    exact h.kept id hid
  · intro id hlo' hhi
    have hhi' : id < σ.size := by simpa using hhi
    by_cases hid : id = cid
    · subst hid
      exact .inr ⟨{ c with released := true }, by rw [get_modify_eq, hc]; rfl, rfl⟩
    · rcases h.rest id hlo' hhi' with hm | ⟨c', hc', hr'⟩
      · rcases List.mem_cons.mp hm with hm | hm
        · exact absurd hm hid
        · exact .inl hm
      · exact .inr ⟨c', by rw [get_modify_ne (Ne.symm hid)]; exact hc', hr'⟩
  · intro id hm
    obtain ⟨hlo', c', hc', hr'⟩ := h.live id (List.mem_cons_of_mem _ hm)
    have hlt := hsorted.1 id hm
    exact ⟨hlo', c', by rw [get_modify_ne (by omega)]; exact hc', hr'⟩

/-! ## Acquiring -/

/-- A cell that the host implements, or that stands for an effect of the host: it uses nothing,
and nothing is provided for it. -/
theorem CellOk.bare {d : Decls} {Δ : StoreTy} {σ : Array Cell} {id : Nat} {e : Name}
    {g : Option (Option Name)} {o : Option Ty} (hg : g ≠ some none) (hM : ∀ x, g = some (some x) → x ∈ M) :
    CellOk d M Δ σ id { iface := e, given := g } ⟨e, [], fun l => l, [], o⟩ :=
  { iface := rfl, ctx := .nil, env := .nil,
    impl := fun ri hri => (by cases hri),
    scope := fun l hl => (by cases hl),
    older := fun l hl => (by cases hl),
    live := fun _ l hl => (by cases hl),
    notGiven := hg, host := hM,
    innerDep := fun _ _ h => (by cases h),
    innerOk := ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h),
      fun _ h => (by cases h), fun _ h => (by cases h)⟩,
    baseOk := ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h),
      fun _ h => (by cases h), fun _ h => (by cases h)⟩,
    baseOlder := fun _ _ h => (by cases h),
    baseLive := fun _ _ _ h => (by cases h),
    needs := fun _ h => (by cases h),
    cbOk := fun _ _ _ _ h => (by cases h) }

/-- Opening a state that holds a value of its type. -/
theorem StoreOk.state {d : Decls} {Δ : StoreTy} {s : St} (h : StoreOk d M Δ s.store s.mem) {v : Val}
    {a : Ty} (hv : HasTy d Δ v a) :
    StoreOk d M (Δ ++ [⟨"State", [], fun l => l, [], some a⟩]) (s.allocState v).store
      (s.allocState v).mem :=
  StoreOk.pushMem h (CellOk.bare (by simp) (fun _ hx => by cases hx))
    (fun id hid => by simp [St.allocState, Nat.ne_of_lt hid])
    (fun a' ha' => by cases ha'; exact ⟨v, by simp [St.allocState], hv.weaken _⟩)

/-- The cell that the host implements, added to a store that agrees. -/
theorem PostOpen.host {d : Decls} {Δ : StoreTy} {s : St} {hs : Stack} {ρ : RSet} {iface : Name}
    (hstore : StoreOk d M Δ s.store s.mem) (evs evs' : List Event) (hevs : evs' = s.events ++ evs)
    (hmay : ∀ ev ∈ evs, EvOk M ev) :
    PostOpen d M Δ s hs ρ iface
      (.ok (.got s.store.size, [],
        { s with events := evs', store := s.store.push { iface := iface } })) := by
  have hcellok : CellOk d M (Δ ++ [⟨iface, [], fun l => l, [], none⟩])
      (s.store.push { iface := iface }) s.store.size { iface := iface }
      ⟨iface, [], fun l => l, [], none⟩ :=
    CellOk.bare (by simp) (fun x hx => by cases hx)
  have hstp := hstore.push hcellok
  refine ⟨[⟨iface, [], fun l => l, [], none⟩], evs, hstp, ?_, hevs, hmay,
    fun _ h => (by
      cases h
      exact ⟨⟨iface, [], fun l => l, [], none⟩, by simp [hstore.1], rfl⟩), fun _ h => (by cases h)⟩
  exact
    { kept := fun id hid => get_push_lt hid
      grew := by simp
      rest := fun id hlo hhi => by
        have : id = s.store.size := by
          simp at hhi
          omega
        exact .inl (by simp [this])
      live := fun id hm => by
        simp at hm
        subst hm
        exact ⟨Nat.le_refl _, _, get_push_size, rfl⟩
      sorted := by simp }

theorem mem_paramRes {n : Nat} {pt : Ty} {el : Elem} (h : el ∈ paramRes n pt) :
    el = .res (.free n) ∧ pt.isRes = true := by
  unfold paramRes at h
  split at h
  · rename_i hres
    simp at h
    exact ⟨h, hres⟩
  · simp at h

/-- The argument of a dyn handler, bound after what its body sees besides: both have the types
the body was checked with. -/
theorem member_env {d : Decls} {Δ : StoreTy} {va : Val} {pt ta : Ty} {η : Place} {env : Env}
    {Γ : Ctx} {π : Place} (p : Name) (hpt : pt.simple = true ∨ pt.isRes = true ∧ pt.written 0 = true)
    (hacc : pt.accepts ta = true) (hva : HasTy d Δ va (ta.placed η)) (hctx : CtxOk Γ)
    (henv : EnvTy d Δ env Γ π) :
    EnvTy d Δ ((p, va) :: env) ((p, paramTy Γ.length pt) :: Γ) (π.set Γ.length (va.place 0)) ∧
      CtxOk ((p, paramTy Γ.length pt) :: Γ) := by
  have hre : EnvTy d Δ env Γ (π.set Γ.length (va.place 0)) :=
    henv.reindex hctx fun l hl => by simp [Place.set, Nat.ne_of_lt hl]
  obtain ⟨hu, hw⟩ := paramTy_ok (n := Γ.length) hpt
  refine ⟨.cons ?_ hre, .cons hu hw hctx⟩
  rcases hpt with hs | ⟨hr, hwr⟩
  · have hv := HasTy.of_accepts_simple hs hacc hva
    rw [paramTy_not_res (Ty.simple_not_res hs), Ty.simple_placed hs]
    exact hv
  · obtain ⟨ida, rfl, _, hty⟩ := arg_cap hr hwr hacc hva
    exact hty Γ.length π

/-- The resource given as the argument is one that R names, when R has those of the argument. -/
theorem arg_in {d : Decls} {Δ : StoreTy} {va : Val} {p ta : Ty} {η : Place} {racq : RSet}
    (hp : p.isRes = true ∧ p.written 0 = true) (hacc : p.accepts ta = true) (hva : HasTy d Δ va (ta.placed η))
    (hsub : ∀ g, g ∈ ta.resSet → Elem.res g ∈ racq) :
    Elem.res (.free (va.place 0)) ∈ rplaced η racq := by
  obtain ⟨ida, rfl, hmem, _⟩ := arg_cap hp.1 hp.2 hacc hva
  obtain ⟨g', hg', hgp⟩ := List.mem_map.mp hmem
  exact res_mem_rplaced.mpr ⟨g', hsub g' hg', hgp⟩

/-! ## `self`, and what the code of a resource runs with -/

/-- `self`, bound after what a resource captured: the context and the environment that the
operations and the release of the resource were checked with. -/
theorem self_env {d : Decls} {Δ : StoreTy} {σ : Array Cell} {id : Nat} {c : Cell} {ct : CellTy}
    (hcok : CellOk d M Δ σ id c ct) (hct : Δ[id]? = some ct) :
    CtxOk (("self", Ty.res ct.iface [.free ct.ctx.length]) :: ct.ctx) ∧
    EnvTy d Δ (("self", .res id) :: c.env)
      (("self", Ty.res ct.iface [.free ct.ctx.length]) :: ct.ctx)
      (ct.place.set ct.ctx.length id) := by
  refine ⟨.cons (by intro l hl; simp at hl; omega) (by intro j hj; simp at hj) hcok.ctx,
    .cons ?_ (hcok.env.reindex hcok.ctx fun l hl => by simp [Place.set, Nat.ne_of_lt hl])⟩
  have : (Ty.res ct.iface [.free ct.ctx.length]).placed (ct.place.set ct.ctx.length id)
      = .res ct.iface [.free id] := by
    simp [Ty.placed, Reg.placed, Place.set]
  rw [this]
  exact .res hct rfl (by simp)

/-- What an operation or the release of a resource may use: what its `provide` may, at the places
the `provide` knows; or `self`, the resource. -/
theorem self_split {d : Decls} {Δ : StoreTy} {σ : Array Cell} {id : Nat} {c : Cell} {ct : CellTy}
    (hcok : CellOk d M Δ σ id c ct) (l : Nat)
    (hl : Elem.res (.free l) ∈ ct.allowed ++ [Elem.res (.free ct.ctx.length)]) :
    (Elem.res (.free l) ∈ ct.allowed ∧ (ct.place.set ct.ctx.length id) l = ct.place l) ∨
    (ct.place.set ct.ctx.length id) l = id := by
  rcases List.mem_append.mp hl with h | h
  · exact .inl ⟨h, by simp [Place.set, Nat.ne_of_lt (hcok.scope l h)]⟩
  · simp at h
    exact .inr (by simp [Place.set, h])

/-- The code of a live resource runs with what its dyn handler provided around its `provide`, in
front of a `T` that has what was provided around the with that acquired it: those providers are in
order and live; the resources it uses, and itself, live; and what it requires by name is answered
there. -/
theorem cell_run {d : Decls} {Δ : StoreTy} {σ : Array Cell} {T : Stack} {id : Nat} {c : Cell}
    {ct : CellTy} (hst : StoreOk d M Δ σ μ) (hc : σ[id]? = some c) (hct : Δ[id]? = some ct)
    (hrel : c.released = false) (hsub : ∀ q, q ∈ c.base → q ∈ T)
    (hstk : StackOk d Δ T) (hsl : StackLive σ T) :
    StackOk d Δ (c.inner ++ T) ∧ StackLive σ (c.inner ++ T) ∧
    (∀ l, Elem.res (.free l) ∈ ct.allowed → Live σ (ct.place l)) ∧
    (∀ x, Elem.eff x ∈ ct.allowed → Have (c.inner ++ T) M x) ∧
    Live σ id := by
  have hcok := hst.cells id c ct hc hct
  have hdep := hcok.live hrel
  refine ⟨hcok.innerOk.append hstk, StackLive.append ?_ hsl, hdep, ?_, c, hc, hrel⟩
  · intro e j hm
    obtain ⟨l, hl, hpl⟩ := hcok.innerDep e j hm
    rw [← hpl]
    exact hdep l hl
  · intro x hx
    rcases hcok.needs x hx with ⟨p, hp⟩ | hM
    · rcases List.mem_append.mp hp with hp | hp
      · exact .inl ⟨p, List.mem_append.mpr (.inl hp)⟩
      · exact .inl ⟨p, List.mem_append.mpr (.inr (hsub _ hp))⟩
    · exact .inr hM

/-- What an operation or the release of a resource uses lives. -/
theorem self_good {d : Decls} {Δ : StoreTy} {σ : Array Cell} {id : Nat} {c : Cell}
    {ct : CellTy} (hcok : CellOk d M Δ σ id c ct)
    (hdep : ∀ l, Elem.res (.free l) ∈ ct.allowed → Live σ (ct.place l))
    (hself : Live σ id) {r : RSet}
    (hsub : ∀ el, el ∈ r → el.isErr = false →
      el ∈ ct.allowed ++ [Elem.res (.free ct.ctx.length)]) :
    ∀ id', Elem.res (.free id') ∈ rplaced (ct.place.set ct.ctx.length id) r → Live σ id' := by
  intro id' hid'
  obtain ⟨l, hl, hη⟩ := free_mem_rplaced.mp hid'
  rcases self_split hcok l (hsub _ hl rfl) with ⟨h, hp⟩ | hp
  · rw [← hη, hp]
    exact hdep l h
  · rw [← hη, hp]
    exact hself

/-- What an operation or the release of a resource uses by name is answered by what it runs with. -/
theorem self_have {S : Stack} {allowed : RSet} {n : Nat}
    (heff : ∀ x, Elem.eff x ∈ allowed → Have S M x) {r : RSet}
    (hsub : ∀ el, el ∈ r → el.isErr = false → el ∈ allowed ++ [Elem.res (.free n)]) :
    ∀ x, Elem.eff x ∈ r → Have S M x := by
  intro x hx
  rcases List.mem_append.mp (hsub _ hx rfl) with h | h
  · exact heff x h
  · simp at h

/-- What the body of an operation or a release was checked against, read for what is not an
error: what the `provide` may use, and `self`. -/
theorem body_sub {allowed : RSet} {n : Nat} {errs : List Name} {r : RSet}
    (hsub : rsubset r (rplain allowed ++ [Elem.res (.free n)] ++ errs.map .err) = true) :
    ∀ el, el ∈ r → el.isErr = false → el ∈ allowed ++ [Elem.res (.free n)] := by
  intro el hel hne
  rcases List.mem_append.mp (rsubset_iff.mp hsub _ hel) with h | h
  · rcases List.mem_append.mp h with h | h
    · exact List.mem_append.mpr (.inl (mem_rplain.mp h).1)
    · exact List.mem_append.mpr (.inr h)
  · obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
    cases hne

/-- The same for a release, which is checked with no error. -/
theorem fin_sub {allowed : RSet} {n : Nat} {r : RSet}
    (hsub : rsubset r (rplain allowed ++ [Elem.res (.free n)]) = true) :
    rsubset r (rplain allowed ++ [Elem.res (.free n)] ++ ([] : List Name).map .err) = true := by
  simpa using hsub

/-- An error of what a with around a `provide` lets the rest use is an error of the dyn handler:
what the with adds is not an error. -/
theorem err_drop {η η' : Place} {allowed : RSet} {el : Elem} (hne : el.isErr = false)
    {tag : Name} (h : Elem.err tag ∈ rplaced η' (allowed ++ [el])) :
    Elem.err tag ∈ rplaced η allowed := by
  rcases List.mem_append.mp (err_mem_rplaced.mp h) with h | h
  · exact err_mem_rplaced.mpr h
  · simp at h
    subst h
    cases hne

/-- A release that ends with a value or a defect says whether it was a defect. -/
theorem releaseFlag_ok {v : Val} (h : ∀ tag, v ≠ .stop (.err tag))
    (hi : v ≠ .stop .interrupted) : ∃ f, releaseFlag v = .ok f := by
  cases v with
  | stop o =>
    cases o with
    | err tag => exact absurd rfl (h tag)
    | interrupted => exact absurd rfl hi
    | defect => exact ⟨true, rfl⟩
  | unit => exact ⟨false, rfl⟩
  | int n => exact ⟨false, rfl⟩
  | res id => exact ⟨false, rfl⟩
  | clo x body env => exact ⟨false, rfl⟩

/-- And for what is an error: one of the errors it was checked with. -/
theorem body_err {allowed : RSet} {n : Nat} {errs : List Name} {r : RSet}
    (hsub : rsubset r (rplain allowed ++ [Elem.res (.free n)] ++ errs.map .err) = true)
    {tag : Name} (h : Elem.err tag ∈ r) : tag ∈ errs := by
  rcases List.mem_append.mp (rsubset_iff.mp hsub _ h) with h | h
  · rcases List.mem_append.mp h with h | h
    · exact absurd h err_not_mem_rplain
    · simp at h
  · simpa using h

/-! ## Acquiring -/

/-- A declared dyn handler, for an argument that the checker accepted: how its body was checked,
and that what the body may use lives. -/
theorem impl_ok {d : Decls} {Δ : StoreTy} {σ : Array Cell} {η : Place} {ta : Ty}
    {va : Val} {iface p : Name} {pt : Ty} {allowed : RSet} {body : Setup} {racq : RSet}
    (himpl : ImplOk d iface p pt allowed body) (hacc : pt.accepts ta = true)
    (hva : HasTy d Δ va (ta.placed η))
    (hargs : Elem.res (.free 0) ∈ allowed → ∀ g, g ∈ ta.resSet → Elem.res g ∈ racq)
    (hlive : ∀ id, Elem.res (.free id) ∈ rplaced η racq → Live σ id) :
    ∃ Γ' η', SetupOk d iface allowed Γ' body ∧ CtxOk Γ' ∧ EnvTy d Δ [(p, va)] Γ' η' ∧
      (∀ l, Elem.res (.free l) ∈ allowed → l < Γ'.length) ∧
      (∀ l, Elem.res (.free l) ∈ allowed → Live σ (η' l)) := by
  obtain ⟨henv', hctx'⟩ := member_env (Γ := []) (env := []) (π := fun l => l) p himpl.param hacc
    hva .nil .nil
  have h0 : (Place.set (fun l => l) ([] : Ctx).length (va.place 0)) 0 = va.place 0 := by
    simp [Place.set]
  have hzero : ∀ l, Elem.res (.free l) ∈ allowed →
      l = 0 ∧ Elem.res (.free (va.place 0)) ∈ rplaced η racq := by
    intro l hl
    obtain ⟨hl0, hpt⟩ := himpl.resArg _ hl
    cases hl0
    exact ⟨rfl, arg_in hpt hacc hva (hargs hl)⟩
  refine ⟨_, _, himpl.body, hctx', henv', ?_, ?_⟩
  · intro l hl
    obtain ⟨rfl, _⟩ := hzero l hl
    simp
  · intro l hl
    obtain ⟨rfl, h⟩ := hzero l hl
    rw [h0]
    exact hlive _ h

/-- A member of a live resource, opened under the providers `hs`, for an argument that the checker
accepted: the host makes the resource, when the host implements the one it is a member
of; or how the body of the member was checked, and that what the body may use can be used where
it runs, which is with what the resource runs with. -/
theorem member_ok {d : Decls} {Δ : StoreTy} {σ : Array Cell} {η : Place} {ta : Ty}
    {va : Val} {id : Nat} {c : Cell} {ct : CellTy} {op : Name} {sig : OpenSig} {racq : RSet}
    (hstore : StoreOk d M Δ σ μ) (hc : σ[id]? = some c) (hct : Δ[id]? = some ct)
    (hrel : c.released = false) (hsig : d.effOpen ct.iface op = .ok sig)
    (hacc : sig.param.accepts ta = true) (hva : HasTy d Δ va (ta.placed η))
    (hargs : ∀ g, g ∈ ta.resSet → Elem.res g ∈ racq)
    (hlive : ∀ id, Elem.res (.free id) ∈ rplaced η racq → Live σ id)
    (hs : Stack) :
    (∃ evo, memberOf d hs σ id op = .ok (sig.iface, none, evo) ∧
      ∀ ev, evo = some ev → EvOk M ev) ∨
    (∃ p body Γ' η' allowed,
      memberOf d hs σ id op = .ok (sig.iface, some (p, body, c.env, c.inner, c.outer hs), none) ∧
      SetupOk d sig.iface allowed Γ' body ∧ CtxOk Γ' ∧ EnvTy d Δ ((p, va) :: c.env) Γ' η' ∧
      StackOk d Δ (c.inner ++ c.outer hs) ∧ StackLive σ (c.inner ++ c.outer hs) ∧
      (∀ x j, (x, Provider.cell j) ∈ c.inner → ∃ l, Elem.res (.free l) ∈ allowed ∧ η' l = j) ∧
      (∀ l, Elem.res (.free l) ∈ allowed → l < Γ'.length) ∧
      (∀ l, Elem.res (.free l) ∈ allowed → Live σ (η' l)) ∧
      (∀ x, Elem.eff x ∈ allowed → Have (c.inner ++ c.outer hs) M x) ∧
      StackOk d Δ (c.outer hs) ∧ StackLive σ (c.outer hs) ∧
      (∀ tag, Elem.err tag ∈ allowed → tag ∈ d.openFails ct.iface op)) := by
  have hcok := hstore.cells id c ct hc hct
  have hsig' : d.effOpen c.iface op = .ok sig := by rw [hcok.iface]; exact hsig
  cases himpl : c.impl with
  | none =>
    refine .inl ⟨c.given.map (givenEvent · id op), ?_, ?_⟩
    · simp [memberOf, hc, hrel, hsig', himpl, orStuck, bind, Except.bind, pure, Except.pure]
    · intro ev hev
      cases hg : c.given with
      | none => simp [hg] at hev
      | some g =>
        simp [hg] at hev
        subst hev
        cases g with
        | none => exact absurd hg hcok.notGiven
        | some e => exact hcok.host e hg
  | some ri =>
    obtain ⟨ed, hed, _, _, hall, hopens⟩ := SetupOk.provide_iff.mp (hcok.impl ri himpl)
    obtain ⟨ed', hed', hfind⟩ := effOpen_find hsig
    rw [hed] at hed'
    cases hed'
    have hmem : sig ∈ ed.opens := List.mem_of_find?_eq_some hfind
    have hname : sig.name = op := by simpa using List.find?_some hfind
    have hsome := hall sig hmem
    rw [hname] at hsome
    obtain ⟨⟨p, body⟩, hpb⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨sig', hsig'', hpt, hbody⟩ := OpensOk.find ri.opens hopens hpb
    rw [hfind] at hsig''
    cases hsig''
    obtain ⟨henv', hctx'⟩ := member_env p hpt hacc hva hcok.ctx hcok.env
    obtain ⟨hstk', hsl', hdep, heff, _⟩ := cell_run hstore hc hct hrel (c.base_sub_outer hs)
      (hcok.baseOk.outer hs) ((hcok.baseLive hrel).outer hs)
    -- What the member may use: what the `provide` may, its own argument, and its own errors.
    have hsplit : ∀ l, Elem.res (.free l) ∈ rplain ct.allowed ++
          paramRes ct.ctx.length sig.param ++ (failsOf ed.openFails op).map .err →
        (Elem.res (.free l) ∈ ct.allowed ∧ l < ct.ctx.length) ∨
        (l = ct.ctx.length ∧ sig.param.isRes = true ∧ sig.param.written 0 = true) := by
      intro l hl
      rcases List.mem_append.mp hl with h | h
      · rcases List.mem_append.mp h with h | h
        · have h' := (mem_rplain.mp h).1
          exact .inl ⟨h', hcok.scope l h'⟩
        · obtain ⟨hel, hres⟩ := mem_paramRes h
          have hln : l = ct.ctx.length := by simpa using hel
          refine .inr ⟨hln, ?_⟩
          rcases hpt with hs' | hi
          · exfalso
            rw [Ty.simple_not_res hs'] at hres
            cases hres
          · exact hi
      · simp at h
    have hplt : ∀ l, l < ct.ctx.length →
        (ct.place.set ct.ctx.length (va.place 0)) l = ct.place l :=
      fun l hl => by simp [Place.set, Nat.ne_of_lt hl]
    have hpn : (ct.place.set ct.ctx.length (va.place 0)) ct.ctx.length = va.place 0 := by
      simp [Place.set]
    have hargin : (sig.param.isRes = true ∧ sig.param.written 0 = true) →
        Elem.res (.free (va.place 0)) ∈ rplaced η racq := by
      intro hp
      exact arg_in hp hacc hva hargs
    refine .inr ⟨p, body, _, _, _, ?_, hbody, hctx', henv', hstk', hsl', ?_, ?_, ?_, ?_,
      hcok.baseOk.outer hs, (hcok.baseLive hrel).outer hs, ?_⟩
    · simp [memberOf, hc, hrel, hsig', himpl, hpb, orStuck, bind, Except.bind, pure, Except.pure]
    · intro x j hm
      obtain ⟨l, hl, hpl⟩ := hcok.innerDep x j hm
      exact ⟨l, List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (mem_rplain.mpr ⟨hl, rfl⟩)))),
        by rw [hplt l (hcok.scope l hl)]; exact hpl⟩
    · intro l hl
      rcases hsplit l hl with ⟨_, h⟩ | ⟨h, _⟩ <;> simp <;> omega
    · intro l hl
      rcases hsplit l hl with ⟨h, hlt⟩ | ⟨rfl, hi⟩
      · rw [hplt l hlt]
        exact hdep l h
      · rw [hpn]
        exact hlive _ (hargin hi)
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h | h
        · exact heff x (mem_rplain.mp h).1
        · cases (mem_paramRes h).1
      · simp at h
    · -- An error of the member is one of its `fails`.
      intro tag ht
      have hlk : d.openFails ct.iface op = failsOf ed.openFails op := by
        simp [Decls.openFails, find_lookup hed]
      rw [hlk]
      rcases List.mem_append.mp ht with h | h
      · rcases List.mem_append.mp h with h | h
        · exact absurd h err_not_mem_rplain
        · cases (mem_paramRes h).1
      · simpa using h

/-- What `resolve` gives for an item that the checker accepted with the interface `iface` and the
effect set `racq`, when what `racq` names lives, or is answered under the providers `hs`: the
host; or the body of a dyn handler, how it was checked and with what bound, the providers it runs
with, and that what the body may use lives, or is answered by them. The dyn handler is a declared
one, or a member of a live resource. -/
theorem resolve_ok {d : Decls} (hd : DeclsOk d) {Δ : StoreTy} {σ : Array Cell} {hs : Stack}
    {env : Env} {Γ : Ctx} {η : Place} {acq : Acq} {ta : Ty} {va : Val} {iface : Name}
    {racq : RSet} (henv : EnvTy d Δ env Γ η) (hstore : StoreOk d M Δ σ μ)
    (hstack : StackOk d Δ hs) (hslive : StackLive σ hs)
    (hacq : acquired d Γ acq ta = .ok (iface, racq)) (hva : HasTy d Δ va (ta.placed η))
    (hI : ∀ x, Elem.eff x ∈ racq → Have hs M x)
    (hlive : ∀ id, Elem.res (.free id) ∈ rplaced η racq → Live σ id) :
    (∃ evo, resolve d hs env σ acq = .ok (iface, none, evo) ∧
      ∀ ev, evo = some ev → EvOk M ev) ∨
    (∃ p body base inner outer evo Γ' η' allowed,
      resolve d hs env σ acq = .ok (iface, some (p, body, base, inner, outer), evo) ∧
      SetupOk d iface allowed Γ' body ∧ CtxOk Γ' ∧ EnvTy d Δ ((p, va) :: base) Γ' η' ∧
      StackOk d Δ (inner ++ outer) ∧ StackLive σ (inner ++ outer) ∧
      (∀ x j, (x, Provider.cell j) ∈ inner → ∃ l, Elem.res (.free l) ∈ allowed ∧ η' l = j) ∧
      (∀ l, Elem.res (.free l) ∈ allowed → l < Γ'.length) ∧
      (∀ l, Elem.res (.free l) ∈ allowed → Live σ (η' l)) ∧
      (∀ x, Elem.eff x ∈ allowed → Have (inner ++ outer) M x) ∧
      StackOk d Δ outer ∧ StackLive σ outer ∧ (masked hs = true → masked outer = true) ∧
      (∀ tag, Elem.err tag ∈ allowed → Elem.err tag ∈ racq)) := by
  cases acq with
  | fn f =>
    obtain ⟨sd, hsd, hacc, rfl, rfl⟩ := acquired_fn_inv hacq
    have himpl := hd.scopedFn f sd hsd
    obtain ⟨hext, hnh, _⟩ := hd.scopedExt f sd hsd
    obtain ⟨Γ', η', hbody, hctx', henv', hscope', hgood'⟩ := impl_ok himpl hacc hva
      (fun h0 g hg => by
        have h0' : Elem.res (.free 0) ∈ ropen 0 [.free 0] sd.uses := by
          rcases List.mem_append.mp h0 with h | h
          · rcases List.mem_append.mp h with h | h
            · exact h
            · simp at h
          · simp at h
        have hb : Elem.res (.bound 0) ∈ sd.uses := by
          rcases res_mem_ropen.mp h0' with ⟨hg', _⟩ | ⟨hb, _⟩
          · have := hd.scopedUses f sd hsd _ hg'
            cases this
          · exact hb
        exact List.mem_append.mpr (.inl (res_mem_ropen.mpr (.inr ⟨hb, hg⟩))))
      hlive
    -- The body runs as a body of a handler of its module: the mark of the module is in front.
    refine .inr ⟨sd.param, sd.body, [], [(sd.ext, .mark)], hs, none, Γ', η', _, ?_, hbody, hctx',
      henv', hstack.push_mark hext hnh, hslive.push_mark, fun _ _ h => (by simp at h), hscope',
      hgood', ?_, hstack, hslive, fun h => h, ?_⟩
    · simp [resolve, hsd, orStuck, bind, Except.bind, pure, Except.pure]
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h | h
        · exact (hI x (List.mem_append.mpr
            (.inl (eff_mem_ropen.mpr (eff_mem_ropen.mp h))))).cons _
        · simp at h
          subst h
          exact .inl ⟨.mark, by simp⟩
      · simp at h
    · -- An error of its init is one of its `fails`, and those are errors of the with.
      intro tag ht
      rcases List.mem_append.mp ht with h | h
      · rcases List.mem_append.mp h with h | h
        · exact List.mem_append.mpr (.inl (err_mem_ropen.mpr (err_mem_ropen.mp h)))
        · simp at h
      · exact List.mem_append.mpr (.inr h)
  | eff e op =>
    obtain ⟨sig, hsig, hacc, rfl, rfl⟩ := acquired_eff_inv hacq
    have hargs : ∀ g, g ∈ ta.resSet → Elem.res g ∈
        runion [.eff e] (ta.resSet.map .res) ++ (d.openFails e op).map .err :=
      fun g hg => List.mem_append.mpr (.inl (sub_r _ (List.mem_map.mpr ⟨g, hg, rfl⟩)))
    cases hfh : findHandler e hs with
    | none =>
      refine .inl ⟨some (.eff e op), ?_, ?_⟩
      · simp [resolve, hsig, hfh, orStuck, bind, Except.bind, pure, Except.pure]
      · intro ev hev
        cases hev
        exact (hI e (List.mem_append.mpr (.inl (sub_l _ (by simp))))).of_none hfh
    | some hp =>
      obtain ⟨pr, outer⟩ := hp
      cases pr with
      | mark =>
        obtain ⟨ed, hed, _, _⟩ := effOpen_inv hsig
        exact (hstack.not_mark hfh (reserved_false (hd.effPlain e ed hed)).2).elim
      | masked =>
        obtain ⟨ed, hed, _, _⟩ := effOpen_inv hsig
        exact (hstack.not_masked hfh (hd.effPlain e ed hed)).elim
      | cell id =>
        obtain ⟨ct, hct, hcti⟩ := hstack.find_cell hfh
        obtain ⟨c, hc, hrel⟩ := hslive e id (findHandler_some hfh).1
        subst hcti
        rcases member_ok hstore hc hct hrel hsig hacc hva hargs hlive hs with
          ⟨evo, hm, hev⟩ | ⟨p, body, Γ', η', allowed, hm, h1, h2, h3, h4, h5, h6, h7, h8, h9,
          h10, h11, herr⟩
        · refine .inl ⟨evo, ?_, hev⟩
          simp [resolve, hsig, hfh, hm, orStuck, bind, Except.bind]
        · refine .inr ⟨p, body, c.env, c.inner, c.outer hs, none, Γ', η', allowed, ?_, h1, h2, h3, h4,
            h5, h6, h7, h8, h9, h10, h11, Cell.masked_outer, fun tag ht => List.mem_append.mpr
              (.inr (List.mem_map.mpr ⟨tag, herr tag ht, rfl⟩))⟩
          simp [resolve, hsig, hfh, hm, orStuck, bind, Except.bind]
  | res x op =>
    obtain ⟨i, set, sig, hx, hsig, hacc, rfl, rfl⟩ := acquired_res_inv hacq
    obtain ⟨v, hv, hvt⟩ := henv.lookup hx
    simp only [Ty.placed] at hvt
    obtain ⟨id, ct, rfl, hct, hcti, hmem⟩ := hvt.res_inv
    obtain ⟨g', hg', hgp⟩ := List.mem_map.mp hmem
    have hidin : Elem.res (.free id) ∈
        rplaced η (runion (set.map .res) (ta.resSet.map .res) ++ (d.openFails i op).map .err) :=
      res_mem_rplaced.mpr ⟨g', List.mem_append.mpr
        (.inl (sub_l _ (List.mem_map.mpr ⟨g', hg', rfl⟩))), hgp⟩
    obtain ⟨c, hc, hrel⟩ := hlive id hidin
    subst hcti
    rcases member_ok hstore hc hct hrel hsig hacc hva
        (fun g hg => List.mem_append.mpr (.inl (sub_r _ (List.mem_map.mpr ⟨g, hg, rfl⟩))))
        hlive hs with
      ⟨evo, hm, hev⟩ | ⟨p, body, Γ', η', allowed, hm, h1, h2, h3, h4, h5, h6, h7, h8, h9,
          h10, h11, herr⟩
    · refine .inl ⟨evo, ?_, hev⟩
      simp [resolve, hv, hm]
    · refine .inr ⟨p, body, c.env, c.inner, c.outer hs, none, Γ', η', allowed, ?_, h1, h2, h3, h4, h5,
        h6, h7, h8, h9, h10, h11, Cell.masked_outer, fun tag ht => List.mem_append.mpr
          (.inr (List.mem_map.mpr ⟨tag, herr tag ht, rfl⟩))⟩
      simp [resolve, hv, hm]

/-! ## Callbacks -/

/-- The host keeps the argument of an external function when the argument is a callback. The
store still agrees: the callback was checked where it was made, and its R has only the External
of the module of the external function, and what the callback of that function requires of the
host, which the entry answers. Nothing else changes. -/
theorem keep_ok {d : Decls} {Δ : StoreTy} {s : St} {η : Place} {xd : ExternDecl} {ta : Ty}
    {va : Val}
    (hpar : xd.param.simple = true ∨ (xd.param.callback = true ∧ xd.pure = false))
    (hext : isExternal xd.ext = true ∧ isHost xd.ext = false)
    (hacc : xd.takes.accepts ta = true) (hva : HasTy d Δ va (ta.placed η))
    (hst : StoreOk d M Δ s.store s.mem)
    (hM : ∀ el, el ∈ xd.cbNeeds → ∃ e, el = Elem.eff e ∧ e ∈ M) :
    ∃ ext, StoreOk d M (Δ ++ ext) (s.keep xd.ext xd.cbParam va).store (s.keep xd.ext xd.cbParam va).mem ∧
      Frame s.store (s.keep xd.ext xd.cbParam va).store ∧
      (s.keep xd.ext xd.cbParam va).events = s.events ∧
      (s.keep xd.ext xd.cbParam va).intr = s.intr := by
  rcases hpar with hsimple | ⟨hcb, _⟩
  · -- An Int or (): the host keeps nothing.
    have htakes : xd.takes = xd.param := by
      unfold ExternDecl.takes
      cases hp : xd.param <;> simp [hp, Ty.simple] at hsimple ⊢
    rw [htakes] at hacc
    have hva' := HasTy.of_accepts_simple hsimple hacc hva
    cases hp : xd.param with
    | unit =>
      rw [hp] at hva'
      have hv : va = .unit := by
        cases hva' with
        | unit => rfl
        | clo _ _ hinf hsub =>
          obtain ⟨_, _, _, _, rfl, _⟩ := infer_lam_inv hinf
          simp [Ty.placed, Ty.sub] at hsub
      subst hv
      exact ⟨[], (by simpa using hst : StoreOk d M (Δ ++ []) s.store s.mem), Frame.refl _, rfl, rfl⟩
    | int =>
      rw [hp] at hva'
      obtain ⟨n, rfl⟩ := hva'.int_inv
      exact ⟨[], (by simpa using hst : StoreOk d M (Δ ++ []) s.store s.mem), Frame.refl _, rfl, rfl⟩
    | res i set => simp [hp, Ty.simple] at hsimple
    | state a set => simp [hp, Ty.simple] at hsimple
    | fn p ret uses => simp [hp, Ty.simple] at hsimple
  · cases hp : xd.param with
    | unit => simp [hp, Ty.callback] at hcb
    | int => simp [hp, Ty.callback] at hcb
    | res i set => simp [hp, Ty.callback] at hcb
    | state a set => simp [hp, Ty.callback] at hcb
    | fn p ret uses =>
      rw [hp] at hcb
      simp only [Ty.callback, Bool.and_eq_true, List.all_eq_true] at hcb
      obtain ⟨⟨hps, hrets⟩, huses⟩ := hcb
      have hcbn : xd.cbNeeds = uses := by simp [ExternDecl.cbNeeds, hp]
      have hcbp : xd.cbParam = p := by simp [ExternDecl.cbParam, hp]
      have htakes : xd.takes = .fn p ret (uses ++ [.eff xd.ext]) := by
        simp [ExternDecl.takes, hp]
      -- Every element of what the callback may use is an effect.
      have heffs : ∀ el, el ∈ uses ++ [Elem.eff xd.ext] → ∃ e, el = Elem.eff e := by
        intro el hel
        rcases List.mem_append.mp hel with h | h
        · have := huses el h
          cases el with
          | eff e => exact ⟨e, rfl⟩
          | res g => simp at this
          | err t => simp at this
        · simp at h
          exact ⟨_, h⟩
      rw [htakes] at hacc
      have hsub : ta.sub (.fn p ret (uses ++ [.eff xd.ext])) = true := by
        simpa [Ty.accepts] using hacc
      have hva' := hva.subsume (Ty.sub_placed (η := η) hsub)
      have hplaced : (Ty.fn p ret (uses ++ [.eff xd.ext])).placed η
          = .fn p ret (uses ++ [.eff xd.ext]) := by
        simp only [Ty.placed, Ty.simple_placed hps, Ty.simple_placed hrets]
        rw [rplaced_id]
        intro l hl
        obtain ⟨e, he⟩ := heffs _ hl
        cases he
      rw [hplaced] at hva'
      obtain ⟨x, body, cenv, Γc, ηc, uc, rc, rfl, hcenv, hcctx, _, hbody, _, hsubr, _⟩ := hva'.fn_inv
      rw [paramTy_not_res (Ty.simple_not_res hps)] at hbody
      -- What the body uses: the External of the module, or what the entry answers.
      have hrc : ∀ el, el ∈ rc → ∃ e, el = Elem.eff e ∧ (e = xd.ext ∨ e ∈ M) := by
        intro el hel
        cases el with
        | eff e =>
          have hin := rsubset_iff.mp hsubr _ (eff_mem_rplaced.mpr (eff_mem_rclose.mpr hel))
          refine ⟨e, rfl, ?_⟩
          rcases List.mem_append.mp hin with h | h
          · obtain ⟨e', he', hm⟩ := hM _ (by rw [hcbn]; exact h)
            cases he'
            exact .inr hm
          · simp at h
            exact .inl h
        | res g =>
          have hin := rsubset_iff.mp hsubr _
            (res_mem_rplaced.mpr ⟨_, res_mem_rclose.mpr ⟨g, hel, rfl⟩, rfl⟩)
          obtain ⟨e, he⟩ := heffs _ hin
          cases he
        | err t =>
          have hin := rsubset_iff.mp hsubr _ (err_mem_rplaced.mpr (err_mem_rclose.mpr hel))
          obtain ⟨e, he⟩ := heffs _ hin
          cases he
      rw [hcbp]
      have hcellok : CellOk d M (Δ ++ [⟨"", Γc, ηc, [], none⟩])
          (s.store.push { iface := "", released := true, env := cenv, cb := some (xd.ext, x, p, body) })
          s.store.size
          { iface := "", released := true, env := cenv, cb := some (xd.ext, x, p, body) }
          ⟨"", Γc, ηc, [], none⟩ :=
        { iface := rfl, ctx := hcctx, env := hcenv.weaken _,
          impl := fun ri hri => (by cases hri),
          scope := fun l hl => (by cases hl),
          older := fun l hl => (by cases hl),
          live := fun _ l hl => (by cases hl),
          notGiven := fun h => (by cases h),
          host := fun e h => (by cases h),
          innerDep := fun _ _ h => (by cases h),
          innerOk := ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h),
            fun _ _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩,
          baseOk := ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h),
            fun _ _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩,
          baseOlder := fun _ _ h => (by cases h),
          baseLive := fun h => (by cases h),
          needs := fun _ h => (by cases h),
          cbOk := fun m x' p' body' h => by
            cases h
            exact ⟨hext.1, hext.2, hps, uc, rc, hbody, hrc⟩ }
      refine ⟨[⟨"", Γc, ηc, [], none⟩], hst.push hcellok, ?_, rfl, rfl⟩
      exact
        { kept := fun id hid => get_push_lt hid
          grew := by simp [St.keep, St.alloc]
          released := fun id hlo hhi => by
            have : id = s.store.size := by
              simp [St.keep, St.alloc] at hhi
              omega
            subst this
            exact ⟨_, get_push_size, rfl⟩ }

end Emela
