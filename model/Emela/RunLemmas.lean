import Emela.InferLemmas

/-!
# Lemmas on values, stores and what a run may cause
-/

namespace Emela

variable {M : List Name}

/-! ## Values -/

mutual

/-- What is known of more cells says no less of a value. -/
theorem HasTy.weaken {d : Decls} {Δ : StoreTy} {v : Val} {t : Ty} (ext : StoreTy) :
    HasTy d Δ v t → HasTy d (Δ ++ ext) v t
  | .unit => .unit
  | .int => .int
  | .res hc hi hm =>
    .res (by simp [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1, hc]) hi hm
  | .state hc hi hm =>
    .state (by simp [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1, hc]) hi hm
  | .clo henv hctx hinf hsub => .clo (EnvTy.weaken ext henv) hctx hinf hsub

theorem EnvTy.weaken {d : Decls} {Δ : StoreTy} {env : Env} {Γ : Ctx} {η : Place} (ext : StoreTy) :
    EnvTy d Δ env Γ η → EnvTy d (Δ ++ ext) env Γ η
  | .nil => .nil
  | .cons hv henv => .cons (HasTy.weaken ext hv) (EnvTy.weaken ext henv)

end

/-- A variable of the context has a value in the environment, of its type. -/
theorem EnvTy.lookup {d : Decls} {Δ : StoreTy} {x : Name} {t : Ty} :
    {env : Env} → {Γ : Ctx} → {η : Place} → EnvTy d Δ env Γ η → Γ.lookup x = some t →
    ∃ v, env.lookup x = some v ∧ HasTy d Δ v (t.placed η)
  | _, _, _, .nil, h => by simp [List.lookup] at h
  | _, _, _, .cons (x := y) hv henv, h => by
    by_cases hxy : x = y
    · subst hxy
      simp [List.lookup] at h ⊢
      subst h
      exact hv
    · have hne : (x == y) = false := by simp [hxy]
      simp [List.lookup, hne] at h ⊢
      exact EnvTy.lookup henv h

/-- The places of positions beyond the context do not matter. -/
theorem EnvTy.reindex {d : Decls} {Δ : StoreTy} {η η' : Place} :
    {env : Env} → {Γ : Ctx} → EnvTy d Δ env Γ η → CtxOk Γ →
    (∀ l, l < Γ.length → η l = η' l) → EnvTy d Δ env Γ η'
  | _, _, .nil, _, _ => .nil
  | _, _, .cons (t := t) (Γ := Γ) hv henv, hctx, h => by
    cases hctx with
    | cons hu hw hctx' =>
      refine .cons ?_ (EnvTy.reindex henv hctx' fun l hl => h l (Nat.lt_succ_of_lt hl))
      rw [← Ty.placed_congr_under hu (fun l hl => h l (by simpa using hl))]
      exact hv

/-- A value of a type has every type above it. -/
theorem HasTy.subsume {d : Decls} {Δ : StoreTy} {v : Val} {a b : Ty} (h : HasTy d Δ v a)
    (hs : a.sub b = true) : HasTy d Δ v b := by
  cases h with
  | unit =>
    cases b <;> simp [Ty.sub] at hs
    exact .unit
  | int =>
    cases b <;> simp [Ty.sub] at hs
    exact .int
  | res hc hi hm =>
    cases b <;> simp [Ty.sub] at hs
    obtain ⟨rfl, hsub⟩ := hs
    exact .res hc hi (hsub _ hm)
  | state hc hi hm =>
    cases b <;> simp [Ty.sub] at hs
    obtain ⟨rfl, hsub⟩ := hs
    exact .state hc hi (hsub _ hm)
  | clo henv hctx hinf hsub => exact .clo henv hctx hinf (Ty.sub_trans hsub hs)

/-- A value of the type of a state is a state that holds values of just that content. -/
theorem HasTy.state_inv {d : Decls} {Δ : StoreTy} {v : Val} {a : Ty} {set : List Reg}
    (h : HasTy d Δ v (.state a set)) :
    ∃ id ct, v = .res id ∧ Δ[id]? = some ct ∧ ct.content = some a ∧ Reg.free id ∈ set := by
  cases h with
  | state hc hi hm => exact ⟨_, _, rfl, hc, hi, hm⟩
  | clo henv hctx hinf hsub =>
    obtain ⟨_, u, r', _, rfl, _⟩ := infer_lam_inv hinf
    simp [Ty.placed, Ty.sub] at hsub

theorem HasTy.res_inv {d : Decls} {Δ : StoreTy} {v : Val} {i : Name} {set : List Reg}
    (h : HasTy d Δ v (.res i set)) :
    ∃ id ct, v = .res id ∧ Δ[id]? = some ct ∧ ct.iface = i ∧ Reg.free id ∈ set := by
  cases h with
  | res hc hi hm => exact ⟨_, _, rfl, hc, hi, hm⟩
  | clo henv hctx hinf hsub =>
    obtain ⟨_, u, r', _, rfl, _⟩ := infer_lam_inv hinf
    simp [Ty.placed, Ty.sub] at hsub

/-- A value of the type Int is an integer. -/
theorem HasTy.int_inv {d : Decls} {Δ : StoreTy} {v : Val} (h : HasTy d Δ v .int) :
    ∃ n, v = .int n := by
  cases h with
  | int => exact ⟨_, rfl⟩
  | clo henv hctx hinf hsub =>
    obtain ⟨_, u, r', _, rfl, _⟩ := infer_lam_inv hinf
    simp [Ty.placed, Ty.sub] at hsub

/-- A value of a function type is a function that was checked where it was made. -/
theorem HasTy.fn_inv {d : Decls} {Δ : StoreTy} {v : Val} {p u : Ty} {r : RSet}
    (h : HasTy d Δ v (.fn p u r)) :
    ∃ x body env Γ η uc rc, v = .clo x body env ∧ EnvTy d Δ env Γ η ∧ CtxOk Γ ∧
      p.written 0 = true ∧ infer d ((x, paramTy Γ.length p) :: Γ) body = .ok (uc, rc) ∧
      ((uc.close Γ.length 0).placed η).sub u = true ∧
      rsubset (rplaced η (rclose Γ.length 0 rc)) r = true ∧ uc.holds (.free Γ.length) = false := by
  cases h with
  | clo henv hctx hinf hsub =>
    obtain ⟨hw, uc, rc, hb, rfl, _, hh⟩ := infer_lam_inv hinf
    simp only [Ty.placed, Ty.sub, Bool.and_eq_true, beq_iff_eq] at hsub
    obtain ⟨⟨hp, hu⟩, hr⟩ := hsub
    rw [Ty.written_placed hw] at hp
    subst hp
    exact ⟨_, _, _, _, _, uc, rc, rfl, henv, hctx, hw, hb, hu, hr, hh⟩

/-- Whatever the host answers with has the type. -/
theorem HasTy.answer {d : Decls} {Δ : StoreTy} {t : Ty} {host : List Int} (h : t.simple = true) :
    HasTy d Δ (t.answer host) t := by
  cases t with
  | unit => exact .unit
  | int => exact .int
  | res i s => simp [Ty.simple] at h
  | state a s => simp [Ty.simple] at h
  | fn p u r => simp [Ty.simple] at h

/-- A value given to a parameter of a simple type has that type. -/
theorem HasTy.of_accepts_simple {d : Decls} {Δ : StoreTy} {v : Val} {p ta : Ty} {η : Place}
    (hp : p.simple = true) (hacc : p.accepts ta = true) (hv : HasTy d Δ v (ta.placed η)) :
    HasTy d Δ v p := by
  have hsub : ta.sub p = true := by
    cases p <;> simp [Ty.simple] at hp <;> simpa [Ty.accepts] using hacc
  have := Ty.sub_of_simple hp hsub
  subst this
  rw [Ty.simple_placed hp] at hv
  exact hv

/-! ## Stores -/

theorem lt_of_get {σ : Array Cell} {id : Nat} {c : Cell} (h : σ[id]? = some c) : id < σ.size :=
  (Array.getElem?_eq_some_iff.mp h).1

theorem Live.lt {σ : Array Cell} {id : Nat} (h : Live σ id) : id < σ.size := by
  obtain ⟨c, hc, _⟩ := h
  exact lt_of_get hc

theorem Frame.refl (σ : Array Cell) : Frame σ σ :=
  ⟨fun _ _ => rfl, Nat.le_refl _, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩

theorem Frame.trans {a b c : Array Cell} (h1 : Frame a b) (h2 : Frame b c) : Frame a c :=
  ⟨fun id hid => by rw [h2.kept id (Nat.lt_of_lt_of_le hid h1.grew), h1.kept id hid],
   Nat.le_trans h1.grew h2.grew,
   fun id hlo hhi => by
     by_cases hb : id < b.size
     · obtain ⟨c', hc, hr⟩ := h1.released id hlo hb
       exact ⟨c', by rw [h2.kept id hb, hc], hr⟩
     · exact h2.released id (Nat.le_of_not_lt hb) hhi⟩

theorem Live.frame {σ σ' : Array Cell} {id : Nat} (h : Live σ id) (hf : Frame σ σ') :
    Live σ' id := by
  have hid := h.lt
  obtain ⟨c, hc, hr⟩ := h
  exact ⟨c, by rw [hf.kept id hid, hc], hr⟩

theorem Have.app {hs : Stack} {M : List Name} {x : Name} (h : Have hs M x) (pre : Stack) :
    Have (pre ++ hs) M x := by
  rcases h with ⟨p, hp⟩ | h
  · exact .inl ⟨p, List.mem_append.mpr (.inr hp)⟩
  · exact .inr h

theorem Have.cons {hs : Stack} {M : List Name} {x : Name} (h : Have hs M x)
    (p : Name × Provider) : Have (p :: hs) M x :=
  h.app [p]

theorem StoreOk.cell {d : Decls} {Δ : StoreTy} {σ : Array Cell} (h : StoreOk d M Δ σ μ) {id : Nat}
    {ct : CellTy} (hct : Δ[id]? = some ct) : ∃ c, σ[id]? = some c ∧ CellOk d M Δ σ id c ct := by
  have hid : id < σ.size := by
    rw [h.1]
    exact (List.getElem?_eq_some_iff.mp hct).1
  exact ⟨σ[id], by simp [hid], h.cells id _ ct (by simp [hid]) hct⟩

/-- A cell that agrees still agrees when more is known and no live cell has died. -/
theorem CellOk.weaken {d : Decls} {Δ : StoreTy} {σ σ' : Array Cell} {id : Nat} {c : Cell}
    {ct : CellTy} (h : CellOk d M Δ σ id c ct) (ext : StoreTy)
    (hlive : ∀ id', Live σ id' → Live σ' id') :
    CellOk d M (Δ ++ ext) σ' id c ct :=
  { iface := h.iface, ctx := h.ctx, env := h.env.weaken ext, impl := h.impl, scope := h.scope,
    older := h.older, live := fun hr l hl => hlive _ (h.live hr l hl),
    notGiven := h.notGiven, host := h.host, innerDep := h.innerDep,
    innerOk :=
      { cell := fun e j hm => by
          obtain ⟨ct', hct', hi⟩ := h.innerOk.cell e j hm
          exact ⟨ct', by
            simp [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hct').1, hct'], hi⟩
        plain := h.innerOk.plain, noExt := h.innerOk.noExt, mark := h.innerOk.mark,
        masked := h.innerOk.masked },
    baseOk :=
      { cell := fun e j hm => by
          obtain ⟨ct', hct', hi⟩ := h.baseOk.cell e j hm
          exact ⟨ct', by
            simp [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hct').1, hct'], hi⟩
        plain := h.baseOk.plain, noExt := h.baseOk.noExt, mark := h.baseOk.mark,
        masked := h.baseOk.masked },
    baseOlder := h.baseOlder,
    baseLive := fun hr e j hm => hlive _ (h.baseLive hr e j hm),
    needs := h.needs, cbOk := h.cbOk }

theorem get_push_lt {σ : Array Cell} {c : Cell} {id : Nat} (h : id < σ.size) :
    (σ.push c)[id]? = σ[id]? := by
  simp [Array.getElem?_push, Nat.ne_of_lt h]

theorem get_push_size {σ : Array Cell} {c : Cell} : (σ.push c)[σ.size]? = some c := by simp

theorem get_modify_ne {σ : Array Cell} {f : Cell → Cell} {i j : Nat} (h : i ≠ j) :
    (σ.modify i f)[j]? = σ[j]? := by
  simp [Array.getElem?_modify, h]

theorem get_modify_eq {σ : Array Cell} {f : Cell → Cell} {i : Nat} :
    (σ.modify i f)[i]? = σ[i]?.map f := by
  simp [Array.getElem?_modify]

/-- Releasing a cell keeps the store in agreement when every cell acquired after it is already
released: no live cell uses it. -/
theorem StoreOk.release {d : Decls} {Δ : StoreTy} {σ : Array Cell} (h : StoreOk d M Δ σ μ) {id : Nat}
    (hrel : ∀ id', id < id' → id' < σ.size → ∃ c, σ[id']? = some c ∧ c.released = true) :
    StoreOk d M Δ (σ.modify id fun c => { c with released := true }) μ := by
  refine ⟨by simp [h.1], ?_, h.mem⟩
  intro j c' ct' hc' hct'
  by_cases hj : id = j
  · subst hj
    rw [get_modify_eq] at hc'
    cases hc0 : σ[id]? with
    | none => simp [hc0] at hc'
    | some c0 =>
      simp [hc0] at hc'
      subst hc'
      have hok := h.cells id c0 ct' hc0 hct'
      exact { iface := hok.iface, ctx := hok.ctx, env := hok.env, impl := hok.impl,
              scope := hok.scope, older := hok.older, live := fun hr => by simp at hr,
              notGiven := hok.notGiven, host := hok.host, innerDep := hok.innerDep,
              innerOk := hok.innerOk, baseOk := hok.baseOk, baseOlder := hok.baseOlder,
              baseLive := fun hr => by simp at hr,
              needs := hok.needs, cbOk := hok.cbOk }
  · rw [get_modify_ne hj] at hc'
    have hok := h.cells j c' ct' hc' hct'
    refine { iface := hok.iface, ctx := hok.ctx, env := hok.env, impl := hok.impl,
             scope := hok.scope, older := hok.older, live := ?_,
             notGiven := hok.notGiven, host := hok.host, innerDep := hok.innerDep,
             innerOk := hok.innerOk, baseOk := hok.baseOk, baseOlder := hok.baseOlder,
             baseLive := ?_, needs := hok.needs, cbOk := hok.cbOk }
    rotate_left
    · -- What was provided around its with is older than it, so it is not what is released.
      intro hr e j' hm
      have hlt := hok.baseOlder e j' hm
      have hl := hok.baseLive hr e j' hm
      by_cases hid : j' = id
      · rw [hid] at hlt
        obtain ⟨c'', hc'', hr''⟩ := hrel j hlt (lt_of_get hc')
        rw [hc'] at hc''
        cases hc''
        rw [hr] at hr''
        cases hr''
      · obtain ⟨c'', hc'', hr''⟩ := hl
        exact ⟨c'', by rw [get_modify_ne (Ne.symm hid)]; exact hc'', hr''⟩
    intro hr l hl
    have hlt := hok.older l hl
    by_cases hid : ct'.place l = id
    · rw [hid] at hlt
      obtain ⟨c'', hc'', hr''⟩ := hrel j hlt (lt_of_get hc')
      rw [hc'] at hc''
      cases hc''
      rw [hr] at hr''
      cases hr''
    · obtain ⟨c'', hc'', hr''⟩ := hok.live hr l hl
      exact ⟨c'', by rw [get_modify_ne (Ne.symm hid)]; exact hc'', hr''⟩

/-! ## Providers -/

theorem findHandler_some {e : Name} : ∀ {hs : Stack} {h : Provider} {outer : Stack},
    findHandler e hs = some (h, outer) → (e, h) ∈ hs ∧ ∀ p, p ∈ outer → p ∈ hs := by
  intro hs
  induction hs with
  | nil => intro h outer hf; simp [findHandler] at hf
  | cons hd tl ih =>
    intro h outer hf
    obtain ⟨e', h'⟩ := hd
    by_cases he : e' = e
    · simp [findHandler, he] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact ⟨by simp [he], fun p hp => List.mem_cons_of_mem _ hp⟩
    · simp [findHandler, he] at hf
      obtain ⟨hmem, hsub⟩ := ih hf
      exact ⟨List.mem_cons_of_mem _ hmem, fun p hp => List.mem_cons_of_mem _ (hsub p hp)⟩

theorem StackOk.weaken {d : Decls} {Δ : StoreTy} {hs : Stack} (h : StackOk d Δ hs)
    (ext : StoreTy) : StackOk d (Δ ++ ext) hs :=
  { cell := fun e id hm => by
      obtain ⟨ct, hct, hi⟩ := h.cell e id hm
      exact ⟨ct, by simp [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hct).1, hct],
        hi⟩
    plain := h.plain, noExt := h.noExt, mark := h.mark, masked := h.masked }

/-- An operation of a host effect has no provider: it goes to the host. -/
theorem StackOk.none_of_host {d : Decls} {Δ : StoreTy} {hs : Stack} {e : Name}
    (h : StackOk d Δ hs) (he : isHost e = true) : findHandler e hs = none := by
  cases hf : findHandler e hs with
  | none => rfl
  | some pr =>
    obtain ⟨p, outer⟩ := pr
    have := h.plain e p (findHandler_some hf).1
    rw [he] at this
    cases this

theorem StackOk.find_cell {d : Decls} {Δ : StoreTy} {hs outer : Stack} {e : Name} {id : Nat}
    (hok : StackOk d Δ hs) (hf : findHandler e hs = some (.cell id, outer)) :
    ∃ ct, Δ[id]? = some ct ∧ ct.iface = e :=
  hok.cell e id (findHandler_some hf).1

theorem StackOk.push_cell {d : Decls} {Δ : StoreTy} {hs : Stack} {e : Name} {id : Nat}
    {ct : CellTy} (hok : StackOk d Δ hs) (hct : Δ[id]? = some ct) (hi : ct.iface = e)
    (hplain : reserved e = false) : StackOk d Δ ((e, .cell id) :: hs) :=
  { cell := fun e' id' hp => by
      rcases List.mem_cons.mp hp with hp | hp
      · cases hp; exact ⟨ct, hct, hi⟩
      · exact hok.cell e' id' hp
    plain := fun e' p hp => by
      rcases List.mem_cons.mp hp with hp | hp
      · cases hp; exact (reserved_false hplain).1
      · exact hok.plain e' p hp
    noExt := fun e' id' hp => by
      rcases List.mem_cons.mp hp with hp | hp
      · cases hp; exact (reserved_false hplain).2
      · exact hok.noExt e' id' hp
    mark := fun e' hp => by
      rcases List.mem_cons.mp hp with hp | hp
      · cases hp
      · exact hok.mark e' hp
    masked := fun e' hp => by
      rcases List.mem_cons.mp hp with hp | hp
      · cases hp
      · exact hok.masked e' hp }

/-- The mark of a module in front: a body of a handler of the module runs. -/
theorem StackOk.push_mark {d : Decls} {Δ : StoreTy} {hs : Stack} {e : Name}
    (hok : StackOk d Δ hs) (hext : isExternal e = true) (hh : isHost e = false) :
    StackOk d Δ ((e, .mark) :: hs) :=
  { cell := fun e' id' hp => by
      rcases List.mem_cons.mp hp with hp | hp
      · cases hp
      · exact hok.cell e' id' hp
    plain := fun e' p hp => by
      rcases List.mem_cons.mp hp with hp | hp
      · cases hp; exact hh
      · exact hok.plain e' p hp
    noExt := fun e' id' hp => by
      rcases List.mem_cons.mp hp with hp | hp
      · cases hp
      · exact hok.noExt e' id' hp
    mark := fun e' hp => by
      rcases List.mem_cons.mp hp with hp | hp
      · cases hp; exact hext
      · exact hok.mark e' hp
    masked := fun e' hp => by
      rcases List.mem_cons.mp hp with hp | hp
      · cases hp
      · exact hok.masked e' hp }

/-- The mark of a running release in front. -/
theorem StackOk.push_masked {d : Decls} {Δ : StoreTy} {hs : Stack} (hok : StackOk d Δ hs) :
    StackOk d Δ ((maskName, .masked) :: hs) :=
  { cell := fun e' id' hp => by
      rcases List.mem_cons.mp hp with hp | hp
      · cases hp
      · exact hok.cell e' id' hp
    plain := fun e' p hp => by
      rcases List.mem_cons.mp hp with hp | hp
      · cases hp; decide
      · exact hok.plain e' p hp
    noExt := fun e' id' hp => by
      rcases List.mem_cons.mp hp with hp | hp
      · cases hp
      · exact hok.noExt e' id' hp
    mark := fun e' hp => by
      rcases List.mem_cons.mp hp with hp | hp
      · cases hp
      · exact hok.mark e' hp
    masked := fun e' hp => by
      rcases List.mem_cons.mp hp with hp | hp
      · cases hp; rfl
      · exact hok.masked e' hp }

theorem StackLive.push_masked {σ : Array Cell} {hs : Stack} (hl : StackLive σ hs) :
    StackLive σ ((maskName, .masked) :: hs) := by
  intro e' id hm
  rcases List.mem_cons.mp hm with hm | hm
  · cases hm
  · exact hl e' id hm

/-- No running release answers for an effect: its mark is under a name that no effect has. -/
theorem StackOk.not_masked {d : Decls} {Δ : StoreTy} {hs outer : Stack} {e : Name}
    (hok : StackOk d Δ hs) (hf : findHandler e hs = some (.masked, outer))
    (hne : reserved e = false) : False :=
  reserved_not_mask hne (hok.masked e (findHandler_some hf).1)

/-- A release that runs around some code runs around the code under more providers. -/
theorem masked_app {pre hs : Stack} (h : masked hs = true) : masked (pre ++ hs) = true := by
  simp only [masked, List.any_append, Bool.or_eq_true]
  exact .inr h

/-- A resource in front is not a running release. -/
theorem masked_cons_cell {e : Name} {id : Nat} {hs : Stack} :
    masked ((e, .cell id) :: hs) = masked hs := by
  simp [masked]

theorem masked_cons_masked {e : Name} {hs : Stack} : masked ((e, .masked) :: hs) = true := by
  simp [masked]

theorem StackLive.push_mark {σ : Array Cell} {hs : Stack} {e : Name} (hl : StackLive σ hs) :
    StackLive σ ((e, .mark) :: hs) := by
  intro e' id hm
  rcases List.mem_cons.mp hm with hm | hm
  · cases hm
  · exact hl e' id hm

/-- No mark answers for an effect that is not an External. -/
theorem StackOk.not_mark {d : Decls} {Δ : StoreTy} {hs outer : Stack} {e : Name}
    (hok : StackOk d Δ hs) (hf : findHandler e hs = some (.mark, outer))
    (hne : isExternal e = false) : False := by
  have := hok.mark e (findHandler_some hf).1
  rw [hne] at this
  cases this

/-- The providers in front of a stack that is in order: what a stack that is in order begins
with. -/
theorem StackOk.left {d : Decls} {Δ : StoreTy} {pre hs : Stack} (h : StackOk d Δ (pre ++ hs)) :
    StackOk d Δ pre :=
  { cell := fun e id hm => h.cell e id (List.mem_append.mpr (.inl hm))
    plain := fun e p hm => h.plain e p (List.mem_append.mpr (.inl hm))
    noExt := fun e id hm => h.noExt e id (List.mem_append.mpr (.inl hm))
    mark := fun e hm => h.mark e (List.mem_append.mpr (.inl hm))
    masked := fun e hm => h.masked e (List.mem_append.mpr (.inl hm)) }

theorem StackOk.append {d : Decls} {Δ : StoreTy} {pre hs : Stack} (h1 : StackOk d Δ pre)
    (h2 : StackOk d Δ hs) : StackOk d Δ (pre ++ hs) :=
  { cell := fun e id hm => by
      rcases List.mem_append.mp hm with hm | hm
      · exact h1.cell e id hm
      · exact h2.cell e id hm
    plain := fun e p hm => by
      rcases List.mem_append.mp hm with hm | hm
      · exact h1.plain e p hm
      · exact h2.plain e p hm
    noExt := fun e id hm => by
      rcases List.mem_append.mp hm with hm | hm
      · exact h1.noExt e id hm
      · exact h2.noExt e id hm
    mark := fun e hm => by
      rcases List.mem_append.mp hm with hm | hm
      · exact h1.mark e hm
      · exact h2.mark e hm
    masked := fun e hm => by
      rcases List.mem_append.mp hm with hm | hm
      · exact h1.masked e hm
      · exact h2.masked e hm }

theorem StackLive.frame {σ σ' : Array Cell} {hs : Stack} (h : StackLive σ hs)
    (hf : Frame σ σ') : StackLive σ' hs :=
  fun e id hm => (h e id hm).frame hf

theorem StackLive.push_cell {σ : Array Cell} {hs : Stack} {e : Name} {id : Nat}
    (hl : StackLive σ hs) (hid : Live σ id) : StackLive σ ((e, .cell id) :: hs) := by
  intro e' id' hp
  rcases List.mem_cons.mp hp with hp | hp
  · cases hp; exact hid
  · exact hl e' id' hp

theorem StackLive.append {σ : Array Cell} {pre hs : Stack} (h1 : StackLive σ pre)
    (h2 : StackLive σ hs) : StackLive σ (pre ++ hs) := by
  intro e id hm
  rcases List.mem_append.mp hm with hm | hm
  · exact h1 e id hm
  · exact h2 e id hm

/-! ### What an operation or a member of a cell runs with (`Cell.outer`) -/

theorem StackOk.outer {d : Decls} {Δ : StoreTy} {c : Cell} (h : StackOk d Δ c.base) (hs : Stack) :
    StackOk d Δ (c.outer hs) := by
  unfold Cell.outer
  split
  · exact h.push_masked
  · exact h

theorem StackLive.outer {σ : Array Cell} {c : Cell} (h : StackLive σ c.base) (hs : Stack) :
    StackLive σ (c.outer hs) := by
  unfold Cell.outer
  split
  · exact h.push_masked
  · exact h

theorem Cell.base_sub_outer (c : Cell) (hs : Stack) : ∀ q, q ∈ c.base → q ∈ c.outer hs := by
  intro q hq
  unfold Cell.outer
  split
  · exact List.mem_cons_of_mem _ hq
  · exact hq

/-- A release that runs around the call runs around the operation. -/
theorem Cell.masked_outer {c : Cell} {hs : Stack} (h : masked hs = true) :
    masked (c.outer hs) = true := by
  simp [Cell.outer, h, masked_cons_masked]

/-- An operation of an effect that no provider answers goes to the entry. -/
theorem Have.of_none {hs : Stack} {x : Name} (h : Have hs M x) (hf : findHandler x hs = none) :
    x ∈ M := by
  rcases h with ⟨p, hp⟩ | h
  · exfalso
    induction hs with
    | nil => cases hp
    | cons hd tl ih =>
      obtain ⟨e', p'⟩ := hd
      by_cases he : e' = x
      · simp [findHandler, he] at hf
      · simp [findHandler, he] at hf
        rcases List.mem_cons.mp hp with hp | hp
        · cases hp
          exact he rfl
        · exact ih hf hp
  · exact h

/-! ## What acquiring leaves to release -/

theorem Pending.nil_frame {σ σ' : Array Cell} (h : Pending σ σ' []) : Frame σ σ' :=
  ⟨h.kept, h.grew, fun id h1 h2 => by
    rcases h.rest id h1 h2 with hm | hr
    · cases hm
    · exact hr⟩

/-- A run after acquiring keeps what is left to release. -/
theorem Pending.frame {σ0 σ1 σ2 : Array Cell} {ids : List Nat} (h1 : Pending σ0 σ1 ids)
    (h2 : Frame σ1 σ2) : Pending σ0 σ2 ids :=
  { kept := fun id hid => by rw [h2.kept id (Nat.lt_of_lt_of_le hid h1.grew), h1.kept id hid]
    grew := Nat.le_trans h1.grew h2.grew
    rest := fun id hlo hhi => by
      by_cases hb : id < σ1.size
      · rcases h1.rest id hlo hb with hm | ⟨c, hc, hr⟩
        · exact .inl hm
        · exact .inr ⟨c, by rw [h2.kept id hb, hc], hr⟩
      · exact .inr (h2.released id (Nat.le_of_not_lt hb) hhi)
    live := fun id hm => by
      obtain ⟨hlo, c, hc, hr⟩ := h1.live id hm
      exact ⟨hlo, c, by rw [h2.kept id (lt_of_get hc), hc], hr⟩
    sorted := h1.sorted }

/-- Acquiring after a run. -/
theorem Frame.then_pending {σ0 σ1 σ2 : Array Cell} {ids : List Nat} (h1 : Frame σ0 σ1)
    (h2 : Pending σ1 σ2 ids) : Pending σ0 σ2 ids :=
  { kept := fun id hid => by rw [h2.kept id (Nat.lt_of_lt_of_le hid h1.grew), h1.kept id hid]
    grew := Nat.le_trans h1.grew h2.grew
    rest := fun id hlo hhi => by
      by_cases hb : id < σ1.size
      · obtain ⟨c, hc, hr⟩ := h1.released id hlo hb
        exact .inr ⟨c, by rw [h2.kept id hb, hc], hr⟩
      · exact h2.rest id (Nat.le_of_not_lt hb) hhi
    live := fun id hm => by
      obtain ⟨hlo, hrest⟩ := h2.live id hm
      exact ⟨Nat.le_trans h1.grew hlo, hrest⟩
    sorted := h2.sorted }

/-- Acquiring after acquiring: what the second left is released before what the first left. -/
theorem Pending.append {σ1 σ2 σ3 : Array Cell} {ids1 ids2 : List Nat} (h1 : Pending σ1 σ2 ids1)
    (h2 : Pending σ2 σ3 ids2) : Pending σ1 σ3 (ids2 ++ ids1) :=
  { kept := fun id hid => by rw [h2.kept id (Nat.lt_of_lt_of_le hid h1.grew), h1.kept id hid]
    grew := Nat.le_trans h1.grew h2.grew
    rest := fun id hlo hhi => by
      by_cases hb : id < σ2.size
      · rcases h1.rest id hlo hb with hm | ⟨c, hc, hr⟩
        · exact .inl (List.mem_append.mpr (.inr hm))
        · exact .inr ⟨c, by rw [h2.kept id hb, hc], hr⟩
      · rcases h2.rest id (Nat.le_of_not_lt hb) hhi with hm | hr
        · exact .inl (List.mem_append.mpr (.inl hm))
        · exact .inr hr
    live := fun id hm => by
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨hlo, hrest⟩ := h2.live id hm
        exact ⟨Nat.le_trans h1.grew hlo, hrest⟩
      · obtain ⟨hlo, c, hc, hr⟩ := h1.live id hm
        exact ⟨hlo, c, by rw [h2.kept id (lt_of_get hc), hc], hr⟩
    sorted := by
      rw [List.pairwise_append]
      refine ⟨h2.sorted, h1.sorted, ?_⟩
      intro a ha b hb
      obtain ⟨hlo, _⟩ := h2.live a ha
      obtain ⟨_, c, hc, _⟩ := h1.live b hb
      exact Nat.lt_of_lt_of_le (lt_of_get hc) hlo }

/-- Every cell acquired after the first one to release is already released. -/
theorem Pending.above_head {σ0 σ : Array Cell} {cid : Nat} {rest : List Nat}
    (h : Pending σ0 σ (cid :: rest)) :
    ∀ id, cid < id → id < σ.size → ∃ c, σ[id]? = some c ∧ c.released = true := by
  intro id hlt hhi
  have hlo : σ0.size ≤ id := Nat.le_of_lt (Nat.lt_of_le_of_lt (h.live cid (by simp)).1 hlt)
  rcases h.rest id hlo hhi with hm | hr
  · rcases List.mem_cons.mp hm with hm | hm
    · omega
    · have := (List.pairwise_cons.mp h.sorted).1 id hm
      omega
  · exact hr

/-- A value that has a type is a value: the code did not end with an error or a defect. -/
theorem HasTy.not_failed {d : Decls} {Δ : StoreTy} {v : Val} {t : Ty} (h : HasTy d Δ v t) :
    v.isStop = false := by
  cases h <;> rfl

theorem HasTy.stopOf {d : Decls} {Δ : StoreTy} {v : Val} {t : Ty} (h : HasTy d Δ v t) :
    v.stopOf = none := by
  cases h <;> rfl

/-- A run that acquired nothing left nothing to release. -/
theorem Frame.pending_nil {σ σ' : Array Cell} (h : Frame σ σ') : Pending σ σ' [] :=
  { kept := h.kept, grew := h.grew, rest := fun id h1 h2 => .inr (h.released id h1 h2),
    live := fun id hm => (by cases hm), sorted := List.Pairwise.nil }

/-- A declaration that `find` gives is the one that a lookup gives. -/
theorem find_lookup {α : Type} {what : String} {l : List (Name × α)} {k : Name} {v : α}
    (h : find what l k = .ok v) : l.lookup k = some v := by
  unfold find at h
  split at h
  · rename_i hl
    cases h
    exact hl
  · cases h

/-! ## `Post` -/

section
variable {d : Decls} {Δ : StoreTy} {s : St} {hs : Stack} {τ : Ty} {ρ : RSet} {m : Bool}

/-- A way to end that a set allows, a larger set allows. -/
theorem StopOk.mono {ρ ρ' : RSet} {o : Stop} (h : StopOk d M Δ ρ m o)
    (hsub : ∀ el, el ∈ ρ → el.isErr = true → el ∈ ρ') : StopOk d M Δ ρ' m o := by
  cases o with
  | err tag v =>
    exact ⟨hsub _ h.1 rfl, h.2.subsume (errTy_sub fun g hg => hsub _ hg rfl)⟩
  | defect => trivial
  | interrupted => exact h

/-- Code that is not interrupted while a release runs around it: seen from where a release runs
only if one runs around the code. -/
theorem StopOk.remask {m' : Bool} {o : Stop} (h : StopOk d M Δ ρ m o)
    (hm : m' = true → m = true) : StopOk d M Δ ρ m' o := by
  cases o with
  | err tag v => exact h
  | defect => trivial
  | interrupted =>
    refine ⟨h.1, ?_⟩
    cases hm' : m' with
    | false => rfl
    | true =>
      have := hm hm'
      rw [h.2] at this
      cases this

/-- The field of an error is what it was after more resources are acquired. -/
theorem StopOk.weaken {o : Stop} (h : StopOk d M Δ ρ m o) (ext : StoreTy) :
    StopOk d M (Δ ++ ext) ρ m o := by
  cases o with
  | err tag v => exact ⟨h.1, h.2.weaken ext⟩
  | defect => trivial
  | interrupted => exact h

/-- What an `escape` does not take is still in the E after it: an error with another tag, a
defect, or an interruption. -/
theorem StopOk.uncaught {η : Place} {r1 r2 : RSet} {tag : Option Name} {o : Stop}
    (h : StopOk d M Δ (rplaced η r1) m o) (hc : catches tag o = false) :
    StopOk d M Δ (rplaced η (runion (rcatch tag r1) r2)) m o := by
  cases o with
  | defect => trivial
  | interrupted => exact h
  | err t v =>
    cases tag with
    | none => simp [catches] at hc
    | some t' =>
      have hne : t ≠ t' := by simpa [catches] using hc
      refine ⟨err_mem_rplaced.mpr (mem_runion.mpr (.inl (mem_rcatch_some
        (err_mem_rplaced.mp h.1) (by simpa [Elem.tag?] using hne)))), h.2.subsume ?_⟩
      refine errTy_sub fun g hg => ?_
      obtain ⟨g', hg', hp⟩ := carry_mem_rplaced.mp hg
      exact carry_mem_rplaced.mpr ⟨g', mem_runion.mpr (.inl (mem_rcatch_some hg'
        (by simpa [Elem.tag?] using hne))), hp⟩

/-- A run whose fuel ran out, seen from where an earlier part of it began. -/
theorem Cut.rebase {s1 : St} {evs1 : List Event} {err : Err}
    (hev1 : s1.events = s.events ++ evs1) (hmay1 : ∀ ev, ev ∈ evs1 → EvOk M ev)
    (h : Cut M s1 err) : Cut M s err := by
  cases err with
  | fuel evs =>
    obtain ⟨evs2, rfl, hmay2⟩ := h
    refine ⟨evs1 ++ evs2, by simp [hev1, List.append_assoc], ?_⟩
    intro ev hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hmay1 ev hmem
    · exact hmay2 ev hmem
  | stuck msg => exact h.elim
  | released id op => exact h.elim

theorem Cut.here : Cut M s (.fuel s.events) := ⟨[], by simp, by simp⟩

/-- A run whose fuel ran out says the same whatever was expected of it. -/
theorem Post.error {err : Err} (h : Post d M Δ s τ ρ m (.error err)) : Cut M s err := h

/-- A run that changes nothing of the store. -/
theorem Post.ok {v : Val} {evs : List Event} {s' : St} (hst : StoreOk d M Δ s.store s.mem)
    (hv : HasTy d Δ v τ)
    (hmay : ∀ ev, ev ∈ evs → EvOk M ev) (hs : s'.store = s.store := by rfl)
    (hevs : s'.events = s.events ++ evs := by rfl) (hm : s'.mem = s.mem := by rfl) :
    Post d M Δ s τ ρ m (.ok (v, s')) :=
  ⟨[], evs, .inr (by simpa using hv), by simpa [hs, hm] using hst, by rw [hs]; exact Frame.refl _,
    hevs, hmay⟩

/-- The body of a with that opened a cell, seen from outside the with: the cell ends with it. -/
theorem Post.ended {ct : CellTy} {c : Cell} {s1 : St} {res : Except Err (Val × St)}
    (hsz : s.store.size = Δ.length) (hs1 : s1.store = s.store.push c) (hev1 : s1.events = s.events)
    (h : Post d M (Δ ++ [ct]) s1 τ ρ m res) :
    Post d M Δ s τ ρ m (match res with
      | .error err => .error err
      | .ok (v, s2) => .ok (v, s2.release s.store.size)) := by
  cases res with
  | error err => exact Cut.rebase (evs1 := []) (by simp [hev1]) (by simp) h
  | ok vs =>
    obtain ⟨v, s2⟩ := vs
    obtain ⟨ext, evs, hv, hst, hfr, hevs, hmay⟩ := h
    rw [hs1] at hfr
    have hsz1 : (s.store.push c).size = s.store.size + 1 := by simp
    have hgrew := hfr.grew
    rw [hsz1] at hgrew
    have hst3 : StoreOk d M (Δ ++ [ct] ++ ext) (s2.release s.store.size).store
        (s2.release s.store.size).mem :=
      hst.release (fun id' h1' h2' => hfr.released id' (by rw [hsz1]; omega) h2')
    refine ⟨[ct] ++ ext, evs, by simpa [List.append_assoc] using hv,
      by simpa [List.append_assoc] using hst3, ?_, (by rw [hevs, hev1] : s2.events = _), hmay⟩
    exact
      { kept := fun id hid => by
          show (s2.store.modify s.store.size _)[id]? = _
          rw [get_modify_ne (by omega), hfr.kept id (by rw [hsz1]; omega)]
          exact get_push_lt hid
        grew := by
          show _ ≤ (s2.store.modify s.store.size _).size
          simp
          omega
        released := fun id hlo hhi => by
          have hhi' : id < s2.store.size := by simpa [St.release] using hhi
          show ∃ c', (s2.store.modify s.store.size _)[id]? = some c' ∧ _
          by_cases hid : id = s.store.size
          · subst hid
            rw [get_modify_eq, hfr.kept _ (by rw [hsz1]; omega), get_push_size]
            exact ⟨_, rfl, rfl⟩
          · obtain ⟨c', hc', hr'⟩ := hfr.released id (by rw [hsz1]; omega) hhi'
            exact ⟨c', by rw [get_modify_ne (Ne.symm hid)]; exact hc', hr'⟩ }

/-- A run whose value has a type has every type above it, and a run that ends within a set ends
within every larger one. -/
theorem Post.imp {τ' : Ty} {ρ' : RSet} {res : Except Err (Val × St)}
    (hty : ∀ ext v, HasTy d (Δ ++ ext) v τ' → HasTy d (Δ ++ ext) v τ)
    (hsub : ∀ el, el ∈ ρ' → el.isErr = true → el ∈ ρ)
    (h : Post d M Δ s τ' ρ' m res) : Post d M Δ s τ ρ m res := by
  cases res with
  | error err => exact h.error
  | ok vs =>
    obtain ⟨v, s'⟩ := vs
    obtain ⟨ext, evs, hv, hst, hfr, hevs, hmay⟩ := h
    refine ⟨ext, evs, ?_, hst, hfr, hevs, hmay⟩
    rcases hv with ⟨o, rfl, ho⟩ | hv
    · exact .inl ⟨o, rfl, ho.mono hsub⟩
    · exact .inr (hty ext v hv)

theorem Post.mono {ρ' : RSet} {res : Except Err (Val × St)}
    (hsub : ∀ el, el ∈ ρ' → el.isErr = true → el ∈ ρ)
    (h : Post d M Δ s τ ρ' m res) : Post d M Δ s τ ρ m res :=
  h.imp (fun _ _ hv => hv) hsub

/-- A run under more providers, seen from under fewer. -/
theorem Post.remask {m' : Bool} {res : Except Err (Val × St)} (hm : m' = true → m = true)
    (h : Post d M Δ s τ ρ m res) : Post d M Δ s τ ρ m' res := by
  cases res with
  | error err => exact h.error
  | ok vs =>
    obtain ⟨v, s'⟩ := vs
    obtain ⟨ext, evs, hv, hst, hfr, hevs, hmay⟩ := h
    refine ⟨ext, evs, ?_, hst, hfr, hevs, hmay⟩
    rcases hv with ⟨o, rfl, ho⟩ | hv
    · exact .inl ⟨o, rfl, ho.remask hm⟩
    · exact .inr hv

/-- The rest of a run, seen from where the run began: what the first part did is added. -/
theorem Post.rebase {ext1 : StoreTy} {evs1 : List Event} {s1 : St}
    {res : Except Err (Val × St)} (_hst1 : StoreOk d M (Δ ++ ext1) s1.store s1.mem)
    (hfr1 : Frame s.store s1.store) (hev1 : s1.events = s.events ++ evs1)
    (hmay1 : ∀ ev, ev ∈ evs1 → EvOk M ev)
    (h : Post d M (Δ ++ ext1) s1 τ ρ m res) : Post d M Δ s τ ρ m res := by
  cases res with
  | error err => exact Cut.rebase hev1 hmay1 h
  | ok vs =>
    obtain ⟨v, s2⟩ := vs
    obtain ⟨ext2, evs2, hv, hst2, hfr2, hev2, hmay2⟩ := h
    refine ⟨ext1 ++ ext2, evs1 ++ evs2, by simpa [List.append_assoc] using hv,
      by simpa [List.append_assoc] using hst2, hfr1.trans hfr2,
      by simp [hev2, hev1, List.append_assoc], ?_⟩
    intro ev hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hmay1 ev hmem
    · exact hmay2 ev hmem

/-! ## `PostOpen` -/

theorem PostOpen.mono {iface : Name} {ρ' : RSet} {res : Except Err (Opened × List Nat × St)}
    (hsub : ∀ el, el ∈ ρ' → el.isErr = true → el ∈ ρ)
    (h : PostOpen d M Δ s hs ρ' iface res) : PostOpen d M Δ s hs ρ iface res := by
  cases res with
  | error err => exact h
  | ok r =>
    obtain ⟨id, fins, s'⟩ := r
    obtain ⟨ext, evs, hst, hp, hevs, hmay, hct, hstop⟩ := h
    exact ⟨ext, evs, hst, hp, hevs, hmay, hct, fun o ho => (hstop o ho).mono hsub⟩

/-- Acquiring under `hs`, seen from under `hs'`. -/
theorem PostOpen.remask {iface : Name} {hs' : Stack} {res : Except Err (Opened × List Nat × St)}
    (hm : masked hs' = true → masked hs = true)
    (h : PostOpen d M Δ s hs ρ iface res) : PostOpen d M Δ s hs' ρ iface res := by
  cases res with
  | error err => exact h
  | ok r =>
    obtain ⟨id, fins, s'⟩ := r
    obtain ⟨ext, evs, hst, hp, hevs, hmay, hct, hstop⟩ := h
    exact ⟨ext, evs, hst, hp, hevs, hmay, hct, fun o ho => (hstop o ho).remask hm⟩

/-- Acquiring after a run, seen from where the run began. -/
theorem PostOpen.rebase {iface : Name} {ext1 : StoreTy} {evs1 : List Event} {s1 : St}
    {res : Except Err (Opened × List Nat × St)} (_hst1 : StoreOk d M (Δ ++ ext1) s1.store s1.mem)
    (hfr1 : Frame s.store s1.store) (hev1 : s1.events = s.events ++ evs1)
    (hmay1 : ∀ ev, ev ∈ evs1 → EvOk M ev)
    (h : PostOpen d M (Δ ++ ext1) s1 hs ρ iface res) : PostOpen d M Δ s hs ρ iface res := by
  cases res with
  | error err => exact Cut.rebase hev1 hmay1 h
  | ok r =>
    obtain ⟨id, fins, s2⟩ := r
    obtain ⟨ext2, evs2, hst2, hp2, hev2, hmay2, hct, hstop⟩ := h
    refine ⟨ext1 ++ ext2, evs1 ++ evs2, by simpa [List.append_assoc] using hst2,
      hfr1.then_pending hp2, by simp [hev2, hev1, List.append_assoc], ?_,
      by simpa [List.append_assoc] using hct,
      by simpa [List.append_assoc] using hstop⟩
    intro ev hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hmay1 ev hmem
    · exact hmay2 ev hmem

/-- A run that ended with an error of its E, with a defect, or interrupted. -/
theorem Post.failed {ext : StoreTy} {evs : List Event} {s1 : St} {o : Stop}
    (hst : StoreOk d M (Δ ++ ext) s1.store s1.mem) (hfr : Frame s.store s1.store)
    (hev : s1.events = s.events ++ evs) (hmay : ∀ ev, ev ∈ evs → EvOk M ev)
    (ho : StopOk d M (Δ ++ ext) ρ m o) :
    Post d M Δ s τ ρ m (.ok (.stop o, s1)) :=
  ⟨ext, evs, .inl ⟨o, rfl, ho⟩, hst, hfr, hev, hmay⟩

/-- A dyn handler that ended before it acquired anything. -/
theorem PostOpen.failed {iface : Name} {ext : StoreTy} {evs : List Event} {s1 : St} {o : Stop}
    (hst : StoreOk d M (Δ ++ ext) s1.store s1.mem) (hfr : Frame s.store s1.store)
    (hev : s1.events = s.events ++ evs) (hmay : ∀ ev, ev ∈ evs → EvOk M ev)
    (ho : StopOk d M (Δ ++ ext) ρ (masked hs) o) :
    PostOpen d M Δ s hs ρ iface (.ok (.stopped o, [], s1)) :=
  ⟨ext, evs, hst, hfr.pending_nil, hev, hmay, fun _ h => (by cases h),
    fun o' h => (by cases h; exact ho)⟩

/-- A dyn handler that ended before its `provide` provided nothing, of whatever interface. Seen
from where it was opened: under fewer providers. -/
theorem PostOpen.none_iface {iface iface' : Name} {fins : List Nat} {s' : St} {hs' : Stack}
    {ρ' : RSet} {o : Stop} (hsub : ∀ el, el ∈ ρ → el.isErr = true → el ∈ ρ')
    (hm : masked hs' = true → masked hs = true)
    (h : PostOpen d M Δ s hs ρ iface (.ok (.stopped o, fins, s'))) :
    PostOpen d M Δ s hs' ρ' iface' (.ok (.stopped o, fins, s')) := by
  obtain ⟨ext, evs, hst, hp, hevs, hmay, _, hstop⟩ := h
  exact ⟨ext, evs, hst, hp, hevs, hmay, fun _ h => (by cases h),
    fun o' ho => ((hstop o' ho).mono hsub).remask hm⟩

end

end Emela
