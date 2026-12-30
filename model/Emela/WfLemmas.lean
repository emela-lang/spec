import Emela.Sound

/-!
# The check of the declarations gives what the proof assumes

`Decls.wf_ok`: declarations that `Decls.wf` accepts are `DeclsOk`. With it, `sound_program` is
the statement about programs and declarations that were only checked.
-/

namespace Emela

variable {M : List Name}

theorem bind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, by simpa [bind, Except.bind] using h⟩

theorem must_ok {c : Bool} {msg : String} (h : must c msg = .ok ()) : c = true := by
  cases c with
  | true => rfl
  | false => simp [must, throw, throwThe, MonadExceptOf.throw] at h

theorem checkAll_ok {α : Type} {f : α → Except String Unit} : ∀ {l : List α},
    checkAll l f = .ok () → ∀ a, a ∈ l → f a = .ok () := by
  intro l
  induction l with
  | nil => intro _ a ha; cases ha
  | cons x rest ih =>
    intro h a ha
    simp only [checkAll] at h
    obtain ⟨u, hx, hrest⟩ := bind_ok h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hx
    · exact ih hrest a ha

theorem find_mem {α : Type} {what : String} {k : Name} {v : α} : ∀ {l : List (Name × α)},
    find what l k = .ok v → (k, v) ∈ l := by
  intro l
  induction l with
  | nil => intro h; simp [find, List.lookup, throw, throwThe, MonadExceptOf.throw] at h
  | cons hd tl ih =>
    intro h
    obtain ⟨y, vy⟩ := hd
    by_cases hky : k = y
    · subst hky
      simp [find, List.lookup, pure, Except.pure] at h
      subst h
      exact List.mem_cons_self ..
    · have hne : (k == y) = false := by simp [hky]
      have h' : find what tl k = .ok v := by
        simpa [find, List.lookup, hne] using h
      exact List.mem_cons_of_mem _ (ih h')

theorem Ty.argOk_inv {t : Ty} (h : t.argOk = true) : t.simple = true ∨ ∃ i, t = .res i [] := by
  cases t with
  | unit => exact .inl rfl
  | int => exact .inl rfl
  | res i set =>
    right
    simp [Ty.argOk] at h
    subst h
    exact ⟨i, rfl⟩
  | fn p u r => simp [Ty.argOk] at h

theorem checkOp_ok {d : Decls} {who : String} {Γ : Ctx} {allowed : RSet}
    {fails : List (Name × List Name)} {impls : List OpImpl}
    {sig : OpSig} (h : checkOp d who Γ allowed fails impls sig = .ok ()) :
    ∃ oi t r, impls.find? (·.op == sig.name) = some oi ∧
      infer d ((oi.param, sig.param) :: Γ) oi.body = .ok (t, r) ∧
      t.sub sig.ret = true ∧
      rsubset r (allowed ++ (failsOf fails sig.name).map .err) = true := by
  unfold checkOp at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · rename_i oi hoi
    obtain ⟨⟨t, r⟩, hinf, h⟩ := bind_ok h
    dsimp only at h
    obtain ⟨_, h1, h2⟩ := bind_ok h
    exact ⟨oi, t, r, hoi, hinf, must_ok h1, must_ok h2⟩

mutual

theorem checkSetup_ok {d : Decls} {who : String} {iface : Name} {allowed : RSet} {Γ : Ctx} :
    (body : Setup) → checkSetup d who iface allowed Γ body = .ok () →
    SetupOk d iface allowed Γ body
  | .provide ops fin opens, h => by
    simp only [checkSetup] at h
    obtain ⟨ed, h1, h⟩ := bind_ok h
    obtain ⟨_, h2, h⟩ := bind_ok h
    obtain ⟨⟨tf, rf⟩, h3, h⟩ := bind_ok h
    dsimp only at h
    obtain ⟨_, h4, h⟩ := bind_ok h
    obtain ⟨_, h5, h6⟩ := bind_ok h
    refine SetupOk.provide_iff.mpr ⟨ed, h1, fun sig hsig => checkOp_ok (checkAll_ok h2 sig hsig),
      ⟨tf, rf, h3, must_ok h4⟩, ?_, checkOpens_ok opens h6⟩
    have hall := must_ok h5
    simp only [List.all_eq_true] at hall
    exact hall
  | .let_ x e rest, h => by
    simp only [checkSetup] at h
    obtain ⟨⟨t, r⟩, he, h⟩ := bind_ok h
    dsimp only at h
    obtain ⟨_, hr, h⟩ := bind_ok h
    exact SetupOk.let_iff.mpr ⟨t, r, he, must_ok hr, checkSetup_ok rest h⟩
  | .withRes x acq arg rest, h => by
    simp only [checkSetup] at h
    obtain ⟨⟨ta, ra⟩, harg, h⟩ := bind_ok h
    dsimp only at h
    obtain ⟨_, hra, h⟩ := bind_ok h
    obtain ⟨⟨ifc, racq⟩, hacq, h⟩ := bind_ok h
    dsimp only at h
    obtain ⟨_, hracq, h⟩ := bind_ok h
    exact SetupOk.withRes_iff.mpr ⟨ta, ra, ifc, racq, harg, must_ok hra, hacq, must_ok hracq,
      checkSetup_ok rest h⟩

  | .fail tag, h => by
    rw [SetupOk]
    simp only [checkSetup] at h
    simpa using must_ok h
  | .panic, _ => by
    rw [SetupOk]
    trivial
  | .withBy e x rest, h => by
    cases hx : Γ.lookup x with
    | none => simp [checkSetup, hx, throw, throwThe, MonadExceptOf.throw] at h
    | some tx =>
      cases tx with
      | res i set =>
        by_cases hi : i = d.base e
        · subst hi
          cases hh : reserved e with
          | true => simp [checkSetup, hx, hh, throw, throwThe, MonadExceptOf.throw] at h
          | false =>
            simp only [checkSetup, hx, hh, ↓reduceIte, Bool.false_eq_true] at h
            obtain ⟨_, hsub, h⟩ := bind_ok h
            exact SetupOk.withBy_iff.mpr ⟨set, hx, hh, must_ok hsub, checkSetup_ok rest h⟩
        · simp [checkSetup, hx, hi, throw, throwThe, MonadExceptOf.throw] at h
      | unit => simp [checkSetup, hx, throw, throwThe, MonadExceptOf.throw] at h
      | int => simp [checkSetup, hx, throw, throwThe, MonadExceptOf.throw] at h
      | fn p u r' => simp [checkSetup, hx, throw, throwThe, MonadExceptOf.throw] at h
  | .branch c a b, h => by
    simp only [checkSetup] at h
    obtain ⟨⟨t, r⟩, hc, h⟩ := bind_ok h
    dsimp only at h
    obtain ⟨_, ht, h⟩ := bind_ok h
    obtain ⟨_, hr, h⟩ := bind_ok h
    obtain ⟨_, ha, hb⟩ := bind_ok h
    have ht' : t = .int := of_decide_eq_true (must_ok ht)
    subst ht'
    exact SetupOk.branch_iff.mpr ⟨r, hc, must_ok hr, checkSetup_ok a ha, checkSetup_ok b hb⟩
  | .withBind x e rest, h => by
    simp only [checkSetup] at h
    obtain ⟨_, hres, h⟩ := bind_ok h
    obtain ⟨_, he, h⟩ := bind_ok h
    exact SetupOk.withBind_iff.mpr
      ⟨by simpa using must_ok hres, rsubset_iff.mp (must_ok he) _ (by simp),
        checkSetup_ok rest h⟩

theorem checkOpens_ok {d : Decls} {who : String} {allowed : RSet} {Γ : Ctx}
    {sigs : List OpenSig} {fails : List (Name × List Name)} :
    (opens : Opens) → checkOpens d who allowed Γ sigs fails opens = .ok () →
    OpensOk d allowed Γ sigs fails opens
  | .nil, _ => by
    rw [OpensOk]
    trivial
  | .cons op p body rest, h => by
    simp only [checkOpens] at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · rename_i sig hsig
      obtain ⟨_, h3, h⟩ := bind_ok h
      obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨_, h4, h2⟩ := bind_ok h
      exact OpensOk.cons_iff.mpr ⟨⟨sig, hsig, Ty.argOk_inv (must_ok h3), checkSetup_ok body h4⟩,
        checkOpens_ok rest h2⟩

end

theorem checkImpl_ok {d : Decls} {who : String} {iface p : Name} {pt : Ty} {allowed : RSet}
    {body : Setup} (h : checkImpl d who iface p pt allowed body = .ok ()) :
    ImplOk d iface p pt allowed body := by
  unfold checkImpl at h
  obtain ⟨_, h1, h⟩ := bind_ok h
  obtain ⟨_, h2, h⟩ := bind_ok h
  have hpt := Ty.argOk_inv (must_ok h1)
  refine { param := hpt, resArg := ?_, body := checkSetup_ok _ h }
  intro g hg
  have hall := must_ok h2
  simp only [resOnlyArg, List.all_eq_true] at hall
  have hg' := hall _ hg
  simp only [Bool.and_eq_true, beq_iff_eq] at hg'
  refine ⟨hg'.1, ?_⟩
  rcases hpt with hs | hi
  · cases pt <;> simp [Ty.simple] at hs <;> simp [Ty.isRes] at hg'
  · exact hi

theorem base_of_not_label {d : Decls} {e : Name} (h : d.isLabel e = false) : d.base e = e := by
  simp only [Decls.isLabel, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
  simp [Decls.base, h]

/-- Declarations that `Decls.wf` accepts are what the proof of `sound` assumes. -/
theorem Decls.wfBase_ok {d : Decls} (h : d.wfBase = .ok ()) : DeclsOk d := by
  unfold Decls.wfBase at h
  obtain ⟨_, he, h⟩ := bind_ok h
  obtain ⟨_, hl, h⟩ := bind_ok h
  obtain ⟨_, hs, hxs⟩ := bind_ok h
  refine { effOps := ?_, effOpens := ?_, opensPlain := ?_, scopedPlain := ?_, effPlain := ?_,
           labelPlain := ?_, opensBase := ?_, scopedBase := ?_,
           scopedExt := ?_, externExt := ?_, externWaits := ?_, externs := ?_, scopedUses := ?_,
           scopedFn := ?_ }
  · intro e ed hf sig hsig
    have hc := checkAll_ok he (e, ed) (find_mem hf)
    unfold checkEffect at hc
    obtain ⟨_, h1, _⟩ := bind_ok hc
    have hall := must_ok h1
    simp only [List.all_eq_true] at hall
    simpa [OpSig.simple] using hall sig hsig
  · intro e ed hf sig hsig
    have hc := checkAll_ok he (e, ed) (find_mem hf)
    unfold checkEffect at hc
    obtain ⟨_, _, h2⟩ := bind_ok hc
    obtain ⟨_, h2, _⟩ := bind_ok h2
    have hall := must_ok h2
    simp only [List.all_eq_true] at hall
    exact Ty.argOk_inv (hall sig hsig)
  · intro e ed hf sig hsig
    have hc := checkAll_ok he (e, ed) (find_mem hf)
    unfold checkEffect at hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, hc, _⟩ := bind_ok hc
    have hall := must_ok hc
    simp only [List.all_eq_true] at hall
    simpa using hall sig hsig
  · intro f sd hf
    have hc := checkAll_ok hs (f, sd) (find_mem hf)
    unfold checkScoped at hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, h3, _⟩ := bind_ok hc
    simpa using must_ok h3
  · intro e ed hf
    have hc := checkAll_ok he (e, ed) (find_mem hf)
    unfold checkEffect at hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, h4, _⟩ := bind_ok hc
    simpa using must_ok h4
  · intro e hlab
    simp only [Decls.isLabel, Option.isSome_iff_exists] at hlab
    obtain ⟨b, hb⟩ := hlab
    have hc := checkAll_ok hl (e, b) (find_mem (what := "") (by simp [find, hb, pure, Except.pure]))
    unfold checkLabel at hc
    obtain ⟨_, h1, _⟩ := bind_ok hc
    simpa using must_ok h1
  · intro e ed hf sig hsig
    have hc := checkAll_ok he (e, ed) (find_mem hf)
    unfold checkEffect at hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, hc, _⟩ := bind_ok hc
    have hall := must_ok hc
    simp only [List.all_eq_true] at hall
    exact base_of_not_label (by simpa using hall sig hsig)
  · intro f sd hf
    have hc := checkAll_ok hs (f, sd) (find_mem hf)
    unfold checkScoped at hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, h4, _⟩ := bind_ok hc
    exact base_of_not_label (by simpa using must_ok h4)
  · intro f sd hf
    have hc := checkAll_ok hs (f, sd) (find_mem hf)
    unfold checkScoped at hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, h4, _⟩ := bind_ok hc
    have := must_ok h4
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  · intro f xd hf
    have hc := checkAll_ok hxs (f, xd) (find_mem hf)
    unfold checkExtern at hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, h4⟩ := bind_ok hc
    have := must_ok h4
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  · intro f xd hf hsus
    have hc := checkAll_ok hxs (f, xd) (find_mem hf)
    unfold checkExtern at hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, h3, _⟩ := bind_ok hc
    have := must_ok h3
    rw [hsus] at this
    simpa using this
  · intro f xd hf
    have hc := checkAll_ok hxs (f, xd) (find_mem hf)
    unfold checkExtern at hc
    obtain ⟨_, h1, h2⟩ := bind_ok hc
    obtain ⟨_, h2, _⟩ := bind_ok h2
    have h1' := must_ok h1
    simp only [Bool.and_eq_true] at h1'
    have h2' := must_ok h2
    simp only [List.all_eq_true] at h2'
    exact ⟨by simpa using h1'.1, h1'.2, h2'⟩
  · intro f sd hf g hg
    have hc := checkAll_ok hs (f, sd) (find_mem hf)
    unfold checkScoped at hc
    obtain ⟨_, h1, _⟩ := bind_ok hc
    have hall := must_ok h1
    simp only [argOnly, List.all_eq_true] at hall
    simpa using hall _ hg
  · intro f sd hf
    have hc := checkAll_ok hs (f, sd) (find_mem hf)
    unfold checkScoped at hc
    obtain ⟨_, _, h2⟩ := bind_ok hc
    obtain ⟨_, _, h2⟩ := bind_ok h2
    obtain ⟨_, _, h2⟩ := bind_ok h2
    obtain ⟨_, _, h2⟩ := bind_ok h2
    obtain ⟨_, _, h2⟩ := bind_ok h2
    obtain ⟨_, _, h2⟩ := bind_ok h2
    exact checkImpl_ok h2

/-- Declarations that `Decls.wf` accepts are what the proof of `sound` assumes. -/
theorem Decls.wf_ok {d : Decls} (h : d.wf = .ok ()) : DeclsOk d := by
  unfold Decls.wf at h
  obtain ⟨_, hb, _⟩ := bind_ok h
  exact Decls.wfBase_ok hb

/-- Rules 1 to 3 are sound for a program.

Take declarations that `Decls.wf` accepts, and a program that `infer` accepts in the empty
context, with effect set `r`. Run it with no handler around it. Unless the fuel runs out, it ends:
it does not get stuck, and it does not use a released resource. Every operation that reached the
host is an operation of an effect in `r`, and every resource it acquired is released. -/
theorem sound_program {d : Decls} (hwf : d.wf = .ok ()) {e : Expr} {t : Ty} {r : RSet}
    (h : infer d [] e = .ok (t, r)) (fuel : Nat) (k : Option Nat) :
    match run d [] e fuel k with
    | .error .fuel => True
    | .error _ => False
    | .ok (evs, store) =>
      (∀ ev, ev ∈ evs → ∃ f op, ev = .eff f op ∧ Elem.eff f ∈ r) ∧
      ∀ (id : Nat) (c : Cell), store[id]? = some c → c.released = true :=
  sound_closed (Decls.wf_ok hwf) h fuel k

end Emela
