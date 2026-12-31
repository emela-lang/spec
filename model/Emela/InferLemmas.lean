import Emela.TyLemmas

/-!
# Lemmas on the checker

For each kind of expression, what it means that `infer` accepted it; and that the type and the R
that `infer` gives name only resources of the context.
-/

namespace Emela

/-! ## Looking up -/

theorem lookup_mem {x : Name} {t : Ty} : ∀ {Γ : Ctx}, Γ.lookup x = some t → (x, t) ∈ Γ := by
  intro Γ
  induction Γ with
  | nil => intro h; simp [List.lookup] at h
  | cons hd tl ih =>
    intro h
    obtain ⟨y, ty⟩ := hd
    by_cases hxy : x = y
    · subst hxy
      simp [List.lookup] at h
      subst h
      exact List.mem_cons_self ..
    · have hne : (x == y) = false := by simp [hxy]
      simp [List.lookup, hne] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem find_ops_inv {sigs : List OpSig} {op : Name} {sig : OpSig}
    (h : sigs.find? (·.name == op) = some sig) : sig ∈ sigs ∧ sig.name = op := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  simpa using this

theorem effOp_inv {d : Decls} {e op : Name} {sig : OpSig} (h : d.effOp e op = .ok sig) :
    ∃ ed, find "effect" d.effects e = .ok ed ∧ sig ∈ ed.ops ∧ sig.name = op := by
  cases hf : find "effect" d.effects e with
  | error err => simp [Decls.effOp, hf, bind, Except.bind] at h
  | ok ed =>
    cases hx : ed.ops.find? (·.name == op) with
    | none => simp [Decls.effOp, hf, hx, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    | some sig' =>
      simp [Decls.effOp, hf, hx, bind, Except.bind, pure, Except.pure] at h
      subst h
      exact ⟨ed, rfl, (find_ops_inv hx).1, (find_ops_inv hx).2⟩

theorem effOpen_inv {d : Decls} {e op : Name} {sig : OpenSig} (h : d.effOpen e op = .ok sig) :
    ∃ ed, find "effect" d.effects e = .ok ed ∧ sig ∈ ed.opens ∧ sig.name = op := by
  cases hf : find "effect" d.effects e with
  | error err => simp [Decls.effOpen, hf, bind, Except.bind] at h
  | ok ed =>
    cases hx : ed.opens.find? (·.name == op) with
    | none =>
      simp [Decls.effOpen, hf, hx, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    | some sig' =>
      simp [Decls.effOpen, hf, hx, bind, Except.bind, pure, Except.pure] at h
      subst h
      refine ⟨ed, rfl, List.mem_of_find?_eq_some hx, ?_⟩
      have := List.find?_some hx
      simpa using this

theorem resOp_inv {d : Decls} {i op : Name} {sig : OpSig} (h : d.resOp i op = .ok sig) :
    ∃ ed, find "effect" d.effects i = .ok ed ∧ sig ∈ ed.ops ∧ sig.name = op :=
  effOp_inv h

/-! ## What `infer` accepted -/

section
variable {d : Decls} {Γ : Ctx} {t : Ty} {r : RSet}

theorem infer_let_inv {x : Name} {e body : Expr} (h : infer d Γ (.let_ x e body) = .ok (t, r)) :
    ∃ t1 r1 r2, infer d Γ e = .ok (t1, r1) ∧ infer d ((x, t1) :: Γ) body = .ok (t, r2) ∧
      r = runion r1 r2 := by
  cases h1 : infer d Γ e with
  | error err => simp [infer, h1, bind, Except.bind] at h
  | ok v =>
    obtain ⟨t1, r1⟩ := v
    cases h2 : infer d ((x, t1) :: Γ) body with
    | error err => simp [infer, h1, h2, bind, Except.bind] at h
    | ok v2 =>
      obtain ⟨u, r2⟩ := v2
      simp [infer, h1, h2, bind, Except.bind, pure, Except.pure] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨t1, r1, r2, rfl, h2, rfl⟩

theorem infer_effOp_inv {e op : Name} {arg : Expr} (h : infer d Γ (.effOp e op arg) = .ok (t, r)) :
    ∃ sig ta ra, d.effOp (d.base e) op = .ok sig ∧ infer d Γ arg = .ok (ta, ra) ∧
      sig.param.accepts ta = true ∧ t = sig.ret ∧
      r = runion ra ([.eff e] ++ (d.opFails (d.base e) op).map .err) := by
  cases h0 : d.effOp (d.base e) op with
  | error err => simp [infer, h0, bind, Except.bind] at h
  | ok sig =>
    cases h1 : infer d Γ arg with
    | error err => simp [infer, h0, h1, bind, Except.bind] at h
    | ok v =>
      obtain ⟨ta, ra⟩ := v
      cases hc : sig.param.accepts ta with
      | false =>
        simp [infer, h0, h1, hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
      | true =>
        simp [infer, h0, h1, hc, bind, Except.bind, pure, Except.pure] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨sig, ta, ra, rfl, rfl, hc, rfl, rfl⟩

theorem infer_ext_inv {f : Name} {arg : Expr} (h : infer d Γ (.ext f arg) = .ok (t, r)) :
    ∃ xd ta ra, find "external fn" d.externs f = .ok xd ∧ infer d Γ arg = .ok (ta, ra) ∧
      xd.takes.accepts ta = true ∧ t = xd.ret ∧
      r = runion ra ((xd.needs ++ xd.outside).map .eff ++ xd.cbNeeds) := by
  cases h0 : find "external fn" d.externs f with
  | error err => simp [infer, h0, bind, Except.bind] at h
  | ok xd =>
    cases h1 : infer d Γ arg with
    | error err => simp [infer, h0, h1, bind, Except.bind] at h
    | ok v =>
      obtain ⟨ta, ra⟩ := v
      cases hc : xd.takes.accepts ta with
      | false =>
        simp [infer, h0, h1, hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
      | true =>
        simp [infer, h0, h1, hc, bind, Except.bind, pure, Except.pure] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨xd, ta, ra, rfl, rfl, hc, rfl, by simp⟩

theorem infer_resOp_inv {recv : Expr} {op : Name} {arg : Expr}
    (h : infer d Γ (.resOp recv op arg) = .ok (t, r)) :
    ∃ iface set rr sig ta ra, infer d Γ recv = .ok (.res iface set, rr) ∧
      d.resOp iface op = .ok sig ∧ infer d Γ arg = .ok (ta, ra) ∧
      sig.param.accepts ta = true ∧ t = sig.ret ∧
      r = runion (runion rr ra) (set.map .res ++ (d.opFails iface op).map .err) := by
  cases h0 : infer d Γ recv with
  | error err => simp [infer, h0, bind, Except.bind] at h
  | ok v =>
    obtain ⟨tr, rr⟩ := v
    cases tr with
    | res iface set =>
      cases h1 : d.resOp iface op with
      | error err => simp [infer, h0, h1, bind, Except.bind] at h
      | ok sig =>
        cases h2 : infer d Γ arg with
        | error err => simp [infer, h0, h1, h2, bind, Except.bind] at h
        | ok v2 =>
          obtain ⟨ta, ra⟩ := v2
          cases hc : sig.param.accepts ta with
          | false =>
            simp [infer, h0, h1, h2, hc, bind, Except.bind, throw, throwThe,
              MonadExceptOf.throw] at h
          | true =>
            simp [infer, h0, h1, h2, hc, bind, Except.bind, pure, Except.pure] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨iface, set, rr, sig, ta, ra, rfl, h1, rfl, hc, rfl, rfl⟩
    | _ => simp [infer, h0, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

theorem infer_lam_inv {x : Name} {t0 : Ty} {body : Expr}
    (h : infer d Γ (.lam x t0 body) = .ok (t, r)) :
    t0.written 0 = true ∧ ∃ u r', infer d ((x, paramTy Γ.length t0) :: Γ) body = .ok (u, r') ∧
      t = .fn t0 (u.close Γ.length 0) (rclose Γ.length 0 r') ∧ r = [] := by
  cases hw' : (t0.written 0 && t0.noLabel d) with
  | false => simp [infer, hw', bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  | true =>
    have hw := (Bool.and_eq_true _ _ ▸ hw').1
    cases h1 : infer d ((x, paramTy Γ.length t0) :: Γ) body with
    | error err => simp [infer, hw', h1, bind, Except.bind, pure, Except.pure] at h
    | ok v =>
      obtain ⟨u, r'⟩ := v
      simp [infer, hw', h1, bind, Except.bind, pure, Except.pure] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hw, u, r', rfl, rfl, rfl⟩

theorem infer_app_inv {f a : Expr} (h : infer d Γ (.app f a) = .ok (t, r)) :
    ∃ p u r0 rf ta ra, infer d Γ f = .ok (.fn p u r0, rf) ∧ infer d Γ a = .ok (ta, ra) ∧
      p.accepts ta = true ∧ t = u.open ta.resSet 0 ∧
      r = runion (runion rf ra) (ropen 0 ta.resSet r0) := by
  cases h0 : infer d Γ f with
  | error err => simp [infer, h0, bind, Except.bind] at h
  | ok v =>
    obtain ⟨tf, rf⟩ := v
    cases h1 : infer d Γ a with
    | error err => simp [infer, h0, h1, bind, Except.bind] at h
    | ok v2 =>
      obtain ⟨ta, ra⟩ := v2
      cases tf with
      | fn p u r0 =>
        cases hc : p.accepts ta with
        | false =>
          simp [infer, h0, h1, hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
        | true =>
          simp [infer, h0, h1, hc, bind, Except.bind, pure, Except.pure] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨p, u, r0, rf, ta, ra, rfl, rfl, hc, rfl, rfl⟩
      | _ => simp [infer, h0, h1, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

/-- `with E by x { body }`. -/
theorem infer_withBy_inv {e x : Name} {body : Expr}
    (h : infer d Γ (.withBy e x body) = .ok (t, r)) :
    ∃ set rb, Γ.lookup x = some (.res (d.base e) set) ∧ reserved e = false ∧
      infer d Γ body = .ok (t, rb) ∧
      r = runion (set.map .res) (rremove (.eff e) rb) := by
  cases hx : Γ.lookup x with
  | none => simp [infer, hx, throw, throwThe, MonadExceptOf.throw] at h
  | some tx =>
    cases tx with
    | res i set =>
      by_cases hi : i = d.base e
      · subst hi
        cases hh : reserved e with
        | true => simp [infer, hx, hh, throw, throwThe, MonadExceptOf.throw] at h
        | false =>
          cases h1 : infer d Γ body with
          | error err => simp [infer, hx, hh, h1, bind, Except.bind] at h
          | ok v =>
            obtain ⟨u, rb⟩ := v
            simp [infer, hx, hh, h1, bind, Except.bind, pure, Except.pure] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨set, rb, rfl, rfl, rfl, rfl⟩
      · simp [infer, hx, hi, throw, throwThe, MonadExceptOf.throw] at h
    | unit => simp [infer, hx, throw, throwThe, MonadExceptOf.throw] at h
    | int => simp [infer, hx, throw, throwThe, MonadExceptOf.throw] at h
    | fn p u r' => simp [infer, hx, throw, throwThe, MonadExceptOf.throw] at h

theorem infer_fail_inv {tag : Name} {t0 : Ty} (h : infer d Γ (.fail tag t0) = .ok (t, r)) :
    t0.simple = true ∧ t = t0 ∧ r = [.err tag] := by
  cases hs : t0.simple with
  | false => simp [infer, hs, throw, throwThe, MonadExceptOf.throw] at h
  | true =>
    simp [infer, hs, pure, Except.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩

theorem infer_panic_inv {t0 : Ty} (h : infer d Γ (.panic t0) = .ok (t, r)) :
    t0.simple = true ∧ t = t0 ∧ r = [] := by
  cases hs : t0.simple with
  | false => simp [infer, hs, throw, throwThe, MonadExceptOf.throw] at h
  | true =>
    simp [infer, hs, pure, Except.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩

theorem infer_escape_inv {tag : Option Name} {e hh : Expr}
    (h : infer d Γ (.escape tag e hh) = .ok (t, r)) :
    ∃ r1 r2, infer d Γ e = .ok (t, r1) ∧ infer d Γ hh = .ok (t, r2) ∧
      r = runion (rcatch tag r1) r2 := by
  cases h1 : infer d Γ e with
  | error err => simp [infer, h1, bind, Except.bind] at h
  | ok v =>
    obtain ⟨t1, r1⟩ := v
    cases h2 : infer d Γ hh with
    | error err => simp [infer, h1, h2, bind, Except.bind] at h
    | ok v2 =>
      obtain ⟨t2, r2⟩ := v2
      by_cases heq : t2 = t1
      · subst heq
        simp [infer, h1, h2, bind, Except.bind, pure, Except.pure] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨r1, r2, rfl, rfl, rfl⟩
      · simp [infer, h1, h2, heq, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

/-- `with x = E { body }`. -/
theorem infer_withBind_inv {x e : Name} {body : Expr}
    (h : infer d Γ (.withBind x e body) = .ok (t, r)) :
    ∃ rb, reserved e = false ∧ infer d ((x, .res (d.base e) [.free Γ.length]) :: Γ) body = .ok (t, rb) ∧
      t.mentions (.free Γ.length) = false ∧
      r = runion [.eff e] (rremove (.res (.free Γ.length)) rb) := by
  cases hres : reserved e with
  | true => simp [infer, hres, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  | false =>
    cases h2 : infer d ((x, .res (d.base e) [.free Γ.length]) :: Γ) body with
    | error err => simp [infer, hres, h2, bind, Except.bind, pure, Except.pure] at h
    | ok v2 =>
      obtain ⟨u, rb⟩ := v2
      cases hm : u.mentions (.free Γ.length) with
      | true =>
        simp [infer, hres, h2, hm, bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] at h
      | false =>
        simp [infer, hres, h2, hm, bind, Except.bind, pure, Except.pure] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rb, rfl, rfl, hm, rfl⟩

theorem infer_withRes_inv {x : Name} {acq : Acq} {arg body : Expr}
    (h : infer d Γ (.withRes (some x) acq arg body) = .ok (t, r)) :
    ∃ ta ra iface racq rb, infer d Γ arg = .ok (ta, ra) ∧ acquired d Γ acq ta = .ok (iface, racq) ∧
      infer d ((x, .res iface [.free Γ.length]) :: Γ) body = .ok (t, rb) ∧
      t.mentions (.free Γ.length) = false ∧
      r = runion (runion ra racq) (rremove (.res (.free Γ.length)) rb) := by
  cases h0 : infer d Γ arg with
  | error err => simp [infer, h0, bind, Except.bind] at h
  | ok v =>
    obtain ⟨ta, ra⟩ := v
    cases h1 : acquired d Γ acq ta with
    | error err => simp [infer, h0, h1, bind, Except.bind] at h
    | ok v1 =>
      obtain ⟨iface, racq⟩ := v1
      cases h2 : infer d ((x, .res iface [.free Γ.length]) :: Γ) body with
      | error err => simp [infer, h0, h1, h2, bind, Except.bind] at h
      | ok v2 =>
        obtain ⟨u, rb⟩ := v2
        cases hm : u.mentions (.free Γ.length) with
        | true =>
          simp [infer, h0, h1, h2, hm, bind, Except.bind, throw, throwThe,
            MonadExceptOf.throw] at h
        | false =>
          simp [infer, h0, h1, h2, hm, bind, Except.bind, pure, Except.pure] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨ta, ra, iface, racq, rb, rfl, h1, h2, hm, rfl⟩

/-- A with of a resource without a name. -/
theorem infer_withRes_none_inv {acq : Acq} {arg body : Expr}
    (h : infer d Γ (.withRes none acq arg body) = .ok (t, r)) :
    ∃ ta ra iface racq rb, infer d Γ arg = .ok (ta, ra) ∧ acquired d Γ acq ta = .ok (iface, racq) ∧
      infer d Γ body = .ok (t, rb) ∧
      r = runion (runion ra racq) (rremove (.eff iface) rb) := by
  cases h0 : infer d Γ arg with
  | error err => simp [infer, h0, bind, Except.bind] at h
  | ok v =>
    obtain ⟨ta, ra⟩ := v
    cases h1 : acquired d Γ acq ta with
    | error err => simp [infer, h0, h1, bind, Except.bind] at h
    | ok v1 =>
      obtain ⟨iface, racq⟩ := v1
      cases h2 : infer d Γ body with
      | error err => simp [infer, h0, h1, h2, bind, Except.bind] at h
      | ok v2 =>
        obtain ⟨u, rb⟩ := v2
        simp [infer, h0, h1, h2, bind, Except.bind, pure, Except.pure] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨ta, ra, iface, racq, rb, rfl, h1, rfl, rfl⟩

end

theorem acquired_fn_inv {d : Decls} {Γ : Ctx} {f : Name} {ta : Ty} {iface : Name} {racq : RSet}
    (h : acquired d Γ (.fn f) ta = .ok (iface, racq)) :
    ∃ sd, d.scopedFn f = .ok sd ∧ sd.paramTy.accepts ta = true ∧ iface = sd.iface ∧
      racq = runion (ropen 0 ta.resSet sd.uses) (ta.resSet.map .res) ++ sd.fails.map .err := by
  cases h0 : d.scopedFn f with
  | error err => simp [acquired, h0, bind, Except.bind] at h
  | ok sd =>
    cases hc : sd.paramTy.accepts ta with
    | false => simp [acquired, h0, hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    | true =>
      simp [acquired, h0, hc, bind, Except.bind, pure, Except.pure] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨sd, rfl, hc, rfl, rfl⟩

theorem acquired_eff_inv {d : Decls} {Γ : Ctx} {e op : Name} {ta : Ty} {iface : Name}
    {racq : RSet} (h : acquired d Γ (.eff e op) ta = .ok (iface, racq)) :
    ∃ sig, d.effOpen (d.base e) op = .ok sig ∧ sig.param.accepts ta = true ∧ iface = sig.iface ∧
      racq = runion [.eff e] (ta.resSet.map .res) ++ (d.openFails (d.base e) op).map .err := by
  cases h0 : d.effOpen (d.base e) op with
  | error err => simp [acquired, h0, bind, Except.bind] at h
  | ok sig =>
    cases hc : sig.param.accepts ta with
    | false => simp [acquired, h0, hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    | true =>
      simp [acquired, h0, hc, bind, Except.bind, pure, Except.pure] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨sig, rfl, hc, rfl, rfl⟩

/-- Acquiring through a resource that a variable holds. -/
theorem acquired_res_inv {d : Decls} {Γ : Ctx} {x op : Name} {ta : Ty} {iface : Name}
    {racq : RSet} (h : acquired d Γ (.res x op) ta = .ok (iface, racq)) :
    ∃ i set sig, Γ.lookup x = some (.res i set) ∧ d.effOpen i op = .ok sig ∧
      sig.param.accepts ta = true ∧ iface = sig.iface ∧
      racq = runion (set.map .res) (ta.resSet.map .res) ++ (d.openFails i op).map .err := by
  cases hx : Γ.lookup x with
  | none => simp [acquired, hx, throw, throwThe, MonadExceptOf.throw] at h
  | some tx =>
    cases tx with
    | res i set =>
      cases h0 : d.effOpen i op with
      | error err => simp [acquired, hx, h0, bind, Except.bind] at h
      | ok sig =>
        cases hc : sig.param.accepts ta with
        | false =>
          simp [acquired, hx, h0, hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
        | true =>
          simp [acquired, hx, h0, hc, bind, Except.bind, pure, Except.pure] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨i, set, sig, rfl, h0, hc, rfl, rfl⟩
    | unit => simp [acquired, hx, throw, throwThe, MonadExceptOf.throw] at h
    | int => simp [acquired, hx, throw, throwThe, MonadExceptOf.throw] at h
    | fn p u r => simp [acquired, hx, throw, throwThe, MonadExceptOf.throw] at h

/-- What a with acquires does not implement a host effect or a host kind. -/
theorem acquired_plain {d : Decls} (hd : DeclsOk d) {Γ : Ctx} {acq : Acq} {ta : Ty}
    {iface : Name} {racq : RSet} (h : acquired d Γ acq ta = .ok (iface, racq)) :
    reserved iface = false := by
  cases acq with
  | fn f =>
    obtain ⟨sd, h0, _, rfl, _⟩ := acquired_fn_inv h
    exact hd.scopedPlain f sd h0
  | eff e op =>
    obtain ⟨sig, h0, _, rfl, _⟩ := acquired_eff_inv h
    obtain ⟨ed, hed, hmem, _⟩ := effOpen_inv h0
    exact hd.opensPlain _ ed hed sig hmem
  | res x op =>
    obtain ⟨i, set, sig, _, h0, _, rfl, _⟩ := acquired_res_inv h
    obtain ⟨ed, hed, hmem, _⟩ := effOpen_inv h0
    exact hd.opensPlain i ed hed sig hmem

/-- Nor does it implement a label. -/
theorem acquired_base {d : Decls} (hd : DeclsOk d) {Γ : Ctx} {acq : Acq} {ta : Ty}
    {iface : Name} {racq : RSet} (h : acquired d Γ acq ta = .ok (iface, racq)) :
    d.base iface = iface := by
  cases acq with
  | fn f =>
    obtain ⟨sd, h0, _, rfl, _⟩ := acquired_fn_inv h
    exact hd.scopedBase f sd h0
  | eff e op =>
    obtain ⟨sig, h0, _, rfl, _⟩ := acquired_eff_inv h
    obtain ⟨ed, hed, hmem, _⟩ := effOpen_inv h0
    exact hd.opensBase _ ed hed sig hmem
  | res x op =>
    obtain ⟨i, set, sig, _, h0, _, rfl, _⟩ := acquired_res_inv h
    obtain ⟨ed, hed, hmem, _⟩ := effOpen_inv h0
    exact hd.opensBase i ed hed sig hmem

/-- An effect that is declared, or a label of one, has a name that a handler can provide. -/
theorem base_plain {d : Decls} (hd : DeclsOk d) {e : Name} {ed : EffectDecl}
    (h : find "effect" d.effects (d.base e) = .ok ed) : reserved e = false := by
  cases hl : d.labels.lookup e with
  | some b => exact hd.labelPlain e (by simp [Decls.isLabel, hl])
  | none =>
    simp only [Decls.base, hl, Option.getD_none] at h
    exact hd.effPlain e ed h

/-- The scoped operation that `effOpen` gives is the first of that name. -/
theorem effOpen_find {d : Decls} {e op : Name} {sig : OpenSig} (h : d.effOpen e op = .ok sig) :
    ∃ ed, find "effect" d.effects e = .ok ed ∧ ed.opens.find? (·.name == op) = some sig := by
  cases hf : find "effect" d.effects e with
  | error err => simp [Decls.effOpen, hf, bind, Except.bind] at h
  | ok ed =>
    cases hx : ed.opens.find? (·.name == op) with
    | none =>
      simp [Decls.effOpen, hf, hx, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    | some sig' =>
      simp [Decls.effOpen, hf, hx, bind, Except.bind, pure, Except.pure] at h
      subst h
      exact ⟨ed, rfl, hx⟩

/-! ## What `infer` gives names only resources of the context -/

theorem Ty.resSet_mentions {t : Ty} {g : Reg} (h : g ∈ t.resSet) : t.mentions g = true := by
  cases t <;> simp [Ty.resSet] at h <;> simp [Ty.mentions, h]

theorem paramTy_wf {n : Nat} {t0 : Ty} (h : t0.written 0 = true) : (paramTy n t0).wf 0 := by
  cases t0 with
  | res i set => intro j hj; simp at hj
  | unit => exact Ty.written_wf h
  | int => exact Ty.written_wf h
  | fn p u r0 => exact Ty.written_wf h

theorem paramTy_mentions {n l : Nat} {t0 : Ty} (h : t0.written 0 = true)
    (hm : (paramTy n t0).mentions (.free l) = true) : l = n := by
  cases t0 with
  | res i set => simpa [paramTy, Ty.mentions] using hm
  | unit => simp [paramTy, Ty.mentions] at hm
  | int => simp [paramTy, Ty.mentions] at hm
  | fn p u r0 =>
    have := Ty.written_no_free (l := l) h
    simp only [paramTy] at hm
    rw [this] at hm
    cases hm

/-- Some type of the context names the resource at position `l`. -/
def Names (Γ : Ctx) (l : Nat) : Prop := ∃ x tx, (x, tx) ∈ Γ ∧ tx.mentions (.free l) = true

theorem Names.tail {Γ : Ctx} {x : Name} {t : Ty} {l : Nat} (h : Names ((x, t) :: Γ) l)
    (hne : t.mentions (.free l) = false) : Names Γ l := by
  obtain ⟨y, ty, hy, hm⟩ := h
  rcases List.mem_cons.mp hy with hy | hy
  · cases hy
    rw [hne] at hm
    cases hm
  · exact ⟨y, ty, hy, hm⟩

/-- The only resources that acquiring puts into R are those of the argument, and those of the
resource that makes it. -/
theorem acquired_ok {d : Decls} (hd : DeclsOk d) {Γ : Ctx} {acq : Acq} {ta : Ty} {iface : Name}
    {racq : RSet} (h : acquired d Γ acq ta = .ok (iface, racq)) :
    ∀ g, Elem.res g ∈ racq → g ∈ ta.resSet ∨
      ∃ x i set, (x, Ty.res i set) ∈ Γ ∧ g ∈ set := by
  cases acq with
  | fn f =>
    obtain ⟨sd, h0, _, _, rfl⟩ := acquired_fn_inv h
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases mem_runion.mp hg with hg | hg
      · rcases res_mem_ropen.mp hg with ⟨hg, hne⟩ | ⟨_, hs⟩
        · exact absurd (hd.scopedUses f sd h0 g hg) hne
        · exact .inl hs
      · exact .inl (by simpa using hg)
    · simp at hg
  | eff e op =>
    obtain ⟨sig, _, _, _, rfl⟩ := acquired_eff_inv h
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases mem_runion.mp hg with hg | hg
      · simp at hg
      · exact .inl (by simpa using hg)
    · simp at hg
  | res x op =>
    obtain ⟨i, set, sig, hx, _, _, _, rfl⟩ := acquired_res_inv h
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases mem_runion.mp hg with hg | hg
      · exact .inr ⟨x, i, set, lookup_mem hx, by simpa using hg⟩
      · exact .inl (by simpa using hg)
    · simp at hg

/-- What the callback of an external function requires is of the host: host effects and host
kinds. -/
theorem ExternDecl.cbNeeds_host {x : ExternDecl}
    (h : x.param.simple = true ∨ x.param.callback = true) :
    ∀ el, el ∈ x.cbNeeds → ∃ e, el = Elem.eff e ∧ isHost e = true := by
  intro el hel
  unfold ExternDecl.cbNeeds at hel
  cases hp : x.param with
  | fn p ret uses =>
    rw [hp] at hel h
    rcases h with h | h
    · simp [Ty.simple] at h
    · simp only [Ty.callback, Bool.and_eq_true, List.all_eq_true] at h
      have := h.2 el hel
      cases el with
      | eff e =>
        simp only [Bool.and_eq_true] at this
        exact ⟨e, rfl, this.1⟩
      | res g => simp at this
      | err t => simp at this
  | unit => rw [hp] at hel; simp at hel
  | int => rw [hp] at hel; simp at hel
  | res i set => rw [hp] at hel; simp at hel

/-- The type that `infer` gives is well formed, its R refers to no parameter of a function type,
and both name only resources that some type of the context names. -/
theorem infer_ok {d : Decls} (hd : DeclsOk d) : ∀ {e : Expr} {Γ : Ctx} {t : Ty} {r : RSet},
    (∀ x tx, (x, tx) ∈ Γ → tx.wf 0) → infer d Γ e = .ok (t, r) →
    t.wf 0 ∧ (∀ k, Elem.res (.bound k) ∉ r) ∧
    ∀ l, (t.mentions (.free l) = true ∨ Elem.res (.free l) ∈ r) → Names Γ l := by
  intro e
  induction e with
  | unit =>
    intro Γ t r _ h
    simp [infer, pure, Except.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨trivial, by simp, by intro l hl; simp [Ty.mentions] at hl⟩
  | int n =>
    intro Γ t r _ h
    simp [infer, pure, Except.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨trivial, by simp, by intro l hl; simp [Ty.mentions] at hl⟩
  | var x =>
    intro Γ t r hΓ h
    cases hx : Γ.lookup x with
    | none => simp [infer, hx, throw, throwThe, MonadExceptOf.throw] at h
    | some t' =>
      simp [infer, hx, pure, Except.pure] at h
      obtain ⟨rfl, rfl⟩ := h
      have hmem := lookup_mem hx
      refine ⟨hΓ _ _ hmem, by simp, ?_⟩
      intro l hl
      rcases hl with hl | hl
      · exact ⟨x, _, hmem, hl⟩
      · simp at hl
  | let_ x e body ihe ihb =>
    intro Γ t r hΓ h
    obtain ⟨t1, r1, r2, h1, h2, rfl⟩ := infer_let_inv h
    obtain ⟨hw1, hb1, hf1⟩ := ihe hΓ h1
    have hΓ' : ∀ y ty, (y, ty) ∈ (x, t1) :: Γ → ty.wf 0 := by
      intro y ty hy
      rcases List.mem_cons.mp hy with hy | hy
      · cases hy; exact hw1
      · exact hΓ _ _ hy
    obtain ⟨hw2, hb2, hf2⟩ := ihb hΓ' h2
    refine ⟨hw2, ?_, ?_⟩
    · intro k hk
      rcases mem_runion.mp hk with hk | hk
      · exact hb1 k hk
      · exact hb2 k hk
    · intro l hl
      have key : Names ((x, t1) :: Γ) l → Names Γ l := by
        intro hn
        cases hm : t1.mentions (.free l) with
        | true => exact hf1 l (.inl hm)
        | false => exact hn.tail hm
      rcases hl with hl | hl
      · exact key (hf2 l (.inl hl))
      · rcases mem_runion.mp hl with hl | hl
        · exact hf1 l (.inr hl)
        · exact key (hf2 l (.inr hl))
  | effOp e op arg ih =>
    intro Γ t r hΓ h
    obtain ⟨sig, ta, ra, h0, h1, _, rfl, rfl⟩ := infer_effOp_inv h
    obtain ⟨ed, hed, hsig, _⟩ := effOp_inv h0
    obtain ⟨_, hret⟩ := hd.effOps _ ed hed sig hsig
    obtain ⟨_, hb, hf⟩ := ih hΓ h1
    refine ⟨Ty.simple_wf hret, ?_, ?_⟩
    · intro k hk
      rcases mem_runion.mp hk with hk | hk
      · exact hb k hk
      · simp at hk
    · intro l hl
      rcases hl with hl | hl
      · rw [Ty.simple_mentions hret] at hl; cases hl
      · rcases mem_runion.mp hl with hl | hl
        · exact hf l (.inr hl)
        · simp at hl
  | ext f arg ih =>
    intro Γ t r hΓ h
    obtain ⟨xd, ta, ra, h0, h1, _, rfl, rfl⟩ := infer_ext_inv h
    obtain ⟨hpar, hret, _⟩ := hd.externs f xd h0
    obtain ⟨_, hb, hf⟩ := ih hΓ h1
    -- What the callback requires is of the host: it names no resource.
    have hnores : ∀ g, Elem.res g ∉ (xd.needs ++ xd.outside).map .eff ++ xd.cbNeeds := by
      intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · simp at hg
      · obtain ⟨e, he, _⟩ := ExternDecl.cbNeeds_host (hpar.imp (fun h => h) (fun h => h.1)) _ hg
        cases he
    refine ⟨Ty.simple_wf hret, ?_, ?_⟩
    · intro k hk
      rcases mem_runion.mp hk with hk | hk
      · exact hb k hk
      · exact absurd hk (hnores _)
    · intro l hl
      rcases hl with hl | hl
      · rw [Ty.simple_mentions hret] at hl; cases hl
      · rcases mem_runion.mp hl with hl | hl
        · exact hf l (.inr hl)
        · exact absurd hl (hnores _)
  | resOp recv op arg ihr iha =>
    intro Γ t r hΓ h
    obtain ⟨iface, set, rr, sig, ta, ra, h0, h1, h2, _, rfl, rfl⟩ := infer_resOp_inv h
    obtain ⟨ed, hs, hsig, _⟩ := resOp_inv h1
    obtain ⟨_, hret⟩ := hd.effOps iface ed hs sig hsig
    obtain ⟨hwr, hbr, hfr⟩ := ihr hΓ h0
    obtain ⟨_, hba, hfa⟩ := iha hΓ h2
    refine ⟨Ty.simple_wf hret, ?_, ?_⟩
    · intro k hk
      rcases mem_runion.mp hk with hk | hk
      · rcases mem_runion.mp hk with hk | hk
        · exact hbr k hk
        · exact hba k hk
      · simp at hk
        exact Nat.not_lt_zero _ (hwr k hk)
    · intro l hl
      rcases hl with hl | hl
      · rw [Ty.simple_mentions hret] at hl; cases hl
      · rcases mem_runion.mp hl with hl | hl
        · rcases mem_runion.mp hl with hl | hl
          · exact hfr l (.inr hl)
          · exact hfa l (.inr hl)
        · simp at hl
          exact hfr l (.inl (by simp [Ty.mentions, hl]))
  | lam x t0 body ih =>
    intro Γ t r hΓ h
    obtain ⟨hw, u, r', h1, rfl, rfl⟩ := infer_lam_inv h
    have hΓ' : ∀ y ty, (y, ty) ∈ (x, paramTy Γ.length t0) :: Γ → ty.wf 0 := by
      intro y ty hy
      rcases List.mem_cons.mp hy with hy | hy
      · cases hy; exact paramTy_wf hw
      · exact hΓ _ _ hy
    obtain ⟨hwu, hbu, hfu⟩ := ih hΓ' h1
    have key : ∀ l, l ≠ Γ.length → Names ((x, paramTy Γ.length t0) :: Γ) l → Names Γ l := by
      intro l hne hn
      apply hn.tail
      cases hm : (paramTy Γ.length t0).mentions (.free l) with
      | false => rfl
      | true => exact absurd (paramTy_mentions hw hm) hne
    refine ⟨⟨hw, Ty.close_wf hwu, ?_⟩, by simp, ?_⟩
    · intro j hj
      obtain ⟨g, hg, hgj⟩ := res_mem_rclose.mp hj
      rcases Reg.close_eq_bound hgj with ⟨_, rfl⟩ | rfl
      · exact Nat.lt_succ_self _
      · exact absurd hg (hbu j)
    · intro l hl
      rcases hl with hl | hl
      · simp only [Ty.mentions, Bool.or_eq_true, List.contains_iff_mem] at hl
        rcases hl with (hl | hl) | hl
        · rw [Ty.written_no_free hw] at hl; cases hl
        · obtain ⟨hm, hne⟩ := Ty.mentions_close hwu hl
          exact key l hne (hfu l (.inl hm))
        · obtain ⟨g, hg, hgl⟩ := res_mem_rclose.mp hl
          obtain ⟨rfl, hne⟩ := Reg.close_eq_free hgl
          exact key l hne (hfu l (.inr hg))
      · simp at hl
  | app f a ihf iha =>
    intro Γ t r hΓ h
    obtain ⟨p, u, r0, rf, ta, ra, hf, ha, _, rfl, rfl⟩ := infer_app_inv h
    obtain ⟨⟨_, hu1, hr0⟩, hbf, hff⟩ := ihf hΓ hf
    obtain ⟨hwa, hba, hfa⟩ := iha hΓ ha
    have hS := Ty.resSet_free hwa
    refine ⟨Ty.open_wf hS hu1, ?_, ?_⟩
    · intro k hk
      rcases mem_runion.mp hk with hk | hk
      · rcases mem_runion.mp hk with hk | hk
        · exact hbf k hk
        · exact hba k hk
      · rcases res_mem_ropen.mp hk with ⟨hk, hne⟩ | ⟨_, hs⟩
        · have hlt := hr0 k hk
          have hk0 : k = 0 := by omega
          exact hne (by rw [hk0])
        · obtain ⟨l, hl⟩ := hS _ hs; cases hl
    · intro l hl
      rcases hl with hl | hl
      · rcases Ty.mentions_open hl with hm | hs
        · exact hff l (.inl (by simp [Ty.mentions, hm]))
        · exact hfa l (.inl (Ty.resSet_mentions hs))
      · rcases mem_runion.mp hl with hl | hl
        · rcases mem_runion.mp hl with hl | hl
          · exact hff l (.inr hl)
          · exact hfa l (.inr hl)
        · rcases res_mem_ropen.mp hl with ⟨hl, _⟩ | ⟨_, hs⟩
          · exact hff l (.inl (by simp [Ty.mentions, hl]))
          · exact hfa l (.inl (Ty.resSet_mentions hs))
  | withBy e x body ihb =>
    intro Γ t r hΓ h
    obtain ⟨set, rb, hx, _, h1, rfl⟩ := infer_withBy_inv h
    obtain ⟨hw, hb, hf⟩ := ihb hΓ h1
    refine ⟨hw, ?_, ?_⟩
    · intro k hk
      rcases mem_runion.mp hk with hk | hk
      · have hk' : Reg.bound k ∈ set := by simpa using hk
        exact absurd (hΓ x _ (lookup_mem hx) k hk') (Nat.not_lt_zero _)
      · exact hb k (mem_rremove.mp hk).1
    · intro l hl
      rcases hl with hl | hl
      · exact hf l (.inl hl)
      · rcases mem_runion.mp hl with hl | hl
        · have hl' : Reg.free l ∈ set := by simpa using hl
          exact ⟨x, _, lookup_mem hx, by simp [Ty.mentions, hl']⟩
        · exact hf l (.inr (mem_rremove.mp hl).1)
  | fail tag t0 =>
    intro Γ t r _ h
    obtain ⟨hs, rfl, rfl⟩ := infer_fail_inv h
    refine ⟨Ty.simple_wf hs, by simp, ?_⟩
    intro l hl
    rcases hl with hl | hl
    · rw [Ty.simple_mentions hs] at hl
      cases hl
    · simp at hl
  | panic t0 =>
    intro Γ t r _ h
    obtain ⟨hs, rfl, rfl⟩ := infer_panic_inv h
    refine ⟨Ty.simple_wf hs, by simp, ?_⟩
    intro l hl
    rcases hl with hl | hl
    · rw [Ty.simple_mentions hs] at hl
      cases hl
    · cases hl
  | escape tag e hh ihe ihh =>
    intro Γ t r hΓ h
    obtain ⟨r1, r2, h1, h2, rfl⟩ := infer_escape_inv h
    obtain ⟨hw1, hb1, hf1⟩ := ihe hΓ h1
    obtain ⟨_, hb2, hf2⟩ := ihh hΓ h2
    refine ⟨hw1, ?_, ?_⟩
    · intro k hk
      rcases mem_runion.mp hk with hk | hk
      · exact hb1 k (mem_rcatch_sub hk)
      · exact hb2 k hk
    · intro l hl
      rcases hl with hl | hl
      · exact hf1 l (.inl hl)
      · rcases mem_runion.mp hl with hl | hl
        · exact hf1 l (.inr (mem_rcatch_sub hl))
        · exact hf2 l (.inr hl)
  | withBind x e body ihb =>
    intro Γ t r hΓ h
    obtain ⟨rb, _, h1, hm, rfl⟩ := infer_withBind_inv h
    have hΓ' : ∀ y ty, (y, ty) ∈ (x, Ty.res (d.base e) [.free Γ.length]) :: Γ → ty.wf 0 := by
      intro y ty hy
      rcases List.mem_cons.mp hy with hy | hy
      · cases hy; intro j hj; simp at hj
      · exact hΓ _ _ hy
    obtain ⟨hwb, hbb, hfb⟩ := ihb hΓ' h1
    have key : ∀ l, l ≠ Γ.length →
        Names ((x, Ty.res (d.base e) [.free Γ.length]) :: Γ) l → Names Γ l := by
      intro l hne hn
      apply hn.tail
      simp [Ty.mentions, hne]
    refine ⟨hwb, ?_, ?_⟩
    · intro k hk
      rcases mem_runion.mp hk with hk | hk
      · simp at hk
      · exact hbb k (mem_rremove.mp hk).1
    · intro l hl
      rcases hl with hl | hl
      · have hne : l ≠ Γ.length := by
          intro e'
          rw [e', hm] at hl
          cases hl
        exact key l hne (hfb l (.inl hl))
      · rcases mem_runion.mp hl with hl | hl
        · simp at hl
        · obtain ⟨hl, hne⟩ := mem_rremove.mp hl
          have hne' : l ≠ Γ.length := fun e' => hne (by rw [e'])
          exact key l hne' (hfb l (.inr hl))
  | withRes x acq arg body iha ihb =>
    intro Γ t r hΓ h
    cases x with
    | none =>
      obtain ⟨ta, ra, iface, racq, rb, h0, hacq, h1, rfl⟩ := infer_withRes_none_inv h
      obtain ⟨hwa, hba, hfa⟩ := iha hΓ h0
      have hS := Ty.resSet_free hwa
      have hacq' := acquired_ok hd hacq
      obtain ⟨hwb, hbb, hfb⟩ := ihb hΓ h1
      refine ⟨hwb, ?_, ?_⟩
      · intro k hk
        rcases mem_runion.mp hk with hk | hk
        · rcases mem_runion.mp hk with hk | hk
          · exact hba k hk
          · rcases hacq' _ hk with hin | ⟨y, i, set, hy, hin⟩
            · obtain ⟨l, hl⟩ := hS _ hin; cases hl
            · exact absurd (hΓ y _ hy k hin) (Nat.not_lt_zero _)
        · exact hbb k (mem_rremove.mp hk).1
      · intro l hl
        rcases hl with hl | hl
        · exact hfb l (.inl hl)
        · rcases mem_runion.mp hl with hl | hl
          · rcases mem_runion.mp hl with hl | hl
            · exact hfa l (.inr hl)
            · rcases hacq' _ hl with hin | ⟨y, i, set, hy, hin⟩
              · exact hfa l (.inl (Ty.resSet_mentions hin))
              · exact ⟨y, _, hy, by simp [Ty.mentions, hin]⟩
          · exact hfb l (.inr (mem_rremove.mp hl).1)
    | some x =>
      obtain ⟨ta, ra, iface, racq, rb, h0, hacq, h1, hm, rfl⟩ := infer_withRes_inv h
      obtain ⟨hwa, hba, hfa⟩ := iha hΓ h0
      have hS := Ty.resSet_free hwa
      have hacq' := acquired_ok hd hacq
      have hΓ' : ∀ y ty, (y, ty) ∈ (x, Ty.res iface [.free Γ.length]) :: Γ → ty.wf 0 := by
        intro y ty hy
        rcases List.mem_cons.mp hy with hy | hy
        · cases hy; intro j hj; simp at hj
        · exact hΓ _ _ hy
      obtain ⟨hwb, hbb, hfb⟩ := ihb hΓ' h1
      have key : ∀ l, l ≠ Γ.length →
          Names ((x, Ty.res iface [.free Γ.length]) :: Γ) l → Names Γ l := by
        intro l hne hn
        apply hn.tail
        simp [Ty.mentions, hne]
      refine ⟨hwb, ?_, ?_⟩
      · intro k hk
        rcases mem_runion.mp hk with hk | hk
        · rcases mem_runion.mp hk with hk | hk
          · exact hba k hk
          · rcases hacq' _ hk with hin | ⟨y, i, set, hy, hin⟩
            · obtain ⟨l, hl⟩ := hS _ hin; cases hl
            · exact absurd (hΓ y _ hy k hin) (Nat.not_lt_zero _)
        · exact hbb k (mem_rremove.mp hk).1
      · intro l hl
        rcases hl with hl | hl
        · have hne : l ≠ Γ.length := by
            intro e
            rw [e, hm] at hl
            cases hl
          exact key l hne (hfb l (.inl hl))
        · rcases mem_runion.mp hl with hl | hl
          · rcases mem_runion.mp hl with hl | hl
            · exact hfa l (.inr hl)
            · rcases hacq' _ hl with hin | ⟨y, i, set, hy, hin⟩
              · exact hfa l (.inl (Ty.resSet_mentions hin))
              · exact ⟨y, _, hy, by simp [Ty.mentions, hin]⟩
          · obtain ⟨hl, hne⟩ := mem_rremove.mp hl
            have hne' : l ≠ Γ.length := fun e => hne (by rw [e])
            exact key l hne' (hfb l (.inr hl))

/-! ## Contexts -/

theorem Ty.under_mono {t : Ty} {n m : Nat} (h : t.under n) (hnm : n ≤ m) : t.under m :=
  Ty.under_of_mentions fun _ hl => Nat.lt_of_lt_of_le (Ty.mentions_under h hl) hnm

theorem CtxOk.wf {Γ : Ctx} (h : CtxOk Γ) : ∀ x tx, (x, tx) ∈ Γ → tx.wf 0 := by
  induction h with
  | nil => intro x tx hx; cases hx
  | cons _ hw _ ih =>
    intro x tx hx
    rcases List.mem_cons.mp hx with hx | hx
    · cases hx; exact hw
    · exact ih x tx hx

theorem CtxOk.under {Γ : Ctx} (h : CtxOk Γ) : ∀ x tx, (x, tx) ∈ Γ → tx.under Γ.length := by
  induction h with
  | nil => intro x tx hx; cases hx
  | cons hu _ _ ih =>
    intro x tx hx
    rcases List.mem_cons.mp hx with hx | hx
    · cases hx; simpa using hu
    · exact Ty.under_mono (ih x tx hx) (by simp)

/-- In a context whose types are in order, what `infer` gives names only positions of the
context. -/
theorem infer_under {d : Decls} (hd : DeclsOk d) {e : Expr} {Γ : Ctx} {t : Ty} {r : RSet}
    (hctx : CtxOk Γ) (h : infer d Γ e = .ok (t, r)) :
    t.under Γ.length ∧ t.wf 0 ∧ (∀ l, Elem.res (.free l) ∈ r → l < Γ.length) ∧
      ∀ k, Elem.res (.bound k) ∉ r := by
  obtain ⟨hw, hb, hf⟩ := infer_ok hd hctx.wf h
  have key : ∀ l, Names Γ l → l < Γ.length := by
    rintro l ⟨x, tx, hx, hm⟩
    exact Ty.mentions_under (hctx.under x tx hx) hm
  exact ⟨Ty.under_of_mentions fun l hl => key l (hf l (.inl hl)), hw,
    fun l hl => key l (hf l (.inr hl)), hb⟩

end Emela
