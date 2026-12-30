import Emela.StoreLemmas

/-!
# The rules are sound

The statement that the tests of `Rule1` to `Rule20` check on finitely many programs, for every
program: `sound`, and `sound_closed` and `fails_closed` at the end of this file. The statements
for whole programs, by topic, are in `Host`.

The model follows emela-lang/spec#111, with what was decided on 2026-12-29: a static handler is a
dyn handler with no parameter, no setup and no release, and the body of a dyn handler is code
that ends with a `provide` whose operations see what is bound before it. A with without a name
around the `provide` provides its effect by name to everything inside it: the setup, and the
operations, the members and the release of the `provide`. What the dyn handler does not provide
itself, an operation gets at the with that opened it, wherever it is called. `with x = E` is that of emela-lang/spec#37.

What the proof keeps (`Have`, `Live`): wherever code runs, every effect in its R is provided
there or answered by the entry, and every resource in its R lives. A resource that lives keeps what it
requires by name: what was provided around the with that opened it lives as long (`CellOk`). So an operation never looks for a provider
that is missing, and what reaches the entry is what the entry answers (`EvOk`).

`DeclsOk` is assumed here; `WfLemmas` proves that `Decls.wf` gives it, and states the result for
programs and declarations that were only checked (`sound_program`).
-/

namespace Emela

variable {M : List Name}

theorem Post.val {d : Decls} {Δ : StoreTy} {s : St} {τ : Ty} {ρ : RSet} {m : Bool} {v : Val}
    (hst : StoreOk d M Δ s.store s.mem) (hv : HasTy d Δ v τ) : Post d M Δ s τ ρ m (.ok (v, s)) :=
  ⟨[], [], .inr (by simpa using hv), by simpa using hst, Frame.refl _, by simp, by simp⟩

/-- What the content of a state that checks names is bound in the context. -/
theorem content_under {Γ : Ctx} {a : Ty} (hctx : CtxOk Γ) (h : a.contentOk Γ = true) :
    a.under Γ.length ∧ a.wf 0 := by
  obtain ⟨hw, hn⟩ := contentOk_inv h
  refine ⟨Ty.under_of_mentions fun l hl => ?_, hw⟩
  obtain ⟨x, tx, hx, hm⟩ := hn l hl
  exact Ty.mentions_under (hctx.under x tx hx) hm

/-- A context with a state bound in it. -/
theorem state_ctx {Γ : Ctx} {a : Ty} (x : Name) (hctx : CtxOk Γ) (hu : a.under Γ.length)
    (hw : a.wf 0) : CtxOk ((x, Ty.state a [.free Γ.length]) :: Γ) :=
  .cons ⟨Ty.under_mono hu (Nat.le_succ _), by intro l hl; simp at hl; omega⟩
    ⟨hw, by intro j hj; simp at hj⟩ hctx

/-- An environment with a state bound in it, that is the last cell of the store. -/
theorem state_env {d : Decls} {Δ : StoreTy} {env : Env} {Γ : Ctx} {η : Place} {x : Name} {a : Ty}
    {id : Nat} {ct : CellTy} (hctx : CtxOk Γ) (henv : EnvTy d Δ env Γ η) (hu : a.under Γ.length)
    (hct : (Δ ++ [ct])[id]? = some ct) (hc : ct.content = some (a.placed η)) :
    EnvTy d (Δ ++ [ct]) ((x, .res id) :: env) ((x, Ty.state a [.free Γ.length]) :: Γ)
      (η.set Γ.length id) := by
  refine .cons ?_ ((henv.weaken _).reindex hctx fun l hl => by simp [Place.set, Nat.ne_of_lt hl])
  have ha : a.placed (η.set Γ.length id) = a.placed η :=
    Ty.placed_congr_under hu fun l hl => by simp [Place.set, Nat.ne_of_lt hl]
  have : (Ty.state a [.free Γ.length]).placed (η.set Γ.length id)
      = .state (a.placed η) [.free id] := by simp [Ty.placed, Reg.placed, Place.set, ha]
  rw [this]
  exact .state hct hc (by simp)

/-! ## The four statements

The interpreter is four functions that call each other: `eval` runs an expression, `setup` runs
the body of a dyn handler up to its `provide`, `openRes` acquires a resource, `finish` releases.
Each has its statement, for runs of a given fuel. -/

/-- Running an expression that checks, where what its R names can be used: every effect in it
is answered, and every resource in it lives. `M` is what the entry answers. -/
def SoundEval (d : Decls) (M : List Name) (fuel : Nat) : Prop :=
  ∀ {Δ : StoreTy} {env : Env} {Γ : Ctx} {η : Place} {hs : Stack} {e : Expr} {t : Ty} {r : RSet}
    {s : St},
    CtxOk Γ → EnvTy d Δ env Γ η → StoreOk d M Δ s.store s.mem → StackOk d Δ hs → StackLive s.store hs →
    infer d Γ e = .ok (t, r) →
    (∀ x, Elem.eff x ∈ r → Have hs M x) →
    (∀ id, Elem.res (.free id) ∈ rplaced η r → Live s.store id) →
    Post d M Δ s (t.placed η) (rplaced η r) (masked hs) (eval d fuel env hs e s)

/-- Running the body of a dyn handler that was checked, up to its `provide`. `hs` is what is
provided around the with that opens it, and `inner` what the body itself provides by name around
the place that runs: the body runs under both. The dyn handler may be a member of a resource:
then `Γ` and `env` begin with what that resource captured, and `inner` with what it runs with. -/
def SoundSetup (d : Decls) (M : List Name) (fuel : Nat) : Prop :=
  ∀ {Δ : StoreTy} {env : Env} {Γ : Ctx} {η : Place} {hs inner : Stack} {iface : Name}
    {allowed : RSet} {body : Setup} {s : St},
    SetupOk d iface allowed Γ body → CtxOk Γ → EnvTy d Δ env Γ η → StoreOk d M Δ s.store s.mem →
    StackOk d Δ (inner ++ hs) → StackLive s.store (inner ++ hs) →
    StackOk d Δ hs → StackLive s.store hs →
    (∀ x j, (x, Provider.cell j) ∈ inner → ∃ l, Elem.res (.free l) ∈ allowed ∧ η l = j) →
    (∀ l, rnames (.free l) allowed = true → l < Γ.length) →
    (∀ x, Elem.eff x ∈ allowed → Have (inner ++ hs) M x) →
    (∀ l, Elem.res (.free l) ∈ allowed → Live s.store (η l)) →
    PostOpen d M Δ s hs (rplaced η allowed) iface (setup d fuel hs inner iface env body s)

/-- Acquiring, for an item of a with that checks: from a declared dyn handler, from a scoped
operation of an effect, or from a member of a resource that a variable holds. -/
def SoundOpen (d : Decls) (M : List Name) (fuel : Nat) : Prop :=
  ∀ {Δ : StoreTy} {env : Env} {Γ : Ctx} {η : Place} {hs : Stack} {acq : Acq} {va : Val} {ta : Ty}
    {iface : Name} {racq : RSet} {s : St},
    EnvTy d Δ env Γ η → acquired d Γ acq ta = .ok (iface, racq) → HasTy d Δ va (ta.placed η) →
    StoreOk d M Δ s.store s.mem → StackOk d Δ hs → StackLive s.store hs →
    (∀ x, Elem.eff x ∈ racq → Have hs M x) →
    (∀ id, Elem.res (.free id) ∈ rplaced η racq → Live s.store id) →
    PostOpen d M Δ s hs (rplaced η racq) iface (openRes d fuel hs env acq va s)

/-- Releasing what an acquiring left: `σ0` is the store before the acquiring, and `ids` what is
left to release since. Where it is released from does not matter: a release block runs with what
was provided where its `provide` was reached. -/
def SoundFin (d : Decls) (M : List Name) (fuel : Nat) : Prop :=
  ∀ {Δ : StoreTy} {σ0 : Array Cell} {s : St} {ids : List Nat},
    StoreOk d M Δ s.store s.mem → Pending σ0 s.store ids →
    PostFin d M σ0 Δ s (finish d fuel ids s)

/-! ## The proof -/

theorem sound_all {d : Decls} (hd : DeclsOk d) :
    ∀ fuel, SoundEval d M fuel ∧ SoundSetup d M fuel ∧ SoundOpen d M fuel ∧ SoundFin d M fuel := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro Δ env Γ η hs e t r s _ _ _ _ _ _ _ _
      simp [eval, throw, throwThe, MonadExceptOf.throw, Post, Cut.here]
    · intro Δ env Γ η hs inner iface allowed body s _ _ _ _ _ _ _ _ _ _ _ _
      simp [setup, throw, throwThe, MonadExceptOf.throw, PostOpen, Cut.here]
    · intro Δ env Γ η hs acq va ta iface racq s _ _ _ _ _ _ _ _
      simp [openRes, throw, throwThe, MonadExceptOf.throw, PostOpen, Cut.here]
    · intro Δ σ0 s ids hstore hpend
      cases ids with
      | nil =>
        simp only [finish, pure, Except.pure]
        exact ⟨[], [], by simpa using hstore, hpend.nil_frame, by simp, by simp⟩
      | cons cid rest => simp [finish, throw, throwThe, MonadExceptOf.throw, PostFin, Cut.here]
  | succ fuel ih =>
    obtain ⟨ihE, ihS, ihO, ihF⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    -- Running an expression.
    · intro Δ env Γ η hs e t r s hctx henv hstore hstack hslive hinfer hI hlive
      -- Calling an operation of a live resource. Its body runs with what its dyn handler provided
      -- around its `provide`, in front of what was provided around the with that acquired it.
      have callCell : ∀ {Δ' : StoreTy} {s' : St} {id : Nat} {c : Cell} {ct : CellTy}
          {ri : ResImpl} {sig : OpSig} {va : Val} {ed : EffectDecl},
          StoreOk d M Δ' s'.store s'.mem →
          s'.store[id]? = some c → Δ'[id]? = some ct → c.released = false → c.impl = some ri →
          find "effect" d.effects ct.iface = .ok ed → sig ∈ ed.ops →
          sig.param.simple = true → sig.ret.simple = true → HasTy d Δ' va sig.param →
          ∃ oi, ri.ops.find? (·.op == sig.name) = some oi ∧
            Post d M Δ' s' sig.ret ((failsOf ed.fails sig.name).map .err) (masked hs)
              (eval d fuel ((oi.param, va) :: ("self", .res id) :: c.env) (c.inner ++ c.outer hs)
                oi.body s') := by
        intro Δ' s' id c ct ri sig va ed hst hc hct hrel himpl hed hsig hpar hret hva
        have hcok := hst.2 id c ct hc hct
        obtain ⟨ed', hed', hops, _, _, _⟩ := SetupOk.provide_iff.mp (hcok.impl ri himpl)
        rw [hed] at hed'
        cases hed'
        obtain ⟨oi, tb, rb, hoi, hib, hsubt, hsubr⟩ := hops sig hsig
        refine ⟨oi, hoi, ?_⟩
        obtain ⟨hctxs, henvs⟩ := self_env hcok hct
        have hctxb : CtxOk ((oi.param, sig.param) ::
            ("self", Ty.res ct.iface [.free ct.ctx.length]) :: ct.ctx) :=
          .cons (Ty.simple_under hpar) (Ty.simple_wf hpar) hctxs
        have henvb : EnvTy d Δ' ((oi.param, va) :: ("self", .res id) :: c.env)
            ((oi.param, sig.param) :: ("self", Ty.res ct.iface [.free ct.ctx.length]) :: ct.ctx)
            (ct.place.set ct.ctx.length id) :=
          .cons (by rw [Ty.simple_placed hpar]; exact hva) henvs
        obtain ⟨hstk', hsl', hdep, heff, hself⟩ := cell_run hst hc hct hrel (c.base_sub_outer hs)
          (hcok.baseOk.outer hs) ((hcok.baseLive hrel).outer hs)
        have ihb := ihE hctxb henvb hst hstk' hsl' hib (self_have heff (body_sub hsubr))
          (self_good hcok hdep hself (body_sub hsubr))
        have htb := Ty.sub_of_simple hret hsubt
        subst htb
        rw [Ty.simple_placed hret] at ihb
        -- An error of the body is one of the `fails` of the operation.
        -- It is interrupted only where the call is: a release that runs around the call runs
        -- around the body.
        exact (ihb.mono fun el h he => body_err_placed hsubr h he).remask fun h => masked_app (Cell.masked_outer h)
      cases e with
      | unit =>
        simp [infer, pure, Except.pure] at hinfer
        obtain ⟨rfl, rfl⟩ := hinfer
        simp only [eval, pure, Except.pure]
        exact Post.val hstore (by simpa [Ty.placed] using HasTy.unit)
      | int n =>
        simp [infer, pure, Except.pure] at hinfer
        obtain ⟨rfl, rfl⟩ := hinfer
        simp only [eval, pure, Except.pure]
        exact Post.val hstore (by simpa [Ty.placed] using HasTy.int)
      | var x =>
        cases hx : Γ.lookup x with
        | none => simp [infer, hx, throw, throwThe, MonadExceptOf.throw] at hinfer
        | some t' =>
          simp [infer, hx, pure, Except.pure] at hinfer
          obtain ⟨rfl, rfl⟩ := hinfer
          obtain ⟨v, hv, hty⟩ := henv.lookup hx
          simp only [eval, hv, pure, Except.pure]
          exact Post.val hstore hty
      | lam x t0 body =>
        have hr := (infer_lam_inv hinfer).2
        obtain ⟨u, r', _, _, rfl, _⟩ := hr
        simp only [eval, pure, Except.pure]
        exact Post.val hstore (HasTy.clo henv hctx hinfer (Ty.sub_refl _))
      | let_ x e1 body =>
        obtain ⟨t1, r1, r2, h1, h2, rfl⟩ := infer_let_inv hinfer
        have ih1 := ihE hctx henv hstore hstack hslive h1
          (fun x hx => hI x (sub_l _ hx))
          (fun id hid => hlive id (rplaced_sub sub_l _ hid))
        cases hev : eval d fuel env hs e1 s with
        | error err =>
          rw [hev] at ih1
          simp only [eval, bind, Except.bind, hev]
          exact ih1.error
        | ok vs =>
          obtain ⟨v1, s1⟩ := vs
          rw [hev] at ih1
          obtain ⟨ext1, evs1, hv1, hst1, hfr1, hev1, hmay1⟩ := ih1
          simp only [eval, bind, Except.bind, hev]
          rcases hv1 with ⟨o, rfl, ho⟩ | hv1
          · simp only [Val.isStop, ↓reduceIte]
            exact Post.failed hst1 hfr1 hev1 hmay1
              (ho.mono fun _ h _ => rplaced_sub sub_l _ h)
          simp only [hv1.not_failed, Bool.false_eq_true, ↓reduceIte]
          have hty1 := infer_under hd hctx h1
          have hctx' : CtxOk ((x, t1) :: Γ) :=
            .cons (Ty.under_mono hty1.1 (Nat.le_succ _)) hty1.2.1 hctx
          have ih2 := ihE hctx' (.cons hv1 (henv.weaken ext1)) hst1 (hstack.weaken ext1)
            (hslive.frame hfr1) h2
            (fun x hx => hI x (sub_r _ hx))
            (fun id hid => (hlive id (rplaced_sub sub_r _ hid)).frame hfr1)
          exact Post.rebase hst1 hfr1 hev1 hmay1
            (ih2.mono fun _ h _ => rplaced_sub sub_r _ h)
      | effOp eff op arg =>
        obtain ⟨sig, ta, ra, h0, h1, hacc, rfl, rfl⟩ := infer_effOp_inv hinfer
        obtain ⟨ed, hed, hsig, hname⟩ := effOp_inv h0
        obtain ⟨hpar, hret⟩ := hd.effOps eff ed hed sig hsig
        have ih1 := ihE hctx henv hstore hstack hslive h1
          (fun x hx => hI x (sub_l _ hx))
          (fun id hid => hlive id (rplaced_sub sub_l _ hid))
        cases hev : eval d fuel env hs arg s with
        | error err =>
          rw [hev] at ih1
          simp only [eval, bind, Except.bind, hev]
          exact ih1.error
        | ok vs =>
          obtain ⟨va, s1⟩ := vs
          rw [hev] at ih1
          obtain ⟨ext1, evs1, hva, hst1, hfr1, hev1, hmay1⟩ := ih1
          rcases hva with ⟨o, rfl, ho⟩ | hva
          · simp only [eval, bind, Except.bind, hev, Val.isStop, ↓reduceIte]
            exact Post.failed hst1 hfr1 hev1 hmay1
              (ho.mono fun _ h _ => rplaced_sub sub_l _ h)
          have hva' : HasTy d (Δ ++ ext1) va sig.param := HasTy.of_accepts_simple hpar hacc hva
          have hstack1 := hstack.weaken ext1
          have hslive1 : StackLive s1.store hs := hslive.frame hfr1
          have hEin : Elem.eff eff ∈ rplaced η (runion ra [.eff eff]) :=
            eff_mem_rplaced.mpr (sub_r _ (by simp))
          simp only [eval, bind, Except.bind, hev, hva.not_failed, Bool.false_eq_true, ↓reduceIte]
          refine Post.rebase hst1 hfr1 hev1 hmay1 ?_
          rw [Ty.simple_placed hret]
          cases hfh : findHandler eff hs with
          | none =>
            simp only [h0, orStuck, pure, Except.pure]
            refine Post.ok (evs := [.eff eff op]) hst1 (HasTy.answer hret) ?_
            intro ev hm
            simp at hm
            subst hm
            exact (hI eff (sub_r _ (by simp))).of_none hfh
          | some hp =>
            obtain ⟨p, outer⟩ := hp
            cases p with
            | mark =>
              exact (hstack1.not_mark hfh (reserved_false (hd.effPlain eff ed hed)).2).elim
            | masked => exact (hstack1.not_masked hfh (hd.effPlain eff ed hed)).elim
            | cell id =>
              -- A resource that was acquired without a name answers.
              obtain ⟨ct, hct, hci⟩ := hstack1.find_cell hfh
              obtain ⟨c, hc, hcok⟩ := hst1.cell hct
              obtain ⟨c', hc', hrel⟩ := hslive1 _ _ (findHandler_some hfh).1
              rw [hc] at hc'
              cases hc'
              simp only [hc, hrel]
              cases himpl : c.impl with
              | none =>
                have hres : d.resOp c.iface op = .ok sig := by rw [hcok.iface, hci]; exact h0
                simp only [hres, orStuck, pure, Except.pure]
                cases hg : c.given with
                | none => exact Post.ok (evs := []) hst1 (HasTy.answer hret) (by simp) rfl (by simp [St.next])
                | some g =>
                  dsimp only
                  refine Post.ok (evs := [givenEvent g id op]) hst1 (HasTy.answer hret) ?_
                  intro ev hm
                  simp at hm
                  subst hm
                  cases g with
                  | none => exact absurd hg hcok.notGiven
                  | some e' => exact hcok.host e' hg
              | some ri =>
                obtain ⟨oi, hoi, hpost⟩ := callCell hst1 hc hct hrel himpl
                  (by rw [hci]; exact hed) hsig hpar hret hva'
                rw [hname] at hoi
                simp only [hoi]
                -- The `fails` of the operation is in the E of the call.
                have hfails : d.opFails eff op = failsOf ed.fails sig.name := by
                  simp [Decls.opFails, find_lookup hed, hname]
                exact hpost.mono fun el h _ => by
                  obtain ⟨tag, htag, rfl⟩ := List.mem_map.mp h
                  exact err_mem_rplaced.mpr (sub_r _ (by
                    rw [hfails]
                    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨tag, htag, rfl⟩))))
      | resOp recv op arg =>
        obtain ⟨iface, set, rr, sig, ta, ra, h0, h1, h2, hacc, rfl, rfl⟩ := infer_resOp_inv hinfer
        obtain ⟨ed, hsigs, hsig, hname⟩ := resOp_inv h1
        obtain ⟨hpar, hret⟩ := hd.effOps iface ed hsigs sig hsig
        have ih0 := ihE hctx henv hstore hstack hslive h0
          (fun x hx => hI x ((fun el h => sub_l _ (sub_l _ h)) _ hx))
          (fun id hid => hlive id (rplaced_sub (fun el h => sub_l _ (sub_l _ h)) _ hid))
        cases hev0 : eval d fuel env hs recv s with
        | error err =>
          rw [hev0] at ih0
          simp only [eval, bind, Except.bind, hev0]
          exact ih0.error
        | ok vs0 =>
          obtain ⟨vr, s0⟩ := vs0
          rw [hev0] at ih0
          obtain ⟨ext0, evs0, hvr, hst0, hfr0, hevs0, hmay0⟩ := ih0
          simp only [eval, bind, Except.bind, hev0]
          rcases hvr with ⟨o, rfl, ho⟩ | hvr
          · simp only [Val.isStop, ↓reduceIte]
            exact Post.failed hst0 hfr0 hevs0
              hmay0
              (ho.mono fun _ h _ => rplaced_sub (fun el h => sub_l _ (sub_l _ h)) _ h)
          simp only [hvr.not_failed, Bool.false_eq_true, ↓reduceIte]
          refine Post.rebase hst0 hfr0 hevs0 hmay0 ?_
          have ih1 := ihE hctx (henv.weaken ext0) hst0 (hstack.weaken ext0) (hslive.frame hfr0) h2
            (fun x hx => hI x ((fun el h => sub_l _ (sub_r _ h)) _ hx))
            (fun id hid => (hlive id (rplaced_sub (fun el h => sub_l _ (sub_r _ h)) _ hid)).frame hfr0)
          cases hev1 : eval d fuel env hs arg s0 with
          | error err =>
            rw [hev1] at ih1
            exact ih1.error
          | ok vs1 =>
            obtain ⟨va, s1⟩ := vs1
            rw [hev1] at ih1
            obtain ⟨ext1, evs1, hva, hst1, hfr1, hevs1, hmay1⟩ := ih1
            rcases hva with ⟨o, rfl, ho⟩ | hva
            · simp only [Val.isStop, ↓reduceIte]
              exact Post.failed hst1 hfr1 hevs1
                hmay1
                (ho.mono fun _ h _ => rplaced_sub (fun el h => sub_l _ (sub_r _ h)) _ h)
            simp only [hva.not_failed, Bool.false_eq_true, ↓reduceIte]
            refine Post.rebase hst1 hfr1 hevs1 hmay1 ?_
            have hvr' := hvr.weaken ext1
            simp only [Ty.placed] at hvr'
            obtain ⟨id, ct, rfl, hct, hci, hmem⟩ := hvr'.res_inv
            have hRid : Elem.res (.free id) ∈
                rplaced η (runion (runion rr ra)
                  (set.map .res ++ (d.opFails iface op).map .err)) :=
              rplaced_sub (fun el h => sub_r _ (List.mem_append.mpr (.inl h))) _
                (res_set_mem_rplaced hmem)
            obtain ⟨c, hc, hcok⟩ := hst1.cell hct
            obtain ⟨c', hc', hrel⟩ := ((hlive id hRid).frame hfr0).frame hfr1
            rw [hc] at hc'
            cases hc'
            have hva' : HasTy d (Δ ++ ext0 ++ ext1) va sig.param :=
              HasTy.of_accepts_simple hpar hacc hva
            rw [Ty.simple_placed hret]
            simp only [hc, hrel]
            cases himpl : c.impl with
            | none =>
              have hres : d.resOp c.iface op = .ok sig := by rw [hcok.iface, hci]; exact h1
              simp only [hres, orStuck, pure, Except.pure]
              cases hg : c.given with
              | none => exact Post.ok (evs := []) hst1 (HasTy.answer hret) (by simp) rfl (by simp [St.next])
              | some g =>
                dsimp only
                refine Post.ok (evs := [givenEvent g id op]) hst1 (HasTy.answer hret) ?_
                intro ev hm
                simp at hm
                subst hm
                cases g with
                | none => exact absurd hg hcok.notGiven
                | some e => exact hcok.host e hg
            | some ri =>
              obtain ⟨oi, hoi, hpost⟩ := callCell hst1 hc hct hrel himpl
                (by rw [hci]; exact hsigs) hsig hpar hret hva'
              rw [hname] at hoi
              simp only [hoi]
              have hfails : d.opFails iface op = failsOf ed.fails sig.name := by
                simp [Decls.opFails, find_lookup hsigs, hname]
              exact hpost.mono fun el h _ => by
                obtain ⟨tag, htag, rfl⟩ := List.mem_map.mp h
                exact err_mem_rplaced.mpr (sub_r _ (by
                  rw [hfails]
                  exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨tag, htag, rfl⟩))))
      | app f a =>
        obtain ⟨p, u, r0, rf, ta, ra, hf, ha, hacc, rfl, rfl⟩ := infer_app_inv hinfer
        have ih0 := ihE hctx henv hstore hstack hslive hf
          (fun x hx => hI x ((fun el h => sub_l _ (sub_l _ h)) _ hx))
          (fun id hid => hlive id (rplaced_sub (fun el h => sub_l _ (sub_l _ h)) _ hid))
        cases hev0 : eval d fuel env hs f s with
        | error err =>
          rw [hev0] at ih0
          simp only [eval, bind, Except.bind, hev0]
          exact ih0.error
        | ok vs0 =>
          obtain ⟨vf, s0⟩ := vs0
          rw [hev0] at ih0
          obtain ⟨ext0, evs0, hvf, hst0, hfr0, hevs0, hmay0⟩ := ih0
          simp only [eval, bind, Except.bind, hev0]
          rcases hvf with ⟨o, rfl, ho⟩ | hvf
          · simp only [Val.isStop, ↓reduceIte]
            exact Post.failed hst0 hfr0 hevs0
              hmay0
              (ho.mono fun _ h _ => rplaced_sub (fun el h => sub_l _ (sub_l _ h)) _ h)
          simp only [hvf.not_failed, Bool.false_eq_true, ↓reduceIte]
          refine Post.rebase hst0 hfr0 hevs0 hmay0 ?_
          have ih1 := ihE hctx (henv.weaken ext0) hst0 (hstack.weaken ext0) (hslive.frame hfr0) ha
            (fun x hx => hI x ((fun el h => sub_l _ (sub_r _ h)) _ hx))
            (fun id hid => (hlive id (rplaced_sub (fun el h => sub_l _ (sub_r _ h)) _ hid)).frame hfr0)
          cases hev1 : eval d fuel env hs a s0 with
          | error err =>
            rw [hev1] at ih1
            exact ih1.error
          | ok vs1 =>
            obtain ⟨va, s1⟩ := vs1
            rw [hev1] at ih1
            obtain ⟨ext1, evs1, hva, hst1, hfr1, hevs1, hmay1⟩ := ih1
            rcases hva with ⟨o, rfl, ho⟩ | hva
            · simp only [Val.isStop, ↓reduceIte]
              exact Post.failed hst1 hfr1 hevs1
                hmay1
                (ho.mono fun _ h _ => rplaced_sub (fun el h => sub_l _ (sub_r _ h)) _ h)
            simp only [hva.not_failed, Bool.false_eq_true, ↓reduceIte]
            refine Post.rebase hst1 hfr1 hevs1 hmay1 ?_
            obtain ⟨_, ⟨hpw, hu1, hr0b⟩, _, _⟩ := infer_under hd hctx hf
            have hvf' := hvf.weaken ext1
            simp only [Ty.placed] at hvf'
            rw [Ty.written_placed hpw] at hvf'
            obtain ⟨x, body, cenv, Γc, ηc, uc, rc, rfl, hcenv, hcctx, _, hbody, hsubu, hsubr,
              hhold⟩ := hvf'.fn_inv
            show Post _ _ _ _ _ _ _ (eval d fuel ((x, va) :: cenv) hs body s1)
            have hpctx : CtxOk ((x, paramTy Γc.length p) :: Γc) :=
              .cons (paramTy_under hpw) (paramTy_wf hpw) hcctx
            obtain ⟨_, hwuc, _, hrcb⟩ := infer_under hd hpctx hbody
            -- The places of the body: the parameter is where the argument is.
            have key : ∃ ηb, EnvTy d (Δ ++ ext0 ++ ext1) ((x, va) :: cenv)
                  ((x, paramTy Γc.length p) :: Γc) ηb ∧
                (uc.placed ηb).sub ((u.open ta.resSet 0).placed η) = true ∧
                ∀ el, el ∈ rplaced ηb rc → el ∈ rplaced η (ropen 0 ta.resSet r0) := by
              cases hres : p.isRes with
              | true =>
                obtain ⟨ida, rfl, hmem, hty⟩ := arg_cap hres hpw hacc hva
                have hS : ∀ g, g ∈ [Reg.free ida] → g ∈ ta.resSet.map (Reg.placed η) := by
                  intro g hg
                  simp at hg
                  subst hg
                  exact hmem
                refine ⟨ηc.set Γc.length ida, .cons ?_ (hcenv.reindex hcctx fun l hl => by
                  simp [Place.set, Nat.ne_of_lt hl]), ?_, ?_⟩
                · exact hty Γc.length ηc
                · rw [← Ty.placed_close_open (k := 0) hwuc hhold, Ty.placed_open]
                  exact Ty.sub_open hS hsubu
                · intro el hel
                  rw [← r_close_open (k := 0) (fun j hj => absurd (hrcb j) (by rw [hj]; simp))] at hel
                  rw [ropen_placed]
                  exact rsubset_iff.mp (rsubset_ropen hsubr hS) el hel
              | false =>
                obtain ⟨hsubp, hS⟩ := accepts_not_res hres hacc
                have hpp : paramTy Γc.length p = p := paramTy_not_res hres
                rw [hpp] at hbody hpctx ⊢
                -- The body does not name the position of a parameter that is not a resource.
                have hnon : ∀ l, (uc.mentions (.free l) = true ∨ rnames (.free l) rc = true) →
                    l < Γc.length := by
                  intro l hl
                  obtain ⟨y, ty, hy, hm⟩ := (infer_ok hd hpctx.wf hbody).2.2 l hl
                  rcases List.mem_cons.mp hy with hy | hy
                  · cases hy
                    rw [Ty.written_no_free hpw] at hm
                    cases hm
                  · exact Ty.mentions_under (hcctx.under y ty hy) hm
                have hucn : uc.mentions (.free Γc.length) = false := by
                  cases hm : uc.mentions (.free Γc.length) with
                  | false => rfl
                  | true => exact absurd (hnon _ (.inl hm)) (Nat.lt_irrefl _)
                have hrcn : rnames (.free Γc.length) rc = false :=
                  eq_false_of_ne_true fun hm => absurd (hnon _ (.inr hm)) (Nat.lt_irrefl _)
                rw [Ty.close_id hucn] at hsubu
                rw [rclose_id hrcn] at hsubr
                refine ⟨ηc, .cons ?_ hcenv, ?_, ?_⟩
                · have := hva.subsume (Ty.sub_placed (η := η) hsubp)
                  rw [Ty.written_placed hpw] at this ⊢
                  exact this
                · rw [Ty.placed_open, hS]
                  have h1 := Ty.sub_open (S := []) (S' := []) (k := 0) (fun _ h => h) hsubu
                  rw [Ty.open_wf_id (Ty.placed_wf hwuc)] at h1
                  simpa using h1
                · intro el hel
                  have hel' := rsubset_iff.mp hsubr el hel
                  rw [ropen_placed]
                  cases el with
                  | err t => exact err_mem_ropen.mpr hel'
                  | eff e => exact eff_mem_ropen.mpr hel'
                  | res g =>
                    refine res_mem_ropen.mpr (.inl ⟨hel', ?_⟩)
                    obtain ⟨g', hg', rfl⟩ := res_mem_rplaced.mp hel
                    cases g' with
                    | free l => simp [Reg.placed]
                    | bound k =>
                      have := hrcb k
                      rw [rnames_iff.mpr (.inl hg')] at this
                      cases this
                  | carry t g =>
                    refine carry_mem_ropen.mpr (.inl ⟨hel', ?_⟩)
                    obtain ⟨g', hg', rfl⟩ := carry_mem_rplaced.mp hel
                    cases g' with
                    | free l => simp [Reg.placed]
                    | bound k =>
                      have := hrcb k
                      rw [rnames_iff.mpr (.inr ⟨t, hg'⟩)] at this
                      cases this
            obtain ⟨ηb, henvb, hsubty, hsubρ⟩ := key
            have hsubρ' : ∀ el, el ∈ rplaced ηb rc →
                el ∈ rplaced η (runion (runion rf ra) (ropen 0 ta.resSet r0)) :=
              fun el h => rplaced_sub sub_r _ (hsubρ el h)
            have ihb := ihE hpctx henvb hst1 ((hstack.weaken ext0).weaken ext1)
              ((hslive.frame hfr0).frame hfr1) hbody
              (fun x hx => hI x (eff_mem_rplaced.mp (hsubρ' _ (eff_mem_rplaced.mpr hx))))
              (fun id hid => ((hlive id (hsubρ' _ hid)).frame hfr0).frame hfr1)
            exact ihb.imp (fun _ _ hv => hv.subsume hsubty) (fun _ h _ => hsubρ' _ h)
      | ext f arg =>
        obtain ⟨xd, ta, ra, hx, h1, hacc, rfl, rfl⟩ := infer_ext_inv hinfer
        obtain ⟨hpar, hret, hkinds⟩ := hd.externs f xd hx
        have ih1 := ihE hctx henv hstore hstack hslive h1
          (fun x hx => hI x (sub_l _ hx))
          (fun id hid => hlive id (rplaced_sub sub_l _ hid))
        cases hev : eval d fuel env hs arg s with
        | error err =>
          rw [hev] at ih1
          simp only [eval, bind, Except.bind, hev]
          exact ih1.error
        | ok vs =>
          obtain ⟨va, s1⟩ := vs
          rw [hev] at ih1
          obtain ⟨ext1, evs1, hva, hst1, hfr1, hev1, hmay1⟩ := ih1
          rcases hva with ⟨o, rfl, ho⟩ | hva
          · simp only [eval, bind, Except.bind, hev, Val.isStop, ↓reduceIte]
            exact Post.failed hst1 hfr1 hev1 hmay1
              (ho.mono fun _ h _ => rplaced_sub sub_l _ h)
          simp only [eval, bind, Except.bind, hev, hva.not_failed, Bool.false_eq_true,
            ↓reduceIte, hx, orStuck, pure, Except.pure]
          refine Post.rebase hst1 hfr1 hev1 hmay1 ?_
          rw [Ty.simple_placed hret]
          -- Whatever leaves with the call is what the entry answers.
          have hevok : ∀ ev, ev ∈ (xd.needs ++
              (if hs.any (fun q => q.1 == xd.ext && q.2 == .mark) then [] else xd.outside)).map
              (fun e => Event.eff e f) → EvOk M ev := by
            intro ev hm
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
            rcases List.mem_append.mp he with he | he
            · -- What the call needs of the host: nothing around the call provides it.
              have hhost : isHost e = true := by
                unfold ExternDecl.needs at he
                split at he
                · cases he
                · rcases List.mem_cons.mp he with rfl | he
                  · rfl
                  · rcases List.mem_append.mp he with he | he
                    · split at he
                      · simp at he
                        subst he
                        rfl
                      · cases he
                    · exact hkinds e he
              exact (hI e (sub_r _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨e, List.mem_append.mpr (.inl he), rfl⟩))))).of_none
                (hstack.none_of_host hhost)
            · -- The External of its module, recorded when no body of a handler of the module is
              -- running. It is in R, and nothing but such a body provides it: the entry answers.
              split at he
              · cases he
              · rename_i hany
                have hR := hI e (sub_r _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨e, List.mem_append.mpr (.inr he), rfl⟩))))
                have hee : e = xd.ext := by
                  unfold ExternDecl.outside at he
                  split at he
                  · cases he
                  · simpa using he
                subst hee
                rcases hR with ⟨p, hp⟩ | hM
                · exfalso
                  cases p with
                  | mark => exact hany (List.any_eq_true.mpr ⟨_, hp, by simp⟩)
                  | masked => exact (hd.externExt f xd hx).2.2 (hstack.masked _ hp)
                  | cell id =>
                    have := hstack.noExt _ id hp
                    rw [(hd.externExt f xd hx).1] at this
                    cases this
                · exact hM
          -- A callback: the host keeps it. What it requires is of the host, and in the R of the
          -- call, so the entry answers it.
          obtain ⟨extc, hstc, hfrc, hevc, _⟩ := keep_ok (s := s1) hpar
            ⟨(hd.externExt f xd hx).1, (hd.externExt f xd hx).2.1⟩ hacc hva hst1
            (fun el hel => by
              obtain ⟨e, rfl, hhost⟩ :=
                ExternDecl.cbNeeds_host (hpar.imp (fun h => h) (fun h => h.1)) el hel
              exact ⟨e, rfl, (hI e (sub_r _ (List.mem_append.mpr (.inr hel)))).of_none
                (hstack.none_of_host hhost)⟩)
          generalize s1.keep xd.ext xd.cbParam va = sc at hstc hfrc hevc ⊢
          generalize (if (hs.any fun q => q.1 == xd.ext && q.2 == .mark) = true then []
            else xd.outside) = out at hevok ⊢
          split
          · -- `[task.interrupt]`: the call waits, an interruption has arrived, and no release is
            -- running. The function waits, so it has Async, which only the entry answers.
            rename_i hcond
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
            obtain ⟨⟨hsus, _⟩, hmask⟩ := hcond
            have hA : "Async" ∈ xd.needs := by
              simp [ExternDecl.needs, hd.externWaits f xd hx hsus, hsus]
            have hAM : "Async" ∈ M :=
              (hI "Async" (sub_r _ (List.mem_append.mpr (.inl (List.mem_map.mpr
                ⟨_, List.mem_append.mpr (.inl hA), rfl⟩))))).of_none (hstack.none_of_host rfl)
            exact ⟨extc, _, .inl ⟨_, rfl, hAM, hmask⟩, hstc, hfrc, by rw [← hevc], hevok⟩
          · cases hsus : xd.suspend with
            | false =>
              exact ⟨extc, _, .inr ((HasTy.answer hret).weaken _), hstc, hfrc,
                by rw [← hevc]; rfl, hevok⟩
            | true =>
              exact ⟨extc, _, .inr ((HasTy.answer hret).weaken _), hstc, hfrc,
                by rw [← hevc]; rfl, hevok⟩
      | withBy e x body =>
        obtain ⟨set, rb, hx, hplain, hb, rfl⟩ := infer_withBy_inv hinfer
        obtain ⟨v, hv, hvt⟩ := henv.lookup hx
        simp only [Ty.placed] at hvt
        obtain ⟨id, ct, rfl, hct, hcti, hmem⟩ := hvt.res_inv
        obtain ⟨g', hg', hgp⟩ := List.mem_map.mp hmem
        have hidin : Elem.res (.free id) ∈
            rplaced η (runion (set.map .res) (rremove (.eff e) rb)) :=
          res_mem_rplaced.mpr ⟨g', sub_l _ (List.mem_map.mpr ⟨g', hg', rfl⟩), hgp⟩
        simp only [eval, hv]
        have hres : ∀ id', Elem.res (.free id') ∈ rplaced η rb → Elem.res (.free id') ∈
            rplaced η (runion (set.map .res) (rremove (.eff e) rb)) := by
          intro id' hid'
          obtain ⟨l, hl, hη⟩ := free_mem_rplaced.mp hid'
          exact rplaced_sub sub_r _ (free_mem_rplaced.mpr ⟨l, mem_rremove.mpr ⟨hl, by simp⟩, hη⟩)
        -- The resource answers the effect by name for the body: it can be used here, as R has it.
        have ihb := ihE hctx henv hstore (hstack.push_cell hct hcti hplain)
          (hslive.push_cell (hlive id hidin)) hb
          (fun x' hx' => by
            by_cases hxe : x' = e
            · exact .inl ⟨.cell id, by simp [hxe]⟩
            · exact (hI x' (sub_r _ (mem_rremove.mpr ⟨hx', by simpa using hxe⟩))).cons _)
          (fun id' hid' => hlive id' (hres id' hid'))
        -- A with takes nothing out of E.
        exact (ihb.mono fun _ h he => rplaced_sub sub_r _ (err_keep rfl h he)).remask
            (by rw [masked_cons_cell]; exact fun h => h)
      | fail tag t0 =>
        obtain ⟨hfield, _, rfl, rfl⟩ := infer_fail_inv hinfer
        simp only [eval, pure, Except.pure]
        exact Post.failed (ext := []) (evs := []) (by simpa using hstore) (Frame.refl _)
          (by simp) (by simp) (show StopOk _ _ _ _ _ (.err tag .unit) from
            ⟨err_mem_rplaced.mpr (by simp), by simp [Decls.errTy, hfield, Ty.withSet, HasTy.unit]⟩)
      | panic t0 =>
        -- A defect is not in the type.
        obtain ⟨_, rfl, rfl⟩ := infer_panic_inv hinfer
        simp only [eval, pure, Except.pure]
        exact Post.failed (ext := []) (evs := []) (by simpa using hstore) (Frame.refl _)
          (by simp) (by simp) (show StopOk _ _ _ _ _ .defect from trivial)
      | escape tag e1 h1 =>
        obtain ⟨r1, r2, he1, hh1, rfl⟩ := infer_escape_inv hinfer
        -- An escape takes nothing out of R.
        have ih1 := ihE hctx henv hstore hstack hslive he1
          (fun x hx => hI x (sub_l _ (mem_rcatch_of_not_err hx rfl)))
          (fun id hid => by
            obtain ⟨l, hl, hη⟩ := free_mem_rplaced.mp hid
            exact hlive id (free_mem_rplaced.mpr ⟨l, sub_l _ (mem_rcatch_of_not_err hl rfl), hη⟩))
        cases hev : eval d fuel env hs e1 s with
        | error err =>
          rw [hev] at ih1
          simp only [eval, bind, Except.bind, hev]
          exact ih1.error
        | ok vs =>
          obtain ⟨v1, s1⟩ := vs
          rw [hev] at ih1
          obtain ⟨ext1, evs1, hv1, hst1, hfr1, hev1, hmay1⟩ := ih1
          simp only [eval, bind, Except.bind, hev]
          rcases hv1 with ⟨o, rfl, ho⟩ | hv1
          · simp only [Val.stopOf]
            cases hc : catches tag o with
            | true =>
              -- The arm takes the error, and runs.
              simp only [↓reduceIte]
              have ih2 := ihE hctx (henv.weaken ext1) hst1 (hstack.weaken ext1)
                (hslive.frame hfr1) hh1
                (fun x hx => hI x (sub_r _ hx))
                (fun id hid => (hlive id (rplaced_sub sub_r _ hid)).frame hfr1)
              exact Post.rebase hst1 hfr1 hev1 hmay1
                (ih2.mono fun _ h _ => rplaced_sub sub_r _ h)
            | false =>
              -- Another error, or a defect: it goes on, and it is still in E.
              simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
              exact Post.failed hst1 hfr1 hev1 hmay1 (ho.uncaught hc)
          · simp only [hv1.stopOf, pure, Except.pure]
            exact ⟨ext1, evs1, .inr hv1, hst1, hfr1, hev1, hmay1⟩
      | failWith tag e1 t0 =>
        obtain ⟨te, re, he1, hacc, _, rfl, rfl⟩ := infer_failWith_inv hinfer
        have ih1 := ihE hctx henv hstore hstack hslive he1
          (fun x hx => hI x (sub_l _ hx))
          (fun id hid => hlive id (rplaced_sub sub_l _ hid))
        cases hev : eval d fuel env hs e1 s with
        | error err =>
          rw [hev] at ih1
          simp only [eval, bind, Except.bind, hev]
          exact ih1.error
        | ok vs =>
          obtain ⟨v1, s1⟩ := vs
          rw [hev] at ih1
          obtain ⟨ext1, evs1, hv1, hst1, hfr1, hev1, hmay1⟩ := ih1
          simp only [eval, bind, Except.bind, hev]
          rcases hv1 with ⟨o, rfl, ho⟩ | hv1
          · simp only [Val.isStop, ↓reduceIte]
            exact Post.failed hst1 hfr1 hev1 hmay1 (ho.mono fun _ h _ => rplaced_sub sub_l _ h)
          simp only [hv1.not_failed, Bool.false_eq_true, ↓reduceIte]
          -- The field has the type of the error, with the resources that E now says it carries.
          refine Post.failed hst1 hfr1 hev1 hmay1 ⟨err_mem_rplaced.mpr (sub_r _ (by simp)), ?_⟩
          rw [← errTy_placed hd]
          refine hv1.subsume (Ty.sub_placed ?_)
          refine Ty.sub_trans (Ty.accepts_withSet hacc) (Ty.withSet_sub fun g hg => ?_)
          exact mem_carried.mpr (sub_r _ (by simp [hg]))
      | escapeAs tag x e1 h1 =>
        obtain ⟨r1, r2, he1, hh1, rfl⟩ := infer_escapeAs_inv hinfer
        have ih1 := ihE hctx henv hstore hstack hslive he1
          (fun x hx => hI x (sub_l _ (mem_rcatch_of_not_err hx rfl)))
          (fun id hid => by
            obtain ⟨l, hl, hη⟩ := free_mem_rplaced.mp hid
            exact hlive id (free_mem_rplaced.mpr ⟨l, sub_l _ (mem_rcatch_of_not_err hl rfl), hη⟩))
        cases hev : eval d fuel env hs e1 s with
        | error err =>
          rw [hev] at ih1
          simp only [eval, bind, Except.bind, hev]
          exact ih1.error
        | ok vs =>
          obtain ⟨v1, s1⟩ := vs
          rw [hev] at ih1
          obtain ⟨ext1, evs1, hv1, hst1, hfr1, hev1, hmay1⟩ := ih1
          simp only [eval, bind, Except.bind, hev]
          rcases hv1 with ⟨o, rfl, ho⟩ | hv1
          · simp only [Val.stopOf]
            cases hc : catches (some tag) o with
            | true =>
              simp only [↓reduceIte]
              -- What the arm holds has the type that E gave the field of the error.
              have hfield : HasTy d (Δ ++ ext1) o.field ((d.errTy tag r1).placed η) := by
                cases o with
                | err t v =>
                  have : t = tag := by simpa [catches] using hc
                  subst this
                  rw [errTy_placed hd]
                  exact ho.2
                | defect => simp [catches] at hc
                | interrupted => simp [catches] at hc
              obtain ⟨_, _, hnames, hnob⟩ := infer_under hd hctx he1
              obtain ⟨hwx, hnx⟩ := errTy_wf hd (tag := tag) hnob
              have hctxh : CtxOk ((x, d.errTy tag r1) :: Γ) :=
                .cons (Ty.under_of_mentions fun l hl =>
                  Nat.lt_succ_of_lt (hnames l (hnx l hl))) hwx hctx
              have ih2 := ihE hctxh (.cons hfield (henv.weaken ext1)) hst1 (hstack.weaken ext1)
                (hslive.frame hfr1) hh1
                (fun x hx => hI x (sub_r _ hx))
                (fun id hid => (hlive id (rplaced_sub sub_r _ hid)).frame hfr1)
              exact Post.rebase hst1 hfr1 hev1 hmay1
                (ih2.mono fun _ h _ => rplaced_sub sub_r _ h)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
              exact Post.failed hst1 hfr1 hev1 hmay1 (ho.uncaught hc)
          · simp only [hv1.stopOf, pure, Except.pure]
            exact ⟨ext1, evs1, .inr hv1, hst1, hfr1, hev1, hmay1⟩
      | withBind x e body =>
        obtain ⟨rb, hnres, h1, hm, hcar, rfl⟩ := infer_withBind_inv hinfer
        simp only [eval]
        have hctxb : CtxOk ((x, Ty.res e [.free Γ.length]) :: Γ) :=
          .cons (by intro l hl; simp at hl; omega) (by intro j hj; simp at hj) hctx
        have hEin : Elem.eff e ∈
            rplaced η (runion [.eff e] (rremove (.res (.free Γ.length)) rb)) :=
          eff_mem_rplaced.mpr (sub_l _ (by simp))
        have hty : ∀ id, t.placed (η.set Γ.length id) = t.placed η := fun id =>
          Ty.placed_congr fun l hl => by
            have hne : l ≠ Γ.length := by
              intro e'
              rw [e', hm] at hl
              cases hl
            simp [Place.set, hne]
        have hxty : ∀ id, (Ty.res e [.free Γ.length]).placed (η.set Γ.length id)
            = .res e [.free id] := fun id => by simp [Ty.placed, Reg.placed, Place.set]
        -- What the body uses is the identity, or something the with keeps in R.
        have hsplit : ∀ id id', Elem.res (.free id') ∈ rplaced (η.set Γ.length id) rb →
            id' = id ∨ Elem.res (.free id') ∈
              rplaced η (runion [.eff e] (rremove (.res (.free Γ.length)) rb)) := by
          intro id id' hid'
          obtain ⟨l, hl, hη⟩ := free_mem_rplaced.mp hid'
          by_cases hln : l = Γ.length
          · subst hln
            simp [Place.set] at hη
            exact .inl hη.symm
          · simp [Place.set, hln] at hη
            exact .inr (rplaced_sub sub_r _ (free_mem_rplaced.mpr
              ⟨l, mem_rremove.mpr ⟨hl, by simpa using hln⟩, hη⟩))
        have heffs : ∀ id e', Elem.eff e' ∈ rplaced (η.set Γ.length id) rb → Elem.eff e' ∈
            rplaced η (runion [.eff e] (rremove (.res (.free Γ.length)) rb)) :=
          fun id e' he' => rplaced_sub sub_r _ (eff_mem_rplaced.mpr
            (mem_rremove.mpr ⟨eff_mem_rplaced.mp he', by simp⟩))
        -- The with takes nothing out of E.
        have herrs : ∀ id el, el ∈ rplaced (η.set Γ.length id) rb → el.isErr = true → el ∈
            rplaced η (runion [.eff e] (rremove (.res (.free Γ.length)) rb)) :=
          fun id el h he => rplaced_sub sub_r _ (err_out hcar h he)
        cases hfh : findHandler e hs with
        | some hp =>
          -- A resource provides the effect by name: the identity is that resource.
          obtain ⟨pr, outer⟩ := hp
          cases pr with
          | mark => exact (hstack.not_mark hfh (reserved_false hnres).2).elim
          | masked => exact (hstack.not_masked hfh hnres).elim
          | cell id =>
            dsimp only
            obtain ⟨ct, hct, hcti⟩ := hstack.find_cell hfh
            have hlv : Live s.store id := hslive e id (findHandler_some hfh).1
            have henvb : EnvTy d Δ ((x, .res id) :: env)
                ((x, Ty.res e [.free Γ.length]) :: Γ) (η.set Γ.length id) :=
              .cons (by rw [hxty]; exact .res hct hcti (by simp))
                (henv.reindex hctx fun l hl => by simp [Place.set, Nat.ne_of_lt hl])
            have ihb := ihE hctxb henvb hstore hstack hslive h1
              (fun x' hx' => hI x' (eff_mem_rplaced.mp (heffs id x' (eff_mem_rplaced.mpr hx'))))
              (fun id' hid' => by
                rcases hsplit id id' hid' with rfl | hin
                · exact hlv
                · exact hlive id' hin)
            rw [hty id] at ihb
            exact ihb.mono (herrs id)
        | none =>
          -- The host provides the effect: the identity is a cell of its own, which ends here.
          simp only [bind, Except.bind]
          -- No provider answers the effect here, so the entry does.
          have heM : e ∈ M := (hI e (sub_l _ (by simp))).of_none hfh
          have hcellok : CellOk d M (Δ ++ [⟨e, [], fun l => l, [], none⟩])
              (s.store.push { iface := e, given := some (some e) }) s.store.size
              { iface := e, given := some (some e) } ⟨e, [], fun l => l, [], none⟩ :=
            CellOk.bare (by simp) (fun x' hx' => by cases hx'; exact heM)
          have hst1 : StoreOk d M (Δ ++ [⟨e, [], fun l => l, [], none⟩])
              (s.alloc { iface := e, given := some (some e) }).store s.mem :=
            hstore.push hcellok
          have hct : (Δ ++ [(⟨e, [], fun l => l, [], none⟩ : CellTy)])[s.store.size]?
              = some ⟨e, [], fun l => l, [], none⟩ := by simp [hstore.1]
          have hcnew : (s.alloc { iface := e, given := some (some e) }).store[s.store.size]?
              = some { iface := e, given := some (some e) } := get_push_size
          have henvb : EnvTy d (Δ ++ [⟨e, [], fun l => l, [], none⟩]) ((x, .res s.store.size) :: env)
              ((x, Ty.res e [.free Γ.length]) :: Γ) (η.set Γ.length s.store.size) :=
            .cons (by rw [hxty]; exact .res hct rfl (by simp))
              ((henv.weaken _).reindex hctx fun l hl => by simp [Place.set, Nat.ne_of_lt hl])
          have ihb := ihE hctxb henvb hst1 (hstack.weaken _)
            (fun e' i hm' => (hslive e' i hm').push) h1
            (fun x' hx' =>
              hI x' (eff_mem_rplaced.mp (heffs s.store.size x' (eff_mem_rplaced.mpr hx'))))
            (fun id' hid' => by
              rcases hsplit _ id' hid' with rfl | hin
              · exact ⟨_, hcnew, rfl⟩
              · exact (hlive id' hin).push)
          cases hevb : eval d fuel ((x, .res s.store.size) :: env) hs body
              (s.alloc { iface := e, given := some (some e) }) with
          | error err =>
            rw [hevb] at ihb
            exact ihb.error
          | ok vs =>
            obtain ⟨v, s2⟩ := vs
            rw [hevb] at ihb
            obtain ⟨ext2, evs2, hv, hst2, hfr2, hevs2, hmay2⟩ := ihb
            dsimp only [pure, Except.pure]
            have hsz1 : (s.alloc { iface := e, given := some (some e) }).store.size
                = s.store.size + 1 := by simp [St.alloc]
            have hkept : s2.store[s.store.size]?
                = some { iface := e, given := some (some e) } := by
              rw [hfr2.kept _ (by rw [hsz1]; omega)]
              exact hcnew
            have hst3 : StoreOk d M (Δ ++ [⟨e, [], fun l => l, [], none⟩] ++ ext2)
                (s2.release s.store.size).store (s2.release s.store.size).mem :=
              hst2.release (fun id' h1' h2' => hfr2.released id' (by rw [hsz1]; omega) h2')
            rw [hty] at hv
            have hv' : (∃ o, v = Val.stop o ∧ StopOk d M (Δ ++ [⟨e, [], fun l => l, [], none⟩] ++ ext2)
                (rplaced η
                  (runion [.eff e] (rremove (.res (.free Γ.length)) rb))) (masked hs) o) ∨
                HasTy d (Δ ++ [⟨e, [], fun l => l, [], none⟩] ++ ext2) v (t.placed η) := by
              rcases hv with ⟨o, ho1, ho2⟩ | hv
              · exact .inl ⟨o, ho1, ho2.mono (herrs _)⟩
              · exact .inr hv
            refine ⟨[⟨e, [], fun l => l, [], none⟩] ++ ext2, evs2,
              by simpa [List.append_assoc] using hv',
              by simpa [List.append_assoc] using hst3, ?_, hevs2, ?_⟩
            · exact
                { kept := fun id hid => by
                    show (s2.store.modify s.store.size _)[id]? = _
                    rw [get_modify_ne (by omega), hfr2.kept id (by rw [hsz1]; omega)]
                    exact get_push_lt hid
                  grew := by
                    have := hfr2.grew
                    simp [St.release] at *
                    omega
                  released := fun id hlo hhi => by
                    by_cases hid : id = s.store.size
                    · subst hid
                      refine ⟨{ iface := e, given := some (some e), released := true }, ?_, rfl⟩
                      show (s2.store.modify s.store.size _)[s.store.size]? = _
                      rw [get_modify_eq, hkept]
                      rfl
                    · have hhi' : id < s2.store.size := by simpa [St.release] using hhi
                      obtain ⟨c', hc', hr'⟩ := hfr2.released id (by rw [hsz1]; omega) hhi'
                      refine ⟨c', ?_, hr'⟩
                      show (s2.store.modify s.store.size _)[id]? = _
                      rw [get_modify_ne (Ne.symm hid)]
                      exact hc' }
            · exact hmay2
      | withState x a e body =>
        obtain ⟨te, re, rb, h0, hc, hsub, h1, hm, hcar, rfl⟩ := infer_withState_inv hinfer
        obtain ⟨hau, haw⟩ := content_under hctx hc
        have ih0 := ihE hctx henv hstore hstack hslive h0
          (fun x hx => hI x (sub_l _ hx))
          (fun id hid => hlive id (rplaced_sub sub_l _ hid))
        cases hev0 : eval d fuel env hs e s with
        | error err =>
          rw [hev0] at ih0
          simp only [eval, bind, Except.bind, hev0]
          exact ih0.error
        | ok vs0 =>
          obtain ⟨v0, s0⟩ := vs0
          rw [hev0] at ih0
          obtain ⟨ext0, evs0, hv0, hst0, hfr0, hevs0, hmay0⟩ := ih0
          simp only [eval, bind, Except.bind, hev0]
          rcases hv0 with ⟨o, rfl, ho⟩ | hv0
          · simp only [Val.isStop, ↓reduceIte]
            exact Post.failed hst0 hfr0 hevs0 hmay0 (ho.mono fun _ h _ => rplaced_sub sub_l _ h)
          simp only [hv0.not_failed, Bool.false_eq_true, ↓reduceIte]
          refine Post.rebase hst0 hfr0 hevs0 hmay0 ?_
          -- The state is a cell of its own, and holds a value of its type.
          have hst1 := hst0.state (hv0.subsume (Ty.sub_placed (η := η) hsub))
          have hctxb : CtxOk ((x, Ty.state a [.free Γ.length]) :: Γ) := state_ctx x hctx hau haw
          have henvb := state_env (x := x) (id := s0.store.size)
            (ct := ⟨"State", [], fun l => l, [], some (a.placed η)⟩) hctx (henv.weaken ext0)
            hau (by rw [hst0.size]; simp) rfl
          have hlv : Live (s0.allocState v0).store s0.store.size := ⟨_, get_push_size, rfl⟩
          have hty : t.placed (η.set Γ.length s0.store.size) = t.placed η :=
            Ty.placed_congr fun l hl => by
              have hne : l ≠ Γ.length := by
                intro e'
                rw [e', hm] at hl
                cases hl
              simp [Place.set, hne]
          have ihb := ihE hctxb henvb hst1 ((hstack.weaken ext0).weaken _)
            (fun e' i hm' => ((hslive.frame hfr0) e' i hm').push) h1
            (fun x' hx' => hI x' (sub_r _ (mem_rremove.mpr ⟨hx', by simp⟩)))
            (fun id' hid' => by
              obtain ⟨l, hl, hη⟩ := free_mem_rplaced.mp hid'
              by_cases hln : l = Γ.length
              · subst hln
                simp [Place.set] at hη
                rw [← hη]
                exact hlv
              · simp [Place.set, hln] at hη
                exact ((hlive id' (rplaced_sub sub_r _ (free_mem_rplaced.mpr
                  ⟨l, mem_rremove.mpr ⟨hl, by simpa using hln⟩, hη⟩))).frame hfr0).push)
          rw [hty] at ihb
          have ihb' := ihb.mono (ρ := rplaced η (runion re (rremove (.res (.free Γ.length)) rb)))
            fun _ h he => rplaced_sub sub_r _ (err_out hcar h he)
          cases hevb : eval d fuel ((x, .res s0.store.size) :: env) hs body (s0.allocState v0) with
          | error err =>
            rw [hevb] at ihb'
            exact Post.ended (s1 := s0.allocState v0) hst0.size rfl rfl ihb'
          | ok vs =>
            rw [hevb] at ihb'
            exact Post.ended (s1 := s0.allocState v0) hst0.size rfl rfl ihb'
      | stGet recv =>
        obtain ⟨set, rr, h0, rfl⟩ := infer_stGet_inv hinfer
        have ih0 := ihE hctx henv hstore hstack hslive h0
          (fun x hx => hI x (sub_l _ hx))
          (fun id hid => hlive id (rplaced_sub sub_l _ hid))
        cases hev0 : eval d fuel env hs recv s with
        | error err =>
          rw [hev0] at ih0
          simp only [eval, bind, Except.bind, hev0]
          exact ih0.error
        | ok vs0 =>
          obtain ⟨vr, s0⟩ := vs0
          rw [hev0] at ih0
          obtain ⟨ext0, evs0, hvr, hst0, hfr0, hevs0, hmay0⟩ := ih0
          simp only [eval, bind, Except.bind, hev0]
          rcases hvr with ⟨o, rfl, ho⟩ | hvr
          · simp only [Val.isStop, ↓reduceIte]
            exact Post.failed hst0 hfr0 hevs0 hmay0 (ho.mono fun _ h _ => rplaced_sub sub_l _ h)
          simp only [hvr.not_failed, Bool.false_eq_true, ↓reduceIte]
          refine Post.rebase hst0 hfr0 hevs0 hmay0 ?_
          simp only [Ty.placed] at hvr
          obtain ⟨id, ct, rfl, hct, hcc, hmem⟩ := hvr.state_inv
          obtain ⟨v, hv, hvt⟩ := stateOf_ok hst0 hct hcc
            ((hlive id (rplaced_sub sub_r _ (res_set_mem_rplaced hmem))).frame hfr0) "get"
          simp only [hv, pure, Except.pure]
          exact Post.val hst0 hvt
      | stSet recv arg =>
        obtain ⟨a, set, rr, ta, ra, h0, h1, hsub, rfl, rfl⟩ := infer_stSet_inv hinfer
        have ih0 := ihE hctx henv hstore hstack hslive h0
          (fun x hx => hI x ((fun el h => sub_l _ (sub_l _ h)) _ hx))
          (fun id hid => hlive id (rplaced_sub (fun el h => sub_l _ (sub_l _ h)) _ hid))
        cases hev0 : eval d fuel env hs recv s with
        | error err =>
          rw [hev0] at ih0
          simp only [eval, bind, Except.bind, hev0]
          exact ih0.error
        | ok vs0 =>
          obtain ⟨vr, s0⟩ := vs0
          rw [hev0] at ih0
          obtain ⟨ext0, evs0, hvr, hst0, hfr0, hevs0, hmay0⟩ := ih0
          simp only [eval, bind, Except.bind, hev0]
          rcases hvr with ⟨o, rfl, ho⟩ | hvr
          · simp only [Val.isStop, ↓reduceIte]
            exact Post.failed hst0 hfr0 hevs0 hmay0
              (ho.mono fun _ h _ => rplaced_sub (fun el h => sub_l _ (sub_l _ h)) _ h)
          simp only [hvr.not_failed, Bool.false_eq_true, ↓reduceIte]
          refine Post.rebase hst0 hfr0 hevs0 hmay0 ?_
          have ih1 := ihE hctx (henv.weaken ext0) hst0 (hstack.weaken ext0) (hslive.frame hfr0) h1
            (fun x hx => hI x ((fun el h => sub_l _ (sub_r _ h)) _ hx))
            (fun id hid => (hlive id (rplaced_sub (fun el h => sub_l _ (sub_r _ h)) _ hid)).frame hfr0)
          cases hev1 : eval d fuel env hs arg s0 with
          | error err =>
            rw [hev1] at ih1
            exact ih1.error
          | ok vs1 =>
            obtain ⟨va, s1⟩ := vs1
            rw [hev1] at ih1
            obtain ⟨ext1, evs1, hva, hst1, hfr1, hevs1, hmay1⟩ := ih1
            rcases hva with ⟨o, rfl, ho⟩ | hva
            · simp only [Val.isStop, ↓reduceIte]
              exact Post.failed hst1 hfr1 hevs1 hmay1
                (ho.mono fun _ h _ => rplaced_sub (fun el h => sub_l _ (sub_r _ h)) _ h)
            simp only [hva.not_failed, Bool.false_eq_true, ↓reduceIte]
            refine Post.rebase hst1 hfr1 hevs1 hmay1 ?_
            have hvr' := hvr.weaken ext1
            simp only [Ty.placed] at hvr'
            obtain ⟨id, ct, rfl, hct, hcc, hmem⟩ := hvr'.state_inv
            obtain ⟨v, hv, _⟩ := stateOf_ok hst1 hct hcc
              (((hlive id (rplaced_sub sub_r _ (res_set_mem_rplaced hmem))).frame hfr0).frame hfr1)
              "set"
            simp only [hv, pure, Except.pure]
            -- What is put in the state has the type of its content.
            have hst2 := hst1.put hct hcc (hva.subsume (Ty.sub_placed (η := η) hsub))
            exact ⟨[], [], .inr .unit, by simpa using hst2, Frame.refl _,
              (List.append_nil _).symm, by simp⟩
      | withRes x acq arg body =>
        -- What the checker accepted, for either form of the with.
        obtain ⟨ta, ra, iface, racq, rb, rout, h0, hacq, hr, hform⟩ :
            ∃ ta ra iface racq rb rout, infer d Γ arg = .ok (ta, ra) ∧
              acquired d Γ acq ta = .ok (iface, racq) ∧ r = runion (runion ra racq) rout ∧
              (match x with
                | some x => infer d ((x, .res iface [.free Γ.length]) :: Γ) body = .ok (t, rb) ∧
                    t.mentions (.free Γ.length) = false ∧ rcarries (.free Γ.length) rb = false ∧
                    rout = rremove (.res (.free Γ.length)) rb
                | none => infer d Γ body = .ok (t, rb) ∧ rout = rremove (.eff iface) rb) := by
          cases x with
          | some x =>
            obtain ⟨ta, ra, iface, racq, rb, h0, hacq, h1, hm, hcar, hr⟩ := infer_withRes_inv hinfer
            exact ⟨ta, ra, iface, racq, rb, _, h0, hacq, hr, h1, hm, hcar, rfl⟩
          | none =>
            obtain ⟨ta, ra, iface, racq, rb, h0, hacq, h1, hr⟩ := infer_withRes_none_inv hinfer
            exact ⟨ta, ra, iface, racq, rb, _, h0, hacq, hr, h1, rfl⟩
        subst hr
        have ih0 := ihE hctx henv hstore hstack hslive h0
          (fun x hx => hI x ((fun el h => sub_l _ (sub_l _ h)) _ hx))
          (fun id hid => hlive id (rplaced_sub (fun el h => sub_l _ (sub_l _ h)) _ hid))
        cases hev0 : eval d fuel env hs arg s with
        | error err =>
          rw [hev0] at ih0
          simp only [eval, bind, Except.bind, hev0]
          exact ih0.error
        | ok vs0 =>
          obtain ⟨va, s0⟩ := vs0
          rw [hev0] at ih0
          obtain ⟨ext0, evs0, hva, hst0, hfr0, hevs0, hmay0⟩ := ih0
          simp only [eval, bind, Except.bind, hev0]
          rcases hva with ⟨o, rfl, ho⟩ | hva
          · simp only [Val.isStop, ↓reduceIte]
            exact Post.failed hst0 hfr0 hevs0
              hmay0
              (ho.mono fun _ h _ => rplaced_sub (fun el h => sub_l _ (sub_l _ h)) _ h)
          simp only [hva.not_failed, Bool.false_eq_true, ↓reduceIte]
          refine Post.rebase hst0 hfr0 hevs0 hmay0 ?_
          have hstack0 := hstack.weaken ext0
          have hslive0 : StackLive s0.store hs := hslive.frame hfr0
          have hRacq : ∀ el, el ∈ rplaced η racq →
              el ∈ rplaced η (runion (runion ra racq) rout) :=
            rplaced_sub (fun el h => sub_l _ (sub_r _ h))
          have hRout : ∀ el, el ∈ rplaced η rout →
              el ∈ rplaced η (runion (runion ra racq) rout) :=
            rplaced_sub sub_r
          have hlive0 : ∀ id, Elem.res (.free id) ∈ rplaced η (runion (runion ra racq) rout) →
              Live s0.store id :=
            fun id hid => (hlive id hid).frame hfr0
          -- Acquiring.
          have ihO' := ihO (henv.weaken ext0) hacq hva hst0 hstack0 hslive0
            (fun x' hx' => hI x' (eff_mem_rplaced.mp (hRacq _ (eff_mem_rplaced.mpr hx'))))
            (fun id hid => hlive0 id (hRacq _ hid))
          cases hop : openRes d fuel hs env acq va s0 with
          | error err =>
            rw [hop] at ihO'
            exact ihO'
          | ok r1 =>
            obtain ⟨oid, fins, s1⟩ := r1
            rw [hop] at ihO'
            obtain ⟨ext1, evs1, hst1, hp1, hevs1, hmay1, hmain1, hstop1⟩ := ihO'
            have hstack1 : StackOk d (Δ ++ ext0 ++ ext1) hs := hstack0.weaken ext1
            -- What could be used before the acquiring still can.
            have holdlive : ∀ i, Live s0.store i → Live s1.store i := by
              intro i hl
              have hi := hl.lt
              obtain ⟨c', hc', hr'⟩ := hl
              exact ⟨c', by rw [hp1.kept i hi, hc'], hr'⟩
            have hslive1 : StackLive s1.store hs := fun e i hm => holdlive i (hslive0 e i hm)
            rcases oid with o | id
            · -- The dyn handler ended before its `provide`: what it had acquired is released.
              dsimp only
              have ihF' := ihF (σ0 := s0.store) (ids := fins) hst1 hp1
              cases hfin : finish d fuel fins s1 with
              | error err =>
                rw [hfin] at ihF'
                exact Cut.rebase hevs1 hmay1 ihF'
              | ok r3 =>
                obtain ⟨b3, s3⟩ := r3
                rw [hfin] at ihF'
                obtain ⟨ext3, evs3, hst3, hfr3, hevs3, hmay3⟩ := ihF'
                refine ⟨ext1 ++ ext3, evs1 ++ evs3, .inl ⟨_, rfl, ?_⟩,
                  by simpa [List.append_assoc] using hst3, hfr3, ?_, ?_⟩
                · -- It ends as the dyn handler did, with an error of its init, or with the
                  -- defect of a release.
                  cases b3 with
                  | true => exact (trivial : StopOk _ _ _ _ _ .defect)
                  | false =>
                    simpa [List.append_assoc] using
                      ((hstop1 o rfl).mono fun _ h _ => hRacq _ h).weaken ext3
                · rw [hevs3, hevs1]
                  simp [List.append_assoc]
                · intro ev hmem
                  rcases List.mem_append.mp hmem with h | h
                  · exact hmay1 ev h
                  · exact hmay3 ev h
            obtain ⟨ct, hct, hcti⟩ := hmain1 id rfl
            obtain ⟨hloid, c, hc, hrel⟩ := hp1.live id (by simp)
            have hcok := hst1.2 id c ct hc hct
            have hifc : c.iface = iface := hcok.iface.trans hcti
            simp only [hc, hifc]
            have hnewlive : Live s1.store id := ⟨c, hc, hrel⟩
            -- The body, for either form of the with.
            have key : ∃ τb ρb,
                Post d M (Δ ++ ext0 ++ ext1) s1 τb ρb (masked hs)
                  (eval d fuel (bindEnv x id env) (bindStack x iface id hs) body s1) ∧
                (∀ ext v, HasTy d (Δ ++ ext0 ++ ext1 ++ ext) v τb →
                  HasTy d (Δ ++ ext0 ++ ext1 ++ ext) v (t.placed η)) ∧
                (∀ el, el ∈ ρb → el.isErr = true →
                  el ∈ rplaced η (runion (runion ra racq) rout)) := by
              cases x with
              | some x =>
                obtain ⟨h1, hm, hcar, rfl⟩ := hform
                simp only [bindEnv, bindStack]
                have hctxb : CtxOk ((x, Ty.res iface [.free Γ.length]) :: Γ) :=
                  .cons (by intro l hl; simp at hl; omega) (by intro j hj; simp at hj) hctx
                have henvb : EnvTy d (Δ ++ ext0 ++ ext1) ((x, .res id) :: env)
                    ((x, Ty.res iface [.free Γ.length]) :: Γ) (η.set Γ.length id) :=
                  .cons (by
                      have : (Ty.res iface [.free Γ.length]).placed (η.set Γ.length id)
                          = .res iface [.free id] := by
                        simp [Ty.placed, Reg.placed, Place.set]
                      rw [this]
                      exact .res hct hcti (by simp))
                    (((henv.weaken ext0).weaken ext1).reindex hctx fun l hl => by
                      simp [Place.set, Nat.ne_of_lt hl])
                have hsplit : ∀ id', Elem.res (.free id') ∈ rplaced (η.set Γ.length id) rb →
                    id' = id ∨ Elem.res (.free id') ∈
                      rplaced η (runion (runion ra racq) (rremove (.res (.free Γ.length)) rb)) := by
                  intro id' hid'
                  obtain ⟨l, hl, hη⟩ := free_mem_rplaced.mp hid'
                  by_cases hln : l = Γ.length
                  · subst hln
                    simp [Place.set] at hη
                    exact .inl hη.symm
                  · simp [Place.set, hln] at hη
                    exact .inr (hRout _ (free_mem_rplaced.mpr
                      ⟨l, mem_rremove.mpr ⟨hl, by simpa using hln⟩, hη⟩))
                have ihb := ihE hctxb henvb hst1 hstack1 hslive1 h1
                  (fun x' hx' => hI x' (eff_mem_rplaced.mp (hRout _ (eff_mem_rplaced.mpr
                    (mem_rremove.mpr ⟨hx', by simp⟩)))))
                  (fun id' hid' => by
                    rcases hsplit id' hid' with rfl | hin
                    · exact hnewlive
                    · exact holdlive id' (hlive0 id' hin))
                refine ⟨_, _, ihb, ?_, fun _ h he => hRout _ (err_out hcar h he)⟩
                intro ext v hv
                have hvty : t.placed (η.set Γ.length id) = t.placed η :=
                  Ty.placed_congr fun l hl => by
                    have hne : l ≠ Γ.length := by
                      intro e
                      rw [e, hm] at hl
                      cases hl
                    simp [Place.set, hne]
                rw [hvty] at hv
                exact hv
              | none =>
                obtain ⟨h1, rfl⟩ := hform
                simp only [bindEnv, bindStack]
                have hres : ∀ id', Elem.res (.free id') ∈ rplaced η rb → Elem.res (.free id') ∈
                    rplaced η (runion (runion ra racq) (rremove (.eff iface) rb)) := by
                  intro id' hid'
                  obtain ⟨l, hl, hη⟩ := free_mem_rplaced.mp hid'
                  exact hRout _ (free_mem_rplaced.mpr ⟨l, mem_rremove.mpr ⟨hl, by simp⟩, hη⟩)
                have ihb := ihE hctx ((henv.weaken ext0).weaken ext1) hst1
                  (hstack1.push_cell hct hcti (acquired_plain hd hacq)) (hslive1.push_cell hnewlive) h1
                  (fun x' hx' => by
                    by_cases hxe : x' = iface
                    · exact .inl ⟨.cell id, by simp [hxe]⟩
                    · exact (hI x' (eff_mem_rplaced.mp (hRout _ (eff_mem_rplaced.mpr
                        (mem_rremove.mpr ⟨hx', by simpa using hxe⟩))))).cons _)
                  (fun id' hid' => holdlive id' (hlive0 id' (hres id' hid')))
                exact ⟨_, _, ihb.remask (by rw [masked_cons_cell]; exact fun h => h),
                  fun _ _ hv => hv, fun _ h he => hRout _ (err_keep rfl h he)⟩
            obtain ⟨τb, ρb, ihb, hty, herrb⟩ := key
            cases hevb : eval d fuel (bindEnv x id env) (bindStack x iface id hs) body s1 with
            | error err =>
              rw [hevb] at ihb
              exact Cut.rebase hevs1 hmay1 ihb.error
            | ok vsb =>
              obtain ⟨v, s2⟩ := vsb
              rw [hevb] at ihb
              obtain ⟨ext2, evs2, hv, hst2, hfr2, hevs2, hmay2⟩ := ihb
              dsimp only
              have hv' : (∃ o, v = Val.stop o ∧
                    StopOk d M (Δ ++ ext0 ++ ext1 ++ ext2) (rplaced η (runion (runion ra racq) rout))
                      (masked hs) o) ∨
                  HasTy d (Δ ++ ext0 ++ ext1 ++ ext2) v (t.placed η) := by
                rcases hv with ⟨o, ho1, ho2⟩ | hv
                · exact .inl ⟨o, ho1, ho2.mono herrb⟩
                · exact .inr (hty ext2 v hv)
              -- Releasing.
              have ihF' := ihF (σ0 := s0.store) (ids := id :: fins) hst2 (hp1.frame hfr2)
              cases hfin : finish d fuel (id :: fins) s2 with
              | error err =>
                rw [hfin] at ihF'
                exact Cut.rebase hevs1 hmay1 (Cut.rebase hevs2 hmay2 ihF')
              | ok r3 =>
                obtain ⟨b3, s3⟩ := r3
                rw [hfin] at ihF'
                obtain ⟨ext3, evs3, hst3, hfr3, hevs3, hmay3⟩ := ihF'
                refine ⟨ext1 ++ ext2 ++ ext3, evs1 ++ evs2 ++ evs3,
                  (by
                    cases b3 with
                    | true => exact .inl ⟨_, rfl, trivial⟩
                    | false =>
                      exact hv'.imp
                        (fun ⟨o, h1, h2⟩ => ⟨o, h1, by
                          simpa [List.append_assoc] using h2.weaken ext3⟩)
                        (fun h => by simpa [List.append_assoc] using h.weaken ext3)),
                  by simpa [List.append_assoc] using hst3, hfr3, ?_, ?_⟩
                · rw [hevs3, hevs2, hevs1]
                  simp [List.append_assoc]
                · intro ev hmem
                  rcases List.mem_append.mp hmem with h | h
                  · rcases List.mem_append.mp h with h | h
                    · exact hmay1 ev h
                    · exact hmay2 ev h
                  · exact hmay3 ev h
    -- Running the body of a dyn handler up to its `provide`.
    · intro Δ env Γ η hs inner iface allowed body s hok hctx henv hstore hstack hslive hbstack
        hbslive hinner hnames hhave hal
      have hscope : ∀ l, Elem.res (.free l) ∈ allowed → l < Γ.length :=
        fun l hl => hnames l (rnames_iff.mpr (.inl hl))
      -- What code of the body uses, when the body may use it, lives.
      have hsubgood : ∀ {r : RSet}, (∀ el, el ∈ rplaced η r → el ∈ rplaced η allowed) →
          ∀ id, Elem.res (.free id) ∈ rplaced η r → Live s.store id := by
        intro r hr id hid
        obtain ⟨l, hl, hη⟩ := free_mem_rplaced.mp (hr _ hid)
        rw [← hη]
        exact hal l hl
      cases body with
      | provide ops fin opens =>
        simp only [setup, pure, Except.pure]
        -- The resource keeps what was provided where its `provide` was reached: what its dyn
        -- handler provided around the `provide`, and what was provided around the with.
        have hcellok : CellOk d M (Δ ++ [⟨iface, Γ, η, allowed, none⟩])
            (s.store.push { iface := iface, impl := some ⟨ops, fin, opens⟩, env := env, inner := inner, base := hs })
            s.store.size
            { iface := iface, impl := some ⟨ops, fin, opens⟩, env := env, inner := inner, base := hs }
            ⟨iface, Γ, η, allowed, none⟩ :=
          { iface := rfl, ctx := hctx, env := henv.weaken _,
            impl := fun ri' hri => (by cases hri; exact hok),
            scope := hscope,
            older := fun l hl => (hal l hl).lt,
            live := fun _ l hl => (hal l hl).push,
            notGiven := fun h => (by cases h),
            host := fun e h => (by cases h),
            innerDep := hinner,
            innerOk := (hstack.weaken _).left,
            baseOk := hbstack.weaken _,
            baseOlder := fun x j hm => (hbslive x j hm).lt,
            baseLive := fun _ => hbslive.push,
            needs := hhave,
            cbOk := fun _ _ _ _ h => (by cases h) }
        have hstp := hstore.push hcellok
        refine ⟨[⟨iface, Γ, η, allowed, none⟩], [], hstp, ?_, by simp [St.alloc], by simp,
          fun _ h => (by
            cases h
            exact ⟨⟨iface, Γ, η, allowed, none⟩, by simp [hstore.1], rfl⟩), fun _ h => (by cases h)⟩
        exact
          { kept := fun id hid => get_push_lt hid
            grew := by simp [St.alloc]
            rest := fun id hlo hhi => by
              have : id = s.store.size := by
                simp [St.alloc] at hhi
                omega
              exact .inl (by simp [this])
            live := fun id hm => by
              simp at hm
              subst hm
              exact ⟨Nat.le_refl _, _, get_push_size, rfl⟩
            sorted := by simp }
      | let_ x e rest =>
        obtain ⟨t, r, he, hr, hrest⟩ := SetupOk.let_iff.mp hok
        have hsubr : ∀ el, el ∈ rplaced η r → el ∈ rplaced η allowed :=
          rplaced_sub (rsubset_iff.mp hr)
        have ih1 := ihE hctx henv hstore hstack hslive he
          (fun x' hx' => hhave x' (rsubset_iff.mp hr _ hx')) (hsubgood hsubr)
        cases hev : eval d fuel env (inner ++ hs) e s with
        | error err =>
          rw [hev] at ih1
          simp only [setup, bind, Except.bind, hev]
          exact ih1
        | ok vs =>
          obtain ⟨v1, s1⟩ := vs
          rw [hev] at ih1
          obtain ⟨ext1, evs1, hv1, hst1, hfr1, hev1, hmay1⟩ := ih1
          simp only [setup, bind, Except.bind, hev]
          rcases hv1 with ⟨o, rfl, ho⟩ | hv1
          · simp only [Val.stopOf]
            exact PostOpen.failed hst1 hfr1 hev1 hmay1 ((ho.mono fun _ h _ => hsubr _ h).remask masked_app)
          simp only [hv1.stopOf]
          have hty1 := infer_under hd hctx he
          have hctx' : CtxOk ((x, t) :: Γ) :=
            .cons (Ty.under_mono hty1.1 (Nat.le_succ _)) hty1.2.1 hctx
          have ih2 := ihS hrest hctx' (.cons hv1 (henv.weaken ext1)) hst1 (hstack.weaken ext1)
            (hslive.frame hfr1) (hbstack.weaken ext1) (hbslive.frame hfr1) hinner
            (fun l hl => Nat.lt_succ_of_lt (hnames l hl))
            hhave
            (fun l hl => (hal l hl).frame hfr1)
          exact PostOpen.rebase hst1 hfr1 hev1 hmay1 ih2
      | withRes x acq arg rest =>
        obtain ⟨ta, ra, ifc, racq, harg, hra, hacq, hracq, hrest⟩ := SetupOk.withRes_iff.mp hok
        have hsubra : ∀ el, el ∈ rplaced η ra → el ∈ rplaced η allowed :=
          rplaced_sub (rsubset_iff.mp hra)
        have hsubq : ∀ el, el ∈ rplaced η racq → el ∈ rplaced η allowed :=
          rplaced_sub (rsubset_iff.mp hracq)
        have ih1 := ihE hctx henv hstore hstack hslive harg
          (fun x' hx' => hhave x' (rsubset_iff.mp hra _ hx')) (hsubgood hsubra)
        cases hev : eval d fuel env (inner ++ hs) arg s with
        | error err =>
          rw [hev] at ih1
          simp only [setup, bind, Except.bind, hev]
          exact ih1
        | ok vs =>
          obtain ⟨va, s1⟩ := vs
          rw [hev] at ih1
          obtain ⟨ext1, evs1, hva, hst1, hfr1, hev1, hmay1⟩ := ih1
          simp only [setup, bind, Except.bind, hev]
          rcases hva with ⟨o, rfl, ho⟩ | hva
          · simp only [Val.stopOf]
            exact PostOpen.failed hst1 hfr1 hev1 hmay1 ((ho.mono fun _ h _ => hsubra _ h).remask masked_app)
          simp only [hva.stopOf]
          refine PostOpen.rebase hst1 hfr1 hev1 hmay1 ?_
          have hal1 : ∀ l, Elem.res (.free l) ∈ allowed → Live s1.store (η l) :=
            fun l hl => (hal l hl).frame hfr1
          have hstack1 := hstack.weaken ext1
          have hslive1 : StackLive s1.store (inner ++ hs) := hslive.frame hfr1
          -- The with acquires where the body runs: under what the body provided, too.
          have ihO' := ihO (henv.weaken ext1) hacq hva hst1 hstack1 hslive1
            (fun x' hx' => hhave x' (rsubset_iff.mp hracq _ hx'))
            (fun id hid => by
              obtain ⟨l, hl, hη⟩ := free_mem_rplaced.mp (hsubq _ hid)
              rw [← hη]
              exact hal1 l hl)
          cases hop : openRes d fuel (inner ++ hs) env acq va s1 with
          | error err =>
            rw [hop] at ihO'
            exact ihO'
          | ok r2 =>
            obtain ⟨oin, finsIn, s2⟩ := r2
            rw [hop] at ihO'
            rcases oin with oIn | idin
            · -- The inner dyn handler ended before its `provide`: so does this one, in the same
              -- way, and what was acquired is left to release.
              dsimp only
              exact ihO'.none_iface (fun _ h _ => hsubq _ h) masked_app
            obtain ⟨ext2, evs2, hst2, hp2, hevs2, hmay2, hmain2, _⟩ := ihO'
            obtain ⟨ctin, hctin, hctini⟩ := hmain2 idin rfl
            dsimp only
            obtain ⟨_, cin, hcin, hrelin⟩ := hp2.live idin (by simp)
            have holdlive : ∀ (i : Nat), Live s1.store i → Live s2.store i := by
              intro i hl
              have hi := hl.lt
              obtain ⟨c', hc', hr'⟩ := hl
              exact ⟨c', by rw [hp2.kept i hi, hc'], hr'⟩
            have hctx' : CtxOk ((x, Ty.res ifc [.free Γ.length]) :: Γ) :=
              .cons (by intro l hl; simp at hl; omega) (by intro j hj; simp at hj) hctx
            have henv' : EnvTy d (Δ ++ ext1 ++ ext2) ((x, .res idin) :: env)
                ((x, Ty.res ifc [.free Γ.length]) :: Γ) (η.set Γ.length idin) :=
              .cons (by
                  have : (Ty.res ifc [.free Γ.length]).placed (η.set Γ.length idin)
                      = .res ifc [.free idin] := by
                    simp [Ty.placed, Reg.placed, Place.set]
                  rw [this]
                  exact .res hctin hctini (by simp))
                (((henv.weaken ext1).weaken ext2).reindex hctx fun l hl => by
                  simp [Place.set, Nat.ne_of_lt hl])
            have hal2 : ∀ l, Elem.res (.free l) ∈ allowed ++ [Elem.res (.free Γ.length)] →
                Live s2.store ((η.set Γ.length idin) l) := by
              intro l hl
              by_cases hln : l = Γ.length
              · subst hln
                simp only [Place.set, ite_true]
                exact ⟨cin, hcin, hrelin⟩
              · have hl' : Elem.res (.free l) ∈ allowed := by
                  rcases List.mem_append.mp hl with hl | hl
                  · exact hl
                  · simp at hl
                    exact absurd hl hln
                simp only [Place.set, hln, ite_false]
                exact holdlive _ (hal1 l hl')
            have hslive2 : StackLive s2.store (inner ++ hs) :=
              fun e i hm => holdlive i (hslive1 e i hm)
            have hbslive2 : StackLive s2.store hs :=
              fun e i hm => holdlive i (hbslive.frame hfr1 e i hm)
            have ihS' := ihS hrest hctx' henv' hst2 (hstack1.weaken ext2) hslive2
              ((hbstack.weaken ext1).weaken ext2) hbslive2
              (fun x' j hm => by
                obtain ⟨l, hl, hη⟩ := hinner x' j hm
                exact ⟨l, List.mem_append.mpr (.inl hl), by
                  simp [Place.set, Nat.ne_of_lt (hscope l hl), hη]⟩)
              (names_push hnames)
              (fun x' hx' => by
                rcases List.mem_append.mp hx' with h | h
                · exact hhave x' h
                · simp at h)
              hal2
            cases hset : setup d fuel hs inner iface ((x, .res idin) :: env) rest s2 with
            | error err =>
              rw [hset] at ihS'
              exact Cut.rebase hevs2 hmay2 ihS'
            | ok r3 =>
              obtain ⟨o, fins, s3⟩ := r3
              rw [hset] at ihS'
              obtain ⟨ext3, evs3, hst3, hp3, hevs3, hmay3, hct3, hstop3⟩ := ihS'
              refine ⟨ext2 ++ ext3, evs2 ++ evs3, by simpa [List.append_assoc] using hst3,
                by simpa [List.append_assoc] using hp2.append hp3,
                by simp [hevs3, hevs2, List.append_assoc], ?_,
                by simpa [List.append_assoc] using hct3,
                fun o' ho' => by
                simpa [List.append_assoc] using (hstop3 o' ho').mono
                  (fun _ h he => err_drop rfl (set_below hnames) h he)⟩
              intro ev hmem
              rcases List.mem_append.mp hmem with h | h
              · exact hmay2 ev h
              · exact hmay3 ev h
      | branch c a b =>
        obtain ⟨r, hc, hr, ha, hb⟩ := SetupOk.branch_iff.mp hok
        have hsubr : ∀ el, el ∈ rplaced η r → el ∈ rplaced η allowed :=
          rplaced_sub (rsubset_iff.mp hr)
        have ih1 := ihE hctx henv hstore hstack hslive hc
          (fun x' hx' => hhave x' (rsubset_iff.mp hr _ hx')) (hsubgood hsubr)
        cases hev : eval d fuel env (inner ++ hs) c s with
        | error err =>
          rw [hev] at ih1
          simp only [setup, bind, Except.bind, hev]
          exact ih1
        | ok vs =>
          obtain ⟨v1, s1⟩ := vs
          rw [hev] at ih1
          obtain ⟨ext1, evs1, hv1, hst1, hfr1, hev1, hmay1⟩ := ih1
          simp only [setup, bind, Except.bind, hev]
          rcases hv1 with ⟨o, rfl, ho⟩ | hv1
          · dsimp only
            exact PostOpen.failed hst1 hfr1 hev1 hmay1 ((ho.mono fun _ h _ => hsubr _ h).remask masked_app)
          simp only [Ty.placed] at hv1
          obtain ⟨n, rfl⟩ := hv1.int_inv
          dsimp only
          refine PostOpen.rebase hst1 hfr1 hev1 hmay1 ?_
          have hal1 : ∀ l, Elem.res (.free l) ∈ allowed → Live s1.store (η l) :=
            fun l hl => (hal l hl).frame hfr1
          -- The branch that is taken ends with its own `provide`.
          split
          · exact ihS ha hctx (henv.weaken ext1) hst1 (hstack.weaken ext1)
              (hslive.frame hfr1) (hbstack.weaken ext1) (hbslive.frame hfr1) hinner hnames hhave
              hal1
          · exact ihS hb hctx (henv.weaken ext1) hst1 (hstack.weaken ext1)
              (hslive.frame hfr1) (hbstack.weaken ext1) (hbslive.frame hfr1) hinner hnames hhave
              hal1
      | withBy e x rest =>
        -- The resource that `x` holds answers `e` by name for everything inside: it goes in
        -- front of what the body provides, and the resource provided keeps it.
        obtain ⟨set, hx, hplain, hsub, hrest⟩ := SetupOk.withBy_iff.mp hok
        obtain ⟨v, hv, hvt⟩ := henv.lookup hx
        simp only [Ty.placed] at hvt
        obtain ⟨id0, ct0, rfl, hct0, hcti0, hmem⟩ := hvt.res_inv
        obtain ⟨g', hg', hgp⟩ := List.mem_map.mp hmem
        have hid0 : Elem.res (.free id0) ∈ rplaced η allowed :=
          res_mem_rplaced.mpr
            ⟨g', rsubset_iff.mp hsub _ (List.mem_map.mpr ⟨g', hg', rfl⟩), hgp⟩
        obtain ⟨l0, hl0, hη0⟩ := free_mem_rplaced.mp hid0
        have hgood0 : Live s.store id0 := by
          rw [← hη0]
          exact hal l0 hl0
        simp only [setup, hv]
        have ih := ihS (inner := (e, .cell id0) :: inner) hrest hctx henv hstore
          (hstack.push_cell hct0 hcti0 hplain) (hslive.push_cell hgood0) hbstack hbslive
          (fun x' j hm => by
            rcases List.mem_cons.mp hm with h | h
            · cases h
              exact ⟨l0, List.mem_append.mpr (.inl hl0), hη0⟩
            · obtain ⟨l, hl, hη⟩ := hinner x' j h
              exact ⟨l, List.mem_append.mpr (.inl hl), hη⟩)
          (fun l hl => by
            rcases rnames_append.mp hl with h | h
            · exact hnames l h
            · simp [rnames] at h)
          (fun x' hx' => by
            rcases List.mem_append.mp hx' with h | h
            · exact (hhave x' h).cons _
            · simp at h
              subst h
              exact .inl ⟨.cell id0, by simp⟩)
          (fun l hl => by
            rcases List.mem_append.mp hl with h | h
            · exact hal l h
            · simp at h)
        exact ih.mono (fun _ h he => err_drop rfl (fun _ _ => rfl) h he)
      | fail tag =>
        -- The error is one that the dyn handler declares.
        rw [SetupOk] at hok
        simp only [setup, pure, Except.pure]
        exact PostOpen.failed (ext := []) (evs := []) (by simpa using hstore) (Frame.refl _)
          (by simp) (by simp) (show StopOk _ _ _ _ _ (.err tag .unit) from
            ⟨err_mem_rplaced.mpr hok.2, by simp [Decls.errTy, hok.1, Ty.withSet, HasTy.unit]⟩)
      | panic =>
        simp only [setup, pure, Except.pure]
        exact PostOpen.failed (ext := []) (evs := []) (by simpa using hstore) (Frame.refl _)
          (by simp) (by simp) (show StopOk _ _ _ _ _ .defect from trivial)
      | withState x a e rest =>
        obtain ⟨t, r, he, hr, hc, hsub, hrest⟩ := SetupOk.withState_iff.mp hok
        obtain ⟨hau, haw⟩ := content_under hctx hc
        have hsubr : ∀ el, el ∈ rplaced η r → el ∈ rplaced η allowed :=
          rplaced_sub (rsubset_iff.mp hr)
        have ih1 := ihE hctx henv hstore hstack hslive he
          (fun x' hx' => hhave x' (rsubset_iff.mp hr _ hx')) (hsubgood hsubr)
        cases hev : eval d fuel env (inner ++ hs) e s with
        | error err =>
          rw [hev] at ih1
          simp only [setup, bind, Except.bind, hev]
          exact ih1
        | ok vs =>
          obtain ⟨v1, s1⟩ := vs
          rw [hev] at ih1
          obtain ⟨ext1, evs1, hv1, hst1, hfr1, hev1, hmay1⟩ := ih1
          simp only [setup, bind, Except.bind, hev]
          rcases hv1 with ⟨o, rfl, ho⟩ | hv1
          · simp only [Val.stopOf]
            exact PostOpen.failed hst1 hfr1 hev1 hmay1
              ((ho.mono fun _ h _ => hsubr _ h).remask masked_app)
          simp only [hv1.stopOf]
          refine PostOpen.rebase hst1 hfr1 hev1 hmay1 ?_
          have hal1 : ∀ l, Elem.res (.free l) ∈ allowed → Live s1.store (η l) :=
            fun l hl => (hal l hl).frame hfr1
          have hst2 := hst1.state (hv1.subsume (Ty.sub_placed (η := η) hsub))
          have hcnew : (s1.allocState v1).store[s1.store.size]? = some { iface := "State" } :=
            get_push_size
          have ih := ihS hrest (state_ctx x hctx hau haw)
            (state_env (x := x) (id := s1.store.size)
              (ct := ⟨"State", [], fun l => l, [], some (a.placed η)⟩) hctx (henv.weaken ext1)
              hau (by rw [hst1.size]; simp) rfl) hst2
            ((hstack.weaken ext1).weaken _)
            (fun e' i hm' => ((hslive.frame hfr1) e' i hm').push)
            ((hbstack.weaken ext1).weaken _)
            (fun e' i hm' => ((hbslive.frame hfr1) e' i hm').push)
            (fun x' j hm => by
              obtain ⟨l, hl, hη⟩ := hinner x' j hm
              exact ⟨l, List.mem_append.mpr (.inl hl), by
                simp [Place.set, Nat.ne_of_lt (hscope l hl), hη]⟩)
            (names_push hnames)
            (fun x' h => by
              rcases List.mem_append.mp h with h | h
              · exact hhave x' h
              · simp at h)
            (fun l hl => by
              by_cases hln : l = Γ.length
              · simp only [Place.set, hln, ite_true]
                exact ⟨_, hcnew, rfl⟩
              · rcases List.mem_append.mp hl with h | h
                · simp only [Place.set, hln, ite_false]
                  exact (hal1 l h).push
                · simp at h
                  exact absurd h hln)
          cases hset : setup d fuel hs inner iface ((x, .res s1.store.size) :: env) rest
              (s1.allocState v1) with
          | error err =>
            rw [hset] at ih
            exact ih
          | ok r3 =>
            obtain ⟨o, fins, s3⟩ := r3
            rw [hset] at ih
            obtain ⟨ext3, evs3, hst3, hp3, hevs3, hmay3, hct3, hstop3⟩ := ih
            dsimp only [pure, Except.pure]
            have hpA : Pending s1.store (s1.allocState v1).store [s1.store.size] :=
              { kept := fun id hid => get_push_lt hid
                grew := by simp [St.allocState]
                rest := fun id hlo hhi => by
                  have : id = s1.store.size := by
                    simp [St.allocState] at hhi
                    omega
                  exact .inl (by simp [this])
                live := fun id hm => by
                  simp at hm
                  subst hm
                  exact ⟨Nat.le_refl _, _, get_push_size, rfl⟩
                sorted := by simp }
            exact ⟨[⟨"State", [], fun l => l, [], some (a.placed η)⟩] ++ ext3, evs3,
              by simpa [List.append_assoc] using hst3,
              by simpa [List.append_assoc] using hpA.append hp3, hevs3,
              fun ev hm => hmay3 ev hm, by simpa [List.append_assoc] using hct3,
              fun o' ho' => by
                simpa [List.append_assoc] using (hstop3 o' ho').mono
                  (fun _ h he => err_drop rfl (set_below hnames) h he)⟩
      | withBind x e rest =>
        obtain ⟨hnres, he, hrest⟩ := SetupOk.withBind_iff.mp hok
        simp only [setup]
        have hctx' : CtxOk ((x, Ty.res e [.free Γ.length]) :: Γ) :=
          .cons (by intro l hl; simp at hl; omega) (by intro j hj; simp at hj) hctx
        have hxty : ∀ id, (Ty.res e [.free Γ.length]).placed (η.set Γ.length id)
            = .res e [.free id] := fun id => by simp [Ty.placed, Reg.placed, Place.set]
        have hscope' := names_push hnames
        -- What the rest may use: the identity, or what the setup may use.
        have hsplit : ∀ id l, Elem.res (.free l) ∈ allowed ++ [Elem.res (.free Γ.length)] →
            (η.set Γ.length id) l = id ∨
            (Elem.res (.free l) ∈ allowed ∧ (η.set Γ.length id) l = η l) := by
          intro id l hl
          by_cases hln : l = Γ.length
          · exact .inl (by simp [Place.set, hln])
          · rcases List.mem_append.mp hl with h | h
            · exact .inr ⟨h, by simp [Place.set, hln]⟩
            · simp at h
              exact absurd h hln
        have hhave' : ∀ x', Elem.eff x' ∈ allowed ++ [Elem.res (.free Γ.length)] →
            Have (inner ++ hs) M x' := by
          intro x' h
          rcases List.mem_append.mp h with h | h
          · exact hhave x' h
          · simp at h
        have hinner' : ∀ id x' j, (x', Provider.cell j) ∈ inner →
            ∃ l, Elem.res (.free l) ∈ allowed ++ [Elem.res (.free Γ.length)] ∧
              (η.set Γ.length id) l = j := by
          intro id x' j hm
          obtain ⟨l, hl, hη⟩ := hinner x' j hm
          exact ⟨l, List.mem_append.mpr (.inl hl), by
            simp [Place.set, Nat.ne_of_lt (hscope l hl), hη]⟩
        cases hfh : findHandler e (inner ++ hs) with
        | some hp =>
          -- A resource provides the effect by name: the identity is that resource.
          obtain ⟨pr, outer⟩ := hp
          cases pr with
          | mark => exact (hstack.not_mark hfh (reserved_false hnres).2).elim
          | masked => exact (hstack.not_masked hfh hnres).elim
          | cell id0 =>
            dsimp only
            obtain ⟨ct0, hct0, hcti0⟩ := hstack.find_cell hfh
            have hlv : Live s.store id0 := hslive e id0 (findHandler_some hfh).1
            have henv' : EnvTy d Δ ((x, .res id0) :: env)
                ((x, Ty.res e [.free Γ.length]) :: Γ) (η.set Γ.length id0) :=
              .cons (by rw [hxty]; exact .res hct0 hcti0 (by simp))
                (henv.reindex hctx fun l hl => by simp [Place.set, Nat.ne_of_lt hl])
            have ih := ihS hrest hctx' henv' hstore hstack hslive hbstack hbslive (hinner' id0)
              hscope' hhave' (fun l hl => by
                rcases hsplit id0 l hl with hp | ⟨h, hp⟩
                · rw [hp]
                  exact hlv
                · rw [hp]
                  exact hal l h)
            exact ih.mono (fun _ h he => err_drop rfl (set_below hnames) h he)
        | none =>
          -- The host provides the effect: the identity is a cell of its own, which ends after
          -- the resource that is provided. No provider answers it here, so the entry does.
          simp only [bind, Except.bind]
          have heM : e ∈ M := (hhave e he).of_none hfh
          have hcellok : CellOk d M (Δ ++ [⟨e, [], fun l => l, [], none⟩])
              (s.store.push { iface := e, given := some (some e) }) s.store.size
              { iface := e, given := some (some e) } ⟨e, [], fun l => l, [], none⟩ :=
            CellOk.bare (by simp) (fun x' hx' => by cases hx'; exact heM)
          have hst1 : StoreOk d M (Δ ++ [⟨e, [], fun l => l, [], none⟩])
              (s.alloc { iface := e, given := some (some e) }).store s.mem :=
            hstore.push hcellok
          have hct : (Δ ++ [(⟨e, [], fun l => l, [], none⟩ : CellTy)])[s.store.size]?
              = some ⟨e, [], fun l => l, [], none⟩ := by simp [hstore.1]
          have hcnew : (s.alloc { iface := e, given := some (some e) }).store[s.store.size]?
              = some { iface := e, given := some (some e) } := get_push_size
          have henv' : EnvTy d (Δ ++ [⟨e, [], fun l => l, [], none⟩]) ((x, .res s.store.size) :: env)
              ((x, Ty.res e [.free Γ.length]) :: Γ) (η.set Γ.length s.store.size) :=
            .cons (by rw [hxty]; exact .res hct rfl (by simp))
              ((henv.weaken _).reindex hctx fun l hl => by simp [Place.set, Nat.ne_of_lt hl])
          have ih := ihS hrest hctx' henv' hst1 (hstack.weaken _)
            (fun e' i hm' => (hslive e' i hm').push) (hbstack.weaken _)
            (fun e' i hm' => (hbslive e' i hm').push) (hinner' s.store.size) hscope' hhave'
            (fun l hl => by
              rcases hsplit s.store.size l hl with hp | ⟨h, hp⟩
              · rw [hp]
                exact ⟨_, hcnew, rfl⟩
              · rw [hp]
                exact (hal l h).push)
          cases hset : setup d fuel hs inner iface ((x, .res s.store.size) :: env) rest
              (s.alloc { iface := e, given := some (some e) }) with
          | error err =>
            rw [hset] at ih
            exact ih
          | ok r3 =>
            obtain ⟨o, fins, s3⟩ := r3
            rw [hset] at ih
            obtain ⟨ext3, evs3, hst3, hp3, hevs3, hmay3, hct3, hstop3⟩ := ih
            dsimp only [pure, Except.pure]
            have hpA : Pending s.store (s.alloc { iface := e, given := some (some e) }).store
                [s.store.size] :=
              { kept := fun id hid => get_push_lt hid
                grew := by simp [St.alloc]
                rest := fun id hlo hhi => by
                  have : id = s.store.size := by
                    simp [St.alloc] at hhi
                    omega
                  exact .inl (by simp [this])
                live := fun id hm => by
                  simp at hm
                  subst hm
                  exact ⟨Nat.le_refl _, _, get_push_size, rfl⟩
                sorted := by simp }
            exact ⟨[⟨e, [], fun l => l, [], none⟩] ++ ext3, evs3,
              by simpa [List.append_assoc] using hst3,
              by simpa [List.append_assoc] using hpA.append hp3, hevs3,
              fun ev hm => hmay3 ev hm, by simpa [List.append_assoc] using hct3,
              fun o' ho' => by
                simpa [List.append_assoc] using (hstop3 o' ho').mono
                  (fun _ h he => err_drop rfl (set_below hnames) h he)⟩
    -- Acquiring.
    · intro Δ env Γ η hs acq va ta iface racq s henv hacq hva hstore hstack hslive hI hlive
      rcases resolve_ok hd henv hstore hstack hslive hacq hva hI hlive with ⟨evo, hres, hev⟩ |
        ⟨p, body, base, inner, outer, evo, Γ', η', allowed, hres, hbody, hctx', henv', hstack',
          hslive', hinner', hscope', hlive', hhave', hostack, hoslive, hmask, herr'⟩
      · -- The host implements the resource.
        simp only [openRes, hres, pure, Except.pure]
        cases evo with
        | none => exact PostOpen.host hstore [] _ (by simp) (by simp)
        | some ev =>
          exact PostOpen.host hstore [ev] _ rfl (fun ev' hm => by
            simp at hm
            subst hm
            exact hev _ rfl)
      · -- A dyn handler: its body runs up to the `provide`, with what is in front of it and
        -- what is provided around the with that opens it. For a member, that is what the resource
        -- that has it runs with.
        simp only [openRes, hres]
        -- An error of its init is one that acquiring declares.
        exact ((ihS hbody hctx' henv' hstore hstack' hslive' hostack hoslive hinner' hscope' hhave'
          hlive').remask hmask).mono herr'
    -- Releasing.
    · intro Δ σ0 s ids hstore hpend
      cases ids with
      | nil =>
        simp only [finish, pure, Except.pure]
        exact ⟨[], [], by simpa using hstore, hpend.nil_frame, by simp, by simp⟩
      | cons cid rest =>
        obtain ⟨hlo, c, hc, hrel⟩ := hpend.live cid (by simp)
        simp only [finish, hc, bind, Except.bind]
        have hcidlt : cid < Δ.length := by rw [← hstore.1]; exact lt_of_get hc
        obtain ⟨ct, hct⟩ : ∃ ct, Δ[cid]? = some ct := ⟨Δ[cid], by simp [hcidlt]⟩
        have hcok := hstore.2 cid c ct hc hct
        -- After the release block the resource ends, and the rest is released.
        have step : ∀ (s2 : St) (ext2 : StoreTy), StoreOk d M (Δ ++ ext2) s2.store s2.mem →
            Frame s.store s2.store →
            PostFin d M σ0 (Δ ++ ext2) s2 (finish d fuel rest (s2.release cid)) := by
          intro s2 ext2 hst2 hfr2
          -- Every resource acquired after this one is released: none that lives uses it.
          have habove : ∀ id', cid < id' → id' < s2.store.size →
              ∃ c', s2.store[id']? = some c' ∧ c'.released = true := by
            intro id' h1 h2
            by_cases hlt' : id' < s.store.size
            · obtain ⟨c', hc', hr'⟩ := hpend.above_head id' h1 hlt'
              exact ⟨c', by rw [hfr2.kept id' hlt']; exact hc', hr'⟩
            · exact hfr2.released id' (Nat.le_of_not_lt hlt') h2
          exact ihF (σ0 := σ0) (hst2.release habove) (hpend.frame hfr2).release_head
        cases himpl : c.impl with
        | none =>
          dsimp only [pure, Except.pure]
          have := step s [] (by simpa using hstore) (Frame.refl _)
          rw [List.append_nil] at this
          cases hfin0 : finish d fuel rest (s.release cid) with
          | error err =>
            rw [hfin0] at this
            exact this
          | ok r0 =>
            obtain ⟨b0, s0'⟩ := r0
            rw [hfin0] at this
            exact this
        | some ri =>
          dsimp only
          obtain ⟨_, _, _, ⟨tf, rfn, hfin, hsubf⟩, _, _⟩ :=
            SetupOk.provide_iff.mp (hcok.impl ri himpl)
          -- The release block runs with what the `provide` captured and `self`, while the
          -- resource lives, under what was provided where the `provide` was reached: what the
          -- dyn handler provided around it, and what was provided around the with.
          obtain ⟨hctxs, henvs⟩ := self_env hcok hct
          obtain ⟨hstk', hsl', hdep, heff, hself⟩ :=
            cell_run hstore hc hct hrel (fun _ h => h) hcok.baseOk (hcok.baseLive hrel)
          -- A release is running: its mark is in front of what the block runs with.
          have ihE' := ihE hctxs henvs hstore hstk'.push_masked hsl'.push_masked hfin
            (fun x hx => (self_have heff (body_sub (fin_sub hsubf)) x hx).cons _)
            (self_good hcok hdep hself (body_sub (fin_sub hsubf)))
          cases hev : eval d fuel (("self", .res cid) :: c.env)
              ((maskName, .masked) :: (c.inner ++ c.base)) ri.fin s with
          | error err =>
            rw [hev] at ihE'
            exact ihE'
          | ok vs =>
            obtain ⟨vf, s2⟩ := vs
            rw [hev] at ihE'
            obtain ⟨ext2, evs2, hvf, hst2, hfr2, hevs2, hmay2⟩ := ihE'
            -- E4007: the E of a release is empty, so the block does not end with an error.
            -- And it is not interrupted: a release is running (`[task.interrupt]`).
            obtain ⟨f, hf⟩ : ∃ f, releaseFlag vf = .ok f := releaseFlag_ok
              (fun tag w hvt => by
                rcases hvf with ⟨o, ho1, ho2⟩ | hvf
                · rw [hvt] at ho1
                  cases ho1
                  have := body_err (fin_sub hsubf) (err_mem_rplaced.mp ho2.1) rfl
                  simp at this
                · rw [hvt] at hvf
                  cases hvf)
              (fun hvt => by
                rcases hvf with ⟨o, ho1, ho2⟩ | hvf
                · rw [hvt] at ho1
                  cases ho1
                  have := ho2.2
                  rw [masked_cons_masked] at this
                  cases this
                · rw [hvt] at hvf
                  cases hvf)
            simp only [hf]
            dsimp only [pure, Except.pure]
            have ihF' := step s2 ext2 hst2 hfr2
            cases hfin2 : finish d fuel rest (s2.release cid) with
            | error err =>
              rw [hfin2] at ihF'
              exact Cut.rebase hevs2 hmay2 ihF'
            | ok r3 =>
              obtain ⟨b3, s3⟩ := r3
              rw [hfin2] at ihF'
              obtain ⟨ext3, evs3, hst3, hfr3, hevs3, hmay3⟩ := ihF'
              refine ⟨ext2 ++ ext3, evs2 ++ evs3, by simpa [List.append_assoc] using hst3, hfr3,
                ?_, ?_⟩
              · rw [hevs3, hevs2]
                simp [List.append_assoc]
              · intro ev hmem
                rcases List.mem_append.mp hmem with h | h
                · exact hmay2 ev h
                · exact hmay3 ev h

/-- Rules 1 to 3 are sound.

Take an expression that checks, with type `t` and effect set `r`, and run it in an environment and
a store that agree with its context, under providers that are what they are listed as, where
every effect in `r` is provided or answered by the entry (`M`), and every resource in `r` and
every resource among the providers lives. Then, unless the fuel runs out, the run
ends with a value or with a failure (a `fail` that no `escape` took): it does not get stuck, it
finds a provider for every operation, and it does not use a released resource. Moreover (`Post`)
- a value has the type `t`;
- the store still agrees, every cell that was there is as it was, and every cell that was added
  is released;
- every event of the run is an operation of an effect that the entry answers. -/
theorem sound {d : Decls} (hd : DeclsOk d) (fuel : Nat) : SoundEval d M fuel :=
  (sound_all hd fuel).1

/-! ## For a whole program -/

/-- A program that checks in the empty context, run with no provider around it, when the entry
answers the effects in its R and only those. -/
theorem closed_post {d : Decls} (hd : DeclsOk d) {e : Expr} {t : Ty} {r : RSet}
    (h : infer d [] e = .ok (t, r)) (fuel : Nat) (k : Option Nat)
    (host : List Int) :
    ∃ M : List Name, (∀ x, x ∈ M ↔ Elem.eff x ∈ r) ∧
      Post d M [] { intr := k, host := host } (t.placed fun l => l) (rplaced (fun l => l) r) false
        (eval d fuel [] [] e { intr := k, host := host }) := by
  have hnores : ∀ id, Elem.res (.free id) ∉ rplaced (fun l => l) r := by
    intro id hid
    obtain ⟨l, hl, _⟩ := free_mem_rplaced.mp hid
    exact Nat.not_lt_zero _ ((infer_under hd .nil h).2.2.1 l (rnames_iff.mpr (.inl hl)))
  -- The entry answers the effects in `r`, and only those.
  let M : List Name := r.filterMap fun el => match el with
    | .eff x => some x
    | .res _ => none
    | .err _ => none
    | .carry .. => none
  have hM : ∀ x, x ∈ M ↔ Elem.eff x ∈ r := by
    intro x
    simp only [M, List.mem_filterMap]
    constructor
    · rintro ⟨el, hel, h⟩
      cases el with
      | eff y =>
        simp at h
        subst h
        exact hel
      | res g => simp at h
      | err tag => simp at h
      | carry t g => simp at h
    · intro h
      exact ⟨.eff x, h, rfl⟩
  exact ⟨M, hM, sound (M := M) hd fuel (Δ := []) (env := []) (Γ := []) (η := fun l => l)
    (hs := []) (s := { intr := k, host := host }) .nil .nil ⟨rfl, fun id c ct hc _ => by simp at hc,
      fun id ct a hct _ => by simp at hct⟩
    ⟨(fun _ _ hp => by cases hp), (fun _ _ hp => by cases hp), (fun _ _ hp => by cases hp),
      (fun _ hp => by cases hp), (fun _ hp => by cases hp)⟩ (fun _ _ hp => by cases hp) h
    (fun x hx => .inr ((hM x).mpr hx))
    (fun id hid => absurd hid (hnores id))⟩

/-- The host calls the callbacks it keeps, after the program. Each one runs as the host's call
into the module of the external function it was passed to. Unless the fuel runs out, they end:
none gets stuck or uses a released resource, the store still agrees, and what leaves is what the
entry answers. -/
theorem drain_ok {d : Decls} (hd : DeclsOk d) : ∀ (fuel i : Nat) {Δ : StoreTy} {s : St},
    StoreOk d M Δ s.store s.mem →
    match drain d fuel i s with
    | .error err => Cut M s err
    | .ok s' => ∃ ext evs, StoreOk d M (Δ ++ ext) s'.store s'.mem ∧ Frame s.store s'.store ∧
        s'.events = s.events ++ evs ∧ ∀ ev, ev ∈ evs → EvOk M ev := by
  intro fuel
  induction fuel with
  | zero =>
    intro i Δ s _
    simp [drain, throw, throwThe, MonadExceptOf.throw, Cut.here]
  | succ fuel ih =>
    intro i Δ s hst
    simp only [drain]
    cases hc : s.store[i]? with
    | none =>
      exact ⟨[], [], by simpa using hst, Frame.refl _, by simp, by simp⟩
    | some c =>
      dsimp only
      cases hcb : c.cb with
      | none => exact ih (i + 1) hst
      | some cb =>
        obtain ⟨m, x, p, body⟩ := cb
        dsimp only
        have hilt : i < Δ.length := by rw [← hst.1]; exact lt_of_get hc
        obtain ⟨ct, hct⟩ : ∃ ct, Δ[i]? = some ct := ⟨Δ[i], by simp [hilt]⟩
        have hcok := hst.2 i c ct hc hct
        obtain ⟨hext, hnh, hps, u, r, hbody, hr⟩ := hcok.cbOk m x p body hcb
        have hctx : CtxOk ((x, p) :: ct.ctx) :=
          .cons (Ty.simple_under hps) (Ty.simple_wf hps) hcok.ctx
        have henv : EnvTy d Δ ((x, p.answer s.host) :: c.env) ((x, p) :: ct.ctx) ct.place :=
          .cons (by rw [Ty.simple_placed hps]; exact HasTy.answer hps) hcok.env
        -- The host's call into the module: the mark of the module, and nothing else.
        have hstk : StackOk d Δ [(m, .mark)] :=
          StackOk.push_mark ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h),
            fun _ _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩ hext hnh
        have hsl : StackLive s.store [(m, .mark)] :=
          StackLive.push_mark (fun _ _ h => by cases h)
        have hpost := sound (M := M) hd fuel (s := s.next) hctx henv hst hstk hsl hbody
          (fun e he => by
            obtain ⟨e', he', hor⟩ := hr _ he
            cases he'
            rcases hor with rfl | hM
            · exact .inl ⟨.mark, by simp⟩
            · exact .inr hM)
          (fun id hid => by
            obtain ⟨l, hl, _⟩ := free_mem_rplaced.mp hid
            obtain ⟨e', he', _⟩ := hr _ hl
            cases he')
        cases hev : eval d fuel ((x, p.answer s.host) :: c.env) [(m, .mark)] body s.next with
        | error err =>
          rw [hev] at hpost
          simp only [bind, Except.bind]
          exact hpost
        | ok vs =>
          obtain ⟨v, s1⟩ := vs
          rw [hev] at hpost
          obtain ⟨ext1, evs1, _, hst1, hfr1, hev1, hmay1⟩ := hpost
          simp only [bind, Except.bind]
          by_cases hdf : v.isDefect = true
          · simp only [hdf, ite_true, pure, Except.pure]
            exact ⟨ext1, evs1, hst1, hfr1, hev1, hmay1⟩
          rw [ite_eq_right hdf]
          have ih' := ih (i + 1) hst1
          cases hdr : drain d fuel (i + 1) s1 with
          | error err =>
            rw [hdr] at ih'
            exact Cut.rebase hev1 hmay1 ih'
          | ok s2 =>
            rw [hdr] at ih'
            obtain ⟨ext2, evs2, hst2, hfr2, hev2, hmay2⟩ := ih'
            refine ⟨ext1 ++ ext2, evs1 ++ evs2, by simpa [List.append_assoc] using hst2,
              hfr1.trans hfr2, by simp [hev2, hev1, St.next, List.append_assoc], ?_⟩
            intro ev hm
            rcases List.mem_append.mp hm with h | h
            · exact hmay1 ev h
            · exact hmay2 ev h

theorem callbacks_ok {d : Decls} (hd : DeclsOk d) (fuel : Nat) (v : Val) {Δ : StoreTy} {s : St}
    (hst : StoreOk d M Δ s.store s.mem) :
    match callbacks d fuel v s with
    | .error err => Cut M s err
    | .ok s' => ∃ ext evs, StoreOk d M (Δ ++ ext) s'.store s'.mem ∧ Frame s.store s'.store ∧
        s'.events = s.events ++ evs ∧ ∀ ev, ev ∈ evs → EvOk M ev := by
  unfold callbacks
  by_cases h : v.isDefect = true
  · rw [ite_eq_left h]
    exact ⟨[], [], by simpa using hst, Frame.refl _, by simp, by simp⟩
  · rw [ite_eq_right h]
    exact drain_ok hd fuel 0 hst

/-- A program that checks in the empty context, with effect set `r`, and is run with no provider
around it. Whatever the host answers with, it does not get stuck, and it does not use a released
resource. Every operation that reached the host is an operation of an effect in `r`, also when the
fuel runs out before the program ends. Unless it does, every resource it acquired is released.

So a `main` whose R has only what the entry gives reaches the host only through that. -/
theorem sound_closed {d : Decls} (hd : DeclsOk d) {e : Expr} {t : Ty} {r : RSet}
    (h : infer d [] e = .ok (t, r)) (fuel : Nat) (k : Option Nat)
    (host : List Int) :
    match run d [] e fuel k host with
    | .error (.fuel evs) => ∀ ev, ev ∈ evs → ∃ f op, ev = .eff f op ∧ Elem.eff f ∈ r
    | .error _ => False
    | .ok (evs, store) =>
      (∀ ev, ev ∈ evs → ∃ f op, ev = .eff f op ∧ Elem.eff f ∈ r) ∧
      ∀ (id : Nat) (c : Cell), store[id]? = some c → c.released = true := by
  obtain ⟨M, hM, hs⟩ := closed_post hd h fuel k host
  have hrun : run d [] e fuel k host
      = (match eval d fuel [] [] e { intr := k, host := host } with
        | .error err => .error err
        | .ok (v, s) =>
          match callbacks d fuel v s with
          | .error err => .error err
          | .ok s => .ok (s.events, s.store)) := rfl
  rw [hrun]
  -- What the entry answers is in `r`.
  have hin : ∀ ev, EvOk M ev → ∃ f op, ev = .eff f op ∧ Elem.eff f ∈ r := by
    intro ev hok
    cases ev with
    | eff f op => exact ⟨f, op, rfl, (hM f).mp hok⟩
    | res id op => exact hok.elim
  cases hev : eval d fuel [] [] e { intr := k, host := host } with
  | error err =>
    rw [hev] at hs
    cases err with
    | fuel evs =>
      obtain ⟨evs', rfl, hmay⟩ := hs
      exact fun ev hm => hin ev (hmay ev (by simpa using hm))
    | stuck msg => exact hs.elim
    | released id op => exact hs.elim
  | ok vs =>
    obtain ⟨v, s'⟩ := vs
    rw [hev] at hs
    obtain ⟨ext, evs, _, hst, hfr, hevs, hmay⟩ := hs
    dsimp only
    -- Then the host calls the callbacks it kept.
    have hdrain := callbacks_ok (M := M) hd fuel v hst
    cases hdr : callbacks d fuel v s' with
    | error err =>
      rw [hdr] at hdrain
      -- What had left before the callbacks counts, too.
      have hdrain := Cut.rebase hevs hmay hdrain
      cases err with
      | fuel evs =>
        obtain ⟨evs', rfl, hmay⟩ := hdrain
        exact fun ev hm => hin ev (hmay ev (by simpa using hm))
      | stuck msg => exact hdrain.elim
      | released id op => exact hdrain.elim
    | ok s2 =>
      rw [hdr] at hdrain
      obtain ⟨ext2, evs2, _, hfr2, hevs2, hmay2⟩ := hdrain
      refine ⟨?_, ?_⟩
      · intro ev hmem
        have hall : s2.events = evs ++ evs2 := by
          have : s'.events = evs := by simpa using hevs
          rw [hevs2, this]
        have hmem' : ev ∈ evs ++ evs2 := by
          rw [← hall]
          exact hmem
        rcases List.mem_append.mp hmem' with h | h
        · exact hin ev (hmay ev h)
        · exact hin ev (hmay2 ev h)
      · intro id c hc
        have hc'' : s2.store[id]? = some c := hc
        obtain ⟨c', hc', hr⟩ := (hfr.trans hfr2).released id (Nat.zero_le _) (lt_of_get hc'')
        rw [hc''] at hc'
        cases hc'
        exact hr

/-- The same program: when its run ends with an error, the error is in its E (`[error.fails]`),
and when it ends interrupted, Async is in its R: only code that waits is interrupted
(`[task.interrupt]`). A run that ends with a defect says nothing of either. -/
theorem fails_closed {d : Decls} (hd : DeclsOk d) {e : Expr} {t : Ty} {r : RSet}
    (h : infer d [] e = .ok (t, r)) (fuel : Nat) (k : Option Nat)
    (host : List Int) :
    match outcome d [] e fuel k host with
    | .ok (some (.err tag)) => Elem.err tag ∈ r
    | .ok (some .interrupted) => Elem.eff "Async" ∈ r
    | _ => True := by
  obtain ⟨M, hM, hs⟩ := closed_post hd h fuel k host
  have hout : outcome d [] e fuel k host
      = (fun (x : Val × St) => x.1.stopOf.map Stop.toEnd) <$> eval d fuel [] [] e { intr := k, host := host } := rfl
  rw [hout]
  cases hev : eval d fuel [] [] e { intr := k, host := host } with
  | error err => trivial
  | ok vs =>
    obtain ⟨v, s'⟩ := vs
    rw [hev] at hs
    obtain ⟨ext, evs, hv, _, _, _, _⟩ := hs
    skip
    rcases hv with ⟨o, rfl, ho⟩ | hv
    · cases o with
      | err tag w => exact err_mem_rplaced.mp ho.1
      | defect => trivial
      | interrupted => exact (hM _).mp ho.1
    · have := hv.stopOf
      simp only [Functor.map, Except.map, this, Option.map]

end Emela
