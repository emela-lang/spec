import Emela.Check
import Emela.Eval

/-!
# The words of the statement

The checker speaks of positions in a context, the interpreter of places in a store. A `Place`
says, for a run, at which place of the store the resource of each position is.
-/

namespace Emela

/-! ## Types at run time -/

/-- Where the resource of each position of a context is in the store. -/
abbrev Place := Nat → Nat

def Place.set (η : Place) (n id : Nat) : Place := fun l => if l = n then id else η l

def Reg.placed (η : Place) : Reg → Reg
  | .free l => .free (η l)
  | .bound k => .bound k

def rplaced (η : Place) (r : RSet) : RSet :=
  r.map fun
    | .res g => .res (g.placed η)
    | .carry t g => .carry t (g.placed η)
    | el => el

/-- The type, with every resource named by its place in the store. -/
def Ty.placed (η : Place) : Ty → Ty
  | .unit => .unit
  | .int => .int
  | .res iface set => .res iface (set.map (Reg.placed η))
  | .state a set => .state (a.placed η) (set.map (Reg.placed η))
  | .fn p ret uses => .fn (p.placed η) (ret.placed η) (rplaced η uses)

/-- Under `k` function types, the type refers only to their parameters, and the type of every
parameter inside it is one that the programmer can write. -/
def Ty.wf : Nat → Ty → Prop
  | _, .unit => True
  | _, .int => True
  | k, .res _ set => ∀ j, Reg.bound j ∈ set → j < k
  | k, .state a set => a.wf 0 ∧ ∀ j, Reg.bound j ∈ set → j < k
  | k, .fn p ret uses =>
    p.written 0 = true ∧ ret.wf (k + 1) ∧ ∀ j, rnames (.bound j) uses = true → j < k + 1

/-- Every resource of the context that the type names is at a position below `n`. -/
def Ty.under (n : Nat) : Ty → Prop
  | .unit => True
  | .int => True
  | .res _ set => ∀ l, Reg.free l ∈ set → l < n
  | .state a set => a.under n ∧ ∀ l, Reg.free l ∈ set → l < n
  | .fn p ret uses => p.under n ∧ ret.under n ∧ ∀ l, rnames (.free l) uses = true → l < n

/-- The type of each binder names only the resources of the binders outside it, and its own. -/
inductive CtxOk : Ctx → Prop
  | nil : CtxOk []
  | cons {x : Name} {t : Ty} {Γ : Ctx} :
      t.under (Γ.length + 1) → t.wf 0 → CtxOk Γ → CtxOk ((x, t) :: Γ)

/-- What is known of a resource in the store, besides the cell itself: how its `provide` was
checked. -/
structure CellTy where
  iface : Name
  /-- The context of the `provide`: everything that was bound before it. -/
  ctx : Ctx
  /-- Where the resources of that context are. -/
  place : Place
  /-- What the operations and the release may use, in that context. -/
  allowed : RSet
  /-- For a state, the type of what it holds, with every resource named by its place. -/
  content : Option Ty

abbrev StoreTy := List CellTy

mutual

/-- The value has the type. In the type, `Reg.free id` is the resource at place `id`. -/
inductive HasTy (d : Decls) (Δ : StoreTy) : Val → Ty → Prop
  | unit : HasTy d Δ .unit .unit
  | int {n : Int} : HasTy d Δ (.int n) .int
  | res {id : Nat} {iface : Name} {set : List Reg} {ct : CellTy} :
      Δ[id]? = some ct → ct.iface = iface → Reg.free id ∈ set →
      HasTy d Δ (.res id) (.res iface set)
  | state {id : Nat} {a : Ty} {set : List Reg} {ct : CellTy} :
      Δ[id]? = some ct → ct.content = some a → Reg.free id ∈ set →
      HasTy d Δ (.res id) (.state a set)
  /-- A function value is checked where it was made, and may be used at any type above that. -/
  | clo {x : Name} {t : Ty} {body : Expr} {env : Env} {Γ : Ctx} {η : Place} {tf T : Ty} :
      EnvTy d Δ env Γ η → CtxOk Γ → infer d Γ (.lam x t body) = .ok (tf, []) →
      (tf.placed η).sub T = true →
      HasTy d Δ (.clo x body env) T

/-- The environment has the types of the context, for the places `η`. -/
inductive EnvTy (d : Decls) (Δ : StoreTy) : Env → Ctx → Place → Prop
  | nil {η : Place} : EnvTy d Δ [] [] η
  | cons {x : Name} {v : Val} {t : Ty} {env : Env} {Γ : Ctx} {η : Place} :
      HasTy d Δ v (t.placed η) → EnvTy d Δ env Γ η →
      EnvTy d Δ ((x, v) :: env) ((x, t) :: Γ) η

end

/-! ## The declarations -/

mutual

/-- What `checkSetup` checks: the body of a dyn handler of the interface `iface` is in order, in
the context `Γ`, using nothing outside `allowed`, which has the errors that its init may end
with. The operations and the release of a `provide` are checked with `self` bound after `Γ`, and
may use it. Their errors are their own: those of the `fails` of the operation, and none for the
release (E4007). -/
def SetupOk (d : Decls) : Name → RSet → Ctx → Setup → Prop
  | iface, allowed, Γ, .provide ops fin opens =>
    ∃ ed, find "effect" d.effects iface = .ok ed ∧
      (∀ sig, sig ∈ ed.ops → ∃ oi t r, ops.find? (·.op == sig.name) = some oi ∧
        infer d ((oi.param, sig.param) :: ("self", .res iface [.free Γ.length]) :: Γ) oi.body
          = .ok (t, r) ∧
        t.sub sig.ret = true ∧
        rsubset r (rplain allowed ++ [.res (.free Γ.length)] ++
          (failsOf ed.fails sig.name).map .err) = true) ∧
      (∃ t r, infer d (("self", .res iface [.free Γ.length]) :: Γ) fin = .ok (t, r) ∧
        rsubset r (rplain allowed ++ [.res (.free Γ.length)]) = true) ∧
      (∀ sig, sig ∈ ed.opens → (opens.find sig.name).isSome = true) ∧
      OpensOk d (rplain allowed) Γ ed.opens ed.openFails opens
  | iface, allowed, Γ, .let_ x e rest =>
    ∃ t r, infer d Γ e = .ok (t, r) ∧ rsubset r allowed = true ∧
      SetupOk d iface allowed ((x, t) :: Γ) rest
  | iface, allowed, Γ, .withRes x acq arg rest =>
    ∃ ta ra ifc racq, infer d Γ arg = .ok (ta, ra) ∧ rsubset ra allowed = true ∧
      acquired d Γ acq ta = .ok (ifc, racq) ∧ rsubset racq allowed = true ∧
      SetupOk d iface (allowed ++ [.res (.free Γ.length)])
        ((x, .res ifc [.free Γ.length]) :: Γ) rest

  | iface, allowed, Γ, .withState x a e rest =>
    ∃ t r, infer d Γ e = .ok (t, r) ∧ rsubset r allowed = true ∧ a.contentOk Γ = true ∧
      t.sub a = true ∧
      SetupOk d iface (allowed ++ [.res (.free Γ.length)])
        ((x, .state a [.free Γ.length]) :: Γ) rest
  | _, allowed, _, .fail tag => d.errField tag = .unit ∧ Elem.err tag ∈ allowed
  | _, _, _, .panic => True
  | iface, allowed, Γ, .withBy e x rest =>
    ∃ set, Γ.lookup x = some (.res e set) ∧ reserved e = false ∧
      rsubset (set.map .res) allowed = true ∧ SetupOk d iface (allowed ++ [.eff e]) Γ rest
  | iface, allowed, Γ, .branch c a b =>
    ∃ r, infer d Γ c = .ok (.int, r) ∧ rsubset r allowed = true ∧
      SetupOk d iface allowed Γ a ∧ SetupOk d iface allowed Γ b
  | iface, allowed, Γ, .withBind x e rest =>
    reserved e = false ∧ Elem.eff e ∈ allowed ∧
      SetupOk d iface (allowed ++ [.res (.free Γ.length)])
        ((x, .res e [.free Γ.length]) :: Γ) rest

/-- What `checkOpens` checks: each member of a `provide` implements a scoped operation of its
interface, and its body is in order; it may use what the `provide` may, and its own argument. -/
def OpensOk (d : Decls) : RSet → Ctx → List OpenSig → List (Name × List Name) → Opens → Prop
  | _, _, _, _, .nil => True
  | allowed, Γ, sigs, fails, .cons op p body rest =>
    (∃ sig, sigs.find? (·.name == op) = some sig ∧
      (sig.param.simple = true ∨ sig.param.isRes = true ∧ sig.param.written 0 = true) ∧
      SetupOk d sig.iface (allowed ++ paramRes Γ.length sig.param ++
          d.declared sig.param (paramRegs Γ.length sig.param) (failsOf fails op))
        ((p, paramTy Γ.length sig.param) :: Γ) body) ∧
    OpensOk d allowed Γ sigs fails rest

end

theorem SetupOk.provide_iff {d : Decls} {iface : Name} {allowed : RSet} {Γ : Ctx}
    {ops : List OpImpl} {fin : Expr} {opens : Opens} :
    SetupOk d iface allowed Γ (.provide ops fin opens) ↔
    ∃ ed, find "effect" d.effects iface = .ok ed ∧
      (∀ sig, sig ∈ ed.ops → ∃ oi t r, ops.find? (·.op == sig.name) = some oi ∧
        infer d ((oi.param, sig.param) :: ("self", .res iface [.free Γ.length]) :: Γ) oi.body
          = .ok (t, r) ∧
        t.sub sig.ret = true ∧
        rsubset r (rplain allowed ++ [.res (.free Γ.length)] ++
          (failsOf ed.fails sig.name).map .err) = true) ∧
      (∃ t r, infer d (("self", .res iface [.free Γ.length]) :: Γ) fin = .ok (t, r) ∧
        rsubset r (rplain allowed ++ [.res (.free Γ.length)]) = true) ∧
      (∀ sig, sig ∈ ed.opens → (opens.find sig.name).isSome = true) ∧
      OpensOk d (rplain allowed) Γ ed.opens ed.openFails opens := by
  rw [SetupOk]

theorem SetupOk.let_iff {d : Decls} {iface : Name} {allowed : RSet} {Γ : Ctx} {x : Name}
    {e : Expr} {rest : Setup} :
    SetupOk d iface allowed Γ (.let_ x e rest) ↔
    ∃ t r, infer d Γ e = .ok (t, r) ∧ rsubset r allowed = true ∧
      SetupOk d iface allowed ((x, t) :: Γ) rest := by
  rw [SetupOk]

theorem SetupOk.withRes_iff {d : Decls} {iface : Name} {allowed : RSet} {Γ : Ctx} {x : Name}
    {acq : Acq} {arg : Expr} {rest : Setup} :
    SetupOk d iface allowed Γ (.withRes x acq arg rest) ↔
    ∃ ta ra ifc racq, infer d Γ arg = .ok (ta, ra) ∧ rsubset ra allowed = true ∧
      acquired d Γ acq ta = .ok (ifc, racq) ∧ rsubset racq allowed = true ∧
      SetupOk d iface (allowed ++ [.res (.free Γ.length)])
        ((x, .res ifc [.free Γ.length]) :: Γ) rest := by
  rw [SetupOk]

theorem SetupOk.withState_iff {d : Decls} {iface : Name} {allowed : RSet} {Γ : Ctx} {x : Name}
    {a : Ty} {e : Expr} {rest : Setup} :
    SetupOk d iface allowed Γ (.withState x a e rest) ↔
    ∃ t r, infer d Γ e = .ok (t, r) ∧ rsubset r allowed = true ∧ a.contentOk Γ = true ∧
      t.sub a = true ∧
      SetupOk d iface (allowed ++ [.res (.free Γ.length)])
        ((x, .state a [.free Γ.length]) :: Γ) rest := by
  rw [SetupOk]

theorem SetupOk.withBy_iff {d : Decls} {iface : Name} {allowed : RSet} {Γ : Ctx} {x e : Name}
    {rest : Setup} :
    SetupOk d iface allowed Γ (.withBy e x rest) ↔
    ∃ set, Γ.lookup x = some (.res e set) ∧ reserved e = false ∧
      rsubset (set.map .res) allowed = true ∧ SetupOk d iface (allowed ++ [.eff e]) Γ rest := by
  rw [SetupOk]

theorem SetupOk.withBind_iff {d : Decls} {iface : Name} {allowed : RSet} {Γ : Ctx} {x e : Name}
    {rest : Setup} :
    SetupOk d iface allowed Γ (.withBind x e rest) ↔
    reserved e = false ∧ Elem.eff e ∈ allowed ∧
      SetupOk d iface (allowed ++ [.res (.free Γ.length)])
        ((x, .res e [.free Γ.length]) :: Γ) rest := by
  rw [SetupOk]

theorem SetupOk.branch_iff {d : Decls} {iface : Name} {allowed : RSet} {Γ : Ctx} {c : Expr}
    {a b : Setup} :
    SetupOk d iface allowed Γ (.branch c a b) ↔
    ∃ r, infer d Γ c = .ok (.int, r) ∧ rsubset r allowed = true ∧
      SetupOk d iface allowed Γ a ∧ SetupOk d iface allowed Γ b := by
  rw [SetupOk]

theorem OpensOk.cons_iff {d : Decls} {allowed : RSet} {Γ : Ctx} {sigs : List OpenSig}
    {fails : List (Name × List Name)} {op p : Name} {body : Setup} {rest : Opens} :
    OpensOk d allowed Γ sigs fails (.cons op p body rest) ↔
    (∃ sig, sigs.find? (·.name == op) = some sig ∧
      (sig.param.simple = true ∨ sig.param.isRes = true ∧ sig.param.written 0 = true) ∧
      SetupOk d sig.iface (allowed ++ paramRes Γ.length sig.param ++
          d.declared sig.param (paramRegs Γ.length sig.param) (failsOf fails op))
        ((p, paramTy Γ.length sig.param) :: Γ) body) ∧
    OpensOk d allowed Γ sigs fails rest := by
  rw [OpensOk]

/-- The body of a member that a `provide` in order has. -/
theorem OpensOk.find {d : Decls} {allowed : RSet} {Γ : Ctx} {sigs : List OpenSig}
    {fails : List (Name × List Name)} {op p : Name}
    {body : Setup} : (opens : Opens) → OpensOk d allowed Γ sigs fails opens →
    opens.find op = some (p, body) →
    ∃ sig, sigs.find? (·.name == op) = some sig ∧
      (sig.param.simple = true ∨ sig.param.isRes = true ∧ sig.param.written 0 = true) ∧
      SetupOk d sig.iface (allowed ++ paramRes Γ.length sig.param ++
          d.declared sig.param (paramRegs Γ.length sig.param) (failsOf fails op))
        ((p, paramTy Γ.length sig.param) :: Γ) body
  | .nil, _, h => by simp [Opens.find] at h
  | .cons o q b rest, hok, h => by
    obtain ⟨hhead, hrest⟩ := OpensOk.cons_iff.mp hok
    simp only [Opens.find] at h
    split at h
    · rename_i ho
      subst ho
      cases h
      exact hhead
    · exact OpensOk.find rest hrest h

/-- What `checkImpl` checks. -/
structure ImplOk (d : Decls) (iface p : Name) (pt : Ty) (allowed : RSet) (body : Setup) :
    Prop where
  param : pt.simple = true ∨ pt.isRes = true ∧ pt.written 0 = true
  /-- The only resource a dyn handler may state is the one it was given. -/
  resArg : ∀ g, Elem.res g ∈ allowed → g = .free 0 ∧ pt.isRes = true ∧ pt.written 0 = true
  body : SetupOk d iface allowed [(p, paramTy 0 pt)] body

/-- What `Decls.wf` checks (`Decls.wf_ok`). -/
structure DeclsOk (d : Decls) : Prop where
  errs : ∀ tag, (d.errField tag).written 0 = true
  effOps : ∀ e ed, find "effect" d.effects e = .ok ed → ∀ sig ∈ ed.ops,
    sig.param.simple = true ∧ sig.ret.simple = true
  effOpens : ∀ e ed, find "effect" d.effects e = .ok ed → ∀ sig ∈ ed.opens,
    sig.param.simple = true ∨ sig.param.isRes = true ∧ sig.param.written 0 = true
  /-- No dyn handler and no member provides a host effect, a host kind or External
  (`[effect.host]`, `[effect.external]`), and no effect is declared with such a name. -/
  opensPlain : ∀ e ed, find "effect" d.effects e = .ok ed → ∀ sig ∈ ed.opens,
    reserved sig.iface = false
  scopedPlain : ∀ f sd, d.scopedFn f = .ok sd → reserved sd.iface = false
  effPlain : ∀ e ed, find "effect" d.effects e = .ok ed → reserved e = false
  /-- The External of the module of a handler or of an external function is one. -/
  scopedExt : ∀ f sd, d.scopedFn f = .ok sd →
    isExternal sd.ext = true ∧ isHost sd.ext = false ∧ sd.ext ≠ maskName
  externExt : ∀ f xd, find "external fn" d.externs f = .ok xd →
    isExternal xd.ext = true ∧ isHost xd.ext = false ∧ xd.ext ≠ maskName
  /-- A function that waits is not a pure fn (E5005): it has Async. -/
  externWaits : ∀ f xd, find "external fn" d.externs f = .ok xd → xd.suspend = true →
    xd.pure = false
  externs : ∀ f xd, find "external fn" d.externs f = .ok xd →
    (xd.param.simple = true ∨ (xd.param.callback = true ∧ xd.pure = false)) ∧
    xd.ret.simple = true ∧ ∀ k, k ∈ xd.kinds → isHost k = true
  scopedUses : ∀ f sd, d.scopedFn f = .ok sd → ∀ g, Elem.res g ∈ sd.uses → g = .bound 0
  scopedNoErr : ∀ f sd, d.scopedFn f = .ok sd → ∀ el, el ∈ sd.uses → el.isErr = false
  scopedFn : ∀ f sd, d.scopedFn f = .ok sd →
    ImplOk d sd.iface sd.param sd.paramTy
      (ropen 0 [.free 0] sd.uses ++ [.eff sd.ext] ++
        d.declared sd.paramTy (paramRegs 0 sd.paramTy) sd.fails) sd.body

/-! ## The store -/

def Live (σ : Array Cell) (id : Nat) : Prop := ∃ c, σ[id]? = some c ∧ c.released = false

/-- Every provider around the running code is what it is listed as: a cell whose interface is
the effect, or the mark of a module under the name of its External. -/
structure StackOk (d : Decls) (Δ : StoreTy) (hs : Stack) : Prop where
  cell : ∀ e id, (e, Provider.cell id) ∈ hs → ∃ ct, Δ[id]? = some ct ∧ ct.iface = e
  /-- Nothing around the running code provides a host effect or a host kind. -/
  plain : ∀ e p, (e, p) ∈ hs → isHost e = false
  /-- No resource provides an External, -/
  noExt : ∀ e id, (e, Provider.cell id) ∈ hs → isExternal e = false
  /-- and a mark is under the name of one. -/
  mark : ∀ e, (e, Provider.mark) ∈ hs → isExternal e = true
  /-- A running release is marked under its own name, which no effect has. -/
  masked : ∀ e, (e, Provider.masked) ∈ hs → e = maskName

theorem reserved_false {e : Name} (h : reserved e = false) :
    isHost e = false ∧ isExternal e = false := by
  simp only [reserved, Bool.or_eq_false_iff] at h
  exact ⟨h.1.1, h.1.2⟩

theorem reserved_not_mask {e : Name} (h : reserved e = false) : e ≠ maskName := by
  simp only [reserved, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  exact h.2

/-- Every resource that provides an effect around the running code lives. -/
def StackLive (σ : Array Cell) (hs : Stack) : Prop :=
  ∀ e id, (e, Provider.cell id) ∈ hs → Live σ id

/-- The effect `x` is answered where the code runs: by a provider around it, or by the entry,
which answers the effects in `M`. -/
def Have (hs : Stack) (M : List Name) (x : Name) : Prop := (∃ p, (x, p) ∈ hs) ∨ x ∈ M

/-- One cell agrees with what is known of it. `M` is what the entry answers. -/
structure CellOk (d : Decls) (M : List Name) (Δ : StoreTy) (σ : Array Cell) (id : Nat) (c : Cell)
    (ct : CellTy) : Prop where
  iface : c.iface = ct.iface
  ctx : CtxOk ct.ctx
  /-- What the cell captured has the types of the context of its `provide`. -/
  env : EnvTy d Δ c.env ct.ctx ct.place
  /-- Its `provide` was checked in that context. -/
  impl : ∀ ri, c.impl = some ri →
    SetupOk d ct.iface ct.allowed ct.ctx (.provide ri.ops ri.fin ri.opens)
  /-- What its `provide` may use is bound in that context. -/
  scope : ∀ l, Elem.res (.free l) ∈ ct.allowed → l < ct.ctx.length
  /-- What a cell uses was acquired before it. -/
  older : ∀ l, Elem.res (.free l) ∈ ct.allowed → ct.place l < id
  /-- While a cell lives, the resources it uses live. -/
  live : c.released = false → ∀ l, Elem.res (.free l) ∈ ct.allowed → Live σ (ct.place l)
  /-- No resource is given from outside the program. -/
  notGiven : c.given ≠ some none
  /-- The effect of the host that it stands for is one that the entry answers. -/
  host : ∀ e, c.given = some (some e) → e ∈ M
  /-- What its dyn handler provided around its `provide` is among the resources it may use. -/
  innerDep : ∀ x j, (x, Provider.cell j) ∈ c.inner →
    ∃ l, Elem.res (.free l) ∈ ct.allowed ∧ ct.place l = j
  innerOk : StackOk d Δ c.inner
  baseOk : StackOk d Δ c.base
  /-- What was provided around the with that acquired it was acquired before it, -/
  baseOlder : ∀ x j, (x, Provider.cell j) ∈ c.base → j < id
  /-- and lives while it does. -/
  baseLive : c.released = false → StackLive σ c.base
  /-- What it requires by name was provided where its `provide` was reached, or the entry
  answers it. -/
  needs : ∀ x, Elem.eff x ∈ ct.allowed → Have (c.inner ++ c.base) M x
  /-- A callback that the host keeps was checked where it was made. Its R has only the External
  of the module of the external function it was passed to, and what the entry answers. -/
  cbOk : ∀ m x p body, c.cb = some (m, x, p, body) →
    isExternal m = true ∧ isHost m = false ∧ p.simple = true ∧
    ∃ u r, infer d ((x, p) :: ct.ctx) body = .ok (u, r) ∧
      ∀ el, el ∈ r → ∃ e, el = Elem.eff e ∧ (e = m ∨ e ∈ M)

/-- The store agrees with what is known of it, and `μ`, what the states hold, too. -/
structure StoreOk (d : Decls) (M : List Name) (Δ : StoreTy) (σ : Array Cell)
    (μ : Nat → Option Val) : Prop where
  size : σ.size = Δ.length
  cells : ∀ id c ct, σ[id]? = some c → Δ[id]? = some ct → CellOk d M Δ σ id c ct
  /-- A state holds a value of its type. -/
  mem : ∀ id ct a, Δ[id]? = some ct → ct.content = some a → ∃ v, μ id = some v ∧ HasTy d Δ v a

/-! ## What may leave the program -/

/-- What may leave a run: an operation of an effect that the entry answers. -/
def EvOk (M : List Name) : Event → Prop
  | .eff x _ => x ∈ M
  | .res _ _ => False

/-- A run from the state `s` that stopped before its end: only because the fuel ran out, and what
had left it by then is what the entry answers. -/
def Cut (M : List Name) (s : St) : Err → Prop
  | .fuel evs => ∃ evs', evs = s.events ++ evs' ∧ ∀ ev ∈ evs', EvOk M ev
  | _ => False

/-- What a run did to the store: it kept every cell that was there as it was, and released every
cell it added. -/
structure Frame (σ σ' : Array Cell) : Prop where
  kept : ∀ id, id < σ.size → σ'[id]? = σ[id]?
  grew : σ.size ≤ σ'.size
  released : ∀ id, σ.size ≤ id → id < σ'.size → ∃ c, σ'[id]? = some c ∧ c.released = true

/-- What acquiring did to the store: it kept every cell that was there as it was, and of the cells
it added, those at `ids` are live and every other one is released. `ids` goes from the last
acquired to the first: that is the order in which they are released. -/
structure Pending (σ σ' : Array Cell) (ids : List Nat) : Prop where
  kept : ∀ id, id < σ.size → σ'[id]? = σ[id]?
  grew : σ.size ≤ σ'.size
  rest : ∀ id, σ.size ≤ id → id < σ'.size → id ∈ ids ∨ ∃ c, σ'[id]? = some c ∧ c.released = true
  live : ∀ id, id ∈ ids → σ.size ≤ id ∧ ∃ c, σ'[id]? = some c ∧ c.released = false
  sorted : ids.Pairwise (fun a b => b < a)

/-- How code may end when it does not end with a value: with an error of its E, whose field has the
type that E gives it, with a defect,
or interrupted. `ρ` is its E and R, and `m` says whether a release is running around it. Code is
interrupted only where it waits, so the entry answers Async, and not while a release is running
(`[task.interrupt]`). -/
def StopOk (d : Decls) (M : List Name) (Δ : StoreTy) (ρ : RSet) (m : Bool) : Stop → Prop
  | .err tag v => Elem.err tag ∈ ρ ∧ HasTy d Δ v (d.errTy tag ρ)
  | .defect => True
  | .interrupted => "Async" ∈ M ∧ m = false

/-- What a run of code of type `τ` and of E and R `ρ` must give, from the state `s`: unless the
fuel ran out (`Cut`), a value of the type, an error of its E, a defect or an interruption; a store that
still agrees in
which the cells that were there are as they were and the cells that were added are released; and
only events that the entry answers. -/
def Post (d : Decls) (M : List Name) (Δ : StoreTy) (s : St) (τ : Ty) (ρ : RSet) (m : Bool) :
    Except Err (Val × St) → Prop
  | .error err => Cut M s err
  | .ok (v, s') =>
    ∃ ext evs, ((∃ o, v = .stop o ∧ StopOk d M (Δ ++ ext) ρ m o) ∨ HasTy d (Δ ++ ext) v τ) ∧
      StoreOk d M (Δ ++ ext) s'.store s'.mem ∧
      Frame s.store s'.store ∧ s'.events = s.events ++ evs ∧ ∀ ev ∈ evs, EvOk M ev

/-- What acquiring a resource of the interface `iface` must give: unless the fuel ran out, the
place of the resource, which lives, or how the dyn handler ended before its `provide`, which is with an error
of `ρ` or a defect; the places of those to release after it; a store that still agrees; and only
events that the entry answers. `hs` is what is provided around the with. -/
def PostOpen (d : Decls) (M : List Name) (Δ : StoreTy) (s : St) (hs : Stack) (ρ : RSet)
    (iface : Name) : Except Err (Opened × List Nat × St) → Prop
  | .error err => Cut M s err
  | .ok (oid, fins, s') =>
    ∃ ext evs, StoreOk d M (Δ ++ ext) s'.store s'.mem ∧
      Pending s.store s'.store (oid.toList ++ fins) ∧
      s'.events = s.events ++ evs ∧ (∀ ev ∈ evs, EvOk M ev) ∧
      (∀ id, oid = .got id →
        ∃ ct, (Δ ++ ext)[id]? = some ct ∧ ct.iface = iface) ∧
      ∀ o, oid = .stopped o → StopOk d M (Δ ++ ext) ρ (masked hs) o

/-- What releasing must give: unless the fuel ran out, a store that still agrees, in which every
cell added since `σ0` is released, and only events that the entry answers. -/
def PostFin (d : Decls) (M : List Name) (σ0 : Array Cell) (Δ : StoreTy) (s : St) :
    Except Err (Bool × St) → Prop
  | .error err => Cut M s err
  | .ok (_, s') =>
    ∃ ext evs, StoreOk d M (Δ ++ ext) s'.store s'.mem ∧ Frame σ0 s'.store ∧
      s'.events = s.events ++ evs ∧ ∀ ev ∈ evs, EvOk M ev

end Emela
