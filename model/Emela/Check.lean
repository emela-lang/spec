import Emela.Syntax

/-!
# The checker

`infer` gives each expression its type and its R.

Rule 1: calling an operation puts what was called into R.
- an operation of an effect puts the name of the effect;
- an operation of a resource puts the resources its receiver may be;
- calling a function puts the R of the function, with the resources of the argument in the place
  of the parameter.

Rule 2: `with acq(arg) { body }` takes the effect that the resource implements out of the R of
the body, and puts in what acquiring needs. What it needs is not given by the resource itself,
nor by anything inside the with.

Rule 3: `with x = acq(arg) { body }` takes x out of the R of the body, and puts in what acquiring
needs. The type of the body MUST NOT mention x.

Rule 3 has nothing to say of `with acq(arg) { body }`: the body is given an effect under its name
and holds no value, so there is nothing that it could take out.
-/

namespace Emela

/-- The innermost binder first. The binder at the end of the list is at position 0. -/
abbrev Ctx := List (Name × Ty)

/-! ## Resources in types -/

/-- Turns the resource at position `n` into the parameter of the `k`-th enclosing function type. -/
def Reg.close (n k : Nat) : Reg → Reg
  | .free l => if l = n then .bound k else .free l
  | .bound j => .bound j

def rclose (n k : Nat) (r : RSet) : RSet :=
  r.map fun
    | .res g => .res (g.close n k)
    | .carry t g => .carry t (g.close n k)
    | el => el

def Ty.close (n : Nat) : Nat → Ty → Ty
  | _, .unit => .unit
  | _, .int => .int
  | k, .res iface set => .res iface (set.map (Reg.close n k))
  -- The content names nothing that ends inside: the checker rejects a function whose result type
  -- has a state with the parameter in its content (`Ty.holds`).
  | k, .state a set => .state a (set.map (Reg.close n k))
  -- The type of a parameter is written by the programmer and names no resource.
  | k, .fn p ret uses => .fn p (ret.close n (k + 1)) (rclose n (k + 1) uses)

/-- Puts the resources `s` in the place of the parameter of the `k`-th enclosing function type. -/
def regsOpen (k : Nat) (s : List Reg) (set : List Reg) : List Reg :=
  set.flatMap fun
    | .bound j => if j = k then s else [.bound j]
    | g => [g]

def ropen (k : Nat) (s : List Reg) (r : RSet) : RSet :=
  r.flatMap fun
    | .res (.bound j) => if j = k then s.map .res else [.res (.bound j)]
    | .carry t (.bound j) => if j = k then s.map (.carry t) else [.carry t (.bound j)]
    | el => [el]

def Ty.open (s : List Reg) : Nat → Ty → Ty
  | _, .unit => .unit
  | _, .int => .int
  | k, .res iface set => .res iface (regsOpen k s set)
  | k, .state a set => .state a (regsOpen k s set)
  | k, .fn p ret uses => .fn p (ret.open s (k + 1)) (ropen (k + 1) s uses)

/-- Whether `g` is in R, or in an error of E. -/
def rnames (g : Reg) (r : RSet) : Bool :=
  r.any fun
    | .res g' => g' == g
    | .carry _ g' => g' == g
    | _ => false

/-- Whether an error of E may carry `g`. -/
def rcarries (g : Reg) (r : RSet) : Bool :=
  r.any fun
    | .carry _ g' => g' == g
    | _ => false

/-- Whether the resource `g` is anywhere in the type: in the set of a resource type, or in the R
or the E of a function type. A value of such a type can reach `g`. -/
def Ty.mentions (g : Reg) : Ty → Bool
  | .res _ set => set.contains g
  | .state a set => a.mentions g || set.contains g
  | .fn p ret uses => p.mentions g || ret.mentions g || rnames g uses
  | _ => false

/-- Whether the content of a state that is in the type mentions the resource `g`. -/
def Ty.holds (g : Reg) : Ty → Bool
  | .state a _ => a.mentions g
  | .fn _ ret _ => ret.holds g
  | _ => false

/-- The resources a value of this type is. -/
def Ty.resSet : Ty → List Reg
  | .res _ set => set
  | .state _ set => set
  | _ => []

def Ty.simple : Ty → Bool
  | .unit | .int => true
  | _ => false

def Ty.isUnit : Ty → Bool
  | .unit => true
  | _ => false

/-- A capability: of a resource, or of a state. -/
def Ty.isRes : Ty → Bool
  | .res .. => true
  | .state .. => true
  | _ => false

/-- A type that the programmer can write under `k` function types: it names no resource of the
context, only the parameters of the function types around it. The type of a parameter names
none of those either. -/
def Ty.written (k : Nat) : Ty → Bool
  | .unit | .int => true
  | .res _ set => set.all fun
      | .bound j => j < k
      | .free _ => false
  | .state a set => a.written 0 && set.all fun
      | .bound j => j < k
      | .free _ => false
  | .fn p ret uses =>
    p.written 0 && ret.written (k + 1) && uses.all fun
      | .res (.bound j) => j < k + 1
      | .res (.free _) => false
      | .carry _ (.bound j) => j < k + 1
      | .carry _ (.free _) => false
      | .eff _ => true
      | .err _ => true

/-- A type that can be the content of a state, under `k` function types: the resources of the
context that it names are among those that `ok` accepts. -/
def Ty.scoped (ok : Nat → Bool) (k : Nat) : Ty → Bool
  | .unit | .int => true
  | .res _ set => set.all fun
      | .bound j => j < k
      | .free l => ok l
  | .state a set => a.scoped ok 0 && set.all fun
      | .bound j => j < k
      | .free l => ok l
  | .fn p ret uses =>
    p.written 0 && ret.scoped ok (k + 1) && uses.all fun
      | .res (.bound j) => j < k + 1
      | .res (.free l) => ok l
      | .carry _ (.bound j) => j < k + 1
      | .carry _ (.free l) => ok l
      | .eff _ => true
      | .err _ => true

/-- Whether `a` can be the content of a state opened in the context `Γ`: it names only resources
that the types of `Γ` name. What is bound later, the with that opens the state cannot name, so a
capability made inside it cannot be put in the state (`[effect.escape]`, E4405). -/
def Ty.contentOk (Γ : Ctx) (a : Ty) : Bool :=
  a.scoped (fun l => Γ.any fun q => q.2.mentions (.free l)) 0

/-- `a` can be used where `b` is expected: a resource that is one of fewer, a function with a
smaller R. -/
def Ty.sub : Ty → Ty → Bool
  | .res i s, .res j t => i == j && s.all fun g => t.contains g
  -- What is put in through one type is taken out through the other: the content is the same.
  | .state a s, .state b t => a == b && s.all fun g => t.contains g
  | .fn p u r, .fn q v s => p == q && u.sub v && rsubset r s
  | a, b => a == b

/-- Whether an argument of type `arg` can be given to a parameter of type `param`.
A resource parameter accepts every resource of its interface: which one it is shows in R. -/
def Ty.accepts (param arg : Ty) : Bool :=
  match param, arg with
  | .res i _, .res j _ => i == j
  | .state a _, .state b _ => a == b
  | p, a => a.sub p

/-- A callback (`[ext.boundary]`): a function on Int and (), whose R has only what the host
gives, the host kinds and Io. It has no Async, as it is Immediate (`[type.effect-bound]`): the
host does not wait for it. It has no effect of the program and no capability: the host may keep
it, and call it after the with of a capability has ended. -/
def Ty.callback : Ty → Bool
  | .fn p ret uses => p.simple && ret.simple && uses.all fun el =>
      match el with
      | .eff x => isHost x && x != "Async"
      | _ => false
  | _ => false

/-- What the callback that an external function takes requires where the host calls it. -/
def ExternDecl.cbNeeds (x : ExternDecl) : RSet :=
  match x.param with
  | .fn _ _ uses => uses
  | _ => []

/-- The type of the argument of an external function. A function passed as a callback may also
have the External of the module of the external function in its R (`[effect.external]`). -/
def ExternDecl.takes (x : ExternDecl) : Ty :=
  match x.param with
  | .fn p ret uses => .fn p ret (uses ++ [.eff x.ext])
  | t => t

/-- The type of the argument that the host gives a callback. -/
def ExternDecl.cbParam (x : ExternDecl) : Ty :=
  match x.param with
  | .fn p _ _ => p
  | _ => .unit

/-! ## Looking up declarations -/

def find (what : String) (l : List (Name × α)) (k : Name) : Except String α :=
  match l.lookup k with
  | some v => pure v
  | none => throw s!"unknown {what} {k}"

def Decls.effOp (d : Decls) (e op : Name) : Except String OpSig := do
  let ed ← find "effect" d.effects e
  match ed.ops.find? (·.name == op) with
  | some sig => pure sig
  | none => throw s!"effect {e} has no operation {op}"

def Decls.effOpen (d : Decls) (e op : Name) : Except String OpenSig := do
  let ed ← find "effect" d.effects e
  match ed.opens.find? (·.name == op) with
  | some sig => pure sig
  | none => throw s!"effect {e} has no scoped operation {op}"

/-- An operation of a resource: an operation of the effect that is its interface. -/
def Decls.resOp (d : Decls) (iface op : Name) : Except String OpSig := d.effOp iface op


/-- The `fails` of an operation of an effect, and of a handler member: nothing when the effect
or the declaration is not there. -/
def Decls.opFails (d : Decls) (e op : Name) : List Name :=
  match d.effects.lookup e with
  | some ed => failsOf ed.fails op
  | none => []

def Decls.openFails (d : Decls) (e op : Name) : List Name :=
  match d.effects.lookup e with
  | some ed => failsOf ed.openFails op
  | none => []

def Decls.scopedFn (d : Decls) (f : Name) : Except String ScopedDecl :=
  find "scoped fn" d.scopedFns f

/-! ## Errors with a field -/

/-- The resources that the error `tag` may carry. -/
def carried (tag : Name) (r : RSet) : List Reg :=
  r.filterMap fun
    | .carry t g => if t = tag then some g else none
    | _ => none

/-- A capability type with the set `s`. Any other type as it is. -/
def Ty.withSet (s : List Reg) : Ty → Ty
  | .res i _ => .res i s
  | .state a _ => .state a s
  | t => t

/-- The type of the field of the error `tag`, where it is raised by code whose E is `r`. -/
def Decls.errTy (d : Decls) (tag : Name) (r : RSet) : Ty := (d.errField tag).withSet (carried tag r)

/-- The E that a declaration states with `fails`, where its parameter has the type `param` and is
one of `gs`. The specification does not say what an error written in `fails` carries
(emela-lang/emela#1066). This is the rule that it has for a capability type in a result type: the
capabilities of the parameters that have the type of the field. The body is checked against it. -/
def Decls.declared (d : Decls) (param : Ty) (gs : List Reg) (fails : List Name) : RSet :=
  fails.flatMap fun t =>
    .err t :: (if (d.errField t).accepts param then gs.map (.carry t) else [])

/-- The resource of a parameter bound at position `n`, when the parameter is a resource. -/
def paramRegs (n : Nat) (pt : Ty) : List Reg := if pt.isRes then [.free n] else []

/-! ## Expressions -/

/-- The type of a parameter as the body sees it: a resource parameter is the resource of its own
binder, at position `n`. -/
def paramTy (n : Nat) : Ty → Ty
  | .res iface _ => .res iface [.free n]
  | .state a _ => .state a [.free n]
  | t => t

/-- The interface of the resource that `acq` gives for an argument of type `ta`, and what
acquiring it puts into R. -/
def acquired (d : Decls) (Γ : Ctx) (acq : Acq) (ta : Ty) : Except String (Name × RSet) :=
  match acq with
  | .fn f => do
    let sd ← d.scopedFn f
    unless sd.paramTy.accepts ta do throw s!"{f}: wrong argument type"
    -- What the dyn handler uses, with the resources of the argument in the place of its parameter.
    -- The errors of its init are errors of the with that opens it.
    pure (sd.iface, ropen 0 ta.resSet sd.uses ++ d.declared sd.paramTy ta.resSet sd.fails)
  | .eff e op => do
    let sig ← d.effOpen e op
    unless sig.param.accepts ta do throw s!"{e}.{op}: wrong argument type"
    -- The name of the effect. Which provider answers is not known here, so the resource may use
    -- every resource it was given. The `fails` of the member is the E of its init.
    pure (sig.iface, runion [.eff e] (ta.resSet.map .res) ++
      d.declared sig.param ta.resSet (d.openFails e op))
  | .res x op =>
    match Γ.lookup x with
    | some (.res i set) => do
      let sig ← d.effOpen i op
      unless sig.param.accepts ta do throw s!"{x}.{op}: wrong argument type"
      -- The resource that makes it, and the resources it was given.
      pure (sig.iface, runion (set.map .res) (ta.resSet.map .res) ++
        d.declared sig.param ta.resSet (d.openFails i op))
    | _ => throw s!"{x} is not a resource"

/-- What is left of E and R after an `escape` with an arm for `tag`, or for every error. -/
def rcatch (tag : Option Name) (r : RSet) : RSet :=
  match tag with
  | some t => r.filter (·.tag? != some t)
  | none => rplain r

def infer (d : Decls) (Γ : Ctx) : Expr → Except String (Ty × RSet)
  | .unit => pure (.unit, [])
  | .int _ => pure (.int, [])
  | .var x =>
    match Γ.lookup x with
    | some t => pure (t, [])
    | none => throw s!"unbound variable {x}"
  | .let_ x e body => do
    let (t, r1) ← infer d Γ e
    let (u, r2) ← infer d ((x, t) :: Γ) body
    pure (u, runion r1 r2)
  | .effOp e op arg => do
    let sig ← d.effOp e op
    let (ta, ra) ← infer d Γ arg
    unless sig.param.accepts ta do throw s!"{e}.{op}: wrong argument type"
    -- Rule 1: the name of the effect enters R. The `fails` of the operation enters E.
    pure (sig.ret, runion ra ([.eff e] ++ (d.opFails e op).map .err))
  | .ext f arg => do
    let xd ← find "external fn" d.externs f
    let (ta, ra) ← infer d Γ arg
    -- E5003: a callback has nothing in its R but what the host gives and that External.
    unless xd.takes.accepts ta do throw s!"{f}: wrong argument type"
    -- `[ext.call]`: what the declaration says of the host enters R, and the External of its
    -- module with it. So does what its callback requires: the host calls it for this call,
    -- during it or after it.
    pure (xd.ret, runion ra ((xd.needs ++ xd.outside).map .eff ++ xd.cbNeeds))
  | .resOp recv op arg => do
    let (tr, rr) ← infer d Γ recv
    match tr with
    | .res iface set =>
      let sig ← d.resOp iface op
      let (ta, ra) ← infer d Γ arg
      unless sig.param.accepts ta do throw s!"{iface}.{op}: wrong argument type"
      -- Rule 1: every resource the receiver may be enters R. The `fails` of the operation
      -- enters E.
      pure (sig.ret, runion (runion rr ra) (set.map .res ++ (d.opFails iface op).map .err))
    | _ => throw s!"{op} is called on a value that is not a resource"
  | .lam x t body => do
    unless t.written 0 do throw "the type of a parameter names a resource"
    let n := Γ.length
    let (u, r) ← infer d ((x, paramTy n t) :: Γ) body
    -- The proof relies on this. No program is known that only this rejects: a state whose content
    -- names the parameter is opened inside the function, and does not leave its with.
    if u.holds (.free n) then throw "the content of a state names the parameter of a function"
    -- Making a function reaches nothing: the R of the body waits in the type, where the resource
    -- of the parameter becomes the parameter of the function type.
    pure (.fn t (u.close n 0) (rclose n 0 r), [])
  | .app f a => do
    let (tf, rf) ← infer d Γ f
    let (ta, ra) ← infer d Γ a
    match tf with
    | .fn p u r =>
      unless p.accepts ta do throw "wrong argument type"
      -- Rule 1: the R of the function enters R, for this argument.
      pure (u.open ta.resSet 0, runion (runion rf ra) (ropen 0 ta.resSet r))
    | _ => throw "a value that is not a function is called"
  | .withBy e x body =>
    match Γ.lookup x with
    | some (.res i set) =>
      if i = e then
        -- `[effect.host]`: nothing but the entry provides a host effect or a host kind.
        if reserved e then throw s!"{e} is not provided by a with"
        else do
          let (t, rb) ← infer d Γ body
          -- spec#74: the effect leaves the R of the body, and the resource that answers enters.
          pure (t, runion (set.map .res) (rremove (.eff e) rb))
      else throw s!"{x} does not implement {e}"
    | _ => throw s!"{x} is not a resource"
  | .fail tag t => do
    -- `[error.fail]`: the tag enters E.
    unless d.errField tag = .unit do throw s!"{tag} has a field"
    if t.simple then pure (t, [.err tag])
    else throw "the model fails only where Int or () is expected"
  | .failWith tag e t => do
    let (te, re) ← infer d Γ e
    unless (d.errField tag).accepts te do throw s!"{tag}: wrong type of the field"
    -- `[type.rules]`: the error records in its tag the capabilities that its field may be.
    if t.simple then pure (t, runion re (.err tag :: te.resSet.map (.carry tag)))
    else throw "the model fails only where Int or () is expected"
  | .panic t =>
    -- `[error.defect]`: a defect is not in the type.
    if t.simple then pure (t, []) else throw "the model panics only where Int or () is expected"
  | .escape tag e h => do
    let (t, r1) ← infer d Γ e
    let (t2, r2) ← infer d Γ h
    -- `[error.escape]`: the errors that the arm takes leave E, and those of the arm enter.
    if t2 = t then pure (t, runion (rcatch tag r1) r2)
    else throw "the arm of an escape has another type"
  | .escapeAs tag x e h => do
    let (t, r1) ← infer d Γ e
    -- What the arm holds is one of what the error may carry, and using it is in R.
    let (t2, r2) ← infer d ((x, d.errTy tag r1) :: Γ) h
    if t2 = t then pure (t, runion (rcatch (some tag) r1) r2)
    else throw "the arm of an escape has another type"
  | .withBind x e body => do
    -- E4402: a host effect, a host kind or External is not bound to a name.
    if reserved e then throw s!"{e} cannot be bound to a name"
    let n := Γ.length
    let (t, rb) ← infer d ((x, .res e [.free n]) :: Γ) body
    -- Rule 3: the identity ends with this with, although what it names lives longer.
    if t.mentions (.free n) then throw s!"the identity {x} leaves the with that made it"
    -- E4405: nor can an error that the body raises.
    if rcarries (.free n) rb then throw s!"an error takes {x} out of the with that made it"
    -- spec#37: the identity leaves the R of the body, and the effect enters: the with requires it.
    pure (t, runion [.eff e] (rremove (.res (.free n)) rb))
  | .withRes (some x) acq arg body => do
    let (ta, ra) ← infer d Γ arg
    let (iface, racq) ← acquired d Γ acq ta
    let n := Γ.length
    let (t, rb) ← infer d ((x, .res iface [.free n]) :: Γ) body
    -- Rule 3: the value of the body cannot be, hold or reach the resource.
    if t.mentions (.free n) then throw s!"resource {x} leaves the with that made it"
    -- E4405: nor can an error that the body raises.
    if rcarries (.free n) rb then throw s!"an error takes {x} out of the with that made it"
    -- Rule 3: the resource leaves the R of the body; what acquiring it needs enters.
    pure (t, runion (runion ra racq) (rremove (.res (.free n)) rb))
  | .withRes none acq arg body => do
    let (ta, ra) ← infer d Γ arg
    let (iface, racq) ← acquired d Γ acq ta
    let (t, rb) ← infer d Γ body
    -- The effect leaves the R of the body; what acquiring needs enters.
    pure (t, runion (runion ra racq) (rremove (.eff iface) rb))

  | .withState x a e body => do
    let (te, re) ← infer d Γ e
    unless a.contentOk Γ do throw s!"the content of the state {x} names a resource not bound here"
    unless te.sub a do throw s!"State({x}): wrong type of the initial value"
    let n := Γ.length
    let (t, rb) ← infer d ((x, .state a [.free n]) :: Γ) body
    -- Rule 3: the state ends with this with.
    if t.mentions (.free n) then throw s!"the state {x} leaves the with that made it"
    -- E4405: nor can an error that the body raises.
    if rcarries (.free n) rb then throw s!"an error takes {x} out of the with that made it"
    pure (t, runion re (rremove (.res (.free n)) rb))
  | .stGet recv => do
    let (tr, rr) ← infer d Γ recv
    match tr with
    -- Rule 1: every state the receiver may be enters R.
    | .state a set => pure (a, runion rr (set.map .res))
    | _ => throw "get is called on a value that is not a state"
  | .stSet recv arg => do
    let (tr, rr) ← infer d Γ recv
    match tr with
    | .state a set =>
      let (ta, ra) ← infer d Γ arg
      -- E4405: a capability made inside the with of the state is not one of those its content names.
      unless ta.sub a do throw "set: wrong type"
      pure (.unit, runion (runion rr ra) (set.map .res))
    | _ => throw "set is called on a value that is not a state"

/-! ## Declarations -/

/-- The type of the argument of a scoped fn or of a scoped operation: Int, (), a resource, or a
state whose content names no resource. -/
def Ty.argOk (t : Ty) : Bool := t.simple || (t.isRes && t.written 0)

def OpSig.simple (sig : OpSig) : Bool := sig.param.simple && sig.ret.simple

/-- Runs a check on every element of a list. -/
def checkAll {α : Type} (l : List α) (f : α → Except String Unit) : Except String Unit :=
  match l with
  | [] => pure ()
  | a :: rest => do
    f a
    checkAll rest f

def must (c : Bool) (msg : String) : Except String Unit := if c then pure () else throw msg

/-- Checks that `impls` implements the operation `sig` with its declared types, using nothing
outside `allowed`. `Γ` is what the implementation sees besides the parameter of the operation. -/
def checkOp (d : Decls) (who : String) (Γ : Ctx) (allowed : RSet)
    (fails : List (Name × List Name)) (impls : List OpImpl) (sig : OpSig) : Except String Unit :=
  match impls.find? (·.op == sig.name) with
  | none => throw s!"{who} does not implement {sig.name}"
  | some oi => do
    let (t, r) ← infer d ((oi.param, sig.param) :: Γ) oi.body
    must (t.sub sig.ret) s!"{who}.{sig.name}: wrong result type"
    -- The E of the body is within the `fails` of the operation (`[effect.handler]`).
    must (rsubset r (allowed ++ (failsOf fails sig.name).map .err))
      s!"{who}.{sig.name} uses more than it states, or fails with more than it declares"

/-- The only resource in `allowed` is the argument, and only when the argument is a resource. -/
def resOnlyArg (pt : Ty) (allowed : RSet) : Bool :=
  allowed.all fun el =>
    match el with
    | .res g => g == .free 0 && pt.isRes
    | .eff _ => true
    | .err _ => true
    | .carry _ g => g == .free 0 && pt.isRes

/-- The parameter, in R. -/
def paramRes (n : Nat) (pt : Ty) : RSet := (paramRegs n pt).map .res

mutual

/-- Checks the body of a dyn handler. `allowed` is what it may use: what it states, and the
resources of the withs that enclose the place being checked. A with that encloses the `provide`
is not checked for what leaves it (rule 3): nothing leaves it, and the resource provided is
released before the one it acquired.

At the `provide`: every operation of `iface` is implemented with the declared types, the
operations and the release use nothing outside `allowed` but `self`, and every scoped operation
of `iface` is implemented by a member, whose body may use what the `provide` may and its own
argument.

`self` is the resource being provided. The operations and the release see it. The setup does not:
the resource is not there yet. The members do not: in a member, `self` is what the member
provides. -/
def checkSetup (d : Decls) (who : String) (iface : Name) : RSet → Ctx → Setup → Except String Unit
  | allowed, Γ, .provide ops fin opens => do
    let ed ← find "effect" d.effects iface
    -- The errors of the init are not errors of what the `provide` has inside: an operation
    -- fails with its own `fails`, a member with its own, and a release with nothing.
    checkAll ed.ops (checkOp d who (("self", .res iface [.free Γ.length]) :: Γ)
      (rplain allowed ++ [.res (.free Γ.length)]) ed.fails ops)
    let (_, r) ← infer d (("self", .res iface [.free Γ.length]) :: Γ) fin
    -- E4007: the E of a release is empty.
    must (rsubset r (rplain allowed ++ [.res (.free Γ.length)]))
      s!"the release of {who} uses more than it states, or can fail"
    must (ed.opens.all fun sig => (opens.find sig.name).isSome)
      s!"{who} does not implement a scoped operation of {iface}"
    checkOpens d who (rplain allowed) Γ ed.opens ed.openFails opens
  | allowed, Γ, .let_ x e rest => do
    let (t, r) ← infer d Γ e
    must (rsubset r allowed) s!"the setup of {who} uses more than it states"
    checkSetup d who iface allowed ((x, t) :: Γ) rest
  | allowed, Γ, .withRes x acq arg rest => do
    let (ta, ra) ← infer d Γ arg
    must (rsubset ra allowed) s!"the setup of {who} uses more than it states"
    let (ifc, racq) ← acquired d Γ acq ta
    must (rsubset racq allowed) s!"the setup of {who} uses more than it states"
    checkSetup d who iface (allowed ++ [.res (.free Γ.length)])
      ((x, .res ifc [.free Γ.length]) :: Γ) rest

  | allowed, Γ, .withState x a e rest => do
    let (t, r) ← infer d Γ e
    must (rsubset r allowed) s!"the setup of {who} uses more than it states"
    must (a.contentOk Γ) s!"{who}: the content of the state {x} names a resource not bound here"
    must (t.sub a) s!"{who}: wrong type of the initial value of the state {x}"
    checkSetup d who iface (allowed ++ [.res (.free Γ.length)])
      ((x, .state a [.free Γ.length]) :: Γ) rest
  | allowed, _, .fail tag => do
    -- The error is one of the `fails` of the dyn handler.
    must (d.errField tag == .unit) s!"{who}: {tag} has a field"
    must (allowed.contains (.err tag)) s!"the setup of {who} fails with more than it declares"
  | _, _, .panic => pure ()
  | allowed, Γ, .branch c a b => do
    let (t, r) ← infer d Γ c
    must (decide (t = Ty.int)) s!"{who}: the model branches on an Int"
    must (rsubset r allowed) s!"the setup of {who} uses more than it states"
    checkSetup d who iface allowed Γ a
    checkSetup d who iface allowed Γ b
  | allowed, Γ, .withBy e x rest =>
    match Γ.lookup x with
    | some (.res i set) =>
      if i = e then
        if reserved e then throw s!"{e} is not provided by a with"
        else do
          -- The resource that answers is one that the dyn handler may use.
          must (rsubset (set.map .res) allowed) s!"the setup of {who} uses more than it states"
          -- Everything inside may use the effect by name, and the dyn handler does not require
          -- it for that: what answers is in front of what the place that runs it provides.
          checkSetup d who iface (allowed ++ [.eff e]) Γ rest
      else throw s!"{x} does not implement {e}"
    | _ => throw s!"{x} is not a resource"
  | allowed, Γ, .withBind x e rest => do
    must (!reserved e) s!"{e} cannot be bound to a name"
    -- The dyn handler requires the effect: it is provided where the dyn handler is opened.
    must (rsubset [.eff e] allowed) s!"the setup of {who} uses more than it states"
    checkSetup d who iface (allowed ++ [.res (.free Γ.length)])
      ((x, .res e [.free Γ.length]) :: Γ) rest

/-- Checks the members of a `provide` against the scoped operations `sigs` of its interface. -/
def checkOpens (d : Decls) (who : String) :
    RSet → Ctx → List OpenSig → List (Name × List Name) → Opens → Except String Unit
  | _, _, _, _, .nil => pure ()
  | allowed, Γ, sigs, fails, .cons op p body rest => do
    match sigs.find? (·.name == op) with
    | none => throw s!"{who}: {op} is not a scoped operation of its interface"
    | some sig =>
      must sig.param.argOk s!"{who}.{op}: the model takes only Int, () or a resource"
      must (!sig.static || body.isStatic)
        s!"{who}.{op}: a static handler member has no setup and no release"
      -- The E of the init of a member is within its `fails`.
      checkSetup d who sig.iface
        (allowed ++ paramRes Γ.length sig.param ++
          d.declared sig.param (paramRegs Γ.length sig.param) (failsOf fails op))
        ((p, paramTy Γ.length sig.param) :: Γ) body
    checkOpens d who allowed Γ sigs fails rest

end

/-- Checks a dyn handler: its argument is Int, () or a resource, the only resource it states is
that argument, and its body is in order. In `allowed`, `Reg.free 0` is the argument. -/
def checkImpl (d : Decls) (who : String) (iface p : Name) (pt : Ty) (allowed : RSet)
    (body : Setup) : Except String Unit := do
  must pt.argOk s!"{who}: the model takes only Int, () or a resource as the argument of a dyn handler"
  must (resOnlyArg pt allowed) s!"{who} uses a resource that it was not given"
  checkSetup d who iface allowed [(p, paramTy 0 pt)] body

/-- In the `uses` of a scoped fn, the only resource is the argument. -/
def argOnly (uses : RSet) : Bool :=
  uses.all fun el =>
    match el with
    | .res g => g == .bound 0
    | .eff _ => true
    -- An error is written in `fails`, not in `uses`.
    | .err _ => false
    | .carry .. => false

def checkScoped (d : Decls) (x : Name × ScopedDecl) : Except String Unit := do
  must (argOnly x.2.uses) s!"{x.1}: a scoped fn uses effects and its argument only"
  must (!x.2.static || (x.2.paramTy.isUnit && x.2.body.isStatic))
    s!"{x.1}: a static handler has no parameter, no setup and no release"
  must (!reserved x.2.iface) s!"{x.1}: no handler implements a host effect, a host kind or External"
  must (isExternal x.2.ext && !isHost x.2.ext && x.2.ext != "release")
    s!"{x.1}: the External of its module"
  -- `[effect.external]`: the External of its module is removed in the bodies of the handler. It
  -- is not among what the handler requires.
  checkImpl d x.1 x.2.iface x.2.param x.2.paramTy
    (ropen 0 [.free 0] x.2.uses ++ [.eff x.2.ext] ++
      d.declared x.2.paramTy (paramRegs 0 x.2.paramTy) x.2.fails) x.2.body

def checkEffect (x : Name × EffectDecl) : Except String Unit := do
  must (x.2.ops.all OpSig.simple) s!"{x.1}: the model has only operations on Int and ()"
  must (x.2.opens.all fun sig => sig.param.argOk)
    s!"{x.1}: the model takes only Int, () or a resource as the argument of a scoped operation"
  must (x.2.opens.all fun sig => !sig.static || sig.param.isUnit)
    s!"{x.1}: a static handler member has no parameter"
  must (!reserved x.1) s!"{x.1}: a host effect, a host kind or External is not declared"
  must (x.2.opens.all fun sig => !reserved sig.iface)
    s!"{x.1}: no handler implements a host effect, a host kind or External"

def checkExtern (x : Name × ExternDecl) : Except String Unit := do
  must ((x.2.param.simple || (x.2.param.callback && !x.2.pure)) && x.2.ret.simple)
    s!"{x.1}: the model has only external functions on Int and (), and callbacks on them"
  must (x.2.kinds.all isHost) s!"{x.1}: the uses clause of an external function has host kinds"
  -- E5005: `pure` is not written on a `suspend fn`.
  must (!(x.2.pure && x.2.suspend)) s!"{x.1}: a suspend fn is not a pure fn"
  must (isExternal x.2.ext && !isHost x.2.ext && x.2.ext != "release")
    s!"{x.1}: the External of its module"

/-- Checks the declarations themselves, without the rule for names in operations (below).
`infer` trusts `requires` and `uses`; this is where they are checked against the bodies. -/
def Decls.wfBase (d : Decls) : Except String Unit := do
  checkAll d.effects checkEffect
  checkAll d.scopedFns (checkScoped d)
  checkAll d.externs checkExtern
  -- The type of a field is one that the programmer can write.
  checkAll d.errors fun x => must (x.2.written 0) s!"{x.1}: the type of its field"

/-! ## An operation uses no effect by name (emela-lang/spec#111)

The body of an operation inside a `provide` does not use an effect by name, and neither does a
member implementation as a whole: its setup, its operations and its release. What they need of
the program is bound in the setup of the top-level dyn handler, and captured
(`with log = Log { provide { ... } }`). The host effects, the host kinds and the External of the
module are bound without being written. The setup and the release of a top-level dyn handler may
use effects by name: they run at the with that opens it.

The operations of a static handler, `handler H: E`, and of a static member of it MAY use an effect
by name. The handler requires it, and it is satisfied at the with that opens the handler
(`[effect.decl]`; `spec/` has a warning for it, W4003, which is not here). A dyn handler member
written directly in a static handler uses no effect by name, and a handler whose dyn member needs
one is a dyn handler itself.

What a with of a member provides by name around its `provide` (`with X by c`) is given to the
setup and to the release of the member, not to its operations.
-/

/-- What the R of an operation or of a member may have: a capability, an error, and by name only
what `own` accepts: the host effects and host kinds, and the External of the module. -/
def okElem (own : Name → Bool) : Elem → Bool
  | .eff x => own x
  | _ => true

def okR (own : Name → Bool) (r : RSet) : Bool := r.all (okElem own)

/-- The same, where the withs around provide the effects `loc` by name. -/
def okIn (own : Name → Bool) (loc : List Name) (r : RSet) : Bool :=
  r.all fun el => okElem own el || match el with
    | .eff x => loc.contains x
    | _ => false

/-- Whether every operation of `iface` that `ops` implements has only that in its R, where `Γ` is
what is bound around the `provide`. -/
def opsOk (d : Decls) (own : Name → Bool) (iface : Name) (Γ : Ctx) (ops : List OpImpl) : Bool :=
  match d.effects.lookup iface with
  | none => false
  | some ed => ed.ops.all fun sig =>
      match ops.find? (·.op == sig.name) with
      | none => false
      | some oi =>
        match infer d ((oi.param, sig.param) :: ("self", .res iface [.free Γ.length]) :: Γ)
            oi.body with
        | .ok (_, r) => okR own r
        | .error _ => false

/-- The same for a release block, which is given what the withs around the `provide` provide by
name (`loc`). An operation is not. -/
def finOk (d : Decls) (own : Name → Bool) (iface : Name) (loc : List Name) (Γ : Ctx) (fin : Expr) : Bool :=
  match infer d (("self", .res iface [.free Γ.length]) :: Γ) fin with
  | .ok (_, r) => okIn own loc r
  | .error _ => false

mutual

/-- The body of a member: its setup, its operations, its release and its own members use nothing
by name, but what a with of the member itself provides (`loc`). `with x = E` in it uses E by
name. -/
def memOk (d : Decls) (own : Name → Bool) (iface : Name) : List Name → Ctx → Setup → Bool
  | loc, Γ, .provide ops fin opens =>
    opsOk d own iface Γ ops && finOk d own iface loc Γ fin &&
      opensOk d own ((d.effects.lookup iface).map (·.opens) |>.getD []) Γ opens
  | loc, Γ, .let_ x e rest =>
    match infer d Γ e with
    | .ok (t, r) => okIn own loc r && memOk d own iface loc ((x, t) :: Γ) rest
    | .error _ => false
  | loc, Γ, .withRes x acq arg rest =>
    match infer d Γ arg with
    | .ok (ta, ra) =>
      match acquired d Γ acq ta with
      | .ok (ifc, racq) =>
        okIn own loc ra && okIn own loc racq && memOk d own iface loc ((x, .res ifc [.free Γ.length]) :: Γ) rest
      | .error _ => false
    | .error _ => false
  | loc, Γ, .withState x a e rest =>
    match infer d Γ e with
    | .ok (_, r) => okIn own loc r && memOk d own iface loc ((x, .state a [.free Γ.length]) :: Γ) rest
    | .error _ => false
  | _, _, .fail _ => true
  | _, _, .panic => true
  | loc, Γ, .branch c a b =>
    match infer d Γ c with
    | .ok (_, r) => okIn own loc r && memOk d own iface loc Γ a && memOk d own iface loc Γ b
    | .error _ => false
  | loc, Γ, .withBy e _ rest => memOk d own iface (e :: loc) Γ rest
  | _, _, .withBind _ _ _ => false

/-- Every member of a `provide`. -/
def opensOk (d : Decls) (own : Name → Bool) (sigs : List OpenSig) : Ctx → Opens → Bool
  | _, .nil => true
  | Γ, .cons op p body rest =>
    (match sigs.find? (·.name == op) with
      | some sig => memOk d own sig.iface [] ((p, paramTy Γ.length sig.param) :: Γ) body
      | none => false) && opensOk d own sigs Γ rest

end

/-- The body of a top-level dyn handler: its setup and its release are free, and the operations
and the members of its `provide` use nothing by name. -/
def topOk (d : Decls) (own : Name → Bool) (iface : Name) : Ctx → Setup → Bool
  | Γ, .provide ops _ opens =>
    opsOk d own iface Γ ops && opensOk d own ((d.effects.lookup iface).map (·.opens) |>.getD []) Γ opens
  | Γ, .let_ x e rest =>
    match infer d Γ e with
    | .ok (t, _) => topOk d own iface ((x, t) :: Γ) rest
    | .error _ => false
  | Γ, .withRes x acq arg rest =>
    match infer d Γ arg with
    | .ok (ta, _) =>
      match acquired d Γ acq ta with
      | .ok (ifc, _) => topOk d own iface ((x, .res ifc [.free Γ.length]) :: Γ) rest
      | .error _ => false
    | .error _ => false
  | Γ, .withState x a _ rest => topOk d own iface ((x, .state a [.free Γ.length]) :: Γ) rest
  | _, .fail _ => true
  | _, .panic => true
  | Γ, .branch _ a b => topOk d own iface Γ a && topOk d own iface Γ b
  | Γ, .withBy _ _ rest => topOk d own iface Γ rest
  | Γ, .withBind x e rest => topOk d own iface ((x, .res e [.free Γ.length]) :: Γ) rest

mutual

/-- The dyn handler members written directly in a static handler, or in a static member of it,
use no effect by name. -/
def dynMembersOk (d : Decls) (own : Name → Bool) (sigs : List OpenSig) : Ctx → Opens → Bool
  | _, .nil => true
  | Γ, .cons op p body rest =>
    (match sigs.find? (·.name == op) with
      | some sig =>
        let Γ' := (p, paramTy Γ.length sig.param) :: Γ
        if sig.static then dynInStatic d own sig.iface Γ' body
        else memOk d own sig.iface [] Γ' body
      | none => false) && dynMembersOk d own sigs Γ rest

/-- The same for the body of a static handler: its own operations are not looked at. -/
def dynInStatic (d : Decls) (own : Name → Bool) (iface : Name) : Ctx → Setup → Bool
  | Γ, .provide _ _ opens =>
    dynMembersOk d own ((d.effects.lookup iface).map (·.opens) |>.getD []) Γ opens
  | _, _ => true

end

/-- A top-level declaration under the rule. -/
def strictDecl (d : Decls) (sd : ScopedDecl) : Bool :=
  -- The External of the module is bound by the declaration of the handler in that module.
  let own := fun x => isHost x || x == sd.ext
  let Γ := [(sd.param, paramTy 0 sd.paramTy)]
  if sd.static then dynInStatic d own sd.iface Γ sd.body else topOk d own sd.iface Γ sd.body

def checkStrict (d : Decls) (x : Name × ScopedDecl) : Except String Unit :=
  must (strictDecl d x.2)
    s!"{x.1}: an operation or a member uses an effect by name (E4301)"

/-- Checks the declarations. -/
def Decls.wf (d : Decls) : Except String Unit := do
  d.wfBase
  checkAll d.scopedFns (checkStrict d)

end Emela
