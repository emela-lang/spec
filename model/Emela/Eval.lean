import Emela.Syntax
import Emela.Check

/-!
# The interpreter

`eval` runs an expression. It does not look at types: what the checker promises is tested against
what really happens here.

- An operation of an effect goes to the innermost provider of that effect: a resource acquired
  without a name. A static handler opened without a name is one.
- The body of a dyn handler runs up to its `provide`, and the resource it provides keeps what
  the withs of that body provide by name around the `provide`, and what was provided around the
  with that opened it. An operation, a member and the release of the resource run with these, and
  not with what is provided at the place that calls the operation or opens the member
  (`[effect.decl]`, emela-lang/spec#111).
- An operation that no provider answers reaches the entry, and is recorded.
- `with x = E` (emela-lang/spec#37) acquires nothing: `x` is what provides `E` by name there.
- Code ends with a value, with an error (`fail`), with a defect (`panic`) or interrupted. An
  error ends the code around it up to an `escape` with an arm for it; nothing takes a defect or
  an interruption. Every with on the way releases what it acquired.
- A resource is released when the body of its with ends, however it ends: its `release` block
  runs then, with what was provided where its `provide` was reached. A release does not end with
  an error (E4007), and is not interrupted (`[task.interrupt]`).
- An operation on a released resource stops the run with `Err.released`.
- A function is run with the providers of the place that calls it, not of the place that made
  it.
- An external function reaches the host. Called while no body of a handler of its module is
  running, it records an operation of the External of the module (`[effect.external]`). A
  `suspend fn` is a suspension point: an interruption that has arrived takes effect there.
- A function passed to an external function is a callback: the host keeps it, and calls it after
  the program has ended (`[ext.boundary]`).

What the host answers is in the state (`St.host`), and nothing is assumed of it. When the fuel runs
out, `Err.fuel` has what had left the program by then.

`Err.stuck` is what a checked program never reaches: an operation without an implementation, a
value of the wrong kind, an error leaving a release, an interruption inside a release.
-/

namespace Emela

/-- Something that left the program: an operation that reached the host, or an operation on a
resource that was given from outside. -/
inductive Event where
  | eff (e op : Name)
  /-- `id` is the place of the resource in the store. -/
  | res (id : Nat) (op : Name)
  deriving DecidableEq, Repr

mutual

/-- How code ends when it does not end with a value. -/
inductive Stop where
  /-- An error (`[error.fail]`): it ends the code around it up to an `escape` with an arm for
  its tag. `v` is its field, `()` when it has none. -/
  | err (tag : Name) (v : Val)
  /-- A defect (`[error.defect]`): no `escape` takes it. -/
  | defect
  /-- An interruption (`[task.interrupt]`): what is no longer continued unwinds from its next
  suspension point. No `escape` takes it. -/
  | interrupted

inductive Val where
  | unit
  | int (n : Int)
  /-- A resource, by its place in the store. -/
  | res (id : Nat)
  | clo (x : Name) (body : Expr) (env : List (Name × Val))
  /-- Not a value: the code ended with an error or a defect, and nothing took it yet. -/
  | stop (o : Stop)

end

/-- The field of the error, for an arm that holds it. -/
def Stop.field : Stop → Val
  | .err _ v => v
  | _ => .unit

def Val.isStop : Val → Bool
  | .stop _ => true
  | _ => false

def Val.stopOf : Val → Option Stop
  | .stop o => some o
  | _ => none

/-- Whether an `escape` with an arm for `tag`, or for every error, takes `o`. A defect is never
taken. -/
def catches (tag : Option Name) : Stop → Bool
  | .err t _ => match tag with
    | some t' => t == t'
    | none => true
  | .defect => false
  | .interrupted => false

/-- What opening a dyn handler gave: the place of the resource it provides, or how its body
ended before the `provide`. -/
inductive Opened where
  | stopped (o : Stop)
  | got (id : Nat)

def Opened.toList : Opened → List Nat
  | .got id => [id]
  | .stopped _ => []

@[simp] theorem Opened.toList_got (id : Nat) : (Opened.got id).toList = [id] := rfl
@[simp] theorem Opened.toList_stopped (o : Stop) : (Opened.stopped o).toList = [] := rfl

abbrev Env := List (Name × Val)

/-- What answers the operations of an effect: a resource that was acquired without a name. Or,
for the External of a module, that the body of a handler of that module is running. -/
inductive Provider where
  /-- The resource at this place of the store. -/
  | cell (id : Nat)
  /-- The body of a handler of the module is running (`[effect.external]`). -/
  | mark
  /-- A release is running: an interruption does not take effect (`[task.interrupt]`). -/
  | masked
  deriving DecidableEq, Repr

/-- What gives the effects around the running code: (effect, provider), the innermost first. -/
abbrev Stack := List (Name × Provider)

/-- The name under which a running release is marked. No effect has it. -/
def maskName : Name := "release"

/-- Whether a release is running around the code. -/
def masked (hs : Stack) : Bool := hs.any (fun q => q.2 == .masked)

def findHandler (e : Name) : Stack → Option (Provider × Stack)
  | [] => none
  | (e', p) :: rest => if e' = e then some (p, rest) else findHandler e rest

/-- A resource at run time. -/
structure Cell where
  /-- The interface it implements. -/
  iface : Name
  /-- How the operations on the cell leave the program. `none`: they do not; the program made
  the resource. `some none`: a resource given from outside; they are recorded as operations of the
  resource. `some (some e)`: the effect `e` of the host, held as a value (`with x = e`); they are
  recorded as operations of `e`. -/
  given : Option (Option Name) := none
  /-- `none`: the host implements it. -/
  impl : Option ResImpl := none
  /-- What was bound where it was provided: the argument of its dyn handler, and what the setup
  bound before the `provide`. Its operations and its release see this. -/
  env : List (Name × Val) := []
  /-- The providers that its `provide` is inside of, in its dyn handler: the withs around the
  `provide` that provide by name, the innermost first. Its operations, its members and its release
  run with them in front of `base`. -/
  inner : Stack := []
  /-- The providers around the with that acquired it. -/
  base : Stack := []
  released : Bool := false
  /-- A callback that the host keeps (`[ext.boundary]`): the External of the module of the
  external function it was passed to, and the function, with what it captured in `env`. Such a
  cell is not a resource. -/
  cb : Option (Name × Name × Ty × Expr) := none

/-- What an operation or a member of the cell runs with behind `inner`, when code under `hs` calls
the operation or opens the member: what was provided around the with that acquired the cell. Of
`hs` it takes only whether a release is running: what a release calls is not interrupted either
(`[task.interrupt]`). -/
def Cell.outer (c : Cell) (hs : Stack) : Stack :=
  if masked hs then (maskName, .masked) :: c.base else c.base

structure St where
  events : List Event := []
  store : Array Cell := #[]
  /-- The interruption that comes from outside, if one does: after how many more suspension
  points it arrives. `some 0`: it has arrived, and stays. -/
  intr : Option Nat := none
  /-- The numbers that the host will answer with, the next one first: one for each answer, and `0`
  when there are no more. Nothing is known of them. -/
  host : List Int := []
  /-- What each state holds (`[effect.state]`), by its place in the store. It is apart from the
  store: a cell does not change while it lives, and what a state holds does. -/
  mem : Nat → Option Val := fun _ => none

/-- An interruption has arrived. -/
def St.arrived (s : St) : Bool := s.intr == some 0

/-- A suspension point is passed. -/
def St.wait (s : St) : St := { s with intr := s.intr.map Nat.pred }

/-- The host has answered: its next answer is another one. -/
def St.next (s : St) : St := { s with host := s.host.tail }

def St.record (s : St) (ev : Event) : St := { s with events := s.events ++ [ev] }

/-- Adds a cell at the end of the store. -/
def St.alloc (s : St) (c : Cell) : St := { s with store := s.store.push c }

/-- Opens a state that holds `v`. Its cell has no operation of an effect and no release block. -/
def St.allocState (s : St) (v : Val) : St :=
  { s with store := s.store.push { iface := "State" },
           mem := fun i => if i = s.store.size then some v else s.mem i }

/-- Puts `v` in the state at `id`. -/
def St.put (s : St) (id : Nat) (v : Val) : St :=
  { s with mem := fun i => if i = id then some v else s.mem i }

/-- Marks the cell at `id` as released. -/
def St.release (s : St) (id : Nat) : St :=
  { s with store := s.store.modify id fun c => { c with released := true } }

/-- The host keeps a function that was passed to it as a callback: `m` is the External of the
module of the external function, and `p` the type of what the host will give the function. -/
def St.keep (s : St) (m : Name) (p : Ty) : Val → St
  | .clo x body cenv =>
    s.alloc { iface := "", released := true, env := cenv, cb := some (m, x, p, body) }
  | _ => s

inductive Err where
  /-- The fuel ran out. `evs` is what had left the program by then, so that something is known of a
  run that does not end. -/
  | fuel (evs : List Event)
  /-- The run cannot go on: a checked program never gets here. -/
  | stuck (msg : String)
  /-- An operation on a released resource. -/
  | released (id : Nat) (op : Name)
  deriving Repr

/-- The place of the state that a value is, when it still lives, and what the state holds. -/
def stateOf (s : St) (op : Name) : Val → Except Err (Nat × Val)
  | .res id =>
    match s.store[id]? with
    | none => throw (.stuck "no such state")
    | some c =>
      if c.released then throw (.released id op)
      else match s.mem id with
        | some v => pure (id, v)
        | none => throw (.stuck s!"{op} is called on a resource that is not a state")
  | _ => throw (.stuck s!"{op} is called on a value that is not a state")

def orStuck : Except String α → Except Err α
  | .ok a => .ok a
  | .error msg => .error (.stuck msg)

/-- The event of an operation on a cell whose operations leave the program. -/
def givenEvent (g : Option Name) (id : Nat) (op : Name) : Event :=
  match g with
  | none => .res id op
  | some e => .eff e op

/-- What the host gives where a value of the type is expected, when `host` is what it will answer
with (`St.host`): the result of an operation or an external function, or the argument of a
callback. -/
def Ty.answer (host : List Int) : Ty → Val
  | .int => .int (host.headD 0)
  | _ => .unit

/-- The member `op` of the resource at `id`: the interface of what it makes, and its body with
the name of its parameter, what the resource captured, which the body sees too, and the providers
that the body runs with (`inner` and `Cell.outer`). Without a body, the host implements the
resource and what it makes; when the resource was given from outside, the operation is
recorded. -/
def memberOf (d : Decls) (hs : Stack) (store : Array Cell) (id : Nat) (op : Name) :
    Except Err (Name × Option (Name × Setup × Env × Stack × Stack) × Option Event) :=
  match store[id]? with
  | none => throw (.stuck "no such resource")
  | some c =>
    if c.released then throw (.released id op)
    else do
      let sig ← orStuck (d.effOpen c.iface op)
      match c.impl with
      | none => pure (sig.iface, none, c.given.map (givenEvent · id op))
      | some ri =>
        match ri.opens.find op with
        | none => throw (.stuck s!"a resource does not implement {op}")
        | some (p, body) => pure (sig.iface, some (p, body, c.env, c.inner, c.outer hs), none)

/-- Who implements the resource that `acq` gives: its interface, and the body of the dyn handler
with the name of its parameter, what that body sees besides, and the providers it runs with: what
is in front, and what is provided around the with that opens it. Without a body, the host
implements the resource; when no provider answered a scoped operation, the operation is
recorded. -/
def resolve (d : Decls) (hs : Stack) (env : Env) (store : Array Cell) (acq : Acq) :
    Except Err (Name × Option (Name × Setup × Env × Stack × Stack) × Option Event) :=
  match acq with
  | .fn f => do
    let sd ← orStuck (d.scopedFn f)
    -- Its body, and the bodies of the resource it provides, are bodies of a handler of its
    -- module: the External of the module is removed there.
    pure (sd.iface, some (sd.param, sd.body, [], [(sd.ext, .mark)], hs), none)
  | .eff eff op => do
    let sig ← orStuck (d.effOpen eff op)
    match findHandler eff hs with
    | none => pure (sig.iface, none, some (.eff eff op))
    -- A resource that was acquired without a name answers, with its member.
    | some (.cell id, _) => memberOf d hs store id op
    | some (.mark, _) => throw (.stuck s!"{eff} has no members")
    | some (.masked, _) => throw (.stuck s!"{eff} has no members")
  | .res x op =>
    match env.lookup x with
    | some (.res id) => memberOf d hs store id op
    | _ => throw (.stuck s!"{x} is not a resource")

/-- How a release block ended: whether with a defect. It does not end with an error: the E of
a release is empty (E4007). -/
def releaseFlag : Val → Except Err Bool
  | .stop (.err tag _) => throw (.stuck s!"a release ended with the error {tag}")
  -- `[task.interrupt]`: a task is not interrupted while a release is running.
  | .stop .interrupted => throw (.stuck "a release was interrupted")
  | .stop .defect => pure true
  | _ => pure false

/-- The environment of the body of a with of a resource: with a name, the body holds the
resource. -/
def bindEnv (x : Option Name) (id : Nat) (env : Env) : Env :=
  match x with
  | some x => (x, .res id) :: env
  | none => env

/-- The providers around the body of a with of a resource: without a name, the resource answers
the operations of its effect. -/
def bindStack (x : Option Name) (iface : Name) (id : Nat) (hs : Stack) : Stack :=
  match x with
  | some _ => hs
  | none => (iface, .cell id) :: hs

mutual

def eval (d : Decls) : Nat → Env → Stack → Expr → St → Except Err (Val × St)
  | 0, _, _, _, s => throw (.fuel s.events)
  | fuel + 1, env, hs, e, s =>
    match e with
    | .unit => pure (.unit, s)
    | .int n => pure (.int n, s)
    | .var x =>
      match env.lookup x with
      | some v => pure (v, s)
      | none => throw (.stuck s!"unbound variable {x}")
    | .let_ x e body => do
      let (v, s) ← eval d fuel env hs e s
      if v.isStop then pure (v, s)
      else eval d fuel ((x, v) :: env) hs body s
    | .effOp eff op arg => do
      let (va, s) ← eval d fuel env hs arg s
      if va.isStop then pure (va, s) else do
        match findHandler eff hs with
        | none =>
          let sig ← orStuck (d.effOp eff op)
          pure (sig.ret.answer s.host, (s.record (.eff eff op)).next)
        | some (.mark, _) => throw (.stuck s!"{eff} has no operations")
        | some (.masked, _) => throw (.stuck s!"{eff} has no operations")
        | some (.cell id, _) =>
          -- A resource that was acquired without a name answers.
          match s.store[id]? with
          | none => throw (.stuck "no such resource")
          | some c =>
            if c.released then throw (.released id op)
            match c.impl with
            | none =>
              let sig ← orStuck (d.resOp c.iface op)
              pure (sig.ret.answer s.host, match c.given with
                | some g => (s.record (givenEvent g id op)).next
                | none => s.next)
            | some ri =>
              match ri.ops.find? (·.op == op) with
              | none => throw (.stuck s!"a resource does not implement {op}")
              | some oi => eval d fuel ((oi.param, va) :: ("self", .res id) :: c.env) (c.inner ++ c.outer hs) oi.body s
    | .resOp recv op arg => do
      let (r, s) ← eval d fuel env hs recv s
      if r.isStop then pure (r, s) else do
        let (va, s) ← eval d fuel env hs arg s
        if va.isStop then pure (va, s) else do
          match r with
          | .res id =>
            match s.store[id]? with
            | none => throw (.stuck "no such resource")
            | some c =>
              if c.released then throw (.released id op)
              match c.impl with
              | none =>
                let sig ← orStuck (d.resOp c.iface op)
                pure (sig.ret.answer s.host, match c.given with
                  | some g => (s.record (givenEvent g id op)).next
                  | none => s.next)
              | some ri =>
                match ri.ops.find? (·.op == op) with
                | none => throw (.stuck s!"a resource does not implement {op}")
                | some oi => eval d fuel ((oi.param, va) :: ("self", .res id) :: c.env) (c.inner ++ c.outer hs) oi.body s
          | _ => throw (.stuck s!"{op} is called on a value that is not a resource")
    | .lam x _ body => pure (.clo x body env, s)
    | .app f a => do
      let (vf, s) ← eval d fuel env hs f s
      if vf.isStop then pure (vf, s) else do
        let (va, s) ← eval d fuel env hs a s
        if va.isStop then pure (va, s) else do
          match vf with
          | .clo x body cenv => eval d fuel ((x, va) :: cenv) hs body s
          | _ => throw (.stuck "a value that is not a function is called")
    | .ext f arg => do
      let (va, s) ← eval d fuel env hs arg s
      if va.isStop then pure (va, s) else do
        let xd ← orStuck (find "external fn" d.externs f)
        -- The host is reached: what the declaration says of the call is recorded, Io first.
        -- When no body of a handler of its module is running, the External of the module is
        -- recorded too: the call is made outside the handlers of the module.
        let out := if hs.any (fun q => q.1 == xd.ext && q.2 == .mark) then [] else xd.outside
        -- A function passed as a callback: the host keeps it, and may call it after the call
        -- has ended.
        let s := s.keep xd.ext xd.cbParam va
        let s := { s with events := s.events ++ (xd.needs ++ out).map (fun e => Event.eff e f) }
        -- `[task.interrupt]`: a `suspend fn` is a suspension point. An interruption that has
        -- arrived takes effect there, unless a release is running.
        if xd.suspend && s.arrived && !masked hs then pure (.stop .interrupted, s)
        else pure (xd.ret.answer s.host, (if xd.suspend then s.wait else s).next)
    | .withBy e x body =>
      match env.lookup x with
      | some (.res id) => eval d fuel env ((e, .cell id) :: hs) body s
      | _ => throw (.stuck s!"{x} is not a resource")
    | .fail tag _ => pure (.stop (.err tag .unit), s)
    | .panic _ => pure (.stop .defect, s)
    | .escape tag e h => do
      let (v, s) ← eval d fuel env hs e s
      match v.stopOf with
      | some o => if catches tag o then eval d fuel env hs h s else pure (v, s)
      | none => pure (v, s)
    | .failWith tag e _ => do
      let (v, s) ← eval d fuel env hs e s
      if v.isStop then pure (v, s) else pure (.stop (.err tag v), s)
    | .escapeAs tag x e h => do
      let (v, s) ← eval d fuel env hs e s
      match v.stopOf with
      | some o =>
        if catches (some tag) o then eval d fuel ((x, o.field) :: env) hs h s else pure (v, s)
      | none => pure (v, s)
    | .withState x _ e body => do
      let (v, s) ← eval d fuel env hs e s
      if v.isStop then pure (v, s) else do
        let id := s.store.size
        let (v, s) ← eval d fuel ((x, .res id) :: env) hs body (s.allocState v)
        -- The state ends, however the body ended. Its release does nothing.
        pure (v, s.release id)
    | .stGet recv => do
      let (r, s) ← eval d fuel env hs recv s
      if r.isStop then pure (r, s) else do
        let (_, v) ← stateOf s "get" r
        pure (v, s)
    | .stSet recv arg => do
      let (r, s) ← eval d fuel env hs recv s
      if r.isStop then pure (r, s) else do
        let (va, s) ← eval d fuel env hs arg s
        if va.isStop then pure (va, s) else do
          let (id, _) ← stateOf s "set" r
          pure (.unit, s.put id va)
    | .withBind x e body =>
      match findHandler e hs with
      -- A resource provides `e` by name here: `x` is that resource, under another identity.
      | some (.cell id, _) => eval d fuel ((x, .res id) :: env) hs body s
      | some (.mark, _) => throw (.stuck s!"{e} is not bound to a name")
      | some (.masked, _) => throw (.stuck s!"{e} is not bound to a name")
      -- The host provides `e`: `x` is the effect of the host held as a value, until this with ends.
      | none => do
        let id := s.store.size
        let (v, s) ← eval d fuel ((x, .res id) :: env) hs body
          (s.alloc { iface := e, given := some (some e) })
        pure (v, s.release id)
    | .withRes x acq arg body => do
      let (va, s) ← eval d fuel env hs arg s
      if va.isStop then pure (va, s) else do
        let (oid, fins, s) ← openRes d fuel hs env acq va s
        match oid with
        -- The dyn handler ended before its `provide`: what it had acquired is released, and
        -- the with ends as the dyn handler did. Neither the body nor a release block of the
        -- `provide` runs. A defect of a release is the result (`[dyn.defect]`).
        | .stopped o => do
          let (b, s) ← finish d fuel fins s
          pure (.stop (if b then .defect else o), s)
        | .got id => do
          let iface := match s.store[id]? with
            | some c => c.iface
            | none => ""
          let (v, s) ← eval d fuel (bindEnv x id env) (bindStack x iface id hs) body s
          -- The resource is released, then those that its dyn handler acquired around the
          -- `provide`, however the body ended. The with ends as the body did, or with the
          -- defect of a release block (`[dyn.defect]`).
          let (b, s) ← finish d fuel (id :: fins) s
          pure (if b then .stop .defect else v, s)

/-- Runs the body of a dyn handler up to its `provide`. `hs` is what is provided around the with
that opens it, and `inner` what the withs of the body itself provide by name around the place
that runs. Gives the place of the resource provided,
or nothing when the body failed before the `provide`; and the places of the resources that the
withs around that point acquired, the innermost first: they are released in that order, after
the one provided. -/
def setup (d : Decls) :
    Nat → Stack → Stack → Name → Env → Setup → St → Except Err (Opened × List Nat × St)
  | 0, _, _, _, _, _, s => throw (.fuel s.events)
  | fuel + 1, hs, inner, iface, env, b, s =>
    match b with
    | .provide ops fin opens =>
      pure (.got s.store.size, [],
        s.alloc { iface := iface, impl := some ⟨ops, fin, opens⟩, env := env, inner := inner,
                  base := hs })
    | .fail tag => pure (.stopped (.err tag .unit), [], s)
    | .panic => pure (.stopped .defect, [], s)
    | .branch c a b => do
      let (v, s) ← eval d fuel env (inner ++ hs) c s
      match v with
      | .int n =>
        if n = 0 then setup d fuel hs inner iface env a s else setup d fuel hs inner iface env b s
      | .stop o => pure (.stopped o, [], s)
      | _ => throw (.stuck "a branch on a value that is not an Int")
    | .let_ x e rest => do
      let (v, s) ← eval d fuel env (inner ++ hs) e s
      match v.stopOf with
      | some o => pure (.stopped o, [], s)
      | none => setup d fuel hs inner iface ((x, v) :: env) rest s
    | .withRes x acq arg rest => do
      let (va, s) ← eval d fuel env (inner ++ hs) arg s
      match va.stopOf with
      | some o => pure (.stopped o, [], s)
      | none => do
        let (oin, finsIn, s) ← openRes d fuel (inner ++ hs) env acq va s
        match oin with
        | .stopped o => pure (.stopped o, finsIn, s)
        | .got idin => do
          let (o, fins, s) ← setup d fuel hs inner iface ((x, .res idin) :: env) rest s
          pure (o, fins ++ idin :: finsIn, s)
    -- The state ends after the resource that is provided.
    | .withState x _ e rest => do
      let (v, s) ← eval d fuel env (inner ++ hs) e s
      match v.stopOf with
      | some o => pure (.stopped o, [], s)
      | none => do
        let idA := s.store.size
        let (o, fins, s) ← setup d fuel hs inner iface ((x, .res idA) :: env) rest (s.allocState v)
        pure (o, fins ++ [idA], s)
    -- The resource that `x` holds answers `e` by name for everything inside: the rest of the
    -- setup, and the operations, the members and the release of the `provide`.
    | .withBy e x rest =>
      match env.lookup x with
      | some (.res id0) => setup d fuel hs ((e, .cell id0) :: inner) iface env rest s
      | _ => throw (.stuck s!"{x} is not a resource")
    | .withBind x e rest =>
      match findHandler e (inner ++ hs) with
      -- A resource provides `e` by name here: `x` is that resource.
      | some (.cell id0, _) => setup d fuel hs inner iface ((x, .res id0) :: env) rest s
      | some (.mark, _) => throw (.stuck s!"{e} is not bound to a name")
      | some (.masked, _) => throw (.stuck s!"{e} is not bound to a name")
      -- The host provides `e`: `x` is the effect of the host held as a value. It ends after the
      -- resource that is provided, as a resource of a with around the `provide` does.
      | none => do
        let idA := s.store.size
        let (o, fins, s) ← setup d fuel hs inner iface ((x, .res idA) :: env) rest
          (s.alloc { iface := e, given := some (some e) })
        pure (o, fins ++ [idA], s)

/-- Acquires the resource that `acq` gives for the argument `va`. Gives its place, and the places
of the resources to release after it. -/
def openRes (d : Decls) :
    Nat → Stack → Env → Acq → Val → St → Except Err (Opened × List Nat × St)
  | 0, _, _, _, _, s => throw (.fuel s.events)
  | fuel + 1, hs, env, acq, va, s =>
    match resolve d hs env s.store acq with
    | .error err => .error err
    | .ok (iface, none, ev) =>
      let s := match ev with
        | some ev => s.record ev
        | none => s
      pure (.got s.store.size, [], s.alloc { iface := iface })
    | .ok (iface, some (p, body, base, inner, outer), _) =>
      setup d fuel outer inner iface ((p, va) :: base) body s

/-- Releases the resources at `ids`, in that order: the release block of each one runs, and then
the resource ends. The block runs with what was provided where the `provide` of the resource was
reached, whatever is around the place that releases it. It sees `self`: the resource lives until
the block is done. A release block does not end with an error (E4007). When one ends with a
defect, the rest is released all the same; the result says whether one did (`[dyn.defect]`). -/
def finish (d : Decls) : Nat → List Nat → St → Except Err (Bool × St)
  | _, [], s => pure (false, s)
  | 0, _ :: _, s => throw (.fuel s.events)
  | fuel + 1, id :: rest, s =>
    match s.store[id]? with
    | none => throw (.stuck "no such resource")
    | some c => do
      let (f, s) ← (match c.impl with
        | some ri => do
          -- The release runs to its end: an interruption does not take effect in it.
          let (v, s) ← eval d fuel (("self", .res id) :: c.env)
            ((maskName, .masked) :: (c.inner ++ c.base)) ri.fin s
          let f ← releaseFlag v
          pure (f, s)
        | none => pure (false, s))
      let (b, s) ← finish d fuel rest (s.release id)
      pure (f || b, s)

end

/-- Whether the code ended with a defect. -/
def Val.isDefect : Val → Bool
  | .stop .defect => true
  | _ => false

/-- The host calls the callbacks it keeps, after the code that passed them has ended: each one
once, in the order in which they were passed, those that a callback passes included. A defect in
one ends the program, and the rest are not called (`[cmd.build]`). A callback
of an external function of a module runs as the host's call into that module: the External of
the module is removed there (`[effect.external]`). -/
def drain (d : Decls) : Nat → Nat → St → Except Err St
  | 0, _, s => throw (.fuel s.events)
  | fuel + 1, i, s =>
    match s.store[i]? with
    | none => pure s
    | some c =>
      match c.cb with
      | none => drain d fuel (i + 1) s
      | some (m, x, p, body) => do
        let (v, s) ← eval d fuel ((x, p.answer s.host) :: c.env) [(m, .mark)] body s.next
        if v.isDefect then pure s else drain d fuel (i + 1) s

/-- What the host does after a program that ended with `v`: it calls the callbacks it kept, but
not after a defect. -/
def callbacks (d : Decls) (fuel : Nat) (v : Val) (s : St) : Except Err St :=
  if v.isDefect then .ok s else drain d fuel 0 s

/-- The environment and the store for a context whose variables are resources given from outside.
The resource at position `l` of the context is at place `l` of the store. -/
def given (Γ : Ctx) : Env × St :=
  Γ.foldr (init := ([], {})) fun (x, t) (env, st) =>
    let iface := match t with
      | .res i _ => i
      | _ => ""
    ((x, .res st.store.size) :: env,
      { st with store := st.store.push { iface := iface, given := some none } })

/-- Runs `e`, with no handler around it, and then the callbacks that the host kept. Gives what
left the program, and the resources at the end. `intr` is when an interruption arrives, and `host`
what the host answers with. -/
def run (d : Decls) (Γ : Ctx) (e : Expr) (fuel : Nat := 1000) (intr : Option Nat := none)
    (host : List Int := []) : Except Err (List Event × Array Cell) :=
  let (env, st) := given Γ
  match eval d fuel env [] e { st with intr := intr, host := host } with
  | .error err => .error err
  | .ok (v, s) =>
    match callbacks d fuel v s with
    | .error err => .error err
    | .ok s => .ok (s.events, s.store)

/-- What a run let out of the program, also when its fuel ran out before it ended. -/
def seen : Except Err (List Event × Array Cell) → List Event
  | .ok (evs, _) => evs
  | .error (.fuel evs) => evs
  | .error _ => []

/-- How a run ended, without the field of its error. -/
inductive End where
  | err (tag : Name)
  | defect
  | interrupted
  deriving DecidableEq, Repr

def Stop.toEnd : Stop → End
  | .err tag _ => .err tag
  | .defect => .defect
  | .interrupted => .interrupted

/-- How the run of `e` ended: with a value, or with an error or a defect that nothing took. -/
def outcome (d : Decls) (Γ : Ctx) (e : Expr) (fuel : Nat := 1000) (intr : Option Nat := none)
    (host : List Int := []) : Except Err (Option End) :=
  let (env, st) := given Γ
  (fun (v, _) => v.stopOf.map Stop.toEnd) <$> eval d fuel env [] e { st with intr := intr, host := host }

/-- Whether the run of `e` ended with an error that is not in `r`. -/
def errOutside (d : Decls) (Γ : Ctx) (e : Expr) (r : RSet) (host : List Int := []) :
    Bool :=
  match outcome d Γ e 1000 none host with
  | .ok (some (.err tag)) => !r.contains (.err tag)
  | _ => false

end Emela
