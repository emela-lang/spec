/-!
# The core language

The part of the language of `spec/` that says which effects, capabilities and errors a computation
may use, with the handlers of the experimental feature `dyn-handler` (`[effect.dyn-handler]`): a
`dyn handler` and its `provide`, and static handlers. What is proved here is proved of this part
only, and `README.md` lists where it differs from `spec/`.

Some names of the model are not those of `spec/`. A resource is what a with acquires, which
`spec/` calls the capability of the handler that the with opened. A `ScopedDecl` (`scoped fn` in
some comments) is a top-level `dyn handler` or `handler`, and a scoped operation of an effect is a
handler member.

An interface is declared once, as an `effect`, and implemented by a `provide`. What a `provide`
gives is a resource: it is acquired by a with and ends with it. The body of the with holds it as
a value, or is given its effect under the name of the effect. A static handler, `handler H: E`,
is a dyn handler without a parameter, a setup or a release.

Only what the rules about effects and resources need. A program of the model is a term of `Expr`;
there is no parser.

Variables have names, and an inner binder may hide an outer one. A resource in a type or in R is
not a name: it is the position in the context of the binder that made it (`Reg.free`), or the
parameter of an enclosing function type (`Reg.bound`). So two binders of the same name are two
resources, and a function type needs no renaming.
-/

namespace Emela

abbrev Name := String

/-- A resource, as types and R see it. -/
inductive Reg where
  /-- The resource of the binder at position `l` of the context. 0 is the outermost binder. -/
  | free (l : Nat)
  /-- The resource given to the parameter of an enclosing function type. 0 is the innermost. -/
  | bound (k : Nat)
  deriving DecidableEq, Repr

/-- An element of what the judgment keeps of a computation: of R, what it requires, and of E, the
errors it can raise. The model keeps the two sets in one list: both are unions over the parts of
an expression, and both are latent in a function type. -/
inductive Elem where
  /-- An effect, given by the caller under its name. -/
  | eff (e : Name)
  | res (g : Reg)
  /-- An error, by its tag: an element of E (`[error.decl]`). -/
  | err (tag : Name)
  /-- The error `tag` may carry the resource `g` in its field: an element of E, beside `err tag`
  (`[type.rules]`: "An error records it in its tag in E"). It is not a use of `g`. -/
  | carry (tag : Name) (g : Reg)
  deriving DecidableEq, Repr

/-- R and E: a set of elements, kept as a list. Order and repetition mean nothing. -/
abbrev RSet := List Elem

def Elem.isErr : Elem → Bool
  | .err _ => true
  | .carry .. => true
  | _ => false

/-- The error that an element of E is about. -/
def Elem.tag? : Elem → Option Name
  | .err t => some t
  | .carry t _ => some t
  | _ => none

/-- R alone: what is left when the errors are taken out. -/
def rplain (r : RSet) : RSet := r.filter (fun el => !el.isErr)

def runion (a b : RSet) : RSet := a ++ b

def rsubset (a b : RSet) : Bool := a.all fun el => b.contains el

/-- The same set. -/
def rsame (a b : RSet) : Bool := rsubset a b && rsubset b a

def rremove (el : Elem) (r : RSet) : RSet := r.filter (· != el)

inductive Ty where
  | unit
  | int
  /-- A resource of the interface `iface`. `set` is the resources the value may be. -/
  | res (iface : Name) (set : List Reg)
  /-- `use State[content]` (`[effect.state]`): the capability of a state that holds a value of the
  type `content`. `set` is the states the value may be. The content is read and written, so a
  state can be used only at the type it was opened with. The resources that `content` names are
  those of binders outside the with that opened the state: never the parameter of a function type
  around it. -/
  | state (content : Ty) (set : List Reg)
  /-- `fn(_: param) -> ret uses { uses }`. In `ret` and `uses`, `Reg.bound 0` is the resource
  given to the parameter. -/
  | fn (param ret : Ty) (uses : RSet)
  deriving DecidableEq, Repr

/-- How an item of a with acquires a resource. -/
inductive Acq where
  /-- `f(arg)`: a scoped fn. -/
  | fn (f : Name)
  /-- `E.op(arg)`: a scoped operation of the effect `E`, reached through its name. -/
  | eff (e op : Name)
  /-- `x.op(arg)`: a scoped operation of the resource that the variable `x` holds. -/
  | res (x op : Name)
  deriving DecidableEq, Repr

inductive Expr where
  | unit
  | int (n : Int)
  | var (x : Name)
  | let_ (x : Name) (e body : Expr)
  /-- `E.op(arg)`: an operation of the effect `E`, reached through its name. -/
  | effOp (e op : Name) (arg : Expr)
  /-- `recv.op(arg)`: an operation of a resource value. -/
  | resOp (recv : Expr) (op : Name) (arg : Expr)
  /-- `|x: t| body`. `t` is written by the programmer and names no resource. -/
  | lam (x : Name) (t : Ty) (body : Expr)
  | app (f a : Expr)
  /-- `with x = acq(arg) { body }` and `with acq(arg) { body }`: acquires a resource for the body,
  and releases it after. With a name, the body holds the resource as the value `x`. Without one,
  the body is given the effect that the resource implements, under its name. -/
  | withRes (x : Option Name) (acq : Acq) (arg body : Expr)
  /-- `with x = E { body }` (emela-lang/spec#37): binds `x` to what provides the effect `E` by
  name here, under an identity that this with makes. It acquires nothing and releases nothing. -/
  | withBind (x : Name) (e : Name) (body : Expr)
  /-- `f(arg)`, where `f` is an external function: a function that the host implements. -/
  | ext (f : Name) (arg : Expr)
  /-- `with E by x { body }` (emela-lang/spec#74): gives the body the effect `E` under its name,
  answered by the resource that the variable `x` holds. It acquires nothing. -/
  | withBy (e : Name) (x : Name) (body : Expr)
  /-- `fail tag`: ends the code around it with the error `tag`, up to the nearest `escape` that
  has an arm for it (`[error.fail]`). `t` is the type that the expression stands for: the model
  has no `Never`. -/
  | fail (tag : Name) (t : Ty)
  /-- `panic(...)`: a defect (`[error.defect]`). It is not in the type, and no `escape` takes
  it. -/
  | panic (t : Ty)
  /-- `e escape { tag -> h }`, and `e escape { _ -> h }` for `none`: the value of `e`, or that of
  `h` when `e` ends with that error (`[error.escape]`). -/
  | escape (tag : Option Name) (e h : Expr)
  /-- `fail tag(field: e)`: the same with an error that has a field (`[error.decl]`). -/
  | failWith (tag : Name) (e : Expr) (t : Ty)
  /-- `e escape { tag(field: x) -> h }`: the arm holds the field of the error as `x`. -/
  | escapeAs (tag x : Name) (e h : Expr)
  /-- `with x = State(e) { body }` (`[effect.state]`): opens a state whose value is that of `e`,
  and binds `x` to its capability until this with ends. `content` is the type argument of State:
  the compiler infers it, and here it is written, with the resources it names. -/
  | withState (x : Name) (content : Ty) (e body : Expr)
  /-- `recv.get()`, on a state. -/
  | stGet (recv : Expr)
  /-- `recv.set(arg)`, on a state. -/
  | stSet (recv arg : Expr)
  deriving Repr

/-! ## Declarations -/

/-- An operation of an effect or of a resource interface. -/
structure OpSig where
  name : Name
  param : Ty
  ret : Ty
  deriving Repr

/-- A member of an effect that makes a resource: `dyn handler name(_: param) -> iface`, or the
static `handler name: iface`, which has no parameter, no setup and no release. -/
structure OpenSig where
  name : Name
  param : Ty
  iface : Name
  static : Bool := false
  deriving Repr

structure EffectDecl where
  ops : List OpSig := []
  opens : List OpenSig := []
  /-- The `fails` of the operations that have one, by the name of the operation. -/
  fails : List (Name × List Name) := []
  /-- The `fails` of the handler members that have one: the E of their init. -/
  openFails : List (Name × List Name) := []
  deriving Repr

/-- The errors that the operation or the member `op` is declared with. -/
def failsOf (l : List (Name × List Name)) (op : Name) : List Name := (l.lookup op).getD []

/-- The implementation of one operation: `fn op(param) { body }`. -/
structure OpImpl where
  op : Name
  param : Name
  body : Expr
  deriving Repr

mutual

/-- The body of a dyn handler (emela-lang/spec#111): code that sets the resource up and ends, on
every path, with one `provide`. The operations, the release and the members of the `provide` see
everything that is bound before it. -/
inductive Setup where
  /-- `provide { ops; release { fin }; members }`. A member is a dyn handler inside the
  `provide`: the resource provided can itself make resources. -/
  | provide (ops : List OpImpl) (fin : Expr) (opens : Opens)
  /-- `x = e`, then the rest. -/
  | let_ (x : Name) (e : Expr) (rest : Setup)
  /-- `with x = acq(arg) { rest }`: a with that encloses the `provide`. The resource it acquires
  lives as long as the one provided, and is released after it. -/
  | withRes (x : Name) (acq : Acq) (arg : Expr) (rest : Setup)
  /-- `with x = E { rest }` (emela-lang/spec#37): binds `x` to what provides the effect `E` by
  name where the dyn handler is opened. The operations of the `provide` see it. -/
  | withBind (x : Name) (e : Name) (rest : Setup)
  /-- `with x = State(e) { rest }`: a with that encloses the `provide` and opens a state. The
  operations, the members and the release see it, and it ends after the resource provided. -/
  | withState (x : Name) (content : Ty) (e : Expr) (rest : Setup)
  /-- A path of the body that ends with the error `tag` instead of reaching a `provide`. -/
  | fail (tag : Name)
  /-- A path of the body that ends with a defect. -/
  | panic
  /-- `if c == 0 { a } else { b }`: each branch ends with its own `provide`. -/
  | branch (c : Expr) (a b : Setup)
  /-- The resource that `x` holds answers the effect `e` by name for everything inside: the rest
  of the setup, and the operations, the members and the release of the `provide`. With
  `withRes`, it is what a with without a name around the `provide` does (emela-lang/spec#111, as
  decided: see `Rule11`). -/
  | withBy (e x : Name) (rest : Setup)

/-- The implementations of scoped operations: `dyn handler op(param) { body }`, one after
another. -/
inductive Opens where
  | nil
  | cons (op param : Name) (body : Setup) (rest : Opens)

end

/-- The implementation of the scoped operation `op`: the name of its parameter and its body. -/
def Opens.find (op : Name) : Opens → Option (Name × Setup)
  | .nil => none
  | .cons o p body rest => if o = op then some (p, body) else rest.find op

/-- The body of a static handler or of a static handler member: a `provide` alone, without a
release. -/
def Setup.isStatic : Setup → Bool
  | .provide _ .unit _ => true
  | _ => false

/-- What a `provide` gave: the operations of the resource, its `release` block and its
members. -/
structure ResImpl where
  ops : List OpImpl
  fin : Expr
  opens : Opens

/-- `dyn handler f(param: paramTy) -> iface`. `uses` is what `body` uses from outside: names of
effects, and `Reg.bound 0` for the resource given as the argument. -/
structure ScopedDecl where
  param : Name
  paramTy : Ty
  iface : Name
  uses : RSet := []
  /-- `handler f: iface`, a static handler: no parameter, no setup, no release. -/
  static : Bool := false
  /-- The External of the module that declares it (`[effect.external]`). -/
  ext : Name := "External"
  /-- `fails`: the E of its init, the code up to the `provide`. -/
  fails : List Name := []
  body : Setup

/-- The names that only the host provides (`[effect.host]`): the host effects Io and Async, and
the host kinds. No handler implements one, and no with takes one out of R: only the entry of a
launch provides them. -/
def isHost (e : Name) : Bool :=
  e == "Io" || e == "Async" || e == "ProcessHost" || e == "PageHost"

/-- What the host gives to `main` (`[effect.with]`): the host effects, and of the host kinds only
ProcessHost. -/
def isMain (e : Name) : Bool :=
  e == "Io" || e == "Async" || e == "ProcessHost"

/-- The External of a module (`[effect.external]`): the effect that stands for the host side
effects of the external functions of that module. The model has one name for each module. Only
the compiler declares them, and only the bodies of the handlers of the module remove them. -/
def isExternal (e : Name) : Bool := e.startsWith "External"

/-- What no handler implements, no with provides and no name binds: the host effects, the host
kinds, and the Externals. And the name under which the interpreter marks a running release, so
that no effect has it. -/
def reserved (e : Name) : Bool := isHost e || isExternal e || e == "release"

/-- `@external fn f(_: param) -> ret` (`[ext.decl]`): a function that the host implements. A
`pure fn` has no host side effects. A `suspend fn` waits for the host. `kinds` are the host kinds
in its uses clause. -/
structure ExternDecl where
  param : Ty
  ret : Ty
  pure : Bool := false
  suspend : Bool := false
  kinds : List Name := []
  /-- The External of the module that declares it. -/
  ext : Name := "External"

/-- What a call of the external function adds to R (`[ext.call]`): nothing for a pure fn;
otherwise Io, Async with it for a suspend fn, and the host kinds of the declaration. -/
def ExternDecl.needs (x : ExternDecl) : List Name :=
  if x.pure then [] else "Io" :: ((if x.suspend then ["Async"] else []) ++ x.kinds)

/-- What a call of the external function requires besides the host: the External of its module,
unless it is a pure fn (`[ext.call]`). -/
def ExternDecl.outside (x : ExternDecl) : List Name :=
  if x.pure then [] else [x.ext]

structure Decls where
  effects : List (Name × EffectDecl) := []
  scopedFns : List (Name × ScopedDecl) := []
  externs : List (Name × ExternDecl) := []
  /-- `error Tag(field: T)`: the errors that have a field, and its type. A capability type is
  written without its set. An error that is not here has no field. -/
  errors : List (Name × Ty) := []

/-- The type of the field of an error; `()` for an error without one. -/
def Decls.errField (d : Decls) (tag : Name) : Ty := (d.errors.lookup tag).getD .unit

end Emela
