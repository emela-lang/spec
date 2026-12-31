import Emela.Sample

/-!
# The items of a with, and layers (`[effect.with]`, `[effect.label]`, `[effect.layer]`)

`Expr` has a with of one item. `desugar` turns a with of a list of items into withs of one item, one
inside another: it drops the items that a later one overrides, evaluates the arguments first, and
puts the rest in the order of their requirements. A layer is expanded into its items before that.
So what is proved of `Expr` holds for such a with. `Rule19` compares what `desugar` gives with the
row of `with` in `[type.rules]`, which is about the list.

The names that `desugar` makes begin with `%`. No program has such a name.
-/

namespace Emela

/-- The source `S` of an item `X by S`. -/
inductive Src where
  /-- `H(arg)`, `F.M(arg)`, `c.M(arg)`: a handler that the item opens. -/
  | open_ (acq : Acq) (arg : Expr)
  /-- An effect or a label: what provides it by name. -/
  | eff (y : Name)
  /-- A capability that the variable `c` holds. -/
  | cap (c : Name)

inductive Item where
  /-- `H(arg)`, `F.M(arg)`, `c.M(arg)`, and `x = ` before one of them. -/
  | open_ (x : Option Name) (acq : Acq) (arg : Expr)
  /-- `X by S`: X is an effect or a label. -/
  | by_ (X : Name) (s : Src)
  /-- `x = E`: E is an effect or a label. -/
  | bind (x e : Name)
  /-- `L(args)`: a layer. -/
  | layer (l : Name) (args : List Expr)

/-- An item of a layer: a handler or a handler member to open, or another layer. It has no name,
and it is not an item `X by S`. -/
inductive LItem where
  | open_ (acq : Acq) (arg : Expr)
  | layer (l : Name) (args : List Expr)

structure LayerDecl where
  params : List (Name × Ty) := []
  items : List LItem

abbrev Layers := List (Name × LayerDecl)

/-- What an item does, once its arguments are bound. `id` is the name of its argument. -/
inductive Act where
  | open_ (x : Option Name) (acq : Acq)
  | byOpen (X : Name) (acq : Acq)
  | byEff (X y : Name)
  | byCap (X : Name)
  | bind (x e : Name)

/-- An item after the layers are expanded. -/
structure Flat where
  id : Name
  act : Act
  /-- What is evaluated before any init: the argument, and the capability that it opens a member
  of or that serves `X`. -/
  binds : List (Name × Expr) := []
  /-- The bindings of the layers that it comes from, the outermost first. -/
  outer : List (Name × Expr) := []
  /-- What it provides by name. -/
  prov : List Name
  /-- What it requires by name. -/
  req : List Name

/-- The interface of what `acq` opens, and the effects it requires by name. -/
def opens (d : Decls) (Γ : Ctx) : Acq → Except String (Name × List Name)
  | .fn f => do
    let sd ← d.scopedFn f
    pure (sd.iface, sd.uses.filterMap fun | .eff e => some e | _ => none)
  | .eff e op => do
    let sig ← d.effOpen (d.base e) op
    pure (sig.iface, [e])
  | .res c op =>
    match Γ.lookup c with
    | some (.res i _) => do
      let sig ← d.effOpen i op
      pure (sig.iface, [])
    | _ => throw s!"{c} is not a capability"

/-- The capability in `acq` under the name `%id.c`, and the binding of that name. -/
def outside (id : Name) (look : Name → Expr) : Acq → Acq × List (Name × Expr)
  | .res c op => (.res s!"{id}.c" op, [(s!"{id}.c", look c)])
  | a => (a, [])

/-- `e` where the parameters `ps` of a layer are bound: to what `%id.p` holds. -/
def inLayer (id : Name) (ps : List (Name × Ty)) (e : Expr) : Expr :=
  ps.foldr (fun p e => .let_ p.1 (.var s!"{id}.{p.1}") e) e

/-- The arguments of a layer, one for each parameter (E4104). -/
def layerArgs (d : Decls) (Γ : Ctx) (l : Name) :
    List (Name × Ty) → List Expr → Except String Unit
  | [], [] => pure ()
  | (p, t) :: ps, a :: as => do
    let (ta, _) ← infer d Γ a
    must (t.accepts ta) s!"{l}: wrong type for {p}"
    layerArgs d Γ l ps as
  | _, _ => throw s!"{l}: the number of arguments is wrong (E4104)"

/-- Checks an item that opens a handler, whether or not a later one overrides it. -/
def openOk (d : Decls) (Γ : Ctx) (acq : Acq) (arg : Expr) : Except String RSet := do
  let (ta, ra) ← infer d Γ arg
  let _ ← acquired d Γ acq ta
  pure ra

/-- The context of the items of a layer: its parameters. -/
def LayerDecl.ctx (ld : LayerDecl) : Ctx :=
  ld.params.foldl (fun Γ p => (p.1, paramTy Γ.length p.2) :: Γ) []

/-- Expands a layer into its items. `id` is the name of this use of it, and `outer` what is bound
around it, its parameters included. -/
def expand (d : Decls) (L : Layers) : Nat → Name → List (Name × Expr) → Name →
    Except String (List Flat)
  -- E4103: more layers inside one another than there are.
  | 0, _, _, l => throw s!"layers include each other: {l} (E4103)"
  | fuel + 1, id, outer, l => do
    let ld ← find "layer" L l
    let parts ← ld.items.zipIdx.mapM fun (it, k) => do
      let idk := s!"{id}.{k}"
      match it with
      | .open_ acq arg =>
        match acq with
        | .eff e _ => must (!d.isLabel e) s!"{l}: a layer opens no member of a label"
        | _ => pure ()
        let (i, req) ← opens d ld.ctx acq
        -- The arguments are pure expressions: E and R are empty.
        let ra ← openOk d ld.ctx acq arg
        must ra.isEmpty s!"{l}: an argument in a layer is not a pure expression"
        let (acq', bc) := outside idk (fun c => .var s!"{id}.{c}") acq
        pure [{ id := idk, act := .open_ none acq', outer := outer, prov := [i], req := req,
                binds := bc ++ [(idk, inLayer id ld.params arg)] : Flat }]
      | .layer m args => do
        let md ← find "layer" L m
        layerArgs d ld.ctx m md.params args
        for a in args do
          let (_, ra) ← infer d ld.ctx a
          must ra.isEmpty s!"{l}: an argument in a layer is not a pure expression"
        expand d L fuel idk
          (outer ++ (md.params.zip args).map fun (p, a) => (s!"{idk}.{p.1}", inLayer id ld.params a)) m
    pure parts.flatten

/-- Expands an item of a with. -/
def Item.flat (d : Decls) (L : Layers) (Γ : Ctx) (id : Name) : Item → Except String (List Flat)
  | .open_ x acq arg => do
    let (i, req) ← opens d Γ acq
    let _ ← openOk d Γ acq arg
    let (acq', bc) := outside id .var acq
    pure [{ id := id, act := .open_ x acq', prov := if x.isSome then [] else [i], req := req,
            binds := bc ++ [(id, arg)] }]
  | .by_ X (.open_ acq arg) => do
    let (i, req) ← opens d Γ acq
    let _ ← openOk d Γ acq arg
    must (i = d.base X) s!"the source of {X} does not provide it (E4203)"
    let (acq', bc) := outside id .var acq
    pure [{ id := id, act := .byOpen X acq', prov := [X], req := req, binds := bc ++ [(id, arg)] }]
  | .by_ X (.eff y) => do
    must (X != y) s!"the source of {X} is itself (E4203)"
    must (d.base X = d.base y) s!"the source of {X} does not provide it (E4203)"
    pure [{ id := id, act := .byEff X y, prov := [X], req := [y] }]
  | .by_ X (.cap c) =>
    match Γ.lookup c with
    | some (.res i _) => do
      must (i = d.base X) s!"the source of {X} does not provide it (E4203)"
      pure [{ id := id, act := .byCap X, prov := [X], req := [], binds := [(id, .var c)] }]
    | _ => throw s!"{c} is not a capability"
  | .bind x e => pure [{ id := id, act := .bind x e, prov := [], req := [e] }]
  | .layer l args => do
    let ld ← find "layer" L l
    layerArgs d Γ l ld.params args
    expand d L (L.length + 1) id ((ld.params.zip args).map fun (p, a) => (s!"{id}.{p.1}", a)) l

/-- The items that no later one overrides: none after it provides the same effect or label. A
named item provides nothing by name, so nothing overrides it. -/
def kept : List Flat → List Flat
  | [] => []
  | f :: rest => if rest.any (fun g => g.prov.any f.prov.contains) then kept rest else f :: kept rest

/-- Whether `f` comes after `g`: `g` provides what `f` requires. What `f` requires and provides
itself is satisfied from outside. -/
def Flat.after (f g : Flat) : Bool := g.id != f.id && g.prov.any f.req.contains

/-- The order of the inits: again and again, the first item as written that comes after none of
those left. Without one, the requirements form a cycle (E4101). -/
def arrange : Nat → List Flat → Except String (List Flat)
  | _, [] => pure []
  | 0, _ => throw "the requirements of the items form a cycle (E4101)"
  | fuel + 1, fs =>
    match fs.find? (fun f => !fs.any f.after) with
    | none => throw "the requirements of the items form a cycle (E4101)"
    | some f => do
      let rest ← arrange fuel (fs.filter (·.id != f.id))
      pure (f :: rest)

/-- The with of one item. -/
def Flat.around (f : Flat) (body : Expr) : Expr :=
  let h := s!"{f.id}.h"
  match f.act with
  | .open_ x acq => .withRes x acq (.var f.id) body
  | .byOpen X acq => .withRes (some h) acq (.var f.id) (.withBy X h body)
  | .byEff X y => .withBind h y (.withBy X h body)
  | .byCap X => .withBy X f.id body
  | .bind x e => .withBind x e body

/-- The labels and effects that the items `X by S` provide. -/
def byNames (items : List Item) : List Name :=
  items.filterMap fun | .by_ X _ => some X | _ => none

/-- The names that the items bind. -/
def Item.bound (items : List Item) : List Name :=
  items.filterMap fun | .open_ x _ _ => x | .bind x _ => some x | _ => none

def distinct : List Name → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinct xs

/-- The items of a with, expanded, without those that a later one overrides. -/
def flatten (d : Decls) (L : Layers) (Γ : Ctx) (items : List Item) : Except String (List Flat) := do
  must (!items.isEmpty) "a with has an item"
  must (distinct (byNames items)) "two items provide the same name with `by` (E4204)"
  -- `spec/` does not say this. The compiler rejects it, and without it what the name means in the
  -- body depends on the order of the inits.
  must (distinct (Item.bound items)) "two items bind the same name (E2109)"
  let fs ← items.zipIdx.mapM fun (it, k) => it.flat d L Γ s!"%{k}"
  pure (kept fs.flatten)

/-- `with items { body }`, where `Γ` is what is bound around it. The arguments of a layer are
evaluated once, when an item of the layer is left. -/
def desugar (d : Decls) (L : Layers) (Γ : Ctx) (items : List Item) (body : Expr) :
    Except String Expr := do
  let fs ← flatten d L Γ items
  let sorted ← arrange fs.length fs
  let binds := fs.foldl (init := []) fun bs f =>
    bs ++ (f.outer ++ f.binds).filter fun b => !bs.any (·.1 == b.1)
  pure (binds.foldr (fun b e => .let_ b.1 b.2 e) (sorted.foldr Flat.around body))

/-- Checks the declaration of a layer: what `expand` checks, that no two items provide the same
effect (E4102), and that the requirements have no cycle (E4101). -/
def checkLayer (d : Decls) (L : Layers) (x : Name × LayerDecl) : Except String Unit := do
  must (distinct (x.2.params.map (·.1))) s!"{x.1}: a parameter is declared twice (E2109)"
  must (x.2.params.all fun p => p.2.argOk && p.2.noLabel d) s!"{x.1}: the type of a parameter"
  let fs ← expand d L (L.length + 1) "%" [] x.1
  must (distinct (fs.flatMap (·.prov))) s!"{x.1}: two items provide the same effect (E4102)"
  let _ ← arrange fs.length fs

def checkLayers (d : Decls) (L : Layers) : Except String Unit := checkAll L (checkLayer d L)

end Emela
