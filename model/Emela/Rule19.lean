import Emela.Rule18

/-!
# A with of several items, and layers (`[effect.with]`, `[effect.label]`, `[effect.layer]`)

`desugar` (`Items`) turns a with of several items into withs of one item. Here its result is
compared with what `[type.rules]` says of the list: `rowOf` computes the R of the row
`with H { e }` from the items, without the withs that `desugar` makes.
-/

namespace Emela.Rule19
open Sample Rule18

/-! ## The row of `with` in `[type.rules]` -/

/-- The capabilities and the errors that `acq` adds for an argument of type `ta`: captures(H),
which has every capability of the argument, the capability that a member is opened of, and the E of
the init. What it requires by name is `Flat.req`. It is written here without `acquired`. -/
def besides (d : Decls) (Γ : Ctx) (acq : Acq) (ta : Ty) : Except String RSet := do
  let fails ← match acq with
    | .fn f => do pure ((← d.scopedFn f).fails.map Elem.err)
    | .eff e op => pure ((d.openFails (d.base e) op).map .err)
    | .res c op =>
      match Γ.lookup c with
      | some (.res i set) => pure (set.map .res ++ (d.openFails i op).map .err)
      | _ => throw s!"{c} is not a capability"
  pure (ta.resSet.map .res ++ fails)

/-- E and R of what the items evaluate outside the with, in `Γ`, and captures and the E of the
inits, for the items `fs` that are left. -/
def rowArgs (d : Decls) (Γ : Ctx) (fs : List Flat) : Except String RSet := do
  let mut Γ' := Γ
  let mut r : RSet := []
  let mut seen : List Name := []
  for f in fs do
    for (x, e) in f.outer ++ f.binds do
      unless seen.contains x do
        let (t, re) ← infer d Γ' e
        r := r ++ re
        Γ' := (x, t) :: Γ'
        seen := x :: seen
    let ta := (Γ'.lookup f.id).getD .unit
    match f.act with
    | .open_ _ acq | .byOpen _ acq => r := r ++ (← besides d Γ' acq ta)
    | .byCap _ => r := r ++ ta.resSet.map .res
    | _ => pure ()
  pure r

/-- The capabilities of the named items: x, and its effect. -/
def named (d : Decls) (Γ : Ctx) : List Item → Except String Ctx
  | [] => pure []
  | .open_ (some x) acq _ :: rest => do
    let (i, _) ← opens d Γ acq
    pure ((x, .res i []) :: (← named d Γ rest))
  | .bind x e :: rest => do pure ((x, .res (d.base e) []) :: (← named d Γ rest))
  | _ :: rest => named d Γ rest

/-- The R of the row: Ra, captures(H), requires(H) without what the other items provide, and the R
of the body without provides(H) and without the capabilities of the items. -/
def rowOf (d : Decls) (L : Layers) (Γ : Ctx) (items : List Item) (body : Expr) :
    Except String RSet := do
  let fs ← flatten d L Γ items
  let r ← rowArgs d Γ fs
  let req := fs.flatMap fun f =>
    f.req.filter fun e => !fs.any fun g => g.id != f.id && g.prov.contains e
  let Γb := (← named d Γ items).foldl (init := Γ) fun Γ' (x, t) =>
    match t with
    | .res i _ => (x, .res i [.free Γ'.length]) :: Γ'
    | t => (x, t) :: Γ'
  let (_, rb) ← infer d Γb body
  let prov := fs.flatMap (·.prov)
  pure (r ++ req.map .eff ++ rb.filter fun
    | .eff e => !prov.contains e
    | .res (.free l) => l < Γ.length
    | _ => true)

/-! ## The declarations of the tests -/

/-- `layer Base { Fixed; Stamped }`, `layer App(n: Int) { Files.open(n); Base() }`, and others. -/
def layers : Layers := [
  -- The order of the list has no meaning: Stamped requires the Clock of Fixed.
  ("Base", { items := [.open_ (.fn "Stamped") .unit, .open_ (.fn "Fixed") .unit] }),
  ("App", { params := [("n", .int)],
            items := [.open_ (.eff "Files" "open") (.var "n"), .open_ (.fn "MemFiles") .unit,
                      .layer "Base" []] }),
  -- A requirement that the layer does not meet stays: Log.
  ("Open", { items := [.open_ (.fn "Noisy") .unit] }),
  -- A capability as a parameter: what the item captures is in the R of the with.
  ("Over", { params := [("src", .res "ReadFile" [])],
             items := [.open_ (.fn "buffer") (.var "src")] }),
  -- A member of a capability that the layer is given.
  ("Inside", { params := [("dir", .res "Files" []), ("n", .int)],
               items := [.open_ (.res "dir" "open") (.ext "len" (.var "n"))] }),
  ("Twice", { params := [("n", .int)], items := [.layer "App" [.ext "len" (.var "n")]] })]

#guard (checkLayers decls18 layers).toOption.isSome

/-- `with items { body }` -/
def with_ (items : List Item) (body : Expr) : Option Expr :=
  (desugar decls18 layers Γ items body).toOption

def hasW (items : List Item) (body : Expr) (r : RSet) : Bool :=
  match with_ items body with
  | some e => hasL e r
  | none => false
def eventsW (items : List Item) (body : Expr) : Option (List Event) :=
  (with_ items body).bind eventsL
def rejectsW (items : List Item) (body : Expr) : Bool :=
  match with_ items body with
  | some e => (rOf e).isNone
  | none => true

def H (h : Name) : Item := .open_ none (.fn h) .unit
def as (x h : Name) : Item := .open_ (some x) (.fn h) .unit
def logs : Expr := info (.int 0)

/-! ## The order of the items -/

-- Stamped requires Clock, which Fixed provides, written before it or after it.
#guard hasW [H "Fixed", H "Stamped"] logs []
#guard hasW [H "Stamped", H "Fixed"] logs []
#guard eventsW [H "Stamped", H "Fixed"] logs == some []
-- A named item provides nothing by name.
#guard hasW [H "Stamped", as "c" "Fixed"] logs [.eff "Clock"]
-- What an item requires and provides itself is satisfied from outside.
#guard hasW [H "Loud"] now [.eff "Clock", .eff "Log"]
-- E4101: Noisy requires Log, and Stamped requires Clock.
#guard with_ [H "Noisy", H "Stamped"] now |>.isNone
-- With a name, Stamped provides no Log: there is no cycle, and Log is required from outside.
#guard hasW [H "Noisy", as "l" "Stamped"] now [.eff "Log"]

/-! ## A later item without a name overrides -/

#guard hasW [H "Noisy", H "Fixed"] now []
#guard hasW [H "Fixed", H "Noisy"] now [.eff "Log"]
-- Its arguments are not evaluated, and are not in E and R. They are checked all the same.
def cellOf (e : Expr) : Item := .open_ none (.fn "cell") e
def readN : Expr := .effOp "ReadFile" "read" (.int 1)
#guard hasW [cellOf now, cellOf (.int 1)] readN []
#guard eventsW [cellOf now, cellOf (.int 1)] readN == some []
#guard rejectsW [cellOf (.var "nothing"), cellOf (.int 1)] readN
#guard rejectsW [cellOf .unit, cellOf (.int 1)] readN
-- A named item is not overridden.
#guard hasW [.open_ (some "c") (.fn "cell") now, cellOf (.int 1)] readN [.eff "Clock"]

/-! ## The arguments are evaluated first, outside the with -/

-- Fixed provides Clock to the body, not to the argument.
#guard hasW [H "Fixed", cellOf now] readN [.eff "Clock"]
#guard eventsW [H "Fixed", cellOf now] readN == some [.eff "Clock" "now"]
-- In the order written, whatever the order of the inits, and before them.
#guard eventsW [ .open_ (some "s") (.fn "stamped") (seq "t" logs (.int 1)), cellOf now ] (.int 0)
  == some [.eff "Log" "info", .eff "Clock" "now", .eff "Clock" "now"]
-- A capability of a named item is not in scope in the other items (E2101).
#guard rejectsW [as "m" "MemFiles", .open_ (some "f") (.res "m" "open") (.int 1)] (.int 0)
#guard rejectsW [as "s" "Stamped", .by_ "AuditLog" (.cap "s")] (.int 0)
-- The outer variable of that name is what the item means.
#guard hasW [.open_ (some "a") (.fn "cell") (.int 1), .open_ (some "y") (.fn "buffer") (.var "a")]
  (.int 0) [ra, .eff "Clock"]

/-! ## The capabilities of an argument are in R, used or not (captures(H)) -/

/-- `dyn handler idle(src: use ReadFile) -> ReadFile`, which does nothing with `src`. -/
def declsIdle : Decls :=
  let idle : ScopedDecl :=
    { param := "src", paramTy := .res "ReadFile" [], iface := "ReadFile", body := prov [⟨"read", "n", .var "n"⟩] }
  { decls18 with scopedFns := ("idle", idle) :: decls18.scopedFns }
#guard !Rule5.rejected declsIdle
def idleOf (e : Expr) : List Item := [.open_ none (.fn "idle") e]
def rIdle (its : List Item) : Option RSet :=
  (desugar declsIdle layers Γ its readN).toOption.bind fun e => (infer declsIdle Γ e).toOption.map (·.2)
#guard (rIdle (idleOf (.var "a"))).any (rsame · [ra])
#guard ((rowOf declsIdle layers Γ (idleOf (.var "a")) readN).toOption).any (rsame · [ra])
-- An item that a later one overrides captures nothing.
#guard (rIdle (idleOf (.var "a") ++ idleOf (.var "b"))).any (rsame · [rb])

/-! ## `X by S` -/

-- The example of `[effect.label]`: `with SystemConsole, AuditLog by FileLog, DebugLog by Console`.
def two : Expr := seq "t" (infoAs "AuditLog") (infoAs "DebugLog")
def example1 : List Item :=
  [H "Stamped", .by_ "AuditLog" (.open_ (.fn "Stamped") .unit), .by_ "DebugLog" (.eff "Log")]
#guard hasW example1 two [.eff "Clock"]
#guard eventsW example1 two == some [.eff "Clock" "now", .eff "Clock" "now"]
-- `L by E` and `E by L`.
#guard hasW [.by_ "AuditLog" (.eff "Log")] (infoAs "AuditLog") [.eff "Log"]
#guard hasW [.by_ "Log" (.eff "AuditLog")] logs [.eff "AuditLog"]
#guard eventsW [.by_ "Log" (.eff "AuditLog")] logs == some [.eff "AuditLog" "info"]
#guard hasW [.by_ "DebugLog" (.eff "AuditLog")] (infoAs "DebugLog") [.eff "AuditLog"]
-- Written before what provides Log, it is after it.
#guard hasW [.by_ "AuditLog" (.eff "Log"), H "Stamped"] (infoAs "AuditLog") [.eff "Clock"]
-- The item provides X alone.
#guard hasW [.by_ "AuditLog" (.open_ (.fn "Stamped") .unit)] logs [.eff "Clock", .eff "Log"]
-- A source that requires X takes it from outside, and its other requirements from the with.
#guard hasW [.by_ "Clock" (.open_ (.fn "Loud") .unit)] now [.eff "Clock", .eff "Log"]
#guard hasW [.by_ "Clock" (.open_ (.fn "Loud") .unit), H "MemFiles"] now [.eff "Clock", .eff "Log"]
-- A handler member as the source, and one of a label.
#guard hasW [.by_ "ReadFile" (.open_ (.eff "TempFiles" "open") (.int 1))] readN [.eff "TempFiles"]
#guard hasW [H "MemFiles", .by_ "TempFiles" (.eff "Files"), .open_ none (.eff "TempFiles" "open") (.int 1)]
  readN [.eff "Log"]
-- A capability: it is in R.
#guard hasW [.by_ "ReadFile" (.cap "a")] readN [ra]
#guard eventsW [.by_ "ReadFile" (.cap "a")] readN == some [.res 0 "read"]
-- It overrides, and is overridden.
#guard hasW [H "Noisy", .by_ "Clock" (.open_ (.fn "Fixed") .unit)] now []
#guard hasW [.by_ "Clock" (.open_ (.fn "Noisy") .unit), H "Fixed"] now []
-- E4203: the source is X itself, or does not provide it.
#guard rejectsW [.by_ "Log" (.eff "Log")] logs
#guard rejectsW [.by_ "AuditLog" (.eff "Clock")] logs
#guard rejectsW [.by_ "AuditLog" (.open_ (.fn "Fixed") .unit)] logs
#guard rejectsW [.by_ "AuditLog" (.cap "a")] logs
-- E4204: the same X twice.
#guard rejectsW [.by_ "AuditLog" (.eff "Log"), .by_ "AuditLog" (.eff "DebugLog")] logs
-- E2106: a host effect.
#guard rejectsW [.by_ "Io" (.eff "Log")] logs
-- A cycle through a label.
#guard rejectsW [.by_ "AuditLog" (.eff "DebugLog"), .by_ "DebugLog" (.eff "AuditLog")] logs

/-! ## `x = E` with other items -/

-- It binds what an item of the same with provides, written before it or after it.
#guard hasW [.bind "x" "Log", H "Stamped"] (infoOn "x" (.int 0)) [.eff "Clock"]
#guard hasW [.bind "x" "Log"] (infoOn "x" (.int 0)) [.eff "Log"]
#guard hasW [.bind "x" "AuditLog", .by_ "AuditLog" (.eff "Log")] (infoOn "x" (.int 0)) [.eff "Log"]
#guard rejectsW [.bind "x" "Log", H "Stamped"] (.var "x")

/-! ## The same name twice

Without the rule, the inits of `x = Stamped, x = Fixed, Fixed` run in the order of the second, the
third and the first, and `x` in the body would be the Log of the first. -/

#guard rejectsW [as "x" "Fixed", as "x" "Stamped"] (.int 0)
#guard rejectsW [as "x" "Fixed", .bind "x" "Log"] (.int 0)

/-! ## Layers -/

def Lay (l : Name) (args : List Expr := []) : Item := .layer l args

#guard hasW [Lay "Base"] logs []
#guard hasW [Lay "Open"] now [.eff "Log"]
#guard with_ [Lay "Open", H "Stamped"] logs |>.isNone
-- An item after the layer replaces one of the layer: the Clock that Stamped uses is Noisy's, and
-- that requires Log, which Stamped provides (E4101, in the with).
#guard with_ [Lay "Base", H "Noisy"] logs |>.isNone
#guard hasW [Lay "Base", H "SystemClock"] logs [.eff "Io"]
-- The member is opened of what provides Files in the same layer, and its release logs.
#guard hasW [Lay "App" [.int 1]] readN []
#guard hasW [Lay "Twice" [.int 1]] readN []
-- The arguments of a layer are evaluated once, outside the with, however many items use them,
#guard hasW [Lay "App" [now]] readN [.eff "Clock"]
#guard eventsW [Lay "App" [now]] readN == some [.eff "Clock" "now"]
-- and not at all when every item of the layer is overridden.
#guard hasW [Lay "Over" [.var "a"]] readN [ra, .eff "Clock"]
#guard hasW [Lay "Over" [seq "t" logs (.var "a")], cellOf (.int 1)] readN []
#guard eventsW [Lay "Over" [seq "t" logs (.var "a")], cellOf (.int 1)] readN == some []
#guard rejectsW [Lay "Over" [.int 1], cellOf (.int 1)] readN
-- A member of a capability that the layer is given.
def inside : Option Expr := do
  let Γm : Ctx := ("m", .res "Files" [.free Γ.length]) :: Γ
  let e ← (desugar decls18 layers Γm [Lay "Inside" [.var "m", .int 3]] readN).toOption
  pure (.withRes (some "m") (.fn "MemFiles") .unit e)
#guard inside.bind rOf |>.any fun r => rsame r [.eff "Log"]
#guard inside.bind eventsL == some [.eff "Log" "info", .eff "Log" "info"]
-- E4104: the number of arguments.
#guard rejectsW [Lay "App"] readN
#guard rejectsW [Lay "Base" [.int 1]] readN

/-! ## Layers that the check rejects -/

def badLayer (ld : LayerDecl) : Bool :=
  (checkLayers decls18 (("Bad", ld) :: layers)).toOption.isNone

#guard !badLayer { items := [.open_ (.fn "Fixed") .unit] }
-- E4102: the same effect twice, in the layer or through another.
#guard badLayer { items := [.open_ (.fn "Fixed") .unit, .open_ (.fn "Noisy") .unit] }
#guard badLayer { items := [.open_ (.fn "Fixed") .unit, .layer "Base" []] }
-- E4103, E4101.
#guard badLayer { items := [.layer "Bad" []] }
#guard badLayer { items := [.open_ (.fn "Noisy") .unit, .open_ (.fn "Stamped") .unit] }
-- An argument with R or E. A pure external function is called.
#guard badLayer { items := [.open_ (.fn "cell") now] }
#guard badLayer { items := [.open_ (.fn "cell") (.fail "Boom" .int)] }
#guard !badLayer { items := [.open_ (.fn "cell") (.ext "len" (.int 1))] }
-- A name that is not a parameter, and a parameter declared twice (E2109).
#guard badLayer { items := [.open_ (.fn "buffer") (.var "a")] }
#guard badLayer { params := [("n", .int), ("n", .int)], items := [.open_ (.fn "Fixed") .unit] }
-- A member of a label.
#guard badLayer { items := [.open_ (.eff "TempFiles" "open") (.int 1)] }

/-! ## Every small with -/

def items : List Item :=
  [ H "Fixed", H "Noisy", H "Stamped", H "Loud", H "SystemClock", H "MemFiles"
  , as "x" "Fixed", as "x" "Stamped"
  , .bind "x" "Clock", .bind "x" "Log", .bind "x" "AuditLog"
  , .by_ "AuditLog" (.eff "Log"), .by_ "Log" (.eff "AuditLog"), .by_ "DebugLog" (.eff "AuditLog")
  , .by_ "AuditLog" (.open_ (.fn "Stamped") .unit), .by_ "Clock" (.open_ (.fn "Loud") .unit)
  , .by_ "TempFiles" (.eff "Files"), .by_ "ReadFile" (.cap "a")
  , .open_ none (.eff "TempFiles" "open") (seq "t" now (.int 1))
  , .open_ none (.fn "buffer") (.var "a"), .open_ none (.fn "badClose") now
  , Lay "Base", Lay "App" [now], Lay "Open", Lay "Over" [seq "t" logs (.var "b")] ]

def bodies : List Expr :=
  [ seq "t" now (seq "u" logs (seq "v" two (.escape none readN (.int 0))))
  , nowOn "x", infoOn "x" (.int 0), .lam "n" .int (seq "t" two now)
  , .fail "Boom" .int, .panic .int ]

def gen : List (List Item × Expr) :=
  let lists := items.flatMap fun a => [a] :: items.flatMap fun b =>
    [a, b] :: (items.take 12).map fun c => [a, b, c]
  lists.flatMap fun l => bodies.map fun b => (l, b)

/-- What `desugar` gives has the R of the row, checks when the row can be computed, and runs as
`sound` says. -/
def agrees (p : List Item × Expr) : Bool :=
  match desugar decls18 layers Γ p.1 p.2 with
  | .error _ => true
  | .ok e =>
    match rOf e, (rowOf decls18 layers Γ p.1 p.2).toOption with
    | some r, some r' => rsame r r' && !Rule5.breaks decls18 e
    | none, none => true
    | _, _ => false

#eval (gen.length, (gen.filter fun p => ((with_ p.1 p.2).bind rOf).isSome).length)
#guard gen.all agrees

end Emela.Rule19
