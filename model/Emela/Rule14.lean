import Emela.Rule13

/-!
# Errors and defects (`[error]`, `[dyn.error]`, `[dyn.defect]`)

`fail` ends the code around it with an error, up to the nearest `escape` that has an arm for its
tag. The tags of the errors that a computation can raise are its E. An operation has the E of its
`fails`, whatever handler answers, so the E of the body of an operation is within its `fails`. A
dyn handler has the E of its init: opening it can fail with that. The E of a release is empty
(E4007).

A defect is not in E, and no `escape` takes it. A with runs its releases however its body ends,
and a defect of a release is the result of the with.

The model keeps E in the same list as R: an error is the element `Elem.err tag`. `hasR` and `hasE`
read the two apart. The theorems are in `Host`: `fails_sound`, `no_fail`.
-/

namespace Emela.Rule14
open Sample

def eOf (d : Decls) (e : Expr) : Option (List Name) :=
  (infer d Γ e).toOption.map fun x => x.2.filterMap fun el =>
    match el with
    | .err tag => some tag
    | _ => none

def outOf (d : Decls) (e : Expr) : Option (Option Stop) := (outcome d Γ e).toOption
def eventsOf (d : Decls) (e : Expr) : Option (List Event) := (run d Γ e).toOption.map (·.1)

/-- `effect Store { fn get(n: Int) -> Int fails Missing;  fn put(n: Int) -> ();
      dyn handler sub(k: Int) -> Store fails Denied }` -/
def storeEff : EffectDecl :=
  { ops := [⟨"get", .int, .int⟩, ⟨"put", .int, .unit⟩],
    opens := [⟨"sub", .int, "Store", false⟩],
    fails := [("get", ["Missing"])],
    openFails := [("sub", ["Denied"])] }

def withStore (ds : List (Name × ScopedDecl)) : Decls :=
  { decls with
    effects := ("Store", storeEff) :: decls.effects
    scopedFns := ds ++ decls.scopedFns }

def get (r arg : Expr) : Expr := .resOp r "get" arg
def put (r arg : Expr) : Expr := .resOp r "put" arg

/-- A store without the key, that logs when it is released.
    dyn handler mem(init: Int) -> Store uses { Log } {
      provide {
        fn get(n) { fail Missing }
        fn put(n) { () }
        dyn handler sub(k) { fail Denied }
        release { Log.info(0) }
      }
    } -/
def mem : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "Store", uses := [.eff "Log"],
    body := prov [⟨"get", "n", .fail "Missing" .int⟩, ⟨"put", "n", .unit⟩] (info (.int 0))
      (.cons "sub" "k" (.fail "Denied") .nil) }

def d0 : Decls := withStore [("mem", mem)]
#guard !Rule5.rejected d0

def withS (body : Expr) : Expr := .withRes (some "s") (.fn "mem") (.int 0) body
def getS : Expr := get (.var "s") (.int 1)

/-! ## An operation has the E of its `fails` -/

#guard eOf d0 (withS getS) == some ["Missing"]
#guard outOf d0 (withS getS) == some (some (.err "Missing"))
-- The resource is released all the same.
#guard eventsOf d0 (withS getS) == some [.eff "Log" "info"]

-- An operation without `fails` adds nothing.
#guard eOf d0 (withS (put (.var "s") (.int 1))) == some []
#guard outOf d0 (withS (put (.var "s") (.int 1))) == some none

-- The same through the name of the effect.
#guard eOf d0 (.withRes none (.fn "mem") (.int 0) (.effOp "Store" "get" (.int 1)))
  == some ["Missing"]
#guard outOf d0 (.withRes none (.fn "mem") (.int 0) (.effOp "Store" "get" (.int 1)))
  == some (some (.err "Missing"))

/-! ## escape -/

-- An arm for the tag takes the error out of E.
#guard eOf d0 (withS (.escape (some "Missing") getS (.int 7))) == some []
#guard outOf d0 (withS (.escape (some "Missing") getS (.int 7))) == some none
-- An arm for another tag takes nothing.
#guard eOf d0 (withS (.escape (some "Denied") getS (.int 7))) == some ["Missing"]
#guard outOf d0 (withS (.escape (some "Denied") getS (.int 7))) == some (some (.err "Missing"))
-- `_ ->` takes every error. The errors of the arm enter.
#guard eOf d0 (withS (.escape none getS (.fail "Boom" .int))) == some ["Boom"]
#guard outOf d0 (withS (.escape none getS (.fail "Boom" .int))) == some (some (.err "Boom"))
-- An escape around the with, too: a with takes nothing out of E.
#guard eOf d0 (.escape (some "Missing") (withS getS) (.int 7)) == some []
#guard eOf d0 (withEff "Fixed" Rule9.oops) == some ["Boom"]

/-! ## A function has its E in its type -/

#guard eOf d0 (.lam "n" .int (.fail "Boom" .int)) == some []
#guard eOf d0 (.app (.lam "n" .int (.fail "Boom" .int)) (.int 1)) == some ["Boom"]
#guard outOf d0 (.app (.lam "n" .int (.fail "Boom" .int)) (.int 1)) == some (some (.err "Boom"))
#guard eOf d0 (.escape (some "Boom") (.app (.lam "n" .int (.fail "Boom" .int)) (.int 1)) (.int 0))
  == some []

/-! ## Opening a dyn handler can fail with the E of its init -/

-- A member with `fails`.
def subS : Expr := .withRes (some "t") (.res "s" "sub") (.int 2) (.int 5)
#guard eOf d0 (withS subS) == some ["Denied"]
#guard outOf d0 (withS subS) == some (some (.err "Denied"))
#guard outOf d0 (withS (.escape (some "Denied") subS (.int 0))) == some none

-- A declared dyn handler with `fails`: `broken` of `Sample`.
#guard eOf d0 (.withRes (some "b") (.fn "broken") (.var "a") (.int 5)) == some ["Boom"]
#guard outOf d0 (.withRes (some "b") (.fn "broken") (.var "a") (.int 5))
  == some (some (.err "Boom"))

/-! ## Declarations that the check rejects -/

/-- `mem`, with other bodies for `get`, `put` and `sub`. -/
def memWith (getB putB : Expr) (subB : Setup) : ScopedDecl :=
  { mem with
    body := prov [⟨"get", "n", getB⟩, ⟨"put", "n", putB⟩] (info (.int 0)) (.cons "sub" "k" subB .nil) }

#guard !Rule5.rejected (withStore [("mem", memWith (.fail "Missing" .int) .unit (.fail "Denied"))])
-- The body of an operation fails with an error that the operation does not declare (E3201).
#guard Rule5.rejected
  (withStore [("mem", memWith (.fail "Missing" .int) (.fail "Missing" .unit) (.fail "Denied"))])
#guard Rule5.rejected (withStore [("mem", memWith (.fail "Other" .int) .unit (.fail "Denied"))])

-- The error of an operation is not an error of a member, and the other way round.
#guard Rule5.rejected (withStore [("mem", memWith (.fail "Denied" .int) .unit (.fail "Denied"))])
#guard Rule5.rejected (withStore [("mem", memWith (.fail "Missing" .int) .unit (.fail "Missing"))])

-- The errors of the init of a dyn handler are not errors of the init of its members.
#guard Rule5.rejected (withStore [("mem",
  { memWith (.fail "Missing" .int) .unit (.fail "Boom") with fails := ["Boom"] })])
#guard !Rule5.rejected (withStore [("mem",
  { memWith (.fail "Missing" .int) .unit (.fail "Denied") with fails := ["Boom"] })])

-- The init fails with an error that the dyn handler does not declare.
def shaky (fails : List Name) : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", fails := fails,
    body := .let_ "t" (.fail "Boom" .int) (prov [⟨"read", "n", .var "t"⟩]) }
#guard Rule5.rejected (withStore [("shaky", shaky [])])
#guard !Rule5.rejected (withStore [("shaky", shaky ["Boom"])])
#guard Rule5.rejected (withStore [("shaky", { shaky [] with body := .fail "Boom" })])

-- The errors of the init are not errors of the operations.
#guard Rule5.rejected (withStore [("shaky",
  { shaky ["Boom"] with body := prov [⟨"read", "n", .fail "Boom" .int⟩] })])

-- A dyn handler that opens one whose init can fail has that error in its own init.
def over (fails : List Name) : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", fails := fails,
    body := .withRes "x" (.fn "shaky") (.int 0) (prov [⟨"read", "n", read (.var "x") (.var "n")⟩]) }
#guard Rule5.rejected (withStore [("shaky", shaky ["Boom"]), ("over", over [])])
#guard !Rule5.rejected (withStore [("shaky", shaky ["Boom"]), ("over", over ["Boom"])])

-- An error in `uses`.
#guard Rule5.rejected (withStore [("shaky", { shaky ["Boom"] with uses := [.err "Boom"] })])

/-! ## The E of a release is empty (E4007) -/

/-- A store over another, whose release reads it.
    dyn handler cache(src: use Store) -> Store {
      provide { fn get(n) { src.get(n) }  fn put(n) { () }
        dyn handler sub(k) { fail Denied }
        release { <fin> } }
    } -/
def cache (fin : Expr) : ScopedDecl :=
  { param := "src", paramTy := .res "Store" [], iface := "Store", uses := [.res (.bound 0)],
    body := prov [⟨"get", "n", get (.var "src") (.var "n")⟩, ⟨"put", "n", .unit⟩] fin
      (.cons "sub" "k" (.fail "Denied") .nil) }

-- The release can fail: with `fail`, and with an operation that can.
#guard Rule5.rejected (withStore [("mem", mem), ("cache", cache (.fail "Boom" .unit))])
#guard Rule5.rejected (withStore [("mem", mem),
  ("cache", cache (seq "u" (get (.var "src") (.int 0)) .unit))])
-- Handled with escape, it cannot.
def cacheOk : ScopedDecl :=
  cache (seq "u" (.escape (some "Missing") (get (.var "src") (.int 0)) (.int 0)) .unit)
def d1 : Decls := withStore [("mem", mem), ("cache", cacheOk)]
#guard !Rule5.rejected d1

/-- `with s = mem(0) { with c = cache(s) { c.get(1) } }` -/
def progCache : Expr :=
  withS (.withRes (some "c") (.fn "cache") (.var "s") (get (.var "c") (.int 1)))
#guard eOf d1 progCache == some ["Missing"]
#guard outOf d1 progCache == some (some (.err "Missing"))
#guard !Rule5.breaks d1 progCache

-- Turned into a defect, it cannot fail either.
#guard !Rule5.rejected (withStore [("mem", mem),
  ("cache", cache (seq "u" (.escape none (get (.var "src") (.int 0)) (.panic .int)) .unit))])

/-! ## Defects -/

-- A defect is not in E, and it is how the run ends.
#guard eOf d0 (.panic .int) == some []
#guard outOf d0 (.panic .int) == some (some .defect)
-- No escape takes it.
#guard outOf d0 (.escape none (.panic .int) (.int 0)) == some (some .defect)
#guard outOf d0 (.escape (some "Boom") (.panic .int) (.int 0)) == some (some .defect)
-- The releases run.
#guard eventsOf d0 (withS (.panic .int)) == some [.eff "Log" "info"]
#guard outOf d0 (withS (.panic .int)) == some (some .defect)

-- A defect of a release is the result of the with: when the body ended with a value,
#guard outOf d0 (.withRes (some "r") (.fn "badClose") (.int 0) (.int 5)) == some (some .defect)
-- and when it ended with an error.
#guard outOf d0 (.withRes (some "r") (.fn "badClose") (.int 0) Rule9.oops) == some (some .defect)
#guard eOf d0 (.withRes (some "r") (.fn "badClose") (.int 0) Rule9.oops) == some ["Boom"]
-- The releases of the rest run: `mem` logs after the release of `badClose` ended with a defect.
#guard eventsOf d0 (withS (.withRes (some "r") (.fn "badClose") (.int 0) (.int 5)))
  == some [.eff "Log" "info"]

-- A dyn handler whose init ends with a defect: the with ends with it, and nothing is declared.
#guard !Rule5.rejected (withStore [("shaky", { shaky [] with body := .panic })])
#guard outOf (withStore [("shaky", { shaky [] with body := .panic })])
  (.withRes (some "x") (.fn "shaky") (.int 0) (.int 5)) == some (some .defect)

/-! ## Every small program around them -/

def allDecls : Decls :=
  withStore [("mem", mem), ("cache", cacheOk), ("shaky", shaky ["Boom"]), ("over", over ["Boom"])]
#guard !Rule5.rejected allDecls

def makers : List (Name × Expr) :=
  [ ("mem", .int 0), ("cache", .var "s0"), ("shaky", .int 0), ("over", .int 0),
    ("badClose", .int 0), ("flaky", .int 0), ("cell", .int 5) ]

def usesE (x : Name) : List Expr :=
  [ .int 1
  , get (.var x) (.int 1)
  , put (.var x) (.int 1)
  , read (.var x) (.int 1)
  , .fail "Boom" .int
  , .panic .int
  , .let_ "q" (get (.var x) (.int 1)) (.fail "Boom" .int)
  , .withRes (some "t") (.res x "sub") (.int 2) (get (.var "t") (.int 3))
  , .app (.lam "p1" .int (.fail "Missing" .int)) (.int 0)
  , .lam "p1" .int (get (.var x) (.var "p1")) ]

def arms : List (Expr → Expr) :=
  [ id
  , fun e => .escape (some "Missing") e (.int 0)
  , fun e => .escape (some "Boom") e (.int 0)
  , fun e => .escape none e (.int 0)
  , fun e => .escape (some "Missing") e (.fail "Boom" .int)
  , fun e => .escape none e (.panic .int)
  , fun e => .let_ "w" e (.int 0) ]

def gen : List Expr :=
  makers.flatMap fun (m, arg) => arms.flatMap fun k1 => arms.flatMap fun k2 =>
    (usesE "r").flatMap fun u =>
      [ k1 (.withRes (some "s0") (.fn "mem") (.int 0) (.withRes (some "r") (.fn m) arg (k2 u)))
      , .withRes (some "s0") (.fn "mem") (.int 0) (k1 (.withRes (some "r") (.fn m) arg (k2 u)))
      , withEff "Fixed" (.withRes (some "s0") (.fn "mem") (.int 0)
          (.withRes (some "r") (.fn m) arg (k1 (k2 u)))) ]

/-- How the run of a program that checks ended: (programs, those that check, with an error, with
a defect). -/
def ends (es : List Expr) : Nat × Nat × Nat × Nat :=
  let ok := es.filter (Rule5.checksWith allDecls)
  (es.length, ok.length,
    (ok.filter fun e => match outOf allDecls e with
      | some (some (.err _)) => true
      | _ => false).length,
    (ok.filter fun e => outOf allDecls e == some (some .defect)).length)

#eval ends gen

-- What `holds` asks, with these declarations: among it, an error that ends a run is in its E.
#guard gen.all fun e => !Rule5.breaks allDecls e
-- A computation whose E is empty does not end with an error.
#guard gen.all fun e =>
  match eOf allDecls e, outOf allDecls e with
  | some [], some (some (.err _)) => false
  | _, _ => true

end Emela.Rule14
