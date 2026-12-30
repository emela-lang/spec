import Emela.Rule19

/-!
# Errors with a field (`[error.decl]`, `[type.rules]`, `[effect.escape]`)

`error Bad(c: use ReadFile)`: an error may carry a capability, and E records which one. An error is
a way out of a with, so a with does not check when an error that its body raises may carry what the
with made (E4405). The arm of an `escape` holds the field, and using it is in R.

`fails Bad` in a declaration does not say what `Bad` carries, and neither does the specification
(emela-lang/emela#1066). Here it is the rule that `[type.rules]` has for a capability type in a
result type: the capabilities of the parameters that have the type of the field
(`Decls.declared`). The body is checked against it, and the with that opens the declaration reads
it for its own argument. The theorems of `Host` hold with it. An operation has no such parameter
in the model, so an error that it states carries nothing: a body that raises one with `self` or
with something captured does not check.
-/

namespace Emela.Rule20
open Sample
open Rule19 (st get set cell file result)

/-- `error Num(n: Int)`, `error Bad(c: use ReadFile)`, `error Fun(f: fn(Int) -> Int)`,
`error Held(s: use State[Int])` and `error Clk(c: use Clock)`. -/
def errs : List (Name × Ty) :=
  [("Num", .int), ("Bad", file []), ("Fun", .fn .int .int []), ("Held", .state .int []),
   ("Clk", .res "Clock" [])]

def d0 : Decls := { decls with errors := errs }
#guard !Rule5.rejected d0

def raise (tag : Name) (e : Expr) : Expr := .failWith tag e .int
def catching (tag : Name) (e h : Expr) : Expr := .escapeAs tag "e" e h

def checks (d : Decls) (e : Expr) : Bool := Rule5.checksWith d e
def late (d : Decls) (e : Expr) : Bool :=
  match run d Γ e with
  | .error (.released ..) => true
  | _ => false
def hasSet (d : Decls) (e : Expr) (r : RSet) : Bool :=
  match infer d Γ e with
  | .ok (_, r') => rsame r' r
  | .error _ => false

/-! ## The field -/

#guard hasSet d0 (raise "Num" (.int 3)) [.err "Num"]
#guard result d0 (catching "Num" (raise "Num" (.int 3)) (.var "e")) == some 3
#guard hasSet d0 (catching "Num" (raise "Num" (.int 3)) (.var "e")) []
-- An arm for another error does not take it.
#guard hasSet d0 (catching "Bad" (raise "Num" (.int 3)) (.int 0)) [.err "Num"]
#guard (outcome d0 Γ (catching "Bad" (raise "Num" (.int 3)) (.int 0))).toOption
  == some (some (.err "Num"))
-- The type of what is given is that of the field, and an error with a field is not raised without.
#guard !checks d0 (raise "Num" .unit)
#guard !checks d0 (raise "Bad" (.int 1))
#guard !checks d0 (.fail "Num" .int)
#guard !checks d0 (raise "Fun" (.lam "n" .int (read (.var "a") (.var "n"))))
-- The type of a field names no resource.
#guard Rule5.rejected { d0 with errors := [("Bad", file [0])] }

-- E says which capability the error carries, and using it in the arm is in R.
#guard hasSet d0 (raise "Bad" (.var "a")) [.err "Bad", .carry "Bad" (.free 0)]
#guard hasSet d0 (catching "Bad" (raise "Bad" (.var "a")) (read (.var "e") (.int 1))) [ra]
#guard hasSet d0 (catching "Bad" (.let_ "u" (raise "Bad" (.var "a")) (raise "Bad" (.var "b")))
  (read (.var "e") (.int 1))) [ra, rb]
-- `_` takes the errors and what they carry out of E.
#guard hasSet d0 (.escape none (raise "Bad" (.var "a")) (.int 0)) []

/-! ## No capability leaves its with in an error -/

/-- `(with c = cell(5) { fail Bad(c) }) escape { Bad(e) -> e.read(1) }` -/
def leak : Expr :=
  catching "Bad" (cell "c" 5 (raise "Bad" (.var "c"))) (read (.var "e") (.int 1))
#guard !checks d0 leak
#guard late d0 leak
-- The error is what is rejected, not the arm.
#guard !checks d0 (cell "c" 5 (raise "Bad" (.var "c")))
-- Taken inside the with, it is fine.
#guard hasSet d0 (cell "c" 5 (catching "Bad" (raise "Bad" (.var "c")) (read (.var "e") (.int 1))))
  []
-- So is an error that carries something from outside.
#guard hasSet d0 (cell "c" 5 (raise "Bad" (.var "a"))) [.err "Bad", .carry "Bad" (.free 0)]

-- Through a function: its E waits in its type, so a closure that would raise it does not leave.
def raiser : Expr := .lam "u" .int (raise "Bad" (.var "c"))
#guard !checks d0 (cell "c" 5 raiser)
#guard late d0 (catching "Bad" (.app (cell "c" 5 raiser) (.int 0)) (read (.var "e") (.int 1)))
/-- A function that is given the capability, with its E inferred. -/
def giveFn : Expr := .lam "x" (file []) (raise "Bad" (.var "x"))
#guard hasSet d0 (.app giveFn (.var "a")) [.err "Bad", .carry "Bad" (.free 0)]
#guard !checks d0 (cell "c" 5 (.app giveFn (.var "c")))

-- A state that an error carries ends with its with too.
#guard !checks d0 (st "s" .int (.int 1) (raise "Held" (.var "s")))
#guard late d0 (catching "Held" (st "s" .int (.int 1) (raise "Held" (.var "s"))) (.stGet (.var "e")))
#guard result d0 (st "s" .int (.int 1) (catching "Held" (raise "Held" (.var "s"))
  (.stGet (.var "e")))) == some 1

-- Nor does an identity leave the with that binds it (emela-lang/spec#37).
#guard !checks d0 (.withBind "c" "Clock" (raise "Clk" (.var "c")))
#guard late d0 (catching "Clk" (.withBind "c" "Clock" (raise "Clk" (.var "c")))
  (.resOp (.var "e") "now" .unit))
#guard hasSet d0 (.withBind "c" "Clock" (catching "Clk" (raise "Clk" (.var "c"))
  (.resOp (.var "e") "now" .unit))) [.eff "Clock"]

/-! ## `fails` (emela-lang/emela#1066) -/

/-- `dyn handler give(src: use ReadFile) -> ReadFile fails Bad`: its setup raises `Bad(what)`. -/
def give (what : Expr) (fails : List Name := ["Bad"]) : ScopedDecl :=
  { param := "src", paramTy := file [], iface := "ReadFile", uses := [.res (.bound 0)],
    fails := fails,
    body := .withRes "own" (.fn "cell") (.int 1)
      (.let_ "u" (raise "Bad" what) (prov [⟨"read", "n", read (.var "src") (.var "n")⟩])) }

def d1 : Decls := { d0 with scopedFns := ("give", give (.var "src")) :: d0.scopedFns }
#guard !Rule5.rejected d1
def giving (arg body : Expr) : Expr := .withRes (some "g") (.fn "give") arg body

-- `Bad` carries the argument, though `fails` does not write it.
#guard hasSet d1 (giving (.var "a") (.int 0)) [ra, .err "Bad", .carry "Bad" (.free 0)]
-- The program of the issue: the error takes `c` out of its with.
def issue : Expr :=
  catching "Bad" (cell "c" 5 (giving (.var "c") (.int 0))) (read (.var "e") (.int 1))
#guard !checks d1 issue
#guard late d1 issue
#guard hasSet d1 (cell "c" 5 (catching "Bad" (giving (.var "c") (.int 0))
  (read (.var "e") (.int 1)))) []

-- What `fails` stands for is the argument: not a capability of the setup, whose with ends.
#guard Rule5.rejected { d0 with scopedFns := ("give", give (.var "own")) :: d0.scopedFns }
#guard Rule5.rejected { d0 with scopedFns := ("give", give (.var "src") []) :: d0.scopedFns }
-- A path of the setup that raises an error with a field gives the field.
#guard Rule5.rejected (Rule5.withDyn "give" { give (.var "src") ["Num"] with body := .fail "Num" }
  |> fun d => { d with errors := errs })
#guard !Rule5.rejected (Rule5.withDyn "give" { give (.var "src") ["Boom"] with body := .fail "Boom" }
  |> fun d => { d with errors := errs })
-- An error whose field has another type than the parameter carries nothing.
#guard d0.declared (file []) [.free 0] ["Held", "Num", "Bad"]
  == [.err "Held", .err "Num", .err "Bad", .carry "Bad" (.free 0)]

/-- An effect whose operation states `fails`, and a handler whose operation raises `e`. -/
def d2 (tag : Name) (e : Expr) : Decls :=
  { d0 with
    effects := ("Try", { ops := [⟨"go", .int, .int⟩], fails := [("go", [tag])] }) :: d0.effects
    scopedFns := ("try", { param := "n", paramTy := .int, iface := "Try",
                           body := .withRes "own" (.fn "cell") (.var "n")
                             (prov [⟨"go", "m", raise tag e⟩]) }) :: d0.scopedFns }
def go : Expr := .withRes (some "t") (.fn "try") (.int 5) (.resOp (.var "t") "go" (.int 7))
#guard !Rule5.rejected (d2 "Num" (.var "m"))
#guard result (d2 "Num" (.var "m")) (catching "Num" go (.var "e")) == some 7
-- An operation has no parameter that `Bad` could carry. It does not raise it with what the handler
-- captured: the with of `t` could not know.
#guard Rule5.rejected (d2 "Bad" (.var "own"))
#guard checks (d2 "Bad" (.var "own")) (catching "Bad" go (.int 0))
#guard late (d2 "Bad" (.var "own")) (catching "Bad" go (read (.var "e") (.int 1)))

/-! ## Every small program around them -/

def raised : List Expr :=
  [ raise "Num" (.int 7), raise "Bad" (.var "a"), raise "Bad" (.var "b"), raise "Bad" (.var "r")
  , raise "Held" (.var "r"), raise "Fun" (.lam "n" .int (.var "n"))
  , .app (.lam "x" (file []) (raise "Bad" (.var "x"))) (.var "r")
  , giving (.var "r") (.int 0), giving (.var "a") (raise "Bad" (.var "g"))
  , st "s" (file [0]) (.var "a") (raise "Bad" (get "s"))
  , .int 0 ]

/-- What an arm does with the field. -/
def arms : List Expr :=
  [ .int 0, .var "e", read (.var "e") (.int 1), .stGet (.var "e"), .app (.var "e") (.int 1)
  , raise "Bad" (.var "e"), giving (.var "e") (.int 0) ]

def around : List (Expr → Expr) :=
  [ id, cell "r" 5, st "r" .int (.int 5), .withRes (some "r") (.fn "cached") (.var "a"), giving (.var "a") ]

def tags : List Name := ["Num", "Bad", "Held", "Fun"]

def gen : List Expr :=
  around.flatMap fun k => raised.flatMap fun e => tags.flatMap fun t => arms.flatMap fun h =>
    [ catching t (k e) h, k (catching t e h)
    , catching t (cell "r" 6 (catching t (k e) h)) h
    , catching "Bad" (k (catching t e h)) (read (.var "e") (.int 2)) ]

#eval (gen.length, (gen.filter (checks d1)).length, (gen.filter (late d1)).length)

#guard gen.all fun e => !Rule5.breaks d1 e
-- Some of those that are rejected use a capability after its with.
#guard gen.any fun e => !checks d1 e && late d1 e

end Emela.Rule20
