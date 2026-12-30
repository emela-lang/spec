import Emela.Rule18

/-!
# State (`[effect.state]`)

`with x = State(e) { body }` opens a state, and `x` is its capability, `use State[S]`, until the
with ends. It is a capability as that of a resource is: using it puts it in R (rule 1), and it
does not leave the with (rule 3).

What a state holds changes, so it is a way out of a with that no type of a value shows: a
capability made in an inner with could be put in a state opened outside it. The content `S` is
fixed where the state is opened, and names only what is bound there (`Ty.contentOk`); a capability
of an inner with is then not one of those that `S` names, and `set` does not take it (E4405,
`[effect.escape]`).

The theorems of `Host` are for programs with states. `update(f)` is written here as a `get` and a
`set`, which is the same as long as no other code runs between them.
-/

namespace Emela.Rule19
open Sample

/-- `with x = State(init) { body }` -/
def st (x : Name) (content : Ty) (init body : Expr) : Expr := .withState x content init body
def get (x : Name) : Expr := .stGet (.var x)
def set (x : Name) (e : Expr) : Expr := .stSet (.var x) e
def cell (x : Name) (n : Int) (body : Expr) : Expr := .withRes (some x) (.fn "cell") (.int n) body

/-- The number that a program ends with. -/
def result (d : Decls) (e : Expr) : Option Int :=
  let (env, s) := given Γ
  match eval d 1000 env [] e s with
  | .ok (.int n, _) => some n
  | _ => none

def file (set : List Nat) : Ty := .res "ReadFile" (set.map .free)

/-! ## Reading and writing -/

#guard result decls (st "s" .int (.int 1) (get "s")) == some 1
#guard result decls (st "s" .int (.int 1) (seq "u" (set "s" (.int 2)) (get "s"))) == some 2
#guard hasR (st "s" .int (.int 1) (seq "u" (set "s" (.int 2)) (get "s"))) []

-- Two states of the same type are apart.
#guard result decls (st "s" .int (.int 1) (st "t" .int (.int 5)
  (seq "u" (set "t" (.int 6)) (get "s")))) == some 1

-- What a state holds is seen through every name for it: here a parameter of a function.
#guard result decls (st "s" .int (.int 1)
  (seq "u" (.app (.lam "c" (.state .int []) (set "c" (.int 9))) (.var "s")) (get "s"))) == some 9

-- The type of what is put in is the content.
#guard rejects (st "s" .int .unit (.int 0))
#guard rejects (st "s" .int (.int 1) (set "s" .unit))
-- A state is not used at another content.
#guard rejects (st "s" .int (.int 1) (.app (.lam "c" (.state .unit []) (get "c")) (.var "s")))
-- `get` and `set` are of a state only.
#guard rejects (get "a")
#guard rejects (set "a" (.int 1))

-- An error leaves the with, and what the state holds is lost with it.
#guard hasE (st "s" .int (.int 1) (.fail "Boom" .int)) ["Boom"]
#guard result decls (st "s" .int (.int 1)
  (seq "u" (.escape none (seq "v" (set "s" (.int 2)) (.fail "Boom" .int)) (.int 0)) (get "s")))
  == some 2

/-! ## The state does not leave its with -/

#guard rejects (st "s" .int (.int 1) (.var "s"))
#guard rejects (st "s" .int (.int 1) (.lam "u" .unit (get "s")))
-- It would be used after its end.
#guard usesAfterRelease (.app (st "s" .int (.int 1) (.lam "u" .unit (get "s"))) .unit)
#guard usesAfterRelease (.stSet (st "s" .int (.int 1) (.var "s")) (.int 2))

/-! ## No capability leaves its with through a state -/

-- A state of files that holds `a`, and may hold `b`.
#guard hasR (st "s" (file [0]) (.var "a") (read (get "s") (.int 1))) [ra]
#guard hasR (st "s" (file [0, 1]) (.var "a")
  (seq "u" (set "s" (.var "b")) (read (get "s") (.int 1)))) [ra, rb]
#guard events (st "s" (file [0, 1]) (.var "a")
  (seq "u" (set "s" (.var "b")) (read (get "s") (.int 1)))) == some [.res 1 "read"]
-- The content says which files: another one is not put in, though it lives as long.
#guard rejects (st "s" (file [0]) (.var "a") (set "s" (.var "b")))

/-- A file made in an inner with is put in the state, and read after its with.
    with s = State(a) { with c = cell(5) { s.set(c) }  s.get().read(1) } -/
def leak (content : Ty) : Expr :=
  st "s" content (.var "a") (seq "u" (cell "c" 5 (set "s" (.var "c"))) (read (get "s") (.int 1)))

#guard rejects (leak (file [0]))
#guard usesAfterRelease (leak (file [0]))
-- Naming the file in the content does not help: `c` is at position 3, and is not bound where the
-- state is opened.
#guard rejects (leak (file [0, 3]))

/-- The same in a function, which has the file in its R. -/
def leakFn (uses : RSet) : Expr :=
  st "s" (.fn .int .int uses) (.lam "n" .int (.var "n"))
    (seq "u" (cell "c" 5 (set "s" (.lam "n" .int (read (.var "c") (.var "n")))))
      (.app (get "s") (.int 1)))

#guard rejects (leakFn [])
#guard rejects (leakFn [ra])
#guard rejects (leakFn [.res (.free 3)])
#guard usesAfterRelease (leakFn [])

-- A function that uses what is bound outside is put in, and calling it is in R.
#guard hasR (st "s" (.fn .int .int [ra]) (.lam "n" .int (.var "n"))
  (seq "u" (set "s" (.lam "n" .int (read (.var "a") (.var "n")))) (.app (get "s") (.int 1)))) [ra]

/-- Through a function kept in a second state, which is given the file inside its with
(emela-lang/emela#1143): `h` puts what it is given in the outer state.
    with s = State(a) {
      with f = State(|c| s.set(c)) { with c = cell(5) { f.get()(c) } }
      s.get().read(1)
    } -/
def leakVia (uses : RSet) : Expr :=
  st "s" (file [0]) (.var "a") (seq "u"
    (st "f" (.fn (file []) .unit uses) (.lam "c" (file []) (set "s" (.var "c")))
      (cell "c" 5 (.app (get "f") (.var "c"))))
    (read (get "s") (.int 1)))

-- It is `h` that is rejected, wherever it is called.
#guard rejects (leakVia [.res (.free 2)])
#guard rejects (st "s" (file [0]) (.var "a") (.lam "c" (file []) (set "s" (.var "c"))))
#guard usesAfterRelease (leakVia [.res (.free 2)])

-- A state in a state: the inner one does not outlive its with either.
#guard result decls (st "s" .int (.int 1) (st "t" (.state .int [.free 2]) (.var "s")
  (seq "u" (.stSet (get "t") (.int 4)) (get "s")))) == some 4
#guard rejects (st "s" .int (.int 1) (st "t" (.state .int [.free 2]) (.var "s")
  (seq "u" (st "v" .int (.int 3) (set "t" (.var "v"))) (.stGet (get "t")))))

/-- A state of `a` kept in a state whose content says that it may hold `b` too, and `b` put in it
through that.
    with s = State(a) { with t = State(s) { t.get().set(b) }  s.get().read(1) } -/
def widened (inner : Ty) : Expr :=
  st "s" (file [0]) (.var "a") (seq "u"
    (st "t" (.state inner [.free 2]) (.var "s") (.stSet (get "t") (.var "b")))
    (read (get "s") (.int 1)))

-- A state is not used at a wider content: `b` would be read, and is not in R.
#guard rejects (widened (file [0, 1]))
#guard rejects (widened (file [0]))
#guard events (widened (file [0, 1])) == some [.res 1 "read"]

/-! ## Handlers with a state -/

/-- A dyn handler that keeps a state of its own, for as long as what it provides.
    dyn handler count(n: Int) -> ReadFile {
      with s = State(n) { provide { fn read(m) { v = s.get(); s.set(m); v }  release { s.set(0) } } }
    } -/
def count : ScopedDecl :=
  { param := "n", paramTy := .int, iface := "ReadFile",
    body := .withState "s" .int (.var "n")
      (prov [⟨"read", "m", .let_ "v" (get "s") (seq "u" (set "s" (.var "m")) (.var "v"))⟩]
        (set "s" (.int 0))) }

/-- A dyn handler over a state that it is given: what it wrote is there after it ends.
    dyn handler over(s: use State[Int]) -> ReadFile {
      provide { fn read(m) { s.set(m); m }  release { s.set(100) } }
    } -/
def over (uses : RSet) : ScopedDecl :=
  { param := "s", paramTy := .state .int [], iface := "ReadFile", uses := uses,
    body := prov [⟨"read", "m", seq "u" (set "s" (.var "m")) (.var "m")⟩] (set "s" (.int 100)) }

/-- A dyn handler that fails after it opened a state. -/
def halfOpen : ScopedDecl :=
  { param := "n", paramTy := .int, iface := "ReadFile", fails := ["Boom"],
    body := .withState "s" .int (.var "n") (.withRes "c" (.fn "cell") (.stGet (.var "s"))
      (.fail "Boom")) }

/-- A dyn handler that keeps files: the state may hold the one it was given, and no other. -/
def keep (last : Expr) : ScopedDecl :=
  { param := "src", paramTy := file [], iface := "ReadFile", uses := [.res (.bound 0)],
    body := .withState "s" (file [0]) (.var "src")
      (prov [⟨"read", "m", seq "u" (set "s" last) (read (get "s") (.var "m"))⟩]
        (read (get "s") (.int 0))) }

def allDecls : Decls :=
  { decls with
    scopedFns := ("count", count) :: ("over", over [.res (.bound 0)]) :: ("halfOpen", halfOpen)
      :: ("keep", keep (.var "src")) :: decls.scopedFns }
#guard !Rule5.rejected allDecls

-- A dyn handler that uses the state it is given says so.
#guard Rule5.rejected (Rule5.withDyn "over" (over []))
-- `self` ends with the resource, before the state: it is not put in the state.
#guard Rule5.rejected (Rule5.withDyn "keep" (keep (.var "self")))

-- The state of a setup is checked as that of a with is: its content, and what it begins with.
def keepOf (content : Ty) (init : Expr) : ScopedDecl :=
  { param := "src", paramTy := file [], iface := "ReadFile", uses := [.res (.bound 0)],
    body := .withState "s" content init (prov [⟨"read", "m", .var "m"⟩]) }
#guard !Rule5.rejected (Rule5.withDyn "keep" (keepOf (file [0]) (.var "src")))
#guard Rule5.rejected (Rule5.withDyn "keep" (keepOf (file [0, 5]) (.var "src")))
#guard Rule5.rejected (Rule5.withDyn "keep" (keepOf .int .unit))

def withR (m : Name) (arg body : Expr) : Expr := .withRes (some "r") (.fn m) arg body
def readR (n : Int) : Expr := read (.var "r") (.int n)

#guard result allDecls (withR "count" (.int 3) (seq "u" (readR 8) (readR 9))) == some 8
-- Each opening has a state of its own.
#guard result allDecls (seq "w" (withR "count" (.int 3) (readR 8)) (withR "count" (.int 4) (readR 9)))
  == some 4
#guard result allDecls (st "s" .int (.int 1) (seq "w" (withR "over" (.var "s") (readR 8)) (get "s")))
  == some 100
#guard (outcome allDecls Γ (withR "halfOpen" (.int 1) (.int 0))).toOption == some (some (.err "Boom"))

/-! ## Every small program around them -/

def contents : List (Ty × Expr) :=
  [ (.int, .int 1), (file [0], .var "a"), (file [0, 1], .var "a"), (file [0, 3], .var "a")
  , (file [3], .var "a")
  , (.fn .int .int [], .lam "n" .int (.var "n")), (.fn .int .int [ra], .lam "n" .int (.var "n"))
  , (.fn .int .int [.res (.free 3)], .lam "n" .int (.var "n")) ]

/-- What is put in the state `s`, where the file or the state `r` is bound inside its with. -/
def values : List Expr :=
  [ .int 7, .var "a", .var "b", .var "r", get "s"
  , .lam "n" .int (.var "n")
  , .lam "n" .int (read (.var "a") (.var "n"))
  , .lam "n" .int (read (.var "r") (.var "n"))
  , .lam "n" .int (seq "u" (.app (get "s") (.var "n")) (.var "n")) ]

/-- What is done with what the state holds, inside the with of `r` or after it. -/
def after : List Expr :=
  [ .int 0, get "s", read (get "s") (.int 1), .app (get "s") (.int 1)
  , .ext "host_write" (get "s"), .fail "Boom" .int ]

def inners : List (Expr → Expr) :=
  [ withR "cell" (.int 5), withR "count" (.int 5), withR "keep" (.var "a")
  , withR "halfOpen" (.int 5), withR "flaky" (.int 5), st "r" .int (.int 5) ]

def gen : List Expr :=
  contents.flatMap fun (c, init) => inners.flatMap fun k => values.flatMap fun v =>
    after.flatMap fun u =>
      [ st "s" c init (seq "w" (k (set "s" v)) u)
      , st "s" c init (k (seq "w" (set "s" v) u))
      , st "s" c init (.escape none (k (seq "w" (set "s" v) u)) (.int 0)) ]

#eval (gen.length, (gen.filter (Rule5.checksWith allDecls)).length)

#guard gen.all fun e => !Rule5.breaks allDecls e
-- Some of those that are rejected use a capability after its with: the rule is what stops them.
#guard gen.any fun e => !Rule5.checksWith allDecls e &&
  match run allDecls Γ e with
  | .error (.released ..) => true
  | _ => false

end Emela.Rule19
