import Emela.Rule4

/-!
# The body of a dyn handler (emela-lang/spec#111)

The body of a dyn handler is code that ends with a `provide`. The operations and the release of
the `provide` see what is bound before it: the argument, the bindings of the setup, and the
resources of the withs that enclose the `provide`. Those resources live as long as the one
provided, and are released after it.

`Rule3` and `Rule4` run their generated programs with these dyn handlers too.
-/

namespace Emela.Rule5
open Sample

def stamped (x : Name) (body : Expr) : Expr := .withRes (some x) (.fn "stamped") (.int 0) body
def cached (x : Name) (src body : Expr) : Expr := .withRes (some x) (.fn "cached") src body
def memo (x : Name) (body : Expr) : Expr := .withRes (some x) (.fn "memo") (.int 0) body

/-! ## Examples -/

-- A binding of the setup: the setup reaches Clock once, when the resource is acquired. The
-- operation reads the binding and reaches nothing.
#guard hasR (stamped "x" (read (.var "x") (.int 1))) [.eff "Clock"]
#guard events (stamped "x" (seq "u" (read (.var "x") (.int 1)) (read (.var "x") (.int 2))))
  == some [.eff "Clock" "now"]

-- A with that encloses the `provide`. Reading goes through the inner resource to the file.
-- At the end the resource provided is released first: its release still uses the inner one.
-- Then the inner one is released.
#guard hasR (cached "x" (.var "a") (read (.var "x") (.int 1))) [ra, .eff "Clock"]
#guard events (cached "x" (.var "a") (read (.var "x") (.int 1)))
  == some [.eff "Clock" "now", .res 0 "read",    -- x.read: inner.read: src.read(Clock.now())
           .eff "Clock" "now", .res 0 "read",    -- release of x: inner.read(0)
           .res 0 "read"]                         -- release of inner: src.read(0)

-- The resources of the withs around a `provide` do not show outside: R has only what the dyn
-- handler states.
#guard hasR (memo "x" (read (.var "x") (.int 1))) [.eff "Clock"]
#guard events (memo "x" (read (.var "x") (.int 1))) == some [.eff "Clock" "now"]

-- Every resource is released, the inner ones too. The store has the two files given from
-- outside, `memo`, its `cell` and its `buffer`, and the Clock of the host that `buffer` holds as
-- a value.
#guard (match run decls Γ (memo "x" (read (.var "x") (.int 1))) with
  | .ok (_, store) => store.size == 6 && store.all (fun c => c.given == some none || c.released)
  | .error _ => false)

-- Rule 3 is as before for the resource provided.
#guard rejects (cached "x" (.var "a") (.var "x"))
#guard rejects (memo "x" (.lam "n" .int (read (.var "x") (.var "n"))))

/-! ## Declarations that the check rejects -/

def withDyn (name : Name) (sd : ScopedDecl) : Decls :=
  { decls with scopedFns := (name, sd) :: decls.scopedFns }

def rejected (d : Decls) : Bool :=
  match d.wf with
  | .ok _ => false
  | .error _ => true

/-- Whether a program checks with these declarations. -/
def checksWith (d : Decls) (e : Expr) : Bool := (infer d Γ e).toOption.isSome

/-- Whether running the program with these declarations breaks what `holds` asks. -/
def breaks (d : Decls) (e : Expr) (host : List Int := []) : Bool :=
  match infer d Γ e with
  | .error _ => false
  | .ok (_, r) =>
    match run d Γ e 1000 none host with
    | .ok (evs, store) =>
      !(evs.all (fun ev => r.contains (Event.elem ev)) && store.all (fun c => c.given == some none || c.released)
        && !errOutside d Γ e r host)
    | .error (.fuel evs) => !evs.all fun ev => r.contains (Event.elem ev)
    | .error _ => true

-- The setup uses an effect that the dyn handler does not state.
def quiet : ScopedDecl :=
  { param := "start", paramTy := .int, iface := "ReadFile", uses := [],
    body := .let_ "t" now (prov [⟨"read", "n", .var "t"⟩]) }
#guard rejected (withDyn "quiet" quiet)
-- Without the check, a program that uses it reaches Clock with an empty R.
#guard breaks (withDyn "quiet" quiet) (.withRes (some "x") (.fn "quiet") (.int 0) (.int 1))

-- The with around the `provide` acquires something that uses what the dyn handler does not state.
def hidden : ScopedDecl :=
  { param := "src", paramTy := .res "ReadFile" [], iface := "ReadFile", uses := [.res (.bound 0)],
    body := .withRes "inner" (.fn "buffer") (.var "src")
      (prov [⟨"read", "n", read (.var "inner") (.var "n")⟩]) }
#guard rejected (withDyn "hidden" hidden)
#guard breaks (withDyn "hidden" hidden)
  (.withRes (some "x") (.fn "hidden") (.var "a") (read (.var "x") (.int 1)))

-- A resource of a with that closed before the `provide` cannot be captured: it is rule 3, in the
-- setup. `kept = with c = cell(init) { c }` does not check.
def stale : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", uses := [],
    body := .let_ "kept" (.withRes (some "c") (.fn "cell") (.var "init") (.var "c"))
      (prov [⟨"read", "n", read (.var "kept") (.var "n")⟩]) }
#guard rejected (withDyn "stale" stale)
-- Without the check, reading uses the released cell.
#guard (match run (withDyn "stale" stale) Γ
    (.withRes (some "x") (.fn "stale") (.int 0) (read (.var "x") (.int 1))) with
  | .error (.released ..) => true
  | _ => false)

-- The operation of the `provide` uses a resource that is not its own.
def stranger : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", uses := [.res (.free 0)],
    body := prov [⟨"read", "n", .var "n"⟩] }
#guard rejected (withDyn "stranger" stranger)

-- An operation of the `provide` uses an effect that the dyn handler does not state.
def chatty : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", uses := [],
    body := prov [⟨"read", "n", now⟩] }
#guard rejected (withDyn "chatty" chatty)
#guard breaks (withDyn "chatty" chatty)
  (.withRes (some "x") (.fn "chatty") (.int 0) (read (.var "x") (.int 1)))

-- The release uses an effect that the dyn handler does not state.
def sloppy : ScopedDecl :=
  { param := "init", paramTy := .int, iface := "ReadFile", uses := [],
    body := prov [⟨"read", "n", .var "n"⟩] now }
#guard rejected (withDyn "sloppy" sloppy)
#guard breaks (withDyn "sloppy" sloppy) (.withRes (some "x") (.fn "sloppy") (.int 0) (.int 1))

end Emela.Rule5
