import Emela.Rule17

/-!
# What is not known of a run: what the host answers with, and whether it ends

Two things decide what a run does and are not in the program. The host answers with any value of
the type that the declaration of an external function gives (`St.host`). And a program that checks
need not end: what it lets out of the program before that is in its R all the same.

The theorems of `Host` are for every list of answers, and speak of what left the program (`seen`)
also when the fuel ran out. The tests here have programs for which that says something: a dyn
handler that never provides, and one that fails or not by what the host answers.
-/

namespace Emela.Rule18
open Sample

/-! ## A program that does not end -/

/-- A dyn handler that opens itself before its `provide`, after a call of the host.
    dyn handler loop(n: Int) -> ReadFile uses { Io } {
      host_write(n)
      with x = loop(n) { provide { fn read(m) { m } } }
    } -/
def loop (uses : RSet) : ScopedDecl :=
  { param := "n", paramTy := .int, iface := "ReadFile", uses := uses,
    body := .let_ "u" (.ext "host_write" (.var "n"))
      (.withRes "x" (.fn "loop") (.var "n") (prov [⟨"read", "m", .var "m"⟩])) }

def dLoop : Decls := Rule5.withDyn "loop" (loop [.eff "Io"])
def openLoop : Expr := .withRes none (.fn "loop") (.int 1) (.int 0)

#guard !Rule5.rejected dLoop
#guard (infer dLoop Γ openLoop).toOption.map (·.2) == some [.eff "Io"]

-- The fuel runs out, however much there is, and what was written by then is seen.
#guard [50, 200, 1000].all fun fuel =>
  match run dLoop Γ openLoop fuel with
  | .error (.fuel evs) => !evs.isEmpty && evs.all (· == .eff "Io" "host_write")
  | _ => false
#guard !Rule5.breaks dLoop openLoop

-- Without Io in its uses clause it is rejected, and its run shows why, though it does not end.
def dLoopQuiet : Decls := Rule5.withDyn "loop" (loop [])
#guard Rule5.rejected dLoopQuiet
#guard Rule5.breaks dLoopQuiet openLoop

/-! ## A program that does what the host answers -/

/-- A dyn handler that fails unless the host answers with 0.
    dyn handler picky() -> ReadFile uses { Io } fails { Boom } {
      if host_now() == 0 { provide { fn read(n) { n } } } else { fail Boom }
    } -/
def picky (fails : List Name) : ScopedDecl :=
  { param := "_", paramTy := .unit, iface := "ReadFile", uses := [.eff "Io"], fails := fails,
    body := .branch (.ext "host_now" .unit) (prov [⟨"read", "n", .var "n"⟩]) (.fail "Boom") }

def dPicky : Decls := Rule5.withDyn "picky" (picky ["Boom"])
def openPicky : Expr := .withRes none (.fn "picky") .unit (.int 0)

#guard !Rule5.rejected dPicky
#guard (outcome dPicky Γ openPicky 1000 none [0]).toOption == some none
#guard (outcome dPicky Γ openPicky 1000 none [7]).toOption == some (some (.err "Boom"))
#guard !Rule5.breaks dPicky openPicky [7]

-- Each call has an answer of its own: the second one fails.
#guard (outcome dPicky Γ (seq "a" openPicky openPicky) 1000 none [0, 7]).toOption
  == some (some (.err "Boom"))

-- Without the error in its `fails` it is rejected. Only an answer that is not 0 shows why.
def dPickyQuiet : Decls := Rule5.withDyn "picky" (picky [])
#guard Rule5.rejected dPickyQuiet
#guard !Rule5.breaks dPickyQuiet openPicky [0]
#guard Rule5.breaks dPickyQuiet openPicky [7]

/-! ## Every small program around them -/

def allDecls : Decls :=
  { decls with
    scopedFns := ("loop", loop [.eff "Io"]) :: ("picky", picky ["Boom"]) :: decls.scopedFns }
#guard !Rule5.rejected allDecls

def answers : List (List Int) := [[], [1], [0, 1], [1, 0, 1]]

/-- Programs whose dyn handlers are opened with what the host answered. -/
def gen : List Expr :=
  let makers : List (Name × Expr) :=
    [ ("picky", .unit), ("either", now), ("cell", now), ("loop", now) ]
  let uses : List Expr :=
    [ read (.var "r") now
    , openPicky
    , .escape (some "Boom") openPicky (.int 0)
    , .escape none (seq "q" openPicky (.fail "Missing" .int)) now
    , info (read (.var "r") now) ]
  let arms : List (Expr → Expr) :=
    [ id, fun e => .escape (some "Boom") e (.int 0), fun e => seq "w" openPicky e ]
  makers.flatMap fun (m, arg) => arms.flatMap fun k1 => arms.flatMap fun k2 => uses.map fun u =>
    withEff "SystemClock" (k1 (.withRes (some "r") (.fn m) arg (k2 u)))

#eval (gen.length, (gen.filter (Rule5.checksWith allDecls)).length)

#guard gen.all fun e => answers.all fun host => !Rule5.breaks allDecls e host
-- The answers make a difference: some of these fail with one list and not with another.
#guard gen.any fun e => Rule5.checksWith allDecls e &&
  (outcome allDecls Γ e 1000 none [0, 0]).toOption != (outcome allDecls Γ e 1000 none [1]).toOption
-- The programs of the host (`Rule12`), whatever the host answers with.
#guard Rule12.genHost.all fun e => answers.all fun host => holds e host

end Emela.Rule18
