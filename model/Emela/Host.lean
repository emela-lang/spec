import Emela.WfLemmas

/-!
# The host (`[effect.host]`, `[effect.host-access]`, `[effect.async]`, `[effect.external]`)

A program reaches the host by calling an external function. What the declaration of the function
says of the host enters R with the call: `Io`, `Async` with it for a function that waits, and its
host kinds. No handler implements those and no with takes them out of R: they go up to the entry.

The call also adds the External of the module that declares the function. The bodies of the
handlers of that module remove it, and nothing else does: the entry does not give it. The
interpreter records an operation of the External when an external function is called while no
body of a handler of its module is running, so that the statements below speak of it as of any
effect.

Nothing is assumed of what the host answers with: the statements are for every list of answers.
They speak of what a run let out (`seen`), also when its fuel ran out before it ended.

The statements here follow from `sound_program`. They are what the specification says of `Io`,
`Async` and the entry, for programs of the model:

- a computation without `Io` in its R does not reach the host (`no_io`);
- a computation without `Async` in its R does not wait for the host (`no_wait`);
- a computation whose R is empty lets nothing out (`pure_silent`);
- a computation without the External of a module in its R calls no external function of the
  module outside the handlers of the module (`no_external`);
- when a run ends with an error, the error is in its E (`fails_sound`, `no_fail`);
- a computation without Async in its R is not interrupted (`interrupted_waits`);
- a `main`, whose R has only what the host gives, runs without a missing handler, and all that
  leaves it is what its external functions say (`sound_main`); it calls every external function
  inside a handler of the module of the function (`main_inside`).

And one of the providers of the program, which needs no check: what an operation on a resource and
a member of a resource do does not depend on the providers of the place that calls the operation
or opens the member (`call_place`, `open_place`).

What the model does not have: tasks and what happens between them at a wait, a `pure fn` whose
declaration is wrong, and functions that the host calls.
-/

namespace Emela

/-- What a run let out of the program is in its R, whether the run ended or its fuel ran out. -/
theorem seen_sound {d : Decls} (hwf : d.wf = .ok ()) {e : Expr} {t : Ty} {r : RSet}
    (h : infer d [] e = .ok (t, r)) (fuel : Nat) (k : Option Nat) (host : List Int) :
    ∀ ev, ev ∈ seen (run d [] e fuel k host) → ∃ f op, ev = .eff f op ∧ Elem.eff f ∈ r := by
  have hs := sound_program hwf h fuel k host
  cases hrun : run d [] e fuel k host with
  | error err =>
    rw [hrun] at hs
    cases err with
    | fuel evs => exact hs
    | stuck msg => exact hs.elim
    | released id op => exact hs.elim
  | ok res =>
    obtain ⟨evs, store⟩ := res
    rw [hrun] at hs
    exact hs.1

/-- What is not in the R of a program, the program does not do: also a program that does not end. -/
theorem not_reached {d : Decls} (hwf : d.wf = .ok ()) {e : Expr} {t : Ty} {r : RSet}
    (h : infer d [] e = .ok (t, r)) {x : Name} (hx : Elem.eff x ∉ r) (fuel : Nat) (k : Option Nat)
    (host : List Int) : ∀ op, Event.eff x op ∉ seen (run d [] e fuel k host) := by
  intro op hmem
  obtain ⟨f, op', heq, hf⟩ := seen_sound hwf h fuel k host _ hmem
  cases heq
  exact hx hf

/-- `[effect.host-access]`: a computation without `Io` in its R does not reach the host. -/
theorem no_io {d : Decls} (hwf : d.wf = .ok ()) {e : Expr} {t : Ty} {r : RSet}
    (h : infer d [] e = .ok (t, r)) (hio : Elem.eff "Io" ∉ r) (fuel : Nat) (k : Option Nat)
    (host : List Int) : ∀ f, Event.eff "Io" f ∉ seen (run d [] e fuel k host) :=
  not_reached hwf h hio fuel k host

/-- `[effect.async]`: a computation without `Async` in its R does not wait for the host. -/
theorem no_wait {d : Decls} (hwf : d.wf = .ok ()) {e : Expr} {t : Ty} {r : RSet}
    (h : infer d [] e = .ok (t, r)) (ha : Elem.eff "Async" ∉ r) (fuel : Nat) (k : Option Nat)
    (host : List Int) : ∀ f, Event.eff "Async" f ∉ seen (run d [] e fuel k host) :=
  not_reached hwf h ha fuel k host

/-- `[effect.external]`: a computation without the External `x` of a module in its R calls no
external function of that module while no body of a handler of the module is running. -/
theorem no_external {d : Decls} (hwf : d.wf = .ok ()) {e : Expr} {t : Ty} {r : RSet}
    (h : infer d [] e = .ok (t, r)) {x : Name} (hx : Elem.eff x ∉ r) (fuel : Nat) (k : Option Nat)
    (host : List Int) : ∀ f, Event.eff x f ∉ seen (run d [] e fuel k host) :=
  not_reached hwf h hx fuel k host

/-- A computation whose R is empty lets nothing out of the program. -/
theorem pure_silent {d : Decls} (hwf : d.wf = .ok ()) {e : Expr} {t : Ty}
    (h : infer d [] e = .ok (t, [])) (fuel : Nat) (k : Option Nat) (host : List Int) :
    seen (run d [] e fuel k host) = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun ev hmem => ?_
  obtain ⟨f, op, _, hf⟩ := seen_sound hwf h fuel k host ev hmem
  cases hf

/-- The entry (`[effect.with]`, `[effect.host]`): the R of `main` has only what the host gives.
Its E may have errors (`[dyn.error]`).
Then no operation is without a handler, and no released resource is used. All that leaves the
program is what its external functions say of the host, which is in R, also when `main` does not
end. When it ends, with a value or a failure, every resource it acquired is released. -/
theorem sound_main {d : Decls} (hwf : d.wf = .ok ()) {e : Expr} {t : Ty} {r : RSet}
    (h : infer d [] e = .ok (t, r))
    (hmain : ∀ el, el ∈ r → el.isErr = true ∨ ∃ x, el = .eff x ∧ isHost x = true)
    (fuel : Nat) (k : Option Nat) (host : List Int) :
    match run d [] e fuel k host with
    | .error (.fuel evs) => ∀ ev, ev ∈ evs → ∃ x op, ev = .eff x op ∧ isHost x = true ∧ Elem.eff x ∈ r
    | .error _ => False
    | .ok (evs, store) =>
      (∀ ev, ev ∈ evs → ∃ x op, ev = .eff x op ∧ isHost x = true ∧ Elem.eff x ∈ r) ∧
      ∀ (id : Nat) (c : Cell), store[id]? = some c → c.released = true := by
  have hs := sound_program hwf h fuel k host
  have hin : ∀ ev, (∃ f op, ev = Event.eff f op ∧ Elem.eff f ∈ r) →
      ∃ x op, ev = .eff x op ∧ isHost x = true ∧ Elem.eff x ∈ r := by
    rintro ev ⟨f, op, heq, hf⟩
    rcases hmain _ hf with herr | ⟨x, hx, hhost⟩
    · cases herr
    · cases hx
      exact ⟨f, op, heq, hhost, hf⟩
  cases hrun : run d [] e fuel k host with
  | error err =>
    rw [hrun] at hs
    cases err with
    | fuel evs => exact fun ev hm => hin ev (hs ev hm)
    | stuck msg => exact hs.elim
    | released id op => exact hs.elim
  | ok res =>
    obtain ⟨evs, store⟩ := res
    rw [hrun] at hs
    exact ⟨fun ev hm => hin ev (hs.1 ev hm), hs.2⟩

/-- `[effect.external]`: a `main` calls no external function outside the handlers of the module
that declares the function. The entry gives no External, so the R of `main` has none. -/
theorem main_inside {d : Decls} (hwf : d.wf = .ok ()) {e : Expr} {t : Ty} {r : RSet}
    (h : infer d [] e = .ok (t, r))
    (hmain : ∀ el, el ∈ r → el.isErr = true ∨ ∃ x, el = .eff x ∧ isHost x = true)
    {f : Name} {xd : ExternDecl} (hf : find "external fn" d.externs f = .ok xd) (fuel : Nat)
    (k : Option Nat) (host : List Int) :
    ∀ op, Event.eff xd.ext op ∉ seen (run d [] e fuel k host) := by
  refine not_reached hwf h (fun hx => ?_) fuel k host
  have hnh := ((Decls.wf_ok hwf).externExt f xd hf).2.1
  rcases hmain _ hx with herr | ⟨x, heq, hhost⟩
  · cases herr
  · cases heq
    rw [hnh] at hhost
    cases hhost

/-! ## Errors (`[error.fails]`, `[effect.handler]`) -/

/-- When the run of a program ends with an error, the error is in its E. So the `fails` of an
operation holds whatever handler answers, the E of opening a dyn handler is that of its init, and
no error leaves a release (E4007): a program that checks does not get stuck there
(`sound_program`). When it ends interrupted, Async is in its R. A run that ends with a defect
says nothing of either. `k` is when the interruption arrives, if one does. -/
theorem fails_sound {d : Decls} (hwf : d.wf = .ok ()) {e : Expr} {t : Ty} {r : RSet}
    (h : infer d [] e = .ok (t, r)) (fuel : Nat) (k : Option Nat)
    (host : List Int) :
    match outcome d [] e fuel k host with
    | .ok (some (.err tag)) => Elem.err tag ∈ r
    | .ok (some .interrupted) => Elem.eff "Async" ∈ r
    | _ => True :=
  fails_closed (Decls.wf_ok hwf) h fuel k host

/-- A computation whose E is empty does not end with an error. -/
theorem no_fail {d : Decls} (hwf : d.wf = .ok ()) {e : Expr} {t : Ty} {r : RSet}
    (h : infer d [] e = .ok (t, r)) (hE : ∀ tag, Elem.err tag ∉ r) (fuel : Nat) (k : Option Nat)
    (host : List Int) :
    ∀ tag, outcome d [] e fuel k host ≠ .ok (some (.err tag)) := by
  intro tag hout
  have := fails_sound hwf h fuel k host
  rw [hout] at this
  exact hE tag this

/-! ## Interruption (`[task.interrupt]`) -/

/-- A computation that does not wait is not interrupted: one without Async in its R does not end
interrupted, whenever the interruption arrives. With `sound_program`, which holds for every `k`:
however the run ends, every resource is released, and a release is not interrupted. -/
theorem interrupted_waits {d : Decls} (hwf : d.wf = .ok ()) {e : Expr} {t : Ty} {r : RSet}
    (h : infer d [] e = .ok (t, r)) (ha : Elem.eff "Async" ∉ r) (fuel : Nat) (k : Option Nat)
    (host : List Int) :
    outcome d [] e fuel k host ≠ .ok (some .interrupted) := by
  intro hout
  have := fails_sound hwf h fuel k host
  rw [hout] at this
  exact ha this

/-! ## The place of a call -/

/-- Calling an operation of a resource that is held as a value gives the same under any two stacks
of providers, when evaluating the resource and the argument does. Of the providers of the place, an
operation takes only whether a release is running there, which decides whether an interruption
takes effect (`[task.interrupt]`). -/
theorem call_place {d : Decls} {env : Env} {hs hs' : Stack} {recv arg : Expr} {op : Name}
    {fuel : Nat} (hm : masked hs = masked hs')
    (hr : ∀ s, eval d fuel env hs recv s = eval d fuel env hs' recv s)
    (ha : ∀ s, eval d fuel env hs arg s = eval d fuel env hs' arg s) (s : St) :
    eval d (fuel + 1) env hs (.resOp recv op arg) s
      = eval d (fuel + 1) env hs' (.resOp recv op arg) s := by
  simp only [eval, hr, ha, Cell.outer, hm]

/-- The same for opening a member of a resource that is held as a value: its setup, its operations
and its release run with what the resource runs with. -/
theorem open_place {d : Decls} {env : Env} {hs hs' : Stack} {x op : Name} {va : Val}
    (hm : masked hs = masked hs') (fuel : Nat) (s : St) :
    openRes d fuel hs env (.res x op) va s = openRes d fuel hs' env (.res x op) va s := by
  cases fuel with
  | zero => simp only [openRes]
  | succ fuel => simp only [openRes, resolve, memberOf, Cell.outer, hm]

end Emela
