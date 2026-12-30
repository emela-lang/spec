import Emela.Rule11

/-!
# The host: `Io`, `Async`, host kinds and the entry (`[effect.host]`)

A call of an external function reaches the host. What its declaration says of the host enters R:
`Io`; `Async`, and `Io` with it, for a `suspend fn`; and the host kinds of its uses clause. A
`pure fn` adds nothing. No handler implements these and no with takes them out of R, so a handler
that calls an external function requires them, and they go up to the entry.

The theorems are in `Host`: `no_io`, `no_wait`, `pure_silent`, `sound_main`.
-/

namespace Emela.Rule12
open Sample

/-! ## What a call adds -/

-- Besides the host, a call requires the External of the module of the function
-- (`[effect.external]`, `Rule13`): outside the handlers of that module, it stays in R.
#guard hasR (.ext "host_write" (.int 1)) [.eff "Io", .eff "External"]
#guard events (.ext "host_write" (.int 1))
  == some [.eff "Io" "host_write", .eff "External" "host_write"]

-- A pure fn adds nothing.
#guard hasR (.ext "len" (.int 1)) []
#guard events (.ext "len" (.int 1)) == some []

-- A suspend fn adds Async, and Io with it.
#guard hasR (.ext "host_sleep" (.int 1)) [.eff "Io", .eff "Async", .eff "External"]
#guard events (.ext "host_sleep" (.int 1))
  == some [.eff "Io" "host_sleep", .eff "Async" "host_sleep", .eff "External" "host_sleep"]

-- A host kind in the uses clause.
#guard hasR (.ext "host_args" .unit) [.eff "Io", .eff "ProcessHost", .eff "External"]

-- A function that calls one has it in its type: calling the function adds it.
#guard hasR (.lam "n" .int (.ext "host_write" (.var "n"))) []
#guard hasR (.app (.lam "n" .int (.ext "host_write" (.var "n"))) (.int 1))
  [.eff "Io", .eff "External"]

/-! ## No with takes it out -/

-- A handler that calls an external function requires Io: it is in the R of its with.
#guard hasR (withEff "SystemClock" now) [.eff "Io"]
#guard events (withEff "SystemClock" now) == some [.eff "Io" "host_now"]

-- `Io` in an R does not say that the host is reached.
#guard hasR (withEff "SystemClock" (.int 1)) [.eff "Io"]
#guard events (withEff "SystemClock" (.int 1)) == some []

-- A handler that answers on the spot requires neither.
#guard hasR (withEff "Fixed" now) []
#guard events (withEff "Fixed" now) == some []

-- A handler that waits requires Async, through every with around it.
#guard hasR (withEff "SleepyClock" now) [.eff "Io", .eff "Async"]
#guard hasR (withEff "Noisy" (withEff "SleepyClock" now)) [.eff "Io", .eff "Async", .eff "Log"]

-- A dyn handler over it: what it opens requires Io, so it does.
#guard hasR (withEff "SystemClock" (Rule8.loudIn now)) [.eff "Io", .eff "Log"]

/-! ## The entry -/

/-- Whether `e` can be the body of `main`: its R has only what the host gives. -/
def entryOk (e : Expr) : Bool :=
  match infer decls [] e with
  | .ok (_, r) => r.all fun el =>
      match el with
      | .eff x => isMain x
      | .res _ => false
      -- The E of `main` may have errors (`[dyn.error]`).
      | .err _ => true
      | .carry .. => true
  | .error _ => false

#guard entryOk (withEff "SystemClock" now)
-- A call of an external function outside the handlers of its module is not.
#guard !entryOk (withEff "SleepyClock" (.ext "host_args" .unit))
-- An effect without a handler is not what the host gives.
#guard !entryOk now
-- `main` is given ProcessHost, and no other host kind: the function has it in the R of its type.
def usesKind (k : Name) : Expr :=
  .app (.lam "f" (.fn .unit .unit [.eff k]) (.app (.var "f") .unit)) (.lam "u" .unit .unit)
#guard entryOk (usesKind "ProcessHost")
#guard !entryOk (usesKind "PageHost")
#guard !entryOk (withEff "Stamped" (info (.int 1)))

/-! ## Declarations that the check rejects -/

-- A dyn handler of a host effect (E4003).
#guard Rule5.rejected (Rule5.withDyn "MyIo"
  { param := "_", paramTy := .unit, iface := "Io", body := .panic })

-- A handler that calls an external function, and does not require Io.
def sneaky : Static :=
  { eff := "Clock", ops := [⟨"now", "u", .ext "host_now" .unit⟩] }
#guard Rule5.rejected (Rule5.withDyn "Sneaky" sneaky.decl)
#guard Rule5.breaks (Rule5.withDyn "Sneaky" sneaky.decl) (withEff "Sneaky" now)

-- A handler that waits, and requires Io only.
def drowsy : Static :=
  { eff := "Clock", requires := [.eff "Io"],
    ops := [⟨"now", "u", seq "t" (.ext "host_sleep" (.int 1)) (.int 0)⟩] }
#guard Rule5.rejected (Rule5.withDyn "Drowsy" drowsy.decl)
#guard Rule5.breaks (Rule5.withDyn "Drowsy" drowsy.decl) (withEff "Drowsy" now)

-- An effect with the name of a host effect, and a member that provides one.
#guard Rule5.rejected
  { decls with effects := ("Async", { ops := [⟨"x", .unit, .unit⟩] }) :: decls.effects }
#guard Rule5.rejected
  { decls with effects := ("Maker", { opens := [⟨"make", .unit, "Io", false⟩] }) :: decls.effects }

-- An external function whose uses clause names something that is not a host kind.
#guard Rule5.rejected
  { decls with
    externs := ("bad", { param := .unit, ret := .unit, kinds := ["Clock"] }) :: decls.externs }

/-! ## Every small program around them -/

def stacks : List (Expr → Expr) :=
  [ id, withEff "Fixed", withEff "SystemClock", withEff "SleepyClock", withEff "Noisy",
    fun e => withEff "SystemClock" (Rule8.loudIn e),
    fun e => withEff "SystemClock" (withEff "Stamped" e) ]

def usesH : List Expr :=
  [ now
  , .ext "host_write" (.int 1)
  , .ext "len" (.int 1)
  , .ext "host_sleep" (.int 1)
  , .ext "host_args" .unit
  , .let_ "t" now (.ext "host_write" (.var "t"))
  , .lam "p1" .int (.ext "host_write" (.var "p1"))
  , .lam "p1" .unit now
  , .escape none (.let_ "q" (.ext "host_write" (.int 1)) Rule9.oops) (.ext "host_now" .unit)
  , info (.int 1)
  , Rule8.bind "c" "Clock" (Rule8.nowOf (.var "c")) ]

def aroundH : List (Expr → Expr) :=
  [ id
  , fun e => .app e (.int 0)
  , fun e => .app e .unit
  , fun e => .let_ "y" e (.app (.var "y") (.int 0))
  , fun e => .ext "host_write" e ]

def genHost : List Expr :=
  stacks.flatMap fun outer => aroundH.flatMap fun k1 => stacks.flatMap fun inner =>
    aroundH.flatMap fun k2 => usesH.map fun u => outer (k1 (inner (k2 u)))

#eval stats genHost
#eval (genHost.filter entryOk).length

#guard genHost.all holds
-- What can be a `main` lets out only what is of the host.
#guard (genHost.filter entryOk).all fun e =>
  match events e with
  | some evs => evs.all fun ev =>
      match ev with
      | .eff x _ => isMain x
      | .res _ _ => false
  | none => true

end Emela.Rule12
