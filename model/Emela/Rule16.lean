import Emela.Rule15

/-!
# Callbacks (`[ext.boundary]`)

A function passed to an external function is a callback. The host may keep it, and call it after
the call that passed it has ended. So its R has nothing but what the host gives (the host effects
and the host kinds) and the External of the module of the external function: no effect of the
program, whose handler may no longer be there, and no capability, whose with may have ended
(E5003).

In the model, the host calls every callback it was given after the program has ended, each one
once. A callback of an external function of a module runs as the host's call into that module, so
the External of the module is removed in it.

What a callback requires of the host, the call that passes it requires: the R of the call has the
R of the type of the callback. In the specification this is the hidden set variable of the
parameter (`[type.fn]`): its effects are added to the side that calls. The model writes the R of
a callback in the declaration, and adds that. Without the rule, a handler that passes a callback
which requires `ProcessHost` would require only `Io`, and an entry that is given no host kind
would run code that works only on a process (`procTicker` below). The theorems are those of
`Host`, which hold with the callbacks that the host calls after the program.
-/

namespace Emela.Rule16
open Sample

def rOf (d : Decls) (e : Expr) : Option RSet := (infer d Γ e).toOption.map (·.2)
def eventsOf (d : Decls) (e : Expr) : Option (List Event) := (run d Γ e).toOption.map (·.1)

/-- The checker gives `e` the set `r`. -/
def sameR (d : Decls) (e : Expr) (r : RSet) : Bool :=
  match rOf d e with
  | some r' => rsame r' r
  | none => false

/-- `@external fn on_tick(cb: fn(Int) -> Int uses { Io })`: the host calls `cb` later.
    `@external fn on_proc(cb: fn(Int) -> Int uses { Io, ProcessHost })`.
    `@external fn other_tick(cb: fn(Int) -> Int uses { Io })`, of a second module. -/
def withCb (hs : List (Name × ScopedDecl)) : Decls :=
  { decls with
    scopedFns := hs ++ decls.scopedFns
    externs := [
      ("on_tick", { param := .fn .int .int [.eff "Io"], ret := .unit }),
      ("on_proc", { param := .fn .int .int [.eff "Io", .eff "ProcessHost"], ret := .unit }),
      ("other_tick", { param := .fn .int .int [.eff "Io"], ret := .unit, ext := "External.other" })]
      ++ decls.externs }

def d0 : Decls := withCb []
#guard !Rule5.rejected d0

/-- `fn(n) { host_write(n); n }` -/
def writer : Expr := .lam "n" .int (seq "u" (.ext "host_write" (.var "n")) (.var "n"))

/-! ## The host calls the callback after the call -/

/-- A handler that passes a callback to the host.
    handler Ticker: Clock uses { Io } { fn now() { on_tick(fn(n) { host_write(n); n }); 0 } } -/
def ticker : ScopedDecl :=
  ({ eff := "Clock", requires := [.eff "Io"],
     ops := [⟨"now", "u", seq "t" (.ext "on_tick" writer) (.int 0)⟩] } : Static).decl

def d1 : Decls := withCb [("Ticker", ticker)]
#guard !Rule5.rejected d1

-- The handler requires `Io`. The callback calls an external function of the module: its R has
-- the External of the module, which the host's call removes.
#guard rOf d1 (withEff "Ticker" now) == some [.eff "Io"]
-- The call, and then the callback, which the host calls after the program: no operation of
-- External is recorded.
#guard eventsOf d1 (withEff "Ticker" now) == some [.eff "Io" "on_tick", .eff "Io" "host_write"]
#guard !Rule5.breaks d1 (withEff "Ticker" now)
-- Passed twice, it is called twice.
#guard eventsOf d1 (withEff "Ticker" (seq "t" now now))
  == some [.eff "Io" "on_tick", .eff "Io" "on_tick", .eff "Io" "host_write", .eff "Io" "host_write"]

-- A callback that passes a callback: the host calls that one too.
def nested : Expr :=
  .lam "n" .int (seq "u" (.ext "on_tick" writer) (.var "n"))
def ticker2 : ScopedDecl :=
  ({ eff := "Clock", requires := [.eff "Io"],
     ops := [⟨"now", "u", seq "t" (.ext "on_tick" nested) (.int 0)⟩] } : Static).decl
#guard !Rule5.rejected (withCb [("Ticker", ticker2)])
#guard eventsOf (withCb [("Ticker", ticker2)]) (withEff "Ticker" now)
  == some [.eff "Io" "on_tick", .eff "Io" "on_tick", .eff "Io" "host_write"]

/-! ## A defect ends the program: the callbacks left are not called (`[cmd.build]`) -/

def dies : Expr := .lam "n" .int (.panic .int)
-- A callback with a defect, before one that writes, and after it.
#guard eventsOf d0 (seq "t" (.ext "on_tick" dies) (.ext "on_tick" writer))
  == some [.eff "Io" "on_tick", .eff "External" "on_tick", .eff "Io" "on_tick",
           .eff "External" "on_tick"]
#guard eventsOf d0 (seq "t" (.ext "on_tick" writer) (.ext "on_tick" dies))
  == some [.eff "Io" "on_tick", .eff "External" "on_tick", .eff "Io" "on_tick",
           .eff "External" "on_tick", .eff "Io" "host_write"]
-- A program that ends with a defect after it passed one.
#guard eventsOf d0 (seq "t" (.ext "on_tick" writer) (.panic .int))
  == some [.eff "Io" "on_tick", .eff "External" "on_tick"]
-- A program that ends with an error is not stopped by a defect.
#guard eventsOf d0 (seq "t" (.ext "on_tick" writer) (.fail "Boom" .int))
  == some [.eff "Io" "on_tick", .eff "External" "on_tick", .eff "Io" "host_write"]

/-! ## What a callback cannot have in its R (E5003) -/

-- An effect of the program: its handler may no longer be there when the host calls.
#guard rOf d0 (.ext "on_tick" (.lam "n" .int now)) == none
#guard rOf d0 (withEff "Fixed" (.ext "on_tick" (.lam "n" .int now))) == none
-- A capability: its with may have ended.
#guard rOf d0 (.ext "on_tick" (.lam "n" .int (read (.var "a") (.var "n")))) == none
-- The External of another module.
#guard rOf d0 (.ext "other_tick" writer) == none
#guard rOf d0 (.ext "on_tick" (.lam "n" .int (seq "u" (.ext "other_tick" writer) (.var "n"))))
  == none
-- An error.
#guard rOf d0 (.ext "on_tick" (.lam "n" .int (.fail "Boom" .int))) == none
-- A host effect that the type of the callback does not have.
#guard rOf d0 (.ext "on_tick" (.lam "n" .int (seq "u" (.ext "host_sleep" (.var "n")) (.var "n"))))
  == none
-- A function that does nothing checks, and so does one that only calls the host.
#guard sameR d0 (.ext "on_tick" (.lam "n" .int (.var "n"))) [.eff "Io", .eff "External"]
#guard sameR d0 (.ext "on_tick" writer) [.eff "Io", .eff "External"]

-- A value that is not a function.
#guard rOf d0 (.ext "on_tick" (.int 1)) == none

/-! ## What the callback requires of the host, the call requires -/

/-- `fn(n) { host_sleep(n); n }`: a callback that waits. -/
def sleeper : Expr := .lam "n" .int (seq "u" (.ext "host_sleep" (.var "n")) (.var "n"))
#guard rOf d0 (.ext "on_proc" sleeper) == none

/-- A handler whose callback asks for the arguments of the process.
    handler ProcTicker: Clock uses { <req> } {
      fn now() { on_proc(fn(n) { host_args() }); 0 }
    } -/
def procTicker (req : RSet) : ScopedDecl :=
  ({ eff := "Clock", requires := req,
     ops := [⟨"now", "u",
       seq "t" (.ext "on_proc" (.lam "n" .int (.ext "host_args" .unit))) (.int 0)⟩] } : Static).decl

-- It requires `ProcessHost`: the host calls the callback, which works only on a process.
#guard !Rule5.rejected (withCb [("ProcTicker", procTicker [.eff "Io", .eff "ProcessHost"])])
#guard sameR (withCb [("ProcTicker", procTicker [.eff "Io", .eff "ProcessHost"])])
  (withEff "ProcTicker" now) [.eff "Io", .eff "ProcessHost"]
#guard eventsOf (withCb [("ProcTicker", procTicker [.eff "Io", .eff "ProcessHost"])])
  (withEff "ProcTicker" now)
  == some [.eff "Io" "on_proc", .eff "Io" "host_args", .eff "ProcessHost" "host_args"]

-- With `Io` alone, the handler does not check. If it did, a program whose R is `{ Io }` would
-- reach `host_args`: an `@export` fn, which is given no host kind, would run code that works
-- only on a process.
#guard Rule5.rejected (withCb [("ProcTicker", procTicker [.eff "Io"])])
#guard Rule5.breaks (withCb [("ProcTicker", procTicker [.eff "Io"])]) (withEff "ProcTicker" now)
#guard rOf (withCb [("ProcTicker", procTicker [.eff "Io"])]) (withEff "ProcTicker" now)
  == some [.eff "Io"]

/-! ## Declarations that the check rejects -/

-- A callback type with an effect of the program, with a capability, with an error.
#guard Rule5.rejected { d0 with externs :=
  ("bad", { param := .fn .int .int [.eff "Clock"], ret := .unit }) :: d0.externs }
#guard Rule5.rejected { d0 with externs :=
  ("bad", { param := .fn .int .int [.res (.bound 0)], ret := .unit }) :: d0.externs }
#guard Rule5.rejected { d0 with externs :=
  ("bad", { param := .fn .int .int [.err "Boom"], ret := .unit }) :: d0.externs }
-- A callback that waits: Async is not Immediate, so the clause is an error.
#guard Rule5.rejected { d0 with externs :=
  ("bad", { param := .fn .int .int [.eff "Io", .eff "Async"], ret := .unit }) :: d0.externs }
-- A callback of a pure fn has no `Io`.
#guard Rule5.rejected { d0 with externs :=
  ("bad", { param := .fn .int .int [.eff "Io"], ret := .unit, pure := true }) :: d0.externs }

/-! ## Every small program around them -/

def allDecls : Decls :=
  withCb [("Ticker", ticker), ("ProcTicker", procTicker [.eff "Io", .eff "ProcessHost"])]
#guard !Rule5.rejected allDecls

def cbs : List Expr :=
  [ writer, sleeper, nested
  , .lam "n" .int (.var "n")
  , .lam "n" .int now
  , .lam "n" .int (.ext "host_args" .unit)
  , .lam "n" .int (read (.var "a") (.var "n"))
  , .lam "n" .int (.panic .int)
  , .int 1 ]

def stacks : List (Expr → Expr) :=
  [ id, withEff "Fixed", withEff "Ticker", withEff "ProcTicker", withEff "SystemClock",
    fun e => .withRes (some "r") (.fn "cell") (.int 5) e,
    fun e => .withRes (some "r") (.fn "badClose") (.int 0) e ]

def calls (cb : Expr) : List Expr :=
  [ .ext "on_tick" cb, .ext "on_proc" cb, .ext "other_tick" cb
  , seq "t" (.ext "on_tick" cb) now
  , seq "f" cb (seq "t" (.ext "on_tick" (.var "f")) (.app (.var "f") (.int 1)))
  , .escape none (seq "t" (.ext "on_proc" cb) Rule9.oops) (.int 0) ]

def gen : List Expr :=
  stacks.flatMap fun outer => stacks.flatMap fun inner => cbs.flatMap fun cb =>
    (calls cb).map fun c => outer (inner c)

#eval (gen.length, (gen.filter (Rule5.checksWith allDecls)).length)

#guard gen.all fun e => !Rule5.breaks allDecls e
-- With an interruption, too.
#guard gen.all fun e => [0, 1].all fun n => !Rule15.breaksAt allDecls e n

end Emela.Rule16
