/-!
# Tail calls: the language

A language of its own, apart from the rest of the model, because the interpreter of `Eval.lean`
does not show the stack. It has what `[fn.loop]` speaks of: calls, bindings, match, escape, with,
anonymous functions, local fns and loop expressions. It has no types.

A function takes one argument. Several are passed as a `pair`. A handler has one operation. A
block is a chain of `letE` and `fnE`, whose last expression is the last expression of the block.
-/

namespace Emela.Tail

abbrev Name := String

/-- How a call is run. `push` leaves a frame that the callee returns to, `jump` does not.
`jumpIf g` jumps when the callee turns out to be the top-level fn `g` (only used in `Impl.lean`).
A program is written with `push`; `mark` (`Position.lean`) says which calls jump. -/
inductive Mode
  | push
  | jump
  | jumpIf (g : Name)
  deriving DecidableEq, Repr

inductive Un
  | con (c : Nat)
  | fst
  | snd
  | fail
  | panic
  | emit
  deriving DecidableEq, Repr

inductive Bin
  | add
  | sub
  | eq
  | lt
  | pair
  deriving DecidableEq, Repr

/-- `con c` matches a value of the constructor `c` and binds its payload. The others bind the
value itself. -/
inductive Pat
  | any
  | int (n : Int)
  | con (c : Nat)
  deriving DecidableEq, Repr

mutual
inductive Expr
  | int (n : Int)
  /-- A variable, or a top-level fn as a value. -/
  | var (x : Name)
  | un (o : Un) (a : Expr)
  | bin (o : Bin) (a b : Expr)
  /-- `x = s`, then the rest of the block. -/
  | letE (x : Name) (s b : Expr)
  | mtch (s : Expr) (as : Arms)
  /-- `f(a)`, where `f` is a variable or a top-level fn. -/
  | call (m : Mode) (f : Name) (a : Expr)
  | esc (t : Expr) (as : Arms)
  /-- `with H(arg) { body }`, with the handler written in place. `arg` is evaluated outside, and
  the operation and the release see it as `s`. `hr` says whether the handler has a release; when
  it is false, `rel` means nothing. -/
  | wth (hr : Bool) (eff s : Name) (arg : Expr) (x : Name) (op rel body : Expr)
  | lam (x : Name) (b : Expr)
  /-- `fn f(x) { b }`, then the rest of the block. -/
  | fnE (f x : Name) (b rest : Expr)
  /-- `loop f(x: init) { b }` -/
  | loopE (f x : Name) (init b : Expr)
  /-- The capability that provides `eff` here. Calling it calls the operation. -/
  | useE (eff : Name)
/-- The arms of a match or an escape: pattern, name, guard, body. -/
inductive Arms
  | nil
  | cons (p : Pat) (x : Name) (g b : Expr) (rest : Arms)
end

deriving instance Repr for Expr, Arms
deriving instance DecidableEq for Expr, Arms

structure Fn where
  param : Name
  body : Expr

abbrev Prog := List (Name × Fn)

def findFn : Prog → Name → Option Fn
  | [], _ => none
  | (g, d) :: P, f => if g = f then some d else findFn P f

/-! ## What the specification explains by a rewrite

if, `&&`, `||` (`[fn.if]`, `[fn.operator]`), ensure (`[fn.ensure]`), postfix `!`, `?` and `?T?`
(`[error.escape]`) and the pipe (`[fn.pipe]`) are the expressions they stand for. `0` is False. -/

/-- An arm without a guard. -/
def arm (p : Pat) (x : Name) (b : Expr) (rest : Arms) : Arms := .cons p x (.int 1) b rest

def ifE (c a b : Expr) : Expr := .mtch c (arm (.int 0) "_" b (arm .any "_" a .nil))
def andE (a b : Expr) : Expr := ifE a b (.int 0)
def orE (a b : Expr) : Expr := ifE a (.int 1) b
def seqE (a b : Expr) : Expr := .letE "_" a b
/-- `ensure c instead { b }`, then `rest`. -/
def ensureE (c b rest : Expr) : Expr := ifE c rest b
/-- `ensure p(x) = v where g instead { b }`, then `rest`. -/
def ensureP (p : Pat) (x : Name) (v g b rest : Expr) : Expr :=
  .mtch v (.cons p x g rest (arm .any "_" b .nil))

/-- Constructors: `None`, `Some`, `Ok`, `Err`, and the errors `Option.Missing` and `Stop`. -/
def cNone := 0
def cSome := 1
def cOk := 2
def cErr := 3
def cMissing := 4
def cStop := 5

def someE (a : Expr) : Expr := .un (.con cSome) a
def noneE : Expr := .un (.con cNone) (.int 0)
def failE (c : Nat) (a : Expr) : Expr := .un .fail (.un (.con c) a)
/-- `e!` on an Option -/
def bangE (e : Expr) : Expr :=
  .mtch e (arm (.con cSome) "v" (.var "v") (arm .any "_" (failE cMissing (.int 0)) .nil))
/-- `e?` -/
def questE (e : Expr) : Expr := .esc (someE e) (arm (.con cMissing) "_" noneE .nil)
/-- `e?T?`, where `T` is the error `c` -/
def questT (c : Nat) (e : Expr) : Expr :=
  .esc (.un (.con cOk) e) (arm (.con c) "p" (.un (.con cErr) (.un (.con c) (.var "p"))) .nil)

/-- A call as it is written. -/
def app (f : Name) (a : Expr) : Expr := .call .push f a
/-- `a |> f` -/
def pipeE (a : Expr) (f : Name) : Expr := app f a
/-- `E.op(a)`: the operation of the innermost handler of `eff`. -/
def opE (eff : Name) (a : Expr) : Expr := .letE "%op" (.useE eff) (app "%op" a)

end Emela.Tail
