import Emela.Tail.Syntax

/-!
# Tail calls: the machine

A machine whose stack is a list of frames. The depth of the stack is the length of the list.

- A call pushes the frame `retF`, unless its mode is a jump. Nothing else is done differently.
- A frame keeps the variables and the handlers of the expression that goes on after it, so
  nothing has to be put back when a frame is left. `retF`, and `withF` (the frame of a with whose
  handler has no release), therefore do nothing when they are left. `Same.lean` proves that.
-/

namespace Emela.Tail

mutual
inductive Val
  | int (n : Int)
  | con (c : Nat) (v : Val)
  | pair (a b : Val)
  /-- A top-level fn. -/
  | glob (f : Name)
  /-- An anonymous function, or with a name a local fn or the function of a loop. -/
  | clo (self : Option Name) (x : Name) (b : Expr) (ρ : Env)
  /-- A capability: the operation of an opened handler, and the handlers outside its with. -/
  | cap (x : Name) (b : Expr) (ρ : Env) (H : HEnv)
inductive Env
  | nil
  | cons (x : Name) (v : Val) (ρ : Env)
/-- The handlers that provide effects by name, innermost first. -/
inductive HEnv
  | nil
  | cons (eff : Name) (v : Val) (H : HEnv)
end

deriving instance Repr for Val, Env, HEnv
deriving instance DecidableEq for Val, Env, HEnv

def Env.find : Env → Name → Option Val
  | .nil, _ => none
  | .cons y v ρ, x => if y = x then some v else ρ.find x

def HEnv.find : HEnv → Name → Option Val
  | .nil, _ => none
  | .cons e v H, x => if e = x then some v else H.find x

def HEnv.length : HEnv → Nat
  | .nil => 0
  | .cons _ _ H => H.length + 1

/-- What is evaluated next. `thr true` is a defect, which no escape catches. `sel` looks for the
arm of a match (`false`) or an escape (`true`). -/
inductive Ctl
  | ev (e : Expr) (ρ : Env) (H : HEnv)
  | ret (v : Val)
  | thr (defect : Bool) (v : Val)
  | sel (isEsc : Bool) (v : Val) (as : Arms) (ρ : Env) (H : HEnv)
  deriving Repr, DecidableEq

/-- How a body ended, kept while its release runs. -/
inductive Pend
  | ret (v : Val)
  | thr (defect : Bool) (v : Val)
  deriving Repr, DecidableEq

inductive Frame
  | unF (o : Un)
  | binL (o : Bin) (b : Expr) (ρ : Env) (H : HEnv)
  | binR (o : Bin) (v : Val)
  | letF (x : Name) (b : Expr) (ρ : Env) (H : HEnv)
  | mtchF (as : Arms) (ρ : Env) (H : HEnv)
  /-- After a guard: the body in `ρ'`, or the other arms in `ρ`. -/
  | guardF (isEsc : Bool) (v : Val) (b : Expr) (ρ' : Env) (rest : Arms) (ρ : Env) (H : HEnv)
  | callF (m : Mode) (f : Val) (H : HEnv)
  | escF (as : Arms) (ρ : Env) (H : HEnv)
  | argF (hr : Bool) (eff s x : Name) (op rel body : Expr) (ρ : Env) (H : HEnv)
  | withF
  | relF (rel : Expr) (ρ : Env) (H : HEnv)
  | aftF (p : Pend)
  | loopF (f x : Name) (b : Expr) (ρ : Env) (H : HEnv)
  | retF
  deriving Repr, DecidableEq

structure State where
  ctl : Ctl
  k : List Frame
  out : List Val
  deriving Repr, DecidableEq

/-- What an implementation chooses: whether a call that does not jump leaves a frame, and whether
a with whose handler has no release does. -/
structure Cfg where
  retFrame : Bool
  withFrame : Bool

/-- The specification: both do. -/
def Cfg.spec : Cfg := ⟨true, true⟩
/-- A with without a release leaves no frame. -/
def Cfg.elide : Cfg := ⟨true, false⟩
/-- Neither leaves a frame. This one says what a program means. -/
def Cfg.bare : Cfg := ⟨false, false⟩

/-- Defects of the machine. A program that has a type does not reach them. -/
def wrong : Ctl := .thr true (.int (-1))

def unop : Un → Val → Ctl × List Val
  | .con c, v => (.ret (.con c v), [])
  | .fst, .pair a _ => (.ret a, [])
  | .snd, .pair _ b => (.ret b, [])
  | .fail, v => (.thr false v, [])
  | .panic, v => (.thr true v, [])
  | .emit, v => (.ret (.int 0), [v])
  | _, _ => (wrong, [])

def ofBool (b : Bool) : Val := .int (if b then 1 else 0)

def binop : Bin → Val → Val → Ctl
  | .pair, a, b => .ret (.pair a b)
  | .add, .int a, .int b => .ret (.int (a + b))
  | .sub, .int a, .int b => .ret (.int (a - b))
  | .eq, .int a, .int b => .ret (ofBool (a == b))
  | .lt, .int a, .int b => .ret (ofBool (decide (a < b)))
  | _, _, _ => wrong

/-- The value that a pattern binds, when it matches. -/
def Pat.bind : Pat → Val → Option Val
  | .any, v => some v
  | .int n, .int m => if n = m then some (.int m) else none
  | .con c, .con d v => if c = d then some v else none
  | _, _ => none

/-- A variable, or else a top-level fn. -/
def look (P : Prog) (ρ : Env) (x : Name) : Option Val :=
  match ρ.find x with
  | some v => some v
  | none => (findFn P x).map fun _ => .glob x

def jumps : Mode → Val → Bool
  | .push, _ => false
  | .jump, _ => true
  | .jumpIf g, .glob f => g == f
  | .jumpIf _, _ => false

def selfV (self : Option Name) (v : Val) (ρ : Env) : Env :=
  match self with
  | some f => .cons f v ρ
  | none => ρ

/-- The body of a function, ready to run. A closure runs with the handlers of the call; an
operation runs with the handlers outside the with that opened its handler. In an operation,
`self` is the operation itself. -/
def enter (P : Prog) (f v : Val) (H : HEnv) : Ctl :=
  match f with
  | .glob g =>
    match findFn P g with
    | some d => .ev d.body (.cons d.param v .nil) H
    | none => wrong
  | .clo s x b ρ => .ev b (.cons x v (selfV s (.clo s x b ρ) ρ)) H
  | .cap x b ρ H' => .ev b (.cons x v (.cons "self" (.cap x b ρ H') ρ)) H'
  | _ => wrong

def pushRet (c : Cfg) (k : List Frame) : List Frame := if c.retFrame then .retF :: k else k

def evStep (P : Prog) (e : Expr) (ρ : Env) (H : HEnv) (k : List Frame) : Ctl × List Frame :=
  match e with
  | .int n => (.ret (.int n), k)
  | .var x =>
    match look P ρ x with
    | some v => (.ret v, k)
    | none => (wrong, k)
  | .un o a => (.ev a ρ H, .unF o :: k)
  | .bin o a b => (.ev a ρ H, .binL o b ρ H :: k)
  | .letE x s b => (.ev s ρ H, .letF x b ρ H :: k)
  | .mtch s as => (.ev s ρ H, .mtchF as ρ H :: k)
  | .call m f a =>
    match look P ρ f with
    | some v => (.ev a ρ H, .callF m v H :: k)
    | none => (wrong, k)
  | .esc t as => (.ev t ρ H, .escF as ρ H :: k)
  | .wth hr eff s arg x op rel body => (.ev arg ρ H, .argF hr eff s x op rel body ρ H :: k)
  | .lam x b => (.ret (.clo none x b ρ), k)
  | .fnE f x b rest => (.ev rest (.cons f (.clo (some f) x b ρ) ρ) H, k)
  | .loopE f x init b => (.ev init ρ H, .loopF f x b ρ H :: k)
  | .useE eff =>
    match H.find eff with
    | some v => (.ret v, k)
    | none => (wrong, k)

/-- A value reaches a frame. -/
def retStep (c : Cfg) (P : Prog) (v : Val) (F : Frame) (k : List Frame) :
    Ctl × List Frame × List Val :=
  match F with
  | .unF o => ((unop o v).1, k, (unop o v).2)
  | .binL o b ρ H => (.ev b ρ H, .binR o v :: k, [])
  | .binR o a => (binop o a v, k, [])
  | .letF x b ρ H => (.ev b (.cons x v ρ) H, k, [])
  | .mtchF as ρ H => (.sel false v as ρ H, k, [])
  | .guardF i w b ρ' rest ρ H =>
    if v = .int 0 then (.sel i w rest ρ H, k, []) else (.ev b ρ' H, k, [])
  | .callF m f H => (enter P f v H, if jumps m f then k else pushRet c k, [])
  | .escF _ _ _ => (.ret v, k, [])
  | .argF hr eff s x op rel body ρ H =>
    (.ev body ρ (.cons eff (.cap x op (.cons s v ρ) H) H),
      if hr then .relF rel (.cons s v ρ) H :: k else if c.withFrame then .withF :: k else k, [])
  | .withF => (.ret v, k, [])
  | .relF rel ρ H => (.ev rel ρ H, .aftF (.ret v) :: k, [])
  | .aftF (.ret w) => (.ret w, k, [])
  | .aftF (.thr d w) => (.thr d w, k, [])
  | .loopF f x b ρ H => (.ev b (.cons x v (.cons f (.clo (some f) x b ρ) ρ)) H, pushRet c k, [])
  | .retF => (.ret v, k, [])

/-- An error or a defect reaches a frame. The first defect stays the result. -/
def thrStep (d : Bool) (v : Val) (F : Frame) (k : List Frame) : Ctl × List Frame :=
  match F with
  | .escF as ρ H => if d then (.thr d v, k) else (.sel true v as ρ H, k)
  | .relF rel ρ H => (.ev rel ρ H, .aftF (.thr d v) :: k)
  | .aftF (.thr true w) => (.thr true w, k)
  | _ => (.thr d v, k)

/-- No arm matches: a match is a defect, an escape lets the error through. -/
def selStep (i : Bool) (v : Val) (as : Arms) (ρ : Env) (H : HEnv) (k : List Frame) :
    Ctl × List Frame :=
  match as with
  | .nil => (if i then .thr false v else wrong, k)
  | .cons p x g b rest =>
    match p.bind v with
    | some w => (.ev g (.cons x w ρ) H, .guardF i v b (.cons x w ρ) rest ρ H :: k)
    | none => (.sel i v rest ρ H, k)

/-- One step. A state that has ended (a value or an error, and no frame) stays as it is. -/
def step (c : Cfg) (P : Prog) (s : State) : State :=
  match s.ctl, s.k with
  | .ev e ρ H, k => let r := evStep P e ρ H k; ⟨r.1, r.2, s.out⟩
  | .sel i v as ρ H, k => let r := selStep i v as ρ H k; ⟨r.1, r.2, s.out⟩
  | .ret _, [] => s
  | .thr _ _, [] => s
  | .ret v, F :: k => let r := retStep c P v F k; ⟨r.1, r.2.1, s.out ++ r.2.2⟩
  | .thr d v, F :: k => let r := thrStep d v F k; ⟨r.1, r.2, s.out⟩

def run (c : Cfg) (P : Prog) : Nat → State → State
  | 0, s => s
  | n + 1, s => run c P n (step c P s)

def State.final (s : State) : Bool :=
  match s.ctl, s.k with
  | .ret _, [] => true
  | .thr _ _, [] => true
  | _, _ => false

def start (e : Expr) : State := ⟨.ev e .nil .nil, [], []⟩

/-! ## For the tests -/

/-- How a run ended, what it wrote, the greatest depth of its stack and of its handlers. -/
structure Report where
  ctl : Ctl
  out : List Val
  depth : Nat
  handlers : Nat
  deriving Repr, DecidableEq

def Ctl.handlers : Ctl → Nat
  | .ev _ _ H => H.length
  | _ => 0

def watch (c : Cfg) (P : Prog) : Nat → State → Nat → Nat → Option Report
  | 0, _, _, _ => none
  | n + 1, s, d, h =>
    if s.final then some ⟨s.ctl, s.out, d, h⟩
    else watch c P n (step c P s) (max d s.k.length) (max h s.ctl.handlers)

def report (c : Cfg) (P : Prog) (e : Expr) : Option Report := watch c P 100000 (start e) 0 0

end Emela.Tail
