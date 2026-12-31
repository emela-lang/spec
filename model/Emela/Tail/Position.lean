import Emela.Tail.Machine

/-!
# Tail calls: positions

A position in the body of a function is a path from the body. This file has

- `TailE`: the tail positions, as `[fn.loop]` lists them
- `Looks`: "looks like a tail call", as #121 defines it: it would be a tail position if the
  target of an escape were in the position of the escape, and the body of a with in that of the
  with
- `cls`: the table of #121, as a function: a tail call, W3102 with its label, or neither
- `selfE`: whether the call at a path is a call to the function itself
- `mark`: which calls jump
-/

namespace Emela.Tail

inductive Dir
  | un | binL | binR | letS | letB | scrut | arms | arg | target | warg | wop | wrel | wbody
  | lam | fnB | fnR | init | loopB
  /-- Inside the arms: the guard and the body of the first, and the others. -/
  | guard | body | next
  deriving DecidableEq, Repr

abbrev Path := List Dir

mutual
def subE : Expr → Path → Option Expr
  | e, [] => some e
  | .un _ a, .un :: p => subE a p
  | .bin _ a _, .binL :: p => subE a p
  | .bin _ _ b, .binR :: p => subE b p
  | .letE _ s _, .letS :: p => subE s p
  | .letE _ _ b, .letB :: p => subE b p
  | .mtch s _, .scrut :: p => subE s p
  | .mtch _ as, .arms :: p => subA as p
  | .call _ _ a, .arg :: p => subE a p
  | .esc t _, .target :: p => subE t p
  | .esc _ as, .arms :: p => subA as p
  | .wth _ _ _ a _ _ _ _, .warg :: p => subE a p
  | .wth _ _ _ _ _ o _ _, .wop :: p => subE o p
  | .wth _ _ _ _ _ _ r _, .wrel :: p => subE r p
  | .wth _ _ _ _ _ _ _ b, .wbody :: p => subE b p
  | .lam _ b, .lam :: p => subE b p
  | .fnE _ _ b _, .fnB :: p => subE b p
  | .fnE _ _ _ r, .fnR :: p => subE r p
  | .loopE _ _ i _, .init :: p => subE i p
  | .loopE _ _ _ b, .loopB :: p => subE b p
  | _, _ => none
def subA : Arms → Path → Option Expr
  | .cons _ _ g _ _, .guard :: p => subE g p
  | .cons _ _ _ b _, .body :: p => subE b p
  | .cons _ _ _ _ r, .next :: p => subA r p
  | _, _ => none
end

/-! ## The tail positions of `[fn.loop]` -/

mutual
inductive TailE : Expr → Path → Prop
  /-- The last expression of the body, or of a block in tail position. -/
  | here (e) : TailE e []
  | letB {x s b p} : TailE b p → TailE (.letE x s b) (.letB :: p)
  | fnR {f x b r p} : TailE r p → TailE (.fnE f x b r) (.fnR :: p)
  /-- The body of each arm of a match in tail position -/
  | mtch {s as p} : TailA as p → TailE (.mtch s as) (.arms :: p)
  /-- or of an escape in tail position. -/
  | esc {t as p} : TailA as p → TailE (.esc t as) (.arms :: p)
inductive TailA : Arms → Path → Prop
  | body {p x g b r q} : TailE b q → TailA (.cons p x g b r) (.body :: q)
  | next {p x g b r q} : TailA r q → TailA (.cons p x g b r) (.next :: q)
end

/-! ## "Looks like a tail call" -/

mutual
/-- Puts the target of every escape, and the body of every with, that the path goes through in
the position of the escape or the with. Gives the new body and the new path. -/
def hoistE : Expr → Path → Expr × Path
  | .esc t _, .target :: p => hoistE t p
  | .wth _ _ _ _ _ _ _ b, .wbody :: p => hoistE b p
  | .letE x s b, .letB :: p => let r := hoistE b p; (.letE x s r.1, .letB :: r.2)
  | .fnE f x b e, .fnR :: p => let r := hoistE e p; (.fnE f x b r.1, .fnR :: r.2)
  | .mtch s as, .arms :: p => let r := hoistA as p; (.mtch s r.1, .arms :: r.2)
  | .esc t as, .arms :: p => let r := hoistA as p; (.esc t r.1, .arms :: r.2)
  | e, p => (e, p)
def hoistA : Arms → Path → Arms × Path
  | .cons p x g b r, .body :: q => let s := hoistE b q; (.cons p x g s.1 r, .body :: s.2)
  | .cons p x g b r, .next :: q => let s := hoistA r q; (.cons p x g b s.1, .next :: s.2)
  | as, p => (as, p)
end

def Looks (e : Expr) (p : Path) : Prop := TailE (hoistE e p).1 (hoistE e p).2

/-! ## The table of #121 -/

/-- `lint q`: W3102, with the label at the escape or the with at the path `q`. -/
inductive Cls
  | tail
  | lint (q : Path)
  | neither
  deriving DecidableEq, Repr

/-- The same, seen from one step further out. -/
def Cls.under (d : Dir) : Cls → Cls
  | .lint q => .lint (d :: q)
  | c => c

/-- Through the target of an escape or the body of a with. A label further in stays. -/
def Cls.cross (d : Dir) : Cls → Cls
  | .tail => .lint []
  | .lint q => .lint (d :: q)
  | .neither => .neither

mutual
def cls : Expr → Path → Cls
  | _, [] => .tail
  | .letE _ _ b, .letB :: p => (cls b p).under .letB
  | .fnE _ _ _ r, .fnR :: p => (cls r p).under .fnR
  | .mtch _ as, .arms :: p => (clsA as p).under .arms
  | .esc _ as, .arms :: p => (clsA as p).under .arms
  | .esc t _, .target :: p => (cls t p).cross .target
  | .wth _ _ _ _ _ _ _ b, .wbody :: p => (cls b p).cross .wbody
  | _, _ => .neither
def clsA : Arms → Path → Cls
  | .cons _ _ _ b _, .body :: p => (cls b p).under .body
  | .cons _ _ _ _ r, .next :: p => (clsA r p).under .next
  | _, _ => .neither
end

/-! ## Calls to the function itself -/

/-- The name still means the function after `x` is bound. -/
def hide (cur : Option Name) (x : Name) : Option Name := if cur = some x then none else cur

mutual
/-- The expression at the path is a call to the function that `cur` names. The body of another
function on the way, or a binding that hides the name, makes it not one. -/
def selfE : Option Name → Expr → Path → Bool
  | cur, .call _ f _, [] => cur == some f
  | cur, .un _ a, .un :: p => selfE cur a p
  | cur, .bin _ a _, .binL :: p => selfE cur a p
  | cur, .bin _ _ b, .binR :: p => selfE cur b p
  | cur, .letE _ s _, .letS :: p => selfE cur s p
  | cur, .letE x _ b, .letB :: p => selfE (hide cur x) b p
  | cur, .mtch s _, .scrut :: p => selfE cur s p
  | cur, .mtch _ as, .arms :: p => selfA cur as p
  | cur, .call _ _ a, .arg :: p => selfE cur a p
  | cur, .esc t _, .target :: p => selfE cur t p
  | cur, .esc _ as, .arms :: p => selfA cur as p
  | cur, .wth _ _ _ a _ _ _ _, .warg :: p => selfE cur a p
  | cur, .wth _ _ _ _ _ _ _ b, .wbody :: p => selfE cur b p
  | cur, .fnE f _ _ r, .fnR :: p => selfE (hide cur f) r p
  | cur, .loopE _ _ i _, .init :: p => selfE cur i p
  | _, _, _ => false
def selfA : Option Name → Arms → Path → Bool
  | cur, .cons _ x g _ _, .guard :: p => selfE (hide cur x) g p
  | cur, .cons _ x _ b _, .body :: p => selfE (hide cur x) b p
  | cur, .cons _ _ _ _ r, .next :: p => selfA cur r p
  | _, _, _ => false
end

mutual
/-- Every path of an expression. -/
def paths : Expr → List Path
  | .int _ | .var _ | .useE _ => [[]]
  | .un _ a => [] :: (paths a).map (.un :: ·)
  | .bin _ a b => [] :: (paths a).map (.binL :: ·) ++ (paths b).map (.binR :: ·)
  | .letE _ s b => [] :: (paths s).map (.letS :: ·) ++ (paths b).map (.letB :: ·)
  | .mtch s as => [] :: (paths s).map (.scrut :: ·) ++ (pathsA as).map (.arms :: ·)
  | .call _ _ a => [] :: (paths a).map (.arg :: ·)
  | .esc t as => [] :: (paths t).map (.target :: ·) ++ (pathsA as).map (.arms :: ·)
  | .wth _ _ _ a _ o r b =>
    [] :: (paths a).map (.warg :: ·) ++ (paths o).map (.wop :: ·) ++ (paths r).map (.wrel :: ·)
      ++ (paths b).map (.wbody :: ·)
  | .lam _ b => [] :: (paths b).map (.lam :: ·)
  | .fnE _ _ b r => [] :: (paths b).map (.fnB :: ·) ++ (paths r).map (.fnR :: ·)
  | .loopE _ _ i b => [] :: (paths i).map (.init :: ·) ++ (paths b).map (.loopB :: ·)
def pathsA : Arms → List Path
  | .nil => []
  | .cons _ _ g b r =>
    (paths g).map (.guard :: ·) ++ (paths b).map (.body :: ·) ++ (pathsA r).map (.next :: ·)
end

/-- The calls of the fn `f(x)` with the body `b` to itself, and what each is. -/
def selfCalls (f x : Name) (b : Expr) : List (Path × Cls) :=
  ((paths b).filter (selfE (hide (some f) x) b)).map fun p => (p, cls b p)

/-- What W3102 reports for the fn: the calls, each with its label. -/
def w3102 (f x : Name) (b : Expr) : List (Path × Path) :=
  (selfCalls f x b).filterMap fun (p, c) => match c with
    | .lint q => some (p, q)
    | _ => none

/-! ## Which calls jump -/

/-- What gets the guarantee beyond a function that calls itself by name (`Impl.lean`), and
whether the body of a with without a release is taken for a tail position. -/
structure Policy where
  /-- `self.op(..)` in the operation `op` -/
  selfOp : Bool := false
  /-- A tail call to anything else -/
  other : Mode := .push
  elide : Bool := false

mutual
/-- `t`: the expression is in tail position. The callee's name is `cur`, unless it is hidden. -/
def mark (π : Policy) : Option Name → Bool → Expr → Expr
  | _, _, .int n => .int n
  | _, _, .var x => .var x
  | _, _, .useE e => .useE e
  | cur, _, .un o a => .un o (mark π cur false a)
  | cur, _, .bin o a b => .bin o (mark π cur false a) (mark π cur false b)
  | cur, t, .letE x s b => .letE x (mark π cur false s) (mark π (hide cur x) t b)
  | cur, t, .mtch s as => .mtch (mark π cur false s) (markA π cur t as)
  | cur, t, .call _ f a =>
    .call (if t then (if cur = some f then .jump else π.other) else .push) f (mark π cur false a)
  | cur, t, .esc e as => .esc (mark π cur false e) (markA π cur t as)
  | cur, t, .wth hr eff s arg x op rel body =>
    .wth hr eff s (mark π cur false arg) x
      (mark π (if π.selfOp then hide (some "self") x else none) true op)
      (mark π none false rel)
      (mark π cur (t && π.elide && !hr) body)
  | _, _, .lam x b => .lam x (mark π none true b)
  | cur, t, .fnE f x b r =>
    .fnE f x (mark π (hide (some f) x) true b) (mark π (hide cur f) t r)
  | cur, _, .loopE f x i b =>
    .loopE f x (mark π cur false i) (mark π (hide (some f) x) true b)
def markA (π : Policy) : Option Name → Bool → Arms → Arms
  | _, _, .nil => .nil
  | cur, t, .cons p x g b r =>
    .cons p x (mark π (hide cur x) false g) (mark π (hide cur x) t b) (markA π cur t r)
end

def markFn (π : Policy) (f : Name) (d : Fn) : Fn :=
  ⟨d.param, mark π (hide (some f) d.param) true d.body⟩

def markProg (π : Policy) (P : Prog) : Prog := P.map fun (f, d) => (f, markFn π f d)

mutual
/-- E3111 and E3112, for the name of a loop expression: it is called in tail position (`t`) and
nowhere else, neither from a function inside nor as a value. -/
def loopE_ok : Option Name → Bool → Expr → Bool
  | _, _, .int _ | _, _, .useE _ => true
  | cur, _, .var x => cur != some x
  | cur, _, .un _ a => loopE_ok cur false a
  | cur, _, .bin _ a b => loopE_ok cur false a && loopE_ok cur false b
  | cur, t, .letE x s b => loopE_ok cur false s && loopE_ok (hide cur x) t b
  | cur, t, .mtch s as => loopE_ok cur false s && loopA_ok cur t as
  | cur, t, .call _ f a => (t || cur != some f) && loopE_ok cur false a
  | cur, t, .esc e as => loopE_ok cur false e && loopA_ok cur t as
  | cur, _, .wth _ _ s arg x op rel body =>
    loopE_ok cur false arg && loopE_ok (hide (hide (hide cur s) "self") x) false op
      && loopE_ok (hide cur s) false rel && loopE_ok cur false body
  | cur, _, .lam x b => loopE_ok (hide cur x) false b
  | cur, t, .fnE f x b r => loopE_ok (hide (hide cur f) x) false b && loopE_ok (hide cur f) t r
  | cur, _, .loopE f x i b => loopE_ok cur false i && loopE_ok (hide (hide cur f) x) false b
def loopA_ok : Option Name → Bool → Arms → Bool
  | _, _, .nil => true
  | cur, t, .cons _ x g b r =>
    loopE_ok (hide cur x) false g && loopE_ok (hide cur x) t b && loopA_ok cur t r
end

/-- `loop f(x: ..) { b }` is accepted. -/
def loopOk (f x : Name) (b : Expr) : Bool := loopE_ok (hide (some f) x) true b

end Emela.Tail
