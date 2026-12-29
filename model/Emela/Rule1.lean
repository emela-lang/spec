import Emela.Sample

/-!
# Rule 1: calling an operation puts what was called into R

What is tested: when the checker gives an expression the set R, everything that leaves the program
when the expression runs is in R. In particular an expression whose R is empty reaches nothing.

To be proved once the rules stop changing:
`infer d Γ e = .ok (t, r) → run d Γ e = .ok (evs, _) → ∀ ev ∈ evs, ev.elem ∈ r`.
-/

namespace Emela.Rule1
open Sample

/-! ## Examples -/

/-- `a.read(10)` -/
def readA : Expr := read (.var "a") (.int 10)

/-- `|f: ReadFile| f.read(10)` -/
def head : Expr := .lam "f" (.res "ReadFile" []) (read (.var "f") (.int 10))

/-- `|n: Int| n` -/
def ident : Expr := .lam "n" .int (.var "n")

/-- `|g: ReadFile| { t = Clock.now(); g.read(t) }` -/
def stamp : Expr := .lam "g" (.res "ReadFile" []) (.let_ "t" now (read (.var "g") (.var "t")))

/-- `|h: fn(Int) -> Int uses { Clock }| h(0)` -/
def caller : Expr := .lam "h" (.fn .int .int [.eff "Clock"]) (.app (.var "h") (.int 0))

-- An operation of an effect puts the name of the effect.
#guard hasR now [.eff "Clock"]
#guard events now == some [.eff "Clock" "now"]

-- An operation of a resource puts that resource.
#guard hasR readA [ra]
#guard events readA == some [.res 0 "read"]

-- Making a function reaches nothing. Its R waits in its type, under the name of the parameter.
#guard hasR head []
#guard tyOf head == some (.fn (.res "ReadFile" []) .int [.res (.bound 0)])
#guard events head == some []

-- Calling it puts the resource that was given, not the parameter.
#guard hasR (.app head (.var "a")) [ra]
#guard hasR (.app head (.var "b")) [rb]
#guard events (.app head (.var "b")) == some [.res 1 "read"]

-- A function that calls nothing has an empty R, and so does a call of it.
#guard tyOf ident == some (.fn .int .int [])
#guard hasR (.app ident (.int 1)) []
#guard events (.app ident (.int 1)) == some []

-- Both kinds together.
#guard hasR (.app stamp (.var "a")) [.eff "Clock", ra]
#guard events (.app stamp (.var "a")) == some [.eff "Clock" "now", .res 0 "read"]

-- A function that takes a function: the R it states for its parameter is what a call of it puts.
-- A function with a smaller R can be given.
#guard hasR (.app caller (.lam "m" .int now)) [.eff "Clock"]
#guard hasR (.app caller ident) [.eff "Clock"]
-- One that reads a file cannot: the parameter states only Clock.
#guard rejects (.app caller (.lam "m" .int readA))

-- A function given as an argument can give back a resource only if the parameter says which.
-- `(|h: fn(Int) -> ReadFile| h(0).read(0))(|n: Int| a)`
#guard rejects
  (.app (.lam "h" (.fn .int (.res "ReadFile" []) []) (read (.app (.var "h") (.int 0)) (.int 0)))
    (.lam "n" .int (.var "a")))

-- An inner binder may hide an outer one: they are two resources.
-- `|a: ReadFile| a.read(0)` given `b` reads `b`, though the context has an `a`.
#guard hasR (.app (.lam "a" (.res "ReadFile" []) (read (.var "a") (.int 0))) (.var "b")) [rb]

-- A function that gives back the file it was given: the result is that file.
-- `(|f: ReadFile| f)(b).read(0)`
#guard hasR (read (.app (.lam "f" (.res "ReadFile" []) (.var "f")) (.var "b")) (.int 0)) [rb]

-- A resource under another name is still that resource.
#guard hasR (.let_ "c" (.var "b") (read (.var "c") (.int 0))) [rb]

/-! ## Every small program -/

def atoms : List Expr :=
  [.unit, .int 0, .var "a", .var "b", .var "p1", .var "p2"]

/-- Every expression of depth at most `n` over a small vocabulary. A binder at depth `k` is named
`p{k}`. -/
def gen : Nat → List Expr
  | 0 => atoms
  | n + 1 =>
    let sub := gen n
    let p := s!"p{n + 1}"
    let pairs := sub.flatMap fun x => sub.map fun y => (x, y)
    atoms
      ++ sub.map (.effOp "Clock" "now")
      ++ pairs.map (fun (x, y) => .resOp x "read" y)
      ++ sub.map (.lam p (.res "ReadFile" []))
      ++ sub.map (.lam p .int)
      ++ sub.map (.lam p (.fn .int .int [.eff "Clock"]))
      ++ pairs.map (fun (x, y) => .app x y)
      ++ pairs.map (fun (x, y) => .let_ p x y)

/-- Functions whose bodies are of depth at most 1, and calls of them. `gen 2` has no call of a
function that reaches an operation: such a call is of depth 3, and `gen 3` is too large. -/
def genCalls : List Expr :=
  let bodies := gen 1
  let fns (t : Ty) : List Expr := bodies.map (.lam "p2" t)
  let firstOrder := fns (.res "ReadFile" []) ++ fns .int
  let direct := firstOrder.flatMap fun f => atoms.map (.app f)
  let named := firstOrder.flatMap fun f => atoms.map fun a => .let_ "p3" f (.app (.var "p3") a)
  -- The same function with two resources.
  let twice := firstOrder.map fun f =>
    .let_ "p3" f (.let_ "p4" (.app (.var "p3") (.var "a")) (.app (.var "p3") (.var "b")))
  -- A function given to a function.
  let callers := fns (.fn .int .int [.eff "Clock"])
  let given := bodies.map (.lam "p1" .int)
  let higher := callers.flatMap fun c => given.map (.app c)
  direct ++ named ++ twice ++ higher

/-- Functions that give back a resource, called directly and given to functions whose parameter
says, or does not say, which resource comes back. -/
def genReturns : List Expr :=
  let file : Ty := .res "ReadFile" []
  let fs : List Expr :=
    [.var "p2", .var "a", .var "b", .let_ "c" (.var "p2") (.var "c")].map (.lam "p2" file)
  let files : List Expr := [.var "a", .var "b"]
  let direct := fs.flatMap fun f => files.map fun x => read (.app f x) (.int 0)
  let anns : List Ty :=
    [.fn .int file [], .fn file (.res "ReadFile" [.bound 0]) [], .fn file file []]
  let args : List Expr := .int 0 :: files
  let callers := anns.flatMap fun t => args.map fun x =>
    Expr.lam "h" t (read (.app (.var "h") x) (.int 0))
  let given := fs ++ files.map (.lam "n" .int)
  let higher := callers.flatMap fun c => given.map (.app c)
  direct ++ higher

#eval stats (gen 2)
#eval stats genCalls
#eval stats genReturns

#guard (gen 2).all holds
#guard genCalls.all holds
#guard genReturns.all holds

end Emela.Rule1
