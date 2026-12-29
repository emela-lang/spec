import Emela.Sample

/-!
# Rule 3: a with of a resource does not let the resource out

What is tested, with the property of `Sample.holds`: a program that checks never calls an
operation of a resource after its release, and releases every resource it acquired.
-/

namespace Emela.Rule3
open Sample

def cell (x : Name) (n : Int) (body : Expr) : Expr := .withRes (some x) (.fn "cell") (.int n) body
def buffer (x : Name) (src : Expr) (body : Expr) : Expr := .withRes (some x) (.fn "buffer") src body
def openFile (x : Name) (body : Expr) : Expr :=
  .withRes (some x) (.eff "Files" "open") (.int 7) body
def wrap (x : Name) (src : Expr) (body : Expr) : Expr :=
  .withRes (some x) (.eff "Wrap" "wrap") src body

/-! ## Examples -/

-- Used inside: the resource is gone from R at the end of its with.
#guard hasR (cell "x" 0 (read (.var "x") (.int 1))) []
#guard events (cell "x" 0 (read (.var "x") (.int 1))) == some []

-- The resource itself, under its name or another, does not leave.
#guard rejects (cell "x" 0 (.var "x"))
#guard rejects (cell "x" 0 (.let_ "c" (.var "x") (.var "c")))

-- Neither does a function that captured it.
#guard rejects (cell "x" 0 (.lam "n" .int (read (.var "x") (.var "n"))))
-- Without the rule, calling that function outside reads a released resource.
#guard usesAfterRelease (.app (cell "x" 0 (.lam "n" .int (read (.var "x") (.var "n")))) (.int 1))

-- A function that takes a file and captures none can leave.
#guard checks (cell "x" 0 (.lam "f" (.res "ReadFile" []) (read (.var "f") (.int 0))))

-- A scoped operation of an effect: acquiring needs the effect, using the file does not.
#guard hasR (openFile "x" (read (.var "x") (.int 1))) [.eff "Files"]
-- With a handler, what remains is what the handler requires. Reading and closing are logged.
#guard hasR (withEff "MemFiles" (openFile "x" (read (.var "x") (.int 1)))) [.eff "Log"]
#guard events (withEff "MemFiles" (openFile "x" (read (.var "x") (.int 1))))
  == some [.eff "Log" "info", .eff "Log" "info"]

-- A resource in front of another: what it uses enters R where it is acquired, also when the body
-- does not use it, because its `finally` does.
#guard hasR (buffer "x" (.var "a") (read (.var "x") (.int 1))) [ra, .eff "Clock"]
#guard events (buffer "x" (.var "a") (read (.var "x") (.int 1)))
  == some [.eff "Clock" "now", .res 0 "read", .res 0 "read"]
#guard hasR (buffer "x" (.var "a") (.int 1)) [ra, .eff "Clock"]
#guard events (buffer "x" (.var "a") (.int 1)) == some [.res 0 "read"]

-- Acquired through an effect, in front of a file: which handler answers is not known where the
-- with is checked, so the file it was given enters R whatever the handler does with it.
#guard hasR (wrap "x" (.var "a") (read (.var "x") (.int 1))) [.eff "Wrap", ra]
#guard hasR (withEff "Plain" (wrap "x" (.var "a") (read (.var "x") (.int 1)))) [ra]
#guard events (withEff "Plain" (wrap "x" (.var "a") (read (.var "x") (.int 1))))
  == some [.res 0 "read", .res 0 "read"]

-- Two resources: the inner one is released first, and may use the outer one until then.
#guard hasR (cell "x" 0 (buffer "z" (.var "x") (read (.var "z") (.int 1)))) [.eff "Clock"]
-- A function that captured the outer one can leave the inner with, and is called in the outer.
#guard hasR
  (cell "x" 0 (.app (cell "z" 1 (.lam "n" .int (read (.var "x") (.var "n")))) (.int 2))) []
-- The inner one cannot leave its with, even into the with of the one it uses.
#guard rejects (cell "x" 0 (.app (buffer "z" (.var "x") (.lam "n" .int (read (.var "z") (.var "n")))) (.int 2)))

-- An operation of a resource runs with the providers of the place that called it: the read is
-- logged through Stamped, which is opened around the call. The `finally` block runs with the
-- providers around the with of the resource, where there is no Stamped.
#guard events (withEff "MemFiles" (openFile "x" (withEff "Stamped" (read (.var "x") (.int 1)))))
  == some [.eff "Clock" "now", .eff "Log" "info"]
#guard hasR (withEff "MemFiles" (openFile "x" (withEff "Stamped" (read (.var "x") (.int 1)))))
  [.eff "Clock", .eff "Log"]

/-! ## Every small program around a with -/

/-- Ways to acquire `x`, from the resource `src` when one is needed. -/
def acquire (x : Name) (src : Expr) : List (Expr → Expr) :=
  [cell x 0, buffer x src, openFile x, wrap x src,
   -- dyn handlers with setup code and withs around their `provide` (`Rule5`)
   .withRes (some x) (.fn "stamped") (.int 0), .withRes (some x) (.fn "cached") src,
   .withRes (some x) (.fn "memo") (.int 0)]

/-- What a body does with the resource `r`. -/
def uses (r : Name) : List Expr :=
  [ read (.var r) (.int 0)                                              -- uses it
  , .var r                                                              -- gives it back
  , .lam "p1" .int (read (.var r) (.var "p1"))                          -- a function that captured it
  , .let_ "c" (.var r) (.var "c")                                       -- under another name
  , .let_ "c" (.var r) (read (.var "c") (.int 0))
  , .int 1
  , .lam "p1" (.res "ReadFile" []) (read (.var "p1") (.int 0))          -- a function that takes a file
  , .app (.lam "p1" (.res "ReadFile" []) (read (.var "p1") (.int 0))) (.var r) ]

/-- What the code around a with does with its value. -/
def around : List (Expr → Expr) :=
  [ id
  , fun e => .app e (.int 0)
  , fun e => .app e (.var "a")
  , fun e => read e (.int 0)
  , fun e => .let_ "y" e (.app (.var "y") (.int 0))
  , fun e => .let_ "y" e (read (.var "y") (.int 0)) ]

def handlerStacks : List (Expr → Expr) :=
  [ id
  , withEff "MemFiles"
  , withEff "Plain"
  , fun e => withEff "MemFiles" (withEff "Plain" e)
  , fun e => withEff "Fixed" (withEff "Stamped" (withEff "MemFiles" (withEff "Plain" e))) ]

/-- One with. -/
def genOne : List Expr :=
  handlerStacks.flatMap fun hs => around.flatMap fun k => (acquire "x" (.var "a")).flatMap fun w =>
    (uses "x").flatMap fun u => [hs (k (w u)), k (hs (w u))]

/-- A with inside a with. The inner body uses either resource. -/
def genTwo : List Expr :=
  handlerStacks.flatMap fun hs => around.flatMap fun k1 => (acquire "x" (.var "a")).flatMap fun w1 =>
    around.flatMap fun k2 => (acquire "z" (.var "x")).flatMap fun w2 =>
      (uses "z" ++ uses "x").map fun u => hs (k1 (w1 (k2 (w2 u))))

/-- (programs, those the checker rejects, those of the rejected that use a resource after its
release when they are run anyway) -/
def rejected (es : List Expr) : Nat × Nat × Nat :=
  let no := es.filter rejects
  (es.length, no.length, (no.filter usesAfterRelease).length)

#eval stats genOne
#eval stats genTwo
#eval rejected (genOne ++ genTwo)

#guard genOne.all holds
#guard genTwo.all holds

end Emela.Rule3
