import Emela.Tail.Sample

/-!
# Tail calls: tests

The examples of `[fn.loop]` and #121, a row of the table each, a with without a release, and the
two rewrites of the help of W3102. `Generated.lean` has the generated functions.
-/

namespace Emela.Tail.Tests

/-! ## The examples of the specification -/

/-- fn count(n) { if n < 0 { fail Stop }; if n == 0 { 0 } else { count(n - 1) escape { Stop -> 0 } } } -/
def count : Fn :=
  ⟨"n", seqE (ifE (.bin .lt n (.int 0)) (failE cStop (.int 0)) (.int 0))
    (ifE isZero (.int 0) (onStop self1 (.int 0)))⟩
/-- fn walk(n) { if n == 0 { 0 } else { with Quiet { walk(n - 1) } } } -/
def walk : Fn := rec0 (quiet self1)
def walkR : Fn := rec0 (loud self1)
def plain : Fn := rec0 self1

#guard kinds plain == [.tail]
#guard kinds count == [.lint [.letB, .arms, .body]]
#guard kinds walk == [.lint [.arms, .body]]
#guard kinds walkR == [.lint [.arms, .body]]
#guard [plain, count, walk, walkR].all fun d => marksTail d.body
#guard flat .spec {} plain
#guard grows .spec {} count
#guard grows .spec {} walk
#guard grows .spec {} walkR
-- Without the jump, the plain recursion grows too: the depth is not flat by accident.
#guard grows .spec {} ⟨"n", ifE isZero (.int 0) (.bin .add self1 (.int 0))⟩
#guard !(report .spec [("f", plain)] (app "f" (.int 20)) == report .spec [("f", plain)] (app "f" (.int 40)))

/-- fn range(from, to) { loop onto(p: (to, [])) { if to <= from { acc } else { onto((to - 1, ..)) } } }
with the sum of the numbers in place of the list. -/
def ontoBody : Expr :=
  ifE (.bin .eq (.un .fst (.var "p")) (.int 0)) (.un .snd (.var "p"))
    (app "onto" (.bin .pair (.bin .sub (.un .fst (.var "p")) (.int 1))
      (.bin .add (.un .snd (.var "p")) (.un .fst (.var "p")))))
def rangeLoop : Fn := ⟨"n", .loopE "onto" "p" (.bin .pair n (.int 0)) ontoBody⟩
def rangeLocal : Fn := ⟨"n", .fnE "onto" "p" ontoBody (app "onto" (.bin .pair n (.int 0)))⟩

#guard loopOk "onto" "p" ontoBody
#guard flat .spec {} rangeLoop
#guard flat .spec {} rangeLocal
#guard means (runF .spec {} rangeLoop 10) == some (.ret (.int 55), [])
#guard means (runF .spec {} rangeLocal 10) == some (.ret (.int 55), [])
-- A loop expression and the local fn it stands for: the depth is the same.
#guard depthOf .spec {} rangeLoop 9 == depthOf .spec {} rangeLocal 9

-- E3111 and E3112
def go : Expr := app "go" (.int 0)
#guard loopOk "go" "a" (ifE (.var "a") go (onStop (.int 0) go))
#guard !loopOk "go" "a" (onStop go (.int 0))
#guard !loopOk "go" "a" (quiet go)
#guard !loopOk "go" "a" (.bin .add go (.int 1))
#guard !loopOk "go" "a" (.letE "r" go (.var "r"))
#guard !loopOk "go" "a" (.lam "u" go)
#guard !loopOk "go" "a" (.fnE "g" "u" go (.int 0))
#guard !loopOk "go" "a" (.loopE "g" "u" (.int 0) go)
#guard !loopOk "go" "a" (.var "go")
#guard !loopOk "go" "a" (bangE go)
#guard !loopOk "go" "a" (questE go)
#guard !loopOk "go" "a" (questT cStop go)
#guard loopOk "go" "a" (.letE "go" (.int 0) (.var "go"))

/-! ## The table of #121, a row each

`k e` is what the self calls of `fn f(n) { e }` are. -/

def allLint (e : Expr) : Bool := !(k e).isEmpty && (k e).all isLint
def noLint (e : Expr) : Bool := !(k e).isEmpty && (k e).all (· == .neither)

-- The target of an escape
#guard k (onStop self1 (.int 0)) == [.lint []]
-- The body of a with, whether or not its handlers have a release
#guard k (quiet self1) == [.lint []]
#guard k (loud self1) == [.lint []]
-- One inside another: reported once, with the label at the innermost
#guard k (quiet (onStop self1 (.int 0))) == [.lint [.wbody]]
#guard k (onStop (quiet self1) (.int 0)) == [.lint [.target]]
#guard k (quiet (quiet (loud self1))) == [.lint [.wbody, .wbody]]
-- The body of an arm of an escape in tail position
#guard k (onStop (.int 0) self1) == [.tail]
-- The body of an arm of an escape in the body of a with or the target of another escape: the
-- label is at that with or escape
#guard k (quiet (onStop (.int 0) self1)) == [.lint []]
#guard k (onStop (onStop (.int 0) self1) (.int 0)) == [.lint []]
#guard k (quiet (quiet (onStop (.int 0) self1))) == [.lint [.wbody]]
-- Inside these: the arms of a match, both branches of an if, the right side of && and ||, the
-- last expression of a block, the rest and the instead block of an ensure
def inside (h : Expr → Expr) : Bool := allLint (quiet (h self1)) && allLint (onStop (h self1) (.int 0))
#guard inside fun c => .mtch n (arm (.int 0) "_" c (arm .any "_" c .nil))
#guard inside fun c => ifE n c c
#guard inside fun c => andE n c
#guard inside fun c => orE n c
#guard inside fun c => .letE "a" (.int 0) c
#guard inside fun c => seqE (.int 0) c
#guard inside fun c => .fnE "g" "a" (.int 0) c
#guard inside fun c => ensureE n c c
#guard inside fun c => ensureP (.con cSome) "v" n (.int 1) c c
-- The same, not inside: tail calls
#guard k (ifE n self1 self1) == [.tail, .tail]
#guard k (andE n self1) == [.tail]
#guard k (orE n self1) == [.tail]
#guard k (ensureE n self1 self1) == [.tail, .tail]
#guard k (ensureP (.con cSome) "v" n (.int 1) self1 self1) == [.tail, .tail]
-- Inside these: a scrutinee, a condition, a guard, an operand, an argument, the right side of a
-- binding, a statement that is not the last
def notIn (h : Expr → Expr) : Bool :=
  marksTail (h self1) &&
  noLint (h self1) && noLint (quiet (h self1)) && noLint (onStop (h self1) (.int 0))
#guard notIn fun c => .mtch c .nil
#guard notIn fun c => ifE c (.int 0) (.int 0)
#guard notIn fun c => .mtch n (.cons .any "_" c (.int 0) .nil)
#guard notIn fun c => .esc n (.cons .any "_" c (.int 0) .nil)
#guard notIn fun c => .bin .add c (.int 1)
#guard notIn fun c => .bin .add (.int 1) c
#guard notIn fun c => app "g" c
#guard notIn fun c => .letE "r" c (.var "r")
#guard notIn fun c => seqE c (.int 0)
#guard notIn fun c => andE c n
#guard notIn fun c => orE c n
#guard notIn fun c => ensureE c (.int 0) (.int 0)
#guard notIn fun c => ensureP (.con cSome) "v" c (.int 1) (.int 0) (.int 0)
#guard notIn fun c => ensureP (.con cSome) "v" n c (.int 0) (.int 0)
-- The arguments of an item of a with
#guard notIn fun c => .wth true "Q" "s" c "x" (.int 0) (.int 0) (.int 0)
-- The operand of postfix `!`, `?` and `?T?`. The rewrite alone gives this: the target of the
-- escape that `e?` stands for is `Some(e)`, so the call is an argument.
#guard notIn bangE
#guard notIn questE
#guard notIn (questT cStop)
-- The body of an anonymous function, a local fn, a loop expression: not a call to the function
#guard k (.lam "a" self1) == []
#guard k (.fnE "g" "a" self1 (.int 0)) == []
#guard k (.loopE "g" "a" (.int 0) self1) == []
-- The name is hidden
#guard k (.letE "f" n self1) == []
#guard k (.fnE "f" "a" (.int 0) self1) == []
#guard kinds ⟨"f", self1⟩ == []
-- A local fn is looked at for calls to itself, wherever it is declared
#guard (selfCalls "g" "a" (quiet (app "g" n))).map (·.2) == [.lint []]
-- A pipe into the name
#guard k (quiet (pipeE n1 "f")) == [.lint []]

/-! ## Definitions that are wrong are seen

The body of every with is taken for a tail position (the policy `elide` on a machine that keeps
the frame): the calls jump, and the stack grows all the same. -/

def flatWhenJumps (c : Cfg) (π : Policy) (e : Expr) : Bool := flat c π (rec0 e)
#guard flatWhenJumps .spec {} self1
#guard !flatWhenJumps .spec { elide := true } (quiet self1)

/-! ## A with without a release

`elide` leaves no frame for it, and takes its body for a tail position. The stack stays flat. The
chain of handlers does not: each call puts one more provider in front. -/

#guard flat .elide { elide := true } walk
#guard grows .elide { elide := true } walkR
-- With a release the call does not jump there either.
#guard (markFn { elide := true } "f" walkR).body == walkR.body
#guard (runF .elide { elide := true } walk 20).map (·.handlers) == some 20
#guard (runF .elide { elide := true } walk 40).map (·.handlers) == some 40

/-- handler Up: Q uses { Q } { fn op(x) { Q.op(x) + 1 } }: the operation uses the provider
outside. The function asks at the end, and the answer counts the withs that are open. -/
def upWith (body : Expr) : Expr :=
  .wth false "Q" "s" (.int 0) "x" (.bin .add (opE "Q" (.var "x")) (.int 1)) (.int 0) body
def climb : Fn := ⟨"n", ifE isZero (opE "Q" (.int 0)) (upWith self1)⟩
def climbs (c : Cfg) (π : Policy) (k : Int) : Option Report :=
  report c (prog π climb) (quiet (app "f" (.int k)))

-- The providers of all calls are needed: no implementation can keep only the last one.
#guard means (climbs .spec {} 5) == some (.ret (.int 5), [])
#guard means (climbs .elide { elide := true } 5) == some (.ret (.int 5), [])
#guard means (climbs .elide { elide := true } 30) == some (.ret (.int 30), [])
-- The recursion is flat, and the call of the operation at its end goes through all of them.
#guard ((climbs .elide { elide := true } 40).map (·.depth)).getD 0
  ≥ ((climbs .elide { elide := true } 20).map (·.depth)).getD 0 + 20

/-! ## The first rewrite of the help: bind the result -/

def bound (h : Expr → Expr) : Expr := h (.letE "r" self1 (.var "r"))
def bindOk (h : Expr → Expr) : Bool :=
  w3102 "f" "n" (h self1) != [] && w3102 "f" "n" (bound h) == [] && noLint (bound h)
    && means (runF .spec {} (rec0 (h self1)) 6) == means (runF .spec {} (rec0 (bound h)) 6)
#guard bindOk quiet
#guard bindOk loud
#guard bindOk fun c => onStop c (.int 0)
#guard bindOk fun c => quiet (ifE n c (.int 0))

/-! ## The second rewrite of the help: write it outside

`fn f(n) { with H { go(n) } }`, where `go` is the recursion without the with. The call becomes a
tail call. What the program does can change. -/

/-- `fn f(n) { h(go(n)) }` and `fn go(n) { b }` -/
def outside (h : Expr → Expr) (b : Expr → Expr) : Prog :=
  markProg {} [("f", ⟨"n", h (app "go" n)⟩), ("go", ⟨"n", b (app "go" n1)⟩)]
def inBase (z c : Expr) : Expr := ifE isZero z c
def runP (P : Prog) (k : Int) : Option Report := report .spec P (app "f" (.int k))
def flatP (P : Prog) : Bool :=
  (runP P 20).isSome && (runP P 20).map (·.depth) == (runP P 40).map (·.depth)

-- walk: the same result, and a tail call
#guard flatP (outside quiet (inBase (.int 0)))
#guard means (runP (outside quiet (inBase (.int 0))) 5) == means (runF .spec {} walk 5)

-- A release that writes: it ran once in each call, and now runs once
#guard flatP (outside loud (inBase (.int 0)))
#guard means (runF .spec {} walkR 3) == some (.ret (.int 0), [.int 9, .int 9, .int 9])
#guard means (runP (outside loud (inBase (.int 0))) 3) == some (.ret (.int 0), [.int 9])

-- A handler that uses the provider outside: climb(3) was 3, and is 1
#guard means (climbs .spec {} 3) == some (.ret (.int 3), [])
#guard means (report .spec (outside upWith (inBase (opE "Q" (.int 0)))) (quiet (app "f" (.int 3))))
  == some (.ret (.int 1), [])

/-- count, with the escape outside: `fn count(n) { go(n) escape { Stop -> 0 } }` -/
def countOut : Prog :=
  markProg {} [("f", ⟨"n", onStop (app "go" n) (.int 0)⟩),
    ("go", ⟨"n", seqE (ifE (.bin .lt n (.int 0)) (failE cStop (.int 0)) (.int 0))
      (ifE isZero (.int 0) (app "go" n1))⟩)]
#guard flatP countOut
#guard means (runP countOut 5) == means (runF .spec {} count 5)
-- count(-1) failed with Stop, and now is 0: the first call was outside every escape.
#guard means (runF .spec {} count (-1)) == some (.thr false (.con cStop (.int 0)), [])
#guard means (runP countOut (-1)) == some (.ret (.int 0), [])

/-- An arm that uses the variables of its call:
    fn last(n) { if n == 0 { fail Stop } else { last(n - 1) escape { Stop -> n } } }
The innermost escape catches it, so last(3) is 1. Outside, the arm sees the first n: 3. -/
def last : Fn := ⟨"n", ifE isZero (failE cStop (.int 0)) (onStop self1 n)⟩
#guard means (runF .spec {} last 3) == some (.ret (.int 1), [])
#guard means (runP (outside (fun c => onStop c n) (inBase (failE cStop (.int 0)))) 3)
  == some (.ret (.int 3), [])

/-- An arm that fails again, so that every escape on the stack has something to do:
    fn deep(n) { if n == 0 { fail Stop(0) } else { deep(n - 1) escape { Stop(e) -> fail Stop(e + 1) } } }
deep(4) fails with Stop(4), and with the escape outside with Stop(1). -/
def again : Expr := failE cStop (.bin .add (.var "e") (.int 1))
def deep : Fn := ⟨"n", ifE isZero (failE cStop (.int 0)) (onStop self1 again)⟩
#guard means (runF .spec {} deep 4) == some (.thr false (.con cStop (.int 4)), [])
#guard means (runP (outside (fun c => onStop c again) (inBase (failE cStop (.int 0)))) 4)
  == some (.thr false (.con cStop (.int 1)), [])

/-! ## How a body can end

An escape does not catch a defect. A release runs however the body ends, and the first defect
stays the result (`[dyn.with]`, `[dyn.error]`). An operation runs with the handlers outside. -/

def ends (e : Expr) : Option (Ctl × List Val) := means (report .spec [] e)
def panicE (k : Int) : Expr := .un .panic (.int k)
/-- A with whose release fails with the defect 4. -/
def badRelease (body : Expr) : Expr :=
  .wth true "Q" "s" (.int 0) "x" (.var "x") (panicE 4) body
#guard ends (.esc (panicE 3) (arm .any "_" (.int 0) .nil)) == some (.thr true (.int 3), [])
#guard ends (onStop (failE cStop (.int 0)) (.int 8)) == some (.ret (.int 8), [])
#guard ends (loud (failE cStop (.int 0))) == some (.thr false (.con cStop (.int 0)), [.int 9])
#guard ends (loud (panicE 3)) == some (.thr true (.int 3), [.int 9])
#guard ends (badRelease (panicE 3)) == some (.thr true (.int 3), [])
#guard ends (badRelease (failE cStop (.int 0))) == some (.thr true (.int 4), [])
#guard ends (badRelease (.int 1)) == some (.thr true (.int 4), [])
#guard ends (quiet (upWith (upWith (opE "Q" (.int 5))))) == some (.ret (.int 7), [])

/-! ## A call from a loop expression to the function around it

`fn f(n) { loop go(i: 3) { if i == 0 { if n == 0 { 0 } else { f(n - 1) } } else { go(i - 1) } } }`
Every call is the last thing written. `[fn.loop]` says that the call of `f` is not a call to the
function itself, so it has no guarantee, and W3102 does not report it. -/

def around : Fn :=
  ⟨"n", .loopE "go" "i" (.int 3)
    (ifE (.bin .eq (.var "i") (.int 0)) (ifE isZero (.int 0) self1)
      (app "go" (.bin .sub (.var "i") (.int 1))))⟩
#guard grows .spec {} around
#guard w3102 "f" "n" around.body == []

end Emela.Tail.Tests
