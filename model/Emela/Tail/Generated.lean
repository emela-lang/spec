import Emela.Tail.Sample

/-!
# Tail calls: generated functions

Bodies of `fn f(n) { if n == 0 { 0 } else { .. } }`: every way of putting the call in two or three
of the places below. The table, the stack and the meaning have to agree. -/

namespace Emela.Tail.Tests

/-- The places, with a type that lets the function run. -/
def places : List (Expr → Expr) :=
  [ fun c => ifE (.int 1) c (.int 7),
    fun c => ifE (.int 0) (.int 7) c,
    fun c => .letE "a" (.int 3) c,
    fun c => seqE (.un .emit n) c,
    fun c => andE (.int 1) c,
    fun c => orE (.int 0) c,
    fun c => ensureE (.int 0) c (.int 7),
    fun c => ensureE (.int 1) (.int 7) c,
    fun c => .fnE "g" "a" (.var "a") c,
    fun c => onStop (failE cStop (.int 0)) c,
    fun c => onStop c (.int 7),
    fun c => .esc c (.cons (.con cStop) "e" (.int 0) (.int 7) .nil),
    quiet,
    loud,
    fun c => .letE "r" c (.var "r"),
    fun c => .bin .add c (.int 1),
    fun c => .bin .add (.int 1) c,
    fun c => ifE c (.int 7) (.int 8),
    fun c => seqE c (.int 7),
    fun c => .mtch (.int 1) (.cons .any "_" c (.int 7) (arm .any "_" (.int 8) .nil)),
    fun c => .mtch (questE c) (arm (.con cSome) "v" (.var "v") (arm .any "_" (.int 7) .nil)),
    fun c => bangE (someE c) ]

def depth2 : List Expr := places.flatMap fun a => places.map fun b => a (b self1)
def depth3 : List Expr := places.flatMap fun a => depth2.map a

/-- The table says tail exactly when the stack stays flat, and any other call leaves a frame. -/
def agrees (e : Expr) : Bool :=
  match k e with
  | [.tail] => flat .spec {} (rec0 e)
  | [_] => grows .spec {} (rec0 e)
  | _ => false
/-- The mode of the calls and the frames that do nothing do not change what a program does. -/
def same (e : Expr) : Bool :=
  let r := means (report .bare [("f", rec0 e)] (app "f" (.int 6)))
  r.isSome && r == means (runF .spec {} (rec0 e) 6)
    && r == means (runF .elide { elide := true } (rec0 e) 6)

#guard depth3.all marksTail
#guard depth2.all agrees
#guard depth2.all same
#guard depth3.length == 10648
#guard (depth3.filter fun e => (k e).any isLint).length > 1000
-- Every seventh, to keep the build short.
def some3 : List Expr := (depth3.zipIdx.filter fun (_, i) => i % 7 == 0).map (·.1)
#guard some3.all agrees
#guard some3.all same

end Emela.Tail.Tests
