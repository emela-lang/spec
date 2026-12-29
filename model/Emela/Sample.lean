import Emela.Check
import Emela.Eval

/-!
# Declarations and helpers for the tests
-/

namespace Emela.Sample

/-- `x = e; body` for an `e` whose value is not used. -/
def seq (x : Name) (e body : Expr) : Expr := .let_ x e body

def now : Expr := .effOp "Clock" "now" .unit
def info (e : Expr) : Expr := .effOp "Log" "info" e
def read (r arg : Expr) : Expr := .resOp r "read" arg
/-- `c.now()` and `c.info(e)`, on a capability bound to a name. -/
def nowOn (c : Name) : Expr := .resOp (.var c) "now" .unit
def infoOn (c : Name) (e : Expr) : Expr := .resOp (.var c) "info" e

/-- `provide { ops; release { fin }; members }` -/
def prov (ops : List OpImpl) (fin : Expr := .unit) (opens : Opens := .nil) : Setup :=
  .provide ops fin opens

/-- `handler H: eff { ops; members }`: a static handler. It is a dyn handler with no parameter, no
setup and no release; `requires` is what its bodies use.

An effect that an operation of a handler uses by name is satisfied at the with that opens the
handler (`[effect.decl]`). `binds` says so: `(log, Log)` binds `log` to what provides `Log` at
that with, and the bodies are written with `log`. So `handler Noisy: Clock { fn now() {
Log.info(0); 1 } }` is `binds := [("log", "Log")]` with `log.info(0)` in the operation. -/
structure Static where
  eff : Name
  requires : RSet := []
  binds : List (Name × Name) := []
  ops : List OpImpl := []
  opens : Opens := .nil
  /-- `dyn handler H() -> eff`: with a dyn handler member that uses what `binds` binds, the handler
  is a dyn handler itself. -/
  isDyn : Bool := false

def Static.decl (h : Static) : ScopedDecl :=
  { param := "_", paramTy := .unit, iface := h.eff, uses := h.requires, static := !h.isDyn,
    body := h.binds.foldr (fun b rest => .withBind b.1 b.2 rest) (.provide h.ops .unit h.opens) }

/-- `with H { body }`: opens the static handler `H` without a name, so that the body is given its
effect under the name of the effect. -/
def withEff (h : Name) (body : Expr) : Expr := .withRes none (.fn h) .unit body

def handlers : List (Name × Static) := [
  -- Answers on the spot.
  ("Fixed", { eff := "Clock", ops := [⟨"now", "u", .int 0⟩] }),
  -- A handler that asks the host: it requires Io (`[effect.host-access]`).
  ("SystemClock", { eff := "Clock", requires := [.eff "Io"],
                    ops := [⟨"now", "u", .ext "host_now" .unit⟩] }),
  -- A handler that waits for the host: it requires Async, and Io with it (`[effect.async]`).
  ("SleepyClock", { eff := "Clock", requires := [.eff "Io", .eff "Async"],
                    ops := [⟨"now", "u", seq "t" (.ext "host_sleep" (.int 1))
                              (.ext "host_now" .unit)⟩] }),
  -- Another handler of Clock, which logs.
  ("Noisy", { eff := "Clock", requires := [.eff "Log"], binds := [("log", "Log")],
              ops := [⟨"now", "u", seq "t" (infoOn "log" (.int 0)) (.int 1)⟩] }),
  -- Requires another effect.
  ("Stamped", { eff := "Log", requires := [.eff "Clock"], binds := [("clock", "Clock")],
                ops := [⟨"info", "n", seq "t" (nowOn "clock") .unit⟩] }),
  -- Uses its own effect by name: `handler Loud: Clock { fn now() { Log.info(0); Clock.now() } }`.
  -- The Clock it reaches is the one of the with that opens it, the Clock behind it.
  ("Loud", { eff := "Clock", requires := [.eff "Clock", .eff "Log"],
             binds := [("clock", "Clock"), ("log", "Log")],
             ops := [⟨"now", "u", seq "t" (infoOn "log" (.int 0)) (nowOn "clock")⟩] }),
  -- Files kept in memory. Reading and closing are logged. The member uses Log, so this is a dyn
  -- handler that binds it: dyn handler MemFiles() -> Files { with log = Log { provide { ... } } }
  ("MemFiles", { eff := "Files", isDyn := true, requires := [.eff "Log"], binds := [("log", "Log")],
                 opens := .cons "open" "path"
                   (prov [⟨"read", "n", seq "t" (infoOn "log" (.var "n")) (.var "path")⟩]
                     (infoOn "log" (.int 0))) .nil }),
  -- A file in front of another file.
  ("Plain", { eff := "Wrap",
              opens := .cons "wrap" "src"
                (prov [⟨"read", "n", read (.var "src") (.var "n")⟩]
                  (read (.var "src") (.int 0))) .nil }),
  -- A sandbox: `create` sets it up and provides Files, whose member `open` sees the bindings
  -- of the sandbox (`id`, `t`). Two levels of dyn handlers.
  --   dyn handler create(id) {
  --     t = clock.now()
  --     provide {
  --       dyn handler open(path) {
  --         provide { fn read(n) { log.info(path); t }  release { log.info(path) } }
  --       }
  --       release { log.info(id) }
  --     }
  --   }
  -- `clock` and `log` are what provides Clock and Log where the sandbox handler is opened. It is a
  -- dyn handler that binds them, as its member uses them.
  -- A handler with a static handler member:
  --   handler Sys: Platform { handler Time { fn now() { Log.info(0); 7 } } }
  ("Sys", { eff := "Platform", requires := [.eff "Log"], binds := [("log", "Log")],
            opens := .cons "Time" "u"
              (prov [⟨"now", "v", seq "t" (infoOn "log" (.int 0)) (.int 7)⟩]) .nil }),
  ("MemSandbox", { eff := "Sandbox", isDyn := true, requires := [.eff "Clock", .eff "Log"],
                   binds := [("clock", "Clock"), ("log", "Log")],
                   opens := .cons "create" "id"
                     (.let_ "t" (nowOn "clock") (prov [] (infoOn "log" (.var "id"))
                       (.cons "open" "path"
                         (prov [⟨"read", "n", seq "u" (infoOn "log" (.var "path")) (.var "t")⟩]
                           (infoOn "log" (.var "path"))) .nil))) .nil })]

def decls : Decls where
  effects := [
    ("Clock", { ops := [⟨"now", .unit, .int⟩] }),
    ("Log", { ops := [⟨"info", .int, .unit⟩] }),
    -- `scoped fn open(path: Int) -> ReadFile`
    ("Files", { opens := [⟨"open", .int, "ReadFile", false⟩] }),
    -- `scoped fn wrap(src: ReadFile) -> ReadFile`
    ("Wrap", { opens := [⟨"wrap", .res "ReadFile" [], "ReadFile", false⟩] }),
    -- An effect that is held as a value: what `open`, `wrap`, `cell` and `buffer` provide.
    ("ReadFile", { ops := [⟨"read", .int, .int⟩] }),
    -- `scoped fn create(id: Int) -> Files`: a resource that makes files, which are resources.
    ("Sandbox", { opens := [⟨"create", .int, "Files", false⟩] }),
    -- An effect with two operations: what `stream` provides.
    ("Stream", { ops := [⟨"next", .int, .int⟩, ⟨"skip", .int, .int⟩] }),
    -- An effect with an operation, a dyn handler member and a static handler member:
    --   effect Dir { fn count(n: Int) -> Int;  dyn handler open(path: Int) -> ReadFile;  handler ReadOnly: ReadFile }
    ("Dir", { ops := [⟨"count", .int, .int⟩],
              opens := [⟨"open", .int, "ReadFile", false⟩, ⟨"ReadOnly", .unit, "ReadFile", true⟩] }),
    -- An effect whose only member is a static handler:
    --   effect Platform { handler Time: Clock }
    ("Platform", { opens := [⟨"Time", .unit, "Clock", true⟩] })]
  externs := [
    -- `@external fn host_now() -> Int`, and so on (`[ext.decl]`).
    ("host_now", { param := .unit, ret := .int }),
    ("host_write", { param := .int, ret := .unit }),
    ("len", { param := .int, ret := .int, pure := true }),
    ("host_sleep", { param := .int, ret := .unit, suspend := true }),
    ("host_args", { param := .unit, ret := .int, kinds := ["ProcessHost"] })]
  scopedFns := handlers.map (fun x => (x.1, x.2.decl)) ++ [
    -- A resource that needs nothing.
    ("cell", { param := "init", paramTy := .int, iface := "ReadFile",
               body := prov [⟨"read", "n", .var "init"⟩] }),
    -- A resource in front of another, that also uses an effect: the setup binds what provides
    -- it, and the operation captures that.
    --   dyn handler buffer(src: use ReadFile) -> ReadFile {
    --     with clock = Clock { provide { fn read(n) { src.read(clock.now()) }  release { src.read(0) } } }
    --   }
    ("buffer", { param := "src", paramTy := .res "ReadFile" [], iface := "ReadFile",
                 uses := [.res (.bound 0), .eff "Clock"],
                 body := .withBind "clock" "Clock"
                   (prov [⟨"read", "n", read (.var "src") (nowOn "clock")⟩]
                     (read (.var "src") (.int 0))) }),
    -- Setup code before the `provide`: `t` is a binding, not a field.
    --   dyn handler stamped(start: Int) -> ReadFile { t = Clock.now(); provide { fn read(n) { t } } }
    ("stamped", { param := "start", paramTy := .int, iface := "ReadFile", uses := [.eff "Clock"],
                  body := .let_ "t" now (prov [⟨"read", "n", .var "t"⟩]) }),
    -- A with that encloses the `provide`: the operations use the resource it acquired.
    --   dyn handler cached(src: ReadFile) -> ReadFile {
    --     with inner = buffer(src) { provide { fn read(n) { inner.read(n) }  release { inner.read(0) } } }
    --   }
    ("cached", { param := "src", paramTy := .res "ReadFile" [], iface := "ReadFile",
                 uses := [.res (.bound 0), .eff "Clock"],
                 body := .withRes "inner" (.fn "buffer") (.var "src")
                   (prov [⟨"read", "n", read (.var "inner") (.var "n")⟩]
                     (read (.var "inner") (.int 0))) }),
    -- Two withs around the `provide`, the second in front of the first, and a binding between.
    ("memo", { param := "init", paramTy := .int, iface := "ReadFile", uses := [.eff "Clock"],
               body := .withRes "c" (.fn "cell") (.var "init")
                 (.let_ "first" (read (.var "c") (.int 0))
                   (.withRes "b" (.fn "buffer") (.var "c")
                     (prov [⟨"read", "n", seq "u" (read (.var "b") (.var "n"))
                              (.var "first")⟩]))) }),
    -- Files kept in a resource of its own: the member uses the resource of the with around the
    -- outer `provide`.
    --   dyn handler tree(init: Int) -> Files {
    --     with c = cell(init) { provide { dyn handler open(path) { provide { fn read(n) { c.read(n) } } } } }
    --   }
    ("tree", { param := "init", paramTy := .int, iface := "Files",
               body := .withRes "c" (.fn "cell") (.var "init")
                 (prov [] .unit (.cons "open" "path"
                   (prov [⟨"read", "n", read (.var "c") (.var "n")⟩]) .nil)) }),
    -- A resource whose member takes a resource: what the member makes uses the one given.
    --   dyn handler wrapper(init: Int) -> Wrap {
    --     provide { dyn handler wrap(src) { provide { fn read(n) { src.read(n) }  release { src.read(0) } } } }
    --   }
    ("wrapper", { param := "init", paramTy := .int, iface := "Wrap",
                  body := prov [] .unit (.cons "wrap" "src"
                    (prov [⟨"read", "n", read (.var "src") (.var "n")⟩]
                      (read (.var "src") (.int 0))) .nil) }),
    -- A Clock in front of a Clock that it is given: it logs and asks the one behind.
    --   dyn handler loudOver(inner: use Clock) -> Clock {
    --     with log = Log { provide { fn now() { log.info(0); inner.now() } } }
    --   }
    ("loudOver", { param := "inner", paramTy := .res "Clock" [], iface := "Clock",
                   uses := [.res (.bound 0), .eff "Log"],
                   body := .withBind "log" "Log"
                     (prov [⟨"now", "u", seq "t" (infoOn "log" (.int 0))
                             (.resOp (.var "inner") "now" .unit)⟩]) }),
    -- The same, without a parameter: the setup binds what provides Clock where the dyn handler
    -- is opened (spec#37, in the place that spec#111 names for it).
    --   dyn handler loudIn() -> Clock {
    --     with inner = Clock, log = Log { provide { fn now() { log.info(0); inner.now() } } }
    --   }
    ("loudIn", { param := "_", paramTy := .unit, iface := "Clock",
                 uses := [.eff "Clock", .eff "Log"],
                 body := .withBind "inner" "Clock" (.withBind "log" "Log"
                   (prov [⟨"now", "u", seq "t" (infoOn "log" (.int 0))
                           (.resOp (.var "inner") "now" .unit)⟩])) }),
    -- A file that reads the ReadFile provided where it is opened, and releases through it.
    --   dyn handler mirror() -> ReadFile {
    --     with src = ReadFile { provide { fn read(n) { src.read(n) }  release { src.read(0) } } }
    --   }
    ("mirror", { param := "_", paramTy := .unit, iface := "ReadFile",
                 uses := [.eff "ReadFile"],
                 body := .withBind "src" "ReadFile"
                   (prov [⟨"read", "n", read (.var "src") (.var "n")⟩]
                     (read (.var "src") (.int 0))) }),
    -- A file whose operation ends with a defect. An operation of ReadFile has no `fails`, so it
    -- cannot end with an error.
    --   dyn handler flaky(init: Int) -> ReadFile {
    --     provide { fn read(n) { panic() }  release { Log.info(0) } }
    --   }
    ("flaky", { param := "init", paramTy := .int, iface := "ReadFile", uses := [.eff "Log"],
                body := prov [⟨"read", "n", .panic .int⟩] (info (.int 0)) }),
    -- A file whose release ends with a defect. A release cannot end with an error (E4007).
    ("badClose", { param := "init", paramTy := .int, iface := "ReadFile",
                   body := prov [⟨"read", "n", .var "init"⟩] (.panic .unit) }),
    -- A dyn handler that fails after it acquired a resource, and never provides.
    --   dyn handler broken(src: use ReadFile) -> ReadFile { with inner = buffer(src) { fail } }
    ("broken", { param := "src", paramTy := .res "ReadFile" [], iface := "ReadFile",
                 uses := [.res (.bound 0), .eff "Clock"], fails := ["Boom"],
                 body := .withRes "inner" (.fn "buffer") (.var "src") (.fail "Boom") }),
    -- The same, where an expression of the setup fails before the `provide`.
    --   dyn handler halfway(src: use ReadFile) -> ReadFile {
    --     with inner = buffer(src) {
    --       t = fail
    --       provide { fn read(n) { inner.read(n) }  release { Log.info(1) } }
    --     }
    --   }
    ("halfway", { param := "src", paramTy := .res "ReadFile" [], iface := "ReadFile",
                  uses := [.res (.bound 0), .eff "Clock", .eff "Log"], fails := ["Boom"],
                  body := .withRes "inner" (.fn "buffer") (.var "src")
                    (.let_ "t" (.fail "Boom" .int)
                      (prov [⟨"read", "n", read (.var "inner") (.var "n")⟩] (info (.int 1)))) }),
    -- A dyn handler whose setup opens one that fails, after it acquired a resource itself.
    --   dyn handler twice(src: use ReadFile) -> ReadFile {
    --     with inner = buffer(src) { with x = broken(inner) { provide { fn read(n) { x.read(n) } } } }
    --   }
    ("twice", { param := "src", paramTy := .res "ReadFile" [], iface := "ReadFile",
                uses := [.res (.bound 0), .eff "Clock"], fails := ["Boom"],
                body := .withRes "inner" (.fn "buffer") (.var "src")
                  (.withRes "x" (.fn "broken") (.var "inner")
                    (prov [⟨"read", "n", read (.var "x") (.var "n")⟩])) }),
    -- A file over a resource of its own, whose release fails.
    --   dyn handler badInner(src: use ReadFile) -> ReadFile {
    --     with inner = buffer(src) { provide { fn read(n) { inner.read(n) }  release { fail } } }
    --   }
    ("badInner", { param := "src", paramTy := .res "ReadFile" [], iface := "ReadFile",
                   uses := [.res (.bound 0), .eff "Clock"],
                   body := .withRes "inner" (.fn "buffer") (.var "src")
                     (prov [⟨"read", "n", read (.var "inner") (.var "n")⟩] (.panic .unit)) }),
    -- Each branch ends with its own `provide`.
    --   dyn handler either(n: Int) -> ReadFile {
    --     if n == 0 { provide { fn read(m) { n }  release { Log.info(0) } } }
    --     else { with inner = cell(n) { provide { fn read(m) { inner.read(m) } } } }
    --   }
    ("either", { param := "n", paramTy := .int, iface := "ReadFile", uses := [.eff "Log"],
                 body := .branch (.var "n")
                   (prov [⟨"read", "m", .var "n"⟩] (info (.int 0)))
                   (.withRes "inner" (.fn "cell") (.var "n")
                     (prov [⟨"read", "m", read (.var "inner") (.var "m")⟩])) }),
    -- spec#111, "Effects used by name in operations": a with around the `provide` gives its
    -- effect by name to the setup and to the release, and an operation uses no effect by name.
    -- Written here with a name and `Clock by c`. The operation reads the Clock of the place that
    -- opens the dyn handler, bound before the with.
    --   dyn handler timed(init: Int) -> ReadFile {
    --     with outer = Clock {
    --       with c = Fixed {
    --         t = with Clock by c { Clock.now() }
    --         provide {
    --           fn read(n) { outer.now() }
    --           release { with Clock by c { Clock.now() } }
    --         }
    --       }
    --     }
    --   }
    ("timed", { param := "init", paramTy := .int, iface := "ReadFile", uses := [.eff "Clock"],
                body := .withBind "outer" "Clock" (.withRes "c" (.fn "Fixed") .unit
                  (.let_ "t" (.withBy "Clock" "c" now)
                    (prov [⟨"read", "n", nowOn "outer"⟩] (.withBy "Clock" "c" now)))) }),
    -- The same without an operation that uses Clock: the dyn handler requires nothing.
    ("timedQuiet", { param := "init", paramTy := .int, iface := "ReadFile",
                     body := .withRes "c" (.fn "Fixed") .unit
                       (.let_ "t" (.withBy "Clock" "c" now)
                         (prov [⟨"read", "n", .var "t"⟩] (.withBy "Clock" "c" now))) }),
    -- `self` in an operation and in the release:
    --   dyn handler stream(src: use ReadFile) -> Stream {
    --     provide { fn next(n) { src.read(n) }  fn skip(n) { self.next(n) }  release { self.next(0) } }
    --   }
    ("stream", { param := "src", paramTy := .res "ReadFile" [], iface := "Stream",
                 uses := [.res (.bound 0)],
                 body := prov [⟨"next", "n", read (.var "src") (.var "n")⟩,
                               ⟨"skip", "n", .resOp (.var "self") "next" (.var "n")⟩]
                   (.resOp (.var "self") "next" (.int 0)) }),
    -- An operation that calls itself through `self`: it checks, and never ends.
    ("spin", { param := "init", paramTy := .int, iface := "Stream",
               body := prov [⟨"next", "n", .resOp (.var "self") "next" (.var "n")⟩,
                             ⟨"skip", "n", .var "n"⟩] }),
    -- `self` given to a dyn handler inside an operation:
    --   dyn handler tap(s: use Stream) -> ReadFile { provide { fn read(n) { s.next(n) } } }
    --   dyn handler relay(src: use ReadFile) -> Stream {
    --     provide { fn next(n) { src.read(n) }  fn skip(n) { with t = tap(self) { t.read(n) } } }
    --   }
    ("tap", { param := "s", paramTy := .res "Stream" [], iface := "ReadFile",
              uses := [.res (.bound 0)],
              body := prov [⟨"read", "n", .resOp (.var "s") "next" (.var "n")⟩] }),
    ("relay", { param := "src", paramTy := .res "ReadFile" [], iface := "Stream",
                uses := [.res (.bound 0)],
                body := prov [⟨"next", "n", read (.var "src") (.var "n")⟩,
                              ⟨"skip", "n", .withRes (some "t") (.fn "tap") (.var "self")
                                (read (.var "t") (.var "n"))⟩] }),
    -- A dyn handler member, a static handler member, and `self` that opens its own member:
    --   dyn handler dir(src: use ReadFile) -> Dir {
    --     provide {
    --       fn count(n) { with f = self.open(n) { f.read(n) } }
    --       dyn handler open(path) { provide { fn read(n) { src.read(n) } } }
    --       handler ReadOnly { fn read(n) { src.read(n) } }
    --       release { self.count(0) }
    --     }
    --   }
    ("dir", { param := "src", paramTy := .res "ReadFile" [], iface := "Dir",
              uses := [.res (.bound 0)],
              body := prov [⟨"count", "n", .withRes (some "f") (.res "self" "open") (.var "n")
                             (read (.var "f") (.var "n"))⟩]
                (.resOp (.var "self") "count" (.int 0))
                (.cons "open" "path" (prov [⟨"read", "n", read (.var "src") (.var "n")⟩])
                  (.cons "ReadOnly" "u" (prov [⟨"read", "n", read (.var "src") (.var "n")⟩])
                    .nil)) }),
    -- The same over a resource of its own, of the with around the `provide`.
    ("vault", { param := "init", paramTy := .int, iface := "Dir",
                body := .withRes "c" (.fn "cell") (.var "init")
                  (prov [⟨"count", "n", .withRes (some "f") (.res "self" "ReadOnly") .unit
                           (read (.var "f") (.var "n"))⟩]
                    (.resOp (.var "self") "count" (.int 0))
                    (.cons "open" "path" (prov [⟨"read", "n", read (.var "c") (.var "n")⟩])
                      (.cons "ReadOnly" "u" (prov [⟨"read", "n", read (.var "c") (.var "n")⟩])
                        .nil))) }),
    -- Files in front of a given file: the member has a with of its own around its `provide`.
    -- What that with requires is bound by the dyn handler, and the member provides it from there.
    --   dyn handler shelf(src: use ReadFile) -> Files {
    --     with clock = Clock {
    --       provide {
    --         dyn handler open(path) {
    --           with Clock by clock { with b = buffer(src) { provide { fn read(n) { b.read(n) } } } }
    --         }
    --       }
    --     }
    --   }
    ("shelf", { param := "src", paramTy := .res "ReadFile" [], iface := "Files",
                uses := [.res (.bound 0), .eff "Clock"],
                body := .withBind "clock" "Clock" (prov [] .unit (.cons "open" "path"
                  (.withBy "Clock" "clock" (.withRes "b" (.fn "buffer") (.var "src")
                    (prov [⟨"read", "n", read (.var "b") (.var "n")⟩]))) .nil)) })]

#guard (match decls.wf with | .ok _ => true | .error _ => false)

/-- Two files, given from outside: `a` at position 0, `b` at position 1. -/
def Γ : Ctx := [("b", .res "ReadFile" [.free 1]), ("a", .res "ReadFile" [.free 0])]

/-- The resources `a` and `b` in an R. -/
def ra : Elem := .res (.free 0)
def rb : Elem := .res (.free 1)

/-- What an event needs in R. The files given from outside are at the places of the store that
are their positions in `Γ`. -/
def Event.elem : Event → Elem
  | .eff e _ => .eff e
  | .res id _ => .res (.free id)

def tyOf (e : Expr) : Option Ty := (infer decls Γ e).toOption.map (·.1)

/-- The checker gives `e` exactly the R `r`. -/
def hasR (e : Expr) (r : RSet) : Bool :=
  match infer decls Γ e with
  | .ok (_, r') => rsame (rplain r') r
  | .error _ => false

/-- The checker gives `e` exactly the E `tags`. -/
def hasE (e : Expr) (tags : List Name) : Bool :=
  match infer decls Γ e with
  | .ok (_, r') => rsame (r'.filter Elem.isErr) (tags.map .err)
  | .error _ => false

def checks (e : Expr) : Bool := (infer decls Γ e).toOption.isSome

def rejects (e : Expr) : Bool := !checks e

/-- What left the program when `e` ran. -/
def events (e : Expr) : Option (List Event) := (run decls Γ e).toOption.map (·.1)

/-- Whether the run of `e` ended with a failure. -/
def failed (e : Expr) : Option Bool :=
  let (env, st) := given Γ
  (eval decls 1000 env [] e st).toOption.map (·.1.isStop)

/-- Whether running `e` used a resource after its release. -/
def usesAfterRelease (e : Expr) : Bool :=
  match run decls Γ e with
  | .error (.released ..) => true
  | _ => false

/-- Whether running `e` did not end within the fuel. -/
def runsOut (e : Expr) : Bool :=
  match run decls Γ e with
  | .error .fuel => true
  | _ => false

/-- The property the rules are tested against, for one program. If the program checks and its run
ends:
- it ends with a value: no operation without an implementation, no use after release;
- everything that left the program is in its R;
- every resource it acquired was released;
- if it ended with an error, the error is in its E.
A program that does not check, or whose run does not end, says nothing. -/
def holds (e : Expr) : Bool :=
  match infer decls Γ e with
  | .error _ => true
  | .ok (_, r) =>
    match run decls Γ e with
    | .ok (evs, store) =>
      evs.all (fun ev => r.contains (Event.elem ev)) && store.all (fun c => c.given == some none || c.released)
        && !errOutside decls Γ e r
    | .error .fuel => true
    | .error _ => false

def reaches (e : Expr) : Bool :=
  match events e with
  | some (_ :: _) => true
  | _ => false

/-- (programs, those that check, those that check and from which something leaves, those that
check and do not end) -/
def stats (es : List Expr) : Nat × Nat × Nat × Nat :=
  let ok := es.filter checks
  (es.length, ok.length, (ok.filter reaches).length, (ok.filter runsOut).length)

end Emela.Sample
