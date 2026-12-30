---
title: "Dynamic handlers (`dyn handler` and `provide`)"
authors: [somnicattus]
status: implemented
issue:
touches:
  - intro.experimental
  - kw.reserved
  - kw.contextual
  - kw.annotation
  - module.pub-signature
  - module.resolution
  - data.type
  - error.fails
  - effect.decl
  - effect.handler
  - effect.dyn-handler (new)
  - effect.with
  - effect.layer
  - effect.label
  - effect.use
  - effect.escape
  - effect.host
  - effect.external
  - type.fn
  - type.rules
  - type.effect-bound
  - trait.decl
  - dyn.with
  - grammar.decl
  - grammar.expr
  - fmt.decl
  - fmt.block
  - lsp.hover
  - lsp.completion
  - lsp.code-action
  - diag.list
requires: [bind-by-name-provider, remove-labels]
related:
  - handler-member
  - handler-member-gaps
  - handler-member-gaps-2
  - handler-field-capability
  - capability-identity
  - handler-init-arguments
  - handler-self-constructor
  - handler-value-by-self
  - fn-delegation-by
  - item-parentheses
  - state-handler
  - experimental-features
  - ensure
pr: 111
decided: 2026-12-30
implementation: emela-lang/emela#1627
---

# Dynamic handlers (`dyn handler` and `provide`)

## Summary

- Split effect providers into two symmetric forms, available both at the top level and as members of an `effect`:
  - **Static `handler`**: has no parameters, fields, `init`, or `release`, and is opened without parentheses in `with`, `layer`, and on the right of `by`.
  - **Dynamic `dyn handler`**: takes parameters (even when empty), runs setup code, may have a `release`, and is opened with parentheses (`dyn handler H(params) -> E [fails ...]`).
- Every *provide position* of a `dyn handler` body ends with `provide { ... }` (containing the operations, member implementations, and an optional `release { ... }` block) or an expression of type `Never`. The body of the `with` runs at the `provide`, followed by the `release` block and then the releases of the inner `with` expressions that enclose the `provide`. `release` keeps empty `E` (E4007); receiving an `Outcome` and allowing `release` to fail are left to separate proposals.
- Operations, nested members, and `release` inside `provide { ... }` lexically capture the parameters, local bindings, and capabilities from enclosing `with` expressions. They are closures: everything they depend on is bound when the handler is opened, and they cannot use an effect by name (E4301). A dependency of a provider is bound before `provide` (`with log = Logger { provide { ... } }`) and captured; the host effects need no binding, because their only provider is the host. So `requires(H)` is what the setup and `release` need, together with the host effects, and is satisfied at the `with`.
- Existing `handler` declarations keep their behavior: an effect used by name in an operation or in an inner handler still reaches the provider at the opening `with`. Such uses get a warning (W4003), and become an error only when the deprecated forms of `handler` are removed.
- Introduced as the experimental feature `dyn-handler` (`[intro.experimental]`). Once stable, handler fields, `init`, `release` on `handler`, `Self(...)`, parenthesis-form `handler` members, and handler member expressions inside `init` are deprecated and then removed, replacing `init-provide` (emela-lang/spec#36) and `handler-implicit-init` (emela-lang/spec#38).

## Motivation

### 1. `init` and `release` cannot wrap the body of a `with`

In `[effect.handler]`, `init` returns a handler value and `release` runs after the `with` body ends, so nothing wraps the body of the `with`. A capability opened by a `with` inside `init` (such as `State` or another handler) ends when `init` returns and cannot be stored in `Self(...)` (E4405). Because of this:

- Stateful test handlers leak `State[...]` into `requires(H)` instead of encapsulating their own state.
- Opening a handler member as an expression inside `init` (`r = Files.Open(path)`) required a dedicated lifetime exception (`[effect.handler]`, `[dyn.with]`), which has subtle lifetime holes (emela#658, emela#946, emela#1071).

### 2. Adding `provide` onto record-shaped handlers still leaves structural friction

Adding `provide Self(...)` inside `init` (emela-lang/spec#36) solves wrapping the body, but keeping `handler` as a record-like declaration whose `init`, operations, and `release` are flat siblings leaves five problems intact:

1. **Fields and `Self(...)` exist only to ferry locals across sibling items**: Every handler with setup state must declare fields, construct `Self(...)` (E4005, E4014, E4015), read `self.field` in operations and `release`, rely on special rules excluding capability fields of `self` from `requires(H)` (`[effect.use]`, `handler-field-capability`) and on `self` in `fn name by e` (`fn-delegation-by`), and still needed a separate implicit-`init` proposal (emela-lang/spec#38) to reduce boilerplate for configuration handlers.
2. **Multi-level nested resources cannot access outer runtime state**: `[effect.handler]` forbids an inner handler from reading the `self` of its outer handler. When multiple parent instances coexist at run time — such as `FileSystemSandbox.Create(id)` creating a sandbox directory `dir` whose `Files.Open(path)` needs `dir` — the parent state cannot be passed through an ambient effect requirement.
3. **Branching implementations are rigid**: An inner handler is one static declaration per provider, so choosing different behavior per argument requires packing variants into fields and matching on every operation call (`handler-member`, Alternatives).
4. **Stateless providers and lifecycle-bearing providers share one `handler` syntax**: For the same `effect Server`, one host environment supplies a single ambient server without open/close lifecycle (a stateless provider), while another opens and closes multiple server instances on distinct ports (a dynamic provider). Merging both under `handler` forced parenthesis rules that depend on inspecting whether a handler declares `init`, fields, or `release` (`[effect.with]`, E4104, E4108).
5. **By-name effects in operations are captured implicitly, an exception to `[effect.use]`**: `log <- Logger` in a function or a closure reaches the provider where it is called, but in an operation it reaches the provider at the `with` that opened the handler. The caller of the operation cannot be asked to provide it, because the declaration of an operation has no `uses` clause (E1211, `[effect.decl]`). Moving that implicit capture to `provide` (emela-lang/spec#36) deepens the exception. A named item `log = Logger` (`[effect.with]`) and `X by S` (`[effect.label]`) state the capture explicitly, so an operation can follow the rules of a closure.

Inverting the nesting — placing `provide { ... }` inside a `dyn handler` setup block — removes fields, `init`, `Self(...)`, and inner handler declarations in one stroke while making multi-level nesting, branching, and state encapsulation fall out of ordinary lexical scoping.

## Proposal

### Syntax

Static `handler` and dynamic `dyn handler` form a symmetric 2x2 grid across top-level declarations and `effect` members. Static forms use `:`; dynamic forms use `->`, aligning with `fn`.

| | Static (no setup, no release, no parentheses) | Dynamic (parameters, setup, optional release, parentheses) |
|---|---|---|
| Top level | `handler H: E { ... }` | `dyn handler H(params) -> E [fails ...] { ... }` |
| `effect` member | `handler M: E` | `[suspend] dyn handler M(params) -> E [fails ...]` |

#### 1. Effects, static `handler`, nested `dyn handler`, and static `handler` members

```emel
effect ReadFile {
  suspend fn read(max: Int) -> Bytes fails IoError
}

effect WriteFile {
  suspend fn write(chunk: Bytes) -> () fails IoError
}

effect Files {
  suspend dyn handler Open(path: String) -> ReadFile + WriteFile fails IoError
}

effect FileSystemSandbox {
  suspend dyn handler Create(id: String) -> Files fails IoError
}

handler SystemFiles: Files {
  dyn handler Open(path) {
    fd = sys_open(path)
    provide {
      fn read(max) { sys_read(fd, max) }
      fn write(chunk) { sys_write(fd, chunk) }
      release { sys_close(fd) escape { _ -> () } }
    }
  }
}

handler SystemSandbox: FileSystemSandbox {
  dyn handler Create(id) {
    dir = sys_mkdir_sandbox(id)
    provide {
      dyn handler Open(path) {
        fd = sys_open("#{dir}/#{path}")
        provide {
          fn read(max) { sys_read(fd, max) }
          fn write(chunk) { sys_write(fd, chunk) }
          release { sys_close(fd) escape { _ -> () } }
        }
      }
      release { sys_rmdir_sandbox(dir) escape { _ -> () } }
    }
  }
}
```

An `effect` MAY also declare static `handler` members without `dyn`, representing sub-capabilities in their own namespace with no additional setup or release.

```emel
effect ReadFiles {
  suspend fn read_all(path: String) -> Bytes fails IoError
}

effect Sandbox {
  handler ReadOnly: ReadFiles
  suspend dyn handler Open(path: String) -> ReadFile + WriteFile fails IoError
}

effect FileSystemSandbox2 {
  suspend dyn handler Create(id: String) -> Sandbox fails IoError
}

handler SystemSandbox2: FileSystemSandbox2 {
  dyn handler Create(id) {
    dir = sys_mkdir_sandbox(id)
    provide {
      handler ReadOnly {
        fn read_all(path) { sys_read_all("#{dir}/#{path}") }
      }
      dyn handler Open(path) {
        fd = sys_open("#{dir}/#{path}")
        provide {
          fn read(max) { sys_read(fd, max) }
          fn write(chunk) { sys_write(fd, chunk) }
          release { sys_close(fd) escape { _ -> () } }
        }
      }
      release { sys_rmdir_sandbox(dir) escape { _ -> () } }
    }
  }
}

# Static handler members are opened without parentheses
with sb = FileSystemSandbox2.Create("a") {
  with ro = sb.ReadOnly {
    ro.read_all("hello.txt")
  }
}
```

#### 2. Top-level `dyn handler`

```emel
# Host resource (multiple instances can be opened)
dyn handler NodeServer(port: Int) -> Server fails BindError {
  srv = sys_listen(port)
  provide {
    fn accept() { sys_accept(srv) }
    release { sys_close_server(srv) escape { _ -> () } }
  }
}

# Configuration handler without release
dyn handler FixedClock(at: Instant) -> Clock {
  provide {
    fn now() { at }
    fn sleep(_ms) { () }
  }
}

# Stateful test handler encapsulating State (State does not leak into requires)
dyn handler InMemoryFiles() -> Files {
  with table = State(Map.empty()) {
    provide {
      dyn handler Open(path) {
        provide {
          fn read(max) { read_from(table.get(), path, max) }
          fn write(chunk) { table.update(|m| write_to(m, path, chunk)) }
        }
      }
    }
  }
}

# A member that needs another effect: the outer `dyn handler` binds it, and the member captures it
dyn handler LoggedFiles() -> Files {
  with log = Logger {
    provide {
      dyn handler Open(path) {
        log.info("open #{path}")
        fd = sys_open(path)
        provide {
          fn read(max) { sys_read(fd, max) }
          fn write(chunk) { sys_write(fd, chunk) }
          release {
            log.info("close #{path}")
            sys_close(fd) escape { _ -> () }
          }
        }
      }
    }
  }
}

# Wrapping a capability with by-delegation (no fields, no self.inner)
# Logger is a dependency of this provider, so it is bound before `provide`
dyn handler LoggingRepo(inner: use Repo) -> Repo {
  with log = Logger {
    provide {
      fn query by inner.query
      fn execute by inner.execute
      fn get(id) {
        log.info("get #{id}")
        inner.get(id)
      }
    }
  }
}

# Hiding an internal dependency via lexical capture and X by c ([effect.label])
dyn handler Pg(url: String) -> Users fails DbError {
  with retry = Retry3 {
    conn = pg_connect(url)
    provide {
      fn find(id) {
        with RetryPolicy by retry { find_with_retry(conn, id) }
      }
      release { pg_close(conn) escape { _ -> () } }
    }
  }
}
```

#### 3. Built-in `dyn handler`

While `dyn-handler` is experimental, the built-in handlers and the handler members of the built-in effects keep their declarations (`handler`). On stabilization, before the forms that they use are deprecated, all of them are declared in the dynamic form:

- The built-in handlers `State`, `Queue`, `Semaphore`, `Tasks`, `Task.Background` and `Generator` become `@intrinsic` top-level `dyn handler`s without a body. The parameters of the `init` of `Task.Background` become the parameters of the `dyn handler`.
- The handler members `Permits` and `TryPermits` of the built-in effect `Semaphore` become `dyn handler` members.

```emel
@intrinsic
pub dyn handler State[S](initial: S) -> State[S]

@intrinsic
pub dyn handler Background[E, R](on_failure: fn(Cause[E]) -> () uses { R }) -> Spawn[E, R]

@intrinsic
pub effect Semaphore {
  suspend dyn handler Permits(n: Int) -> Permit
  dyn handler TryPermits(n: Int) -> Permit fails NoPermits
  fn available() -> Int
}
```

Only the declarations change. The names stay (a built-in handler with the name of its effect is told apart by its parentheses, `[module.resolution]`), and so do the items that open them (`Tasks()`, `s.Permits(n: 1)`), which have parentheses today. What they require, what they fail with and when they suspend are not derived from a body: the sections that describe them (`[effect.state]`, `[task.group]`, `[task.background]`, `[task.semaphore]`, `[task.queue]`, `[api.std.generator]`) say it, as today.

#### 4. Grammar (`[grammar.decl]`, `[grammar.expr]`)

```ebnf
item              = fn_decl | type_decl | enum_decl | error_decl | const_decl
                  | effect_decl | handler_decl | dyn_handler_decl | layer_decl | trait_decl

effect_member     = op_sig | static_member_sig | dyn_member_sig
static_member_sig = "handler" type_name ":" effect_ref { "+" effect_ref }
dyn_member_sig    = [ "suspend" ] "dyn" "handler" type_name "(" [ params ] ")"
                    "->" effect_ref { "+" effect_ref } [ "fails" error_set ]

handler_decl      = "handler" type_name [ type_params ] ":" effect_ref { "+" effect_ref }
                    "{" { impl_item NL } "}"

dyn_handler_decl  = "dyn" "handler" type_name [ type_params ] "(" [ params ] ")"
                    "->" effect_ref { "+" effect_ref } [ "fails" error_set ] [ block ]

impl_item         = "fn" lower_name ( "(" [ pat_param { "," pat_param } ] ")" block | "by" expr )
                  | "handler" type_name "{" { impl_item NL } "}"
                  | "dyn" "handler" type_name "(" [ pat_param { "," pat_param } ] ")" block

provide_expr      = "provide" "{" { provide_item NL } "}"
provide_item      = impl_item | "release" block

supply            = type_ref [ "." type_name ] [ "[" type_arg { "," type_arg } "]" ] [ "(" [ args ] ")" ]
                  | lower_name "." type_name [ "(" [ args ] ")" ]
with_item         = [ lower_name "=" ] supply
                  | type_ref [ "[" type_arg { "," type_arg } "]" ] "by" source
source            = supply | cap_path
cap_path          = lower_name { "." lower_name } | "self"
```

- `dyn` is a contextual keyword (`[kw.contextual]`): it acts as a keyword only immediately before `handler`, in the same way `pure` acts before `fn` or `suspend fn`. `release` stays a contextual keyword inside `provide { ... }` blocks (as inside `handler` bodies today).
- `provide` is a reserved word (`[kw.reserved]`) in modules that enable `dyn-handler`, and becomes a reserved word globally when the feature becomes stable.
- Omitting `block` on `dyn_handler_decl` is allowed only on a top-level `@intrinsic` `dyn handler` in the bundled sources (as for built-in handlers today; E1101 elsewhere).
- `cap_path` in `X by S` (`[effect.label]`) no longer has `self.field` once handler fields are removed; `self` alone (`with AuditLog by self`) remains valid. `lower_name "." type_name` in `supply` (for static handler members `sb.ReadOnly`) does not collide with `cap_path` (`lower_name "." lower_name`) because of identifier case.
- While `dyn-handler` is experimental, the existing `handler_decl` (with fields, `init`, `release`, and inner handlers) and existing `member_sig` (`[ "suspend" ] "handler" ...`) remain accepted alongside the new forms.

### Meaning

#### 1. Static `handler` vs dynamic `dyn handler`

- A `dyn handler` is a handler, and a static `handler` member and a `dyn handler` member are handler members. The rules on handlers and handler members in the other sections apply to them, with the parameters and the setup of a `dyn handler` in place of the parameters and the body of an `init`, except where this proposal says otherwise.
- **Static `handler`** (top-level and `effect` member): has no parameters, fields, `init`, or `release`. It MUST be written without parentheses in `with`, `layer`, and on the right of `by` (`with SystemFiles`, `with Platform.Clock`, `with ro = sb.ReadOnly`; E4104 with parentheses).
  - A static `handler` member declaration in an `effect` (`handler ReadOnly: ReadFiles`) has no `suspend`, no parameters, and no `fails`; opening it neither suspends nor fails.
  - Its implementation omits `: E` (`handler ReadOnly { ... }`), inheriting its implemented effects from the `effect` declaration.
  - When a module and an effect of the same name are both in scope, `X.M` follows the existing rule of `[module.resolution]`: it names the member `M` of the effect if it has one, and otherwise the definition `M` of the module.
  - Static `handler` members can be listed without parentheses in a `layer` (`Platform.Clock`, `p.Clock`, `[effect.layer]`), are inherited by labels (`L.ReadOnly`, `[effect.label]`), can be bound with a name (`with ro = sb.ReadOnly`, NOT E4105 because it opens a member providing `effects(M)`), and cannot be opened through an effect alias (`sb <- Sandbox; sb.ReadOnly` is E4404, `[effect.use]`).
- **Dynamic `dyn handler`** (top-level and `effect` member): has a parameter list (empty `()` when taking no parameters) and a body. It MUST be written with parentheses in `with`, `layer`, and on the right of `by` (`with NodeServer(port: 8080)`, `with InMemoryFiles()`, `with f = Files.Open("a.txt")`, `with f = fs.Open("a.txt")`). Without parentheses it is E4104 when an argument is needed, and E4108 otherwise.
  - `suspend` MAY appear only on a `dyn handler` member declaration inside an `effect`, never on a top-level `dyn handler` or an implementation (E4017).
  - A `dyn handler` member implementation (`dyn handler Open(path) { ... }`) inherits its parameter types, implemented effects, and `fails` from the `effect` declaration. Its parameters are patterns (`pat_param`), as for `fn` operation implementations: the number of parameters MUST match (E3101), any written parameter type MUST match the declared type (E3001), and named argument labels at opening sites are the parameter names of the `effect` declaration.
  - Implementing a static `handler` member as a `dyn handler`, or a `dyn handler` member as a static `handler`, is a compile error (E4011).
- An existing `handler` that has fields, `init` or `release`, and a handler member declared with parentheses (`handler Open(path: String): ReadFile`), are not static `handler`s. As long as they are accepted, they are opened with parentheses as today, on the right of `by` too (`Audit by FileLog(path: p)`, `ReadFile by Files.Open(p)`).
- Neither a `dyn handler` (top-level or member) nor a static `handler` member can be called as an ordinary expression (E4106); they are opened only as items of `with`, `layer`, or on the right of `by`.
- A `dyn handler` has no handler fields and no `Self(...)` constructor. Those of `handler` are deprecated and removed once `dyn-handler` is stable. `[module.resolution]` removes "handlers with fields" from `Constructors`, `[data.type]` removes them from field access and `..` record update, and `[trait.decl]` removes `Self(...)` as a handler constructor value.

#### 2. Provide positions

The *provide positions* of a `dyn handler` body are:

- the last expression of the body,
- the last expression of each branch of an `if` or a `match` in a provide position,
- the last expression of the body of a `with` in a provide position,
- the last expression of the rest and of the `instead` block of an `ensure` statement whose block is in a provide position (`[fn.ensure]`),
- the last expression of a block expression in a provide position.

A provide position that is an `if`, a `match`, a `with` or a block expression is checked at the provide positions inside it. Every other provide position MUST be a `provide` expression or an expression of type `Never` (`fail`, `panic`, a call returning `Never`, or a non-breaking `loop`). A `provide` that is not in a provide position is a compile error (E4018), and a provide position that is none of these is a compile error (E4019). An `if` without `else` in a provide position is E4019, because its missing branch is `()` (`[fn.if]`). In particular, the target and arms of an `escape`, the right-hand side of `&&` and `||`, the bodies of anonymous functions, local `fn`s, and `loop` expressions, and the bodies of `fn` operations, `release` blocks, and static `handler` members inside a `provide` are NOT provide positions. The body of a nested `dyn handler` member inside a `provide` starts its own provide positions for that inner `dyn handler`.

As a result, on every normal path through a `dyn handler` body, exactly one `provide` runs. On any path ending with an error, defect, or interruption before reaching a `provide`, neither `provide` nor its `release` runs. Excluding the target of `escape` ensures that a `dyn handler` cannot catch errors raised by the body of the enclosing `with`.

The *setup* of a `dyn handler` is its whole body except the `provide` expressions. It includes the paths that end with an expression of type `Never` and reach no `provide`, and the `with`s that enclose a `provide`, with the releases of their items. The requirements, the errors and the suspension of opening a `dyn handler` are determined from the setup ("Typing rules" and "Suspension (`suspend`) and `Immediate`" below), so a path that fails before any `provide` counts too.

#### 3. `provide { ... }`, `self`, capability-bound types, and `by` delegation

- `provide { ... }` implements the effects declared after `->` of the enclosing `dyn handler` (or the `effect`'s `dyn handler` member declaration); the effect names are not repeated at `provide`. Listing the same effect twice or two effects with an operation or member of the same name remains E4012.
- Inside `provide { ... }`, every operation and member of those effects MUST be implemented exactly once (E4001, E4002, E2102). At most one `release { ... }` block MAY appear inside `provide { ... }` (more than one is E4020).
- Operations, nested members, and `release` inside `provide { ... }` lexically capture parameters, local bindings, capabilities created by `with` items enclosing the `provide`, and outer `dyn handler` bindings.
- Different branches of `if` or `match` MAY end in different `provide { ... }` expressions, selecting different implementations and `release` blocks at run time.
- **`self`**: This proposal does not change the rules of `self`. In the operation bodies and the `release` block inside a `provide { ... }`, `self` follows the rules of `self` in a `handler` without fields (`[effect.handler]`): it is the capability of the handler, and can be passed to a parameter of type `use E`. In the setup it is E2108, as in an `init`. The setup of a nested `dyn handler M(a) { ... }` has no `self` either (E2108). In the operation bodies of a nested `handler M { ... }`, and in the operation bodies and the `release` of the `provide` of a nested `dyn handler M(a) { ... }`, `self` is the inner handler. The outer `self` cannot be used anywhere in a nested member, as in an inner handler today; outer state is reached by lexical capture of outer bindings. In a static `handler`, `self` stays as it is. Whether an operation can call another operation of its handler as `self.op(...)` is the subject of emela-lang/spec#115 and emela-lang/spec#118, not of this proposal. What is decided there for a `handler` without fields holds inside `provide` too.
- **Capability-bound types (E4407, `[type.rules]`)**: A value of a capability-bound type of `E` (`type EnemyId uses Engine`) can be constructed only inside an operation body of a static `handler` implementing `E`, or inside a `provide { ... }` (its operation bodies, its `release` block, and anonymous functions inside them) of a `dyn handler` implementing `E`. Constructing one in the setup before `provide` is E4407, because `self` does not exist yet before `provide`.
- **`fn name by e` delegation (`[effect.handler]`, `fn-delegation-by`)**: With handler fields removed, no special rule is needed for reading capability fields or value fields through `self` in `by e`. `fn query by inner.query` and `fn find by conn.find_user` follow the ordinary rules for capability operations and method references on lexically captured bindings. `self` in `e` follows the rules of `self` above.

#### 4. Running a `with` item

`with x = H(a) { body }` (and unnamed `with H(a) { body }`, `E.M(a)`, `c.M(a)`, and `X by H(a)` / `X by E.M(a)` / `X by c.M(a)`) runs in this order:

1. Evaluate the arguments `a` outside the `with`.
2. Run the body of the `dyn handler` until it reaches a `provide`. At that point, all inner `with` items enclosing the `provide` have been initialized.
3. Run the body of the `with` (`body`).
4. Run the `release` block inside that `provide`, if any.
5. Release the inner `with` items that enclose the `provide`, from the inside out (`[dyn.with]`).
6. The result of `body` (a value, an error, a defect, or an interruption) is the result of the `with`, unless step 4 or 5 ends with a defect (`[dyn.defect]`), or a task of a group whose `with` encloses the `provide` has failed (section 9).

In a `with` of several items, the `body` of an item in steps 3 to 6 is the remaining items initialized after it together with the `with` body.

#### 5. `release`

- A `provide { ... }` block MAY contain at most one `release { ... }` block (E4020).
- The `E` of `release` MUST be empty (E4007): cleanup that can fail handles errors with `escape` or turns them into defects with `panic`.
- `release` MAY suspend, is not interrupted (`[task.interrupt]`), runs under the conditions of `[dyn.with]`, discards its value, and MUST NOT use a capability of `Yield` (E4016).
- Defects in `release` follow `[dyn.defect]` unchanged.
- Receiving `Outcome` (`release(outcome)`) and relaxing E4007 to allow failable cleanup are left to separate future proposals.

#### 6. Effects used by name in operations

An operation inside `provide { ... }` is a closure. What it takes from outside is what it captures: bound values and capabilities. The caller of an operation cannot be asked for an effect, because the declaration of an operation has no `uses` clause (E1211, `[effect.decl]`), so an operation cannot use an effect by name.

- The body of an operation inside `provide { ... }` MUST NOT use an effect by name (E4301), directly (`log <- Logger`, or `Files.Open(path)` as an item of a `with`), through a function that has the effect in its `uses`, or by opening a handler that requires it. This does not apply to the effects that a `with` inside the body provides.
- The same holds for a member implementation inside `provide { ... }`, static or `dyn`, as a whole: its setup, its operations and its `release`. The one who opens the member cannot be asked for an effect either, because the declaration of a member has no `uses` clause. The same also holds for a `dyn handler` member implemented directly in a `handler`. An unnamed `with` in the setup of a member (`with Logger by log { ... }`) provides its effects to the rest of the setup inside it and to the `release`, not to the operations.
- A dependency of a member is therefore bound in the setup of the outermost, top-level `dyn handler`, and the member captures it (`LoggedFiles` above). It cannot be bound in the setup of the member: `with log = Logger { ... }` there uses `Logger` by name itself, and is E4301. A static `handler` has no setup, so a handler whose `dyn handler` member has a dependency is a `dyn handler` itself, even when it has no parameters and nothing else to set up, and is opened with parentheses (`with LoggedFiles()`).
- The host effects (`Io`, `Async`), the host kinds and the `External` of the module are bound without being written. The host is their only provider, for the whole run, and no `with` can replace it (`[effect.host]`), so the provider at the opening `with` and the one at the call are always the same. They cannot be bound with a name (`x = Io` is E4402). The host effects and host kinds of an operation are in `requires(H)`, as if the setup had bound them: the `with` that opens the handler needs them, and the caller of the operation does not. The `External` of the module is bound even earlier, by the declaration of the handler in that module, and is not in `requires(H)` (`[effect.external]`).
- The setup and `release` of a top-level `dyn handler` MAY use effects by name. They run at a fixed place, the `with` that opens the handler. The unnamed `with` items that enclose them provide their effects, and `requires(H)` has the others.
- A dependency of a provider is therefore bound in the setup, and captured: `with log = Logger { provide { ... } }` binds the capability that provides `Logger` where the handler is opened. An unnamed `with` that encloses `provide` provides its effects to the setup and to `release`, not to the operations (the rule of a local `fn` inside a `with`, `[effect.with]`); give the item a name to use it in the operations. To call a function that uses the effect by name, or to open a handler that requires it, provide the captured capability to that call or `with`: `with Logger by log { audit(id) }` (`[effect.label]`).
- As a result, no provider that an operation needs depends on where the operation is called. A `with` in the body of the opening `with` that provides the same effect again does not change what the operations reach. This rests on the rule for existing `handler` declarations below as well: an operation can capture a capability that such a `handler` provides, and the effects that the operations of that `handler` use by name reach the providers at the `with` that opened it. If they were resolved at the call, what the capturing operation does would depend on where it is called.
- Wrapping a provider of the effect that the handler implements follows the same rule: `with inner = Console { provide { ... } }`, or a parameter `inner: use Console`.

**Existing `handler` declarations.** The operations of a `handler`, with or without fields, `init` and `release`, and its inner handlers (their `init`, operations and `release`) and static `handler` members keep the current rule: an effect used by name reaches the provider at the `with` that opens the handler, and is in `requires(H)`. For an inner handler this is the `with` that opens the outer handler, not the one that opens the member. In a module that enables `dyn-handler`, W4003 is reported at each such use of an effect that an operation inside `provide` could not use. The `init` and `release` of the top-level `handler` itself get no warning, because the setup and `release` of a top-level `dyn handler` can use effects by name too. The two rules exist side by side until the deprecated forms of `handler` are removed (Compatibility). From then on, the operations of a static `handler` follow the rule of operations inside `provide`.

#### 7. Suspension (`suspend`) and `Immediate`

- For a `dyn handler` member declared without `suspend` in an `effect`, the setup and every `release` block inside its `provide`s MUST satisfy the non-suspending condition of `fn` operations (E4303, `[effect.decl]`). An `effect` with a `suspend dyn handler` member is not `Immediate` (`[type.effect-bound]`).
- Opening a static `handler` member does not suspend.
- Opening a top-level `dyn handler` may suspend at entry if its setup fails the non-suspending condition (matching the `init` of a top-level `handler` in `[effect.decl]`). It may suspend at exit if a `release` block inside its `provide`s fails the condition, or if the setup fails it and a `with` that encloses a `provide` may suspend at its end.
- The end of a `with` in the setup counts as in any other body (`[effect.decl]`): it may suspend when the release of an item may. For a `with` that encloses a `provide`, it counts at entry as well as at exit, because the items are released at entry when the setup fails inside that `with`.
- Suspension and `Immediate` checks on calls through lexically captured capabilities follow the ordinary rules for capability variables (`[effect.use]`, `[effect.decl]`); no capability-field special case is needed.

#### 8. Type parameters and function types in parameters

- Top-level `handler` and `dyn handler` declarations MAY declare type parameters (`dyn handler Memory[S](initial: S) -> State[S]`). Type parameters are limited to ordinary types (E4009) and MUST appear in the implemented effects or parameter types (E4013).
- Member implementations (static `handler` and `dyn handler`) cannot declare type parameters of their own (E1213) and MAY use the type parameters of their enclosing `handler` or `dyn handler`.
- **Function types in `dyn handler` parameters (`[type.fn]`)**: A function type written inside a parameter of a `dyn handler` (top-level or `effect` member declaration) treats omitted `fails` and `uses` clauses as **empty** (`fails {} uses {}`), as in `type`, `enum`, `error`, and `effect` declarations — no hidden set variables are introduced. This preserves E4009 (only built-in handlers have set type parameters, `[task.group]`) and keeps handlers such as `dyn handler TestServer(respond: fn(Request) -> Response) -> Server` usable inside operations and `release` without E3201, E4303, or E4007. A `dyn handler` that accepts a failing or effectful function writes `fails` and `uses` explicitly.

#### 9. `Tasks` enclosing `provide`

When a `Tasks` `with` inside a `dyn handler` body encloses a `provide`, the body of the group is the body of the outer `with` that opened the `dyn handler`. The rules of `[task.group]` apply to it as they are:

- A failure of a task (an error or a defect) unwinds that outer body from its next suspension point. Neither an `escape` nor an `Exit.attempt` inside the outer body receives it. It becomes the failure of the group `with`, and thus of the item that opened the `dyn handler`.
- The item ends with the failure also when the outer body ends with a value. This happens when the outer body reaches no suspension point after the task failed, and when the task fails after the outer body has ended: while the `release` inside the `provide` runs, or while the group is released (steps 4 and 5 of section 4).
- After a task has failed, the group is closed, and a `start` on it is a defect (`tasks were used after they closed`). When an operation of the `dyn handler` calls `start`, and the outer body calls that operation before its next suspension point, the defect is raised at that call. It does not hide the failure of the task: the item ends with that failure, and a defect that reaches the group is a note of it. An `Exit.attempt` around the call receives the defect, and the item ends with the failure of the task all the same, whether the outer body reaches another suspension point, where it unwinds, or ends with a value before that. When the failure of one task is not to stop the others and the outer body, the `dyn handler` uses `Task.Background`, on which a `start` is never a defect (`[task.background]`), or wraps the function of each task with `Exit.attempt`.
- The `release` inside the `provide` runs before the release of the group (steps 4 and 5 of section 4), so the tasks may still run, and it can wait for one with `join`. When that task has failed, or was interrupted because another task failed, the `join` returns no value and ends the `release` there (`[task.cause]`), so what is written after it does not run. What is written before it runs while the task may still be working. So what a task uses is opened in a `with` that encloses the `with` of the group. It is released after all the tasks have unwound, whether they failed or not:

  ```emel
  dyn handler AuditFile(path: String) -> Audit {
    with sink = FileSink(path), lines = Queue(capacity: 16) {
      with tasks = Tasks() {
        writer = tasks.start(|| drain(lines, sink))
        provide {
          fn record(line) { lines.offer(line) escape { QueueClosed -> () } }
          release {
            lines.close()
            writer.join()
          }
        }
      }
    }
  }
  ```

  `drain` writes what it takes from `lines` to `sink`, until `lines` is closed and empty. The `release` lets `writer` write the lines that are left. If `writer` has failed, the `join` ends the `release`, and `sink` is closed all the same.

### Typing rules

- **`requires`**:
  - For a static `handler`, `requires(H)` is as today: the union of the `R`s of all its operation and member bodies, minus the module's `External` (`[effect.external]`) and the capability of `self`. An effect in it other than a host effect or a host kind is reported as W4003 at its use, except in a `dyn handler` member, where it is E4301 (see the item on the `R` of an operation body below). In an existing `handler` with an `init` or `release`, W4003 is reported in its operations and its inner handlers, and not in its own `init` and `release`.
  - For a top-level `dyn handler`, `requires(H)` is the union of:
    - the `R` of the setup (defined in "Provide positions"), including the paths that reach no `provide`. It is the `R` of the body with each `provide` taken as an expression of type `Never` with empty `E` and `R`, so an effect that an enclosing `with` provides by name is not in it,
    - for every `provide`, the `R` of its `release` block (minus effects provided by name by `with` items enclosing that `provide`),
    - for every `provide`, the host effects and host kinds in the `R` of each operation and nested member body inside it (their `R` has nothing else, see the next item),
    minus:
    - the module's `External`,
    - the capability sets of the `dyn handler`'s parameters (recorded as `captures(H)` at each opening item, `[type.rules]`),
    - the capability of `self`,
    - the capabilities created by named `with` items enclosing that `provide`.
  - The `R` of an operation body inside `provide`, and of the setup, the operations and the `release` of a member implementation inside `provide`, MUST contain only host effects and host kinds, once the following are removed: the module's `External`, the capability of `self`, the capability sets of the parameters of the operation, of the member and of the `dyn handler`, the capabilities that the body captures, and, for the `release` of a `dyn handler` member, the effects that the `with` items of the member enclosing its `provide` provide by name. Anything else is E4301. The same holds for a `dyn handler` member implemented directly in a `handler`.
  - Requirements of nested static `handler` and `dyn handler` members (to any nesting depth) are collected into `requires(H)` of the outermost top-level `handler` or `dyn handler`, so replacing a provider never changes the caller's `R` (`[effect.decl]`).
- **`External` removal (`[effect.external]`)**: The `External` of module `M` is removed from the `R` of the bodies of top-level `handler`s and `dyn handler`s declared in `M` (including setup, `provide` operations, `release`, and nested static `handler` and `dyn handler` members), and is NOT removed from the types of anonymous functions and local `fn`s written inside them.
- **Errors `E`**:
  - For a `dyn handler` member declaration in an `effect`, or a bodyless `@intrinsic` top-level `dyn handler`, omitting `fails` declares `E = ∅`. The `E` of the setup of a member implementation (of its body with each `provide` taken as for `requires`) MUST be contained in the member's declared `fails` (E3201).
  - For a top-level `dyn handler` with a body, `fails` is optional:
    - When `fails` is omitted, the `E` of opening the `dyn handler` is inferred as the `E` of its setup. For `dyn handler H() -> Files { fail Closed() }` it is `Closed`.
    - When `fails Err` (including `fails {}`) is written, the `E` of the setup MUST be contained in `Err` (E3201), and the `E` of opening the `dyn handler` is `Err`.
    - When a top-level `pub dyn handler` with a body omits `fails` and its inferred `E` is non-empty, `W3003` (`[module.pub-signature]`, `[cmd.lint]`) is reported at its name, with an automatic quick fix that inserts `fails ...` (`[lsp.code-action]`). `W3203` (`[error.fails]`) also applies to the `E` of a `pub dyn handler`.
  - The `E` of `release` MUST be empty (E4007).
  - `provide` has no value type of its own and is checked by the provide-position rule.
- **Capability escape (`[effect.escape]`, E4405)**:
  - Capabilities created by a `with` inside a `dyn handler` that **encloses** a `provide` MAY be lexically captured by the operations, nested members, and `release` of that `provide` (the enclosing `with` outlives the outer `with` body).
  - Capabilities created by a `with` that closed **before** a `provide` cannot be captured (E4405).
  - Operation return types still cannot contain capability types or capability-bound types of other effects (E4406).

## Diagnostics

- E4018 (new, experimental `dyn-handler`): `provide` outside a `dyn handler` body or outside a provide position of it (`[effect.dyn-handler]`)
- E4019 (new, experimental `dyn-handler`): a provide position of a `dyn handler` body, other than an `if`, a `match`, a `with` or a block, which are checked inside, is neither `provide` nor of type `Never` (for a `loop` expression, help says to bind its value and write `provide` after it)
- E4020 (new, experimental `dyn-handler`): more than one `release` block in the same `provide { ... }` block
- W4003 (new, experimental `dyn-handler`): an operation of a `handler`, an inner handler of it (its `init`, an operation or its `release`), or a static member of it uses an effect by name, other than a host effect or a host kind; the help suggests making the top-level handler a `dyn handler` that binds the effect before its `provide`
- E4301: extended to an operation or a member body inside `provide` that uses an effect by name, other than a host effect or a host kind. The help names the top-level handler, because a member cannot bind the effect in its own setup:
  - in a top-level `dyn handler`, its members included: ``= help: bind it in `LoggedFiles` before its `provide`: `with x = Logger { provide { ... } }` ``
  - in a `dyn handler` member of a `handler`: ``= help: make `SystemFiles` a `dyn handler` and bind it before its `provide`: `with x = Logger { provide { ... } }` ``
  - for an effect that comes from a call of a function or from a handler that is opened, also ``= help: then provide it by name where it is needed: `with Logger by x { ... }` ``
- E1109: `dyn handler`, `provide`, or a static `handler` member written in a module that does not enable `dyn-handler`, with the experimental feature note and help
- E1101: an `init`, a `release`, or an inner handler with fields or with `:` in the implementation of a static `handler` member, and a `dyn handler` without a body outside the bundled sources (existing code)
- E1213: type parameters on the implementation of a static `handler` member or a `dyn handler` member (existing code)
- E2108: `self` in the setup of a `dyn handler` (existing code)
- E2202 (`[kw.annotation]`): a top-level `dyn handler` without a body is added to what `@intrinsic` can be attached to; on a `dyn handler` with a body or a `dyn handler` member it is E2202
- E4007: `release` inside `provide { ... }` can fail (existing code)
- E4011: extended for mismatch between static `handler` member and `dyn handler` member (`dyn handler` member parameter count mismatch uses E3101 and written type mismatch uses E3001, matching `fn` operations)
- E4016: `release` inside `provide { ... }` uses a capability of `Yield` (existing code)
- E4017: extended to `suspend` written on a top-level `dyn handler` or a `dyn handler` member implementation
- E4104 / E4108: parentheses on a static `handler` or static `handler` member (E4104); missing parentheses on a `dyn handler` or `dyn handler` member (E4104 when an argument is needed, E4108 otherwise)
- E4106: opening a `dyn handler` or static `handler` member outside `with`, `layer`, or the right of `by`
- E4407: a value of a capability-bound type constructed in the setup of a `dyn handler` (existing code)
- W3003 (`[module.pub-signature]`): extended to a top-level `pub dyn handler` with a body that omits `fails` when its inferred `E` is non-empty, with an automatic quick fix
- W3203 (`[error.fails]`): extended to the `E` of a `pub dyn handler`. For it and for a `dyn handler` member, which return no value, the help is only ``= help: turn it into a named error with `escape` ``
- Retired upon stabilization (after one minor version of deprecation warnings): E4005, E4006, E4014, E4015, and deprecation warnings then errors for `handler` with fields/`init`/`release`, parenthesis-form `handler` members in `effect`, and handler member expressions in `init`

## Compatibility

- Released first as the experimental feature `dyn-handler` (`[intro.experimental]`). While experimental, existing `handler` declarations (with fields, `init`, `release`, `Self(...)`, and inner handlers) and handler member expressions inside `init` keep working with the same behavior, even in modules that enable `dyn-handler`. The only new diagnostic on them is the warning W4003, in modules that enable `dyn-handler`.
- `dyn` is a contextual keyword only immediately before `handler`, and `release` is already a contextual keyword, so neither breaks existing identifiers. `provide` is reserved only in modules that enable `dyn-handler` while experimental, and becomes globally reserved on stabilization. Neither `dyn` nor `provide` is used as an identifier in any `.emel` file of `emela-lang/emela`.
- **By-name effects in operations and inner handlers**: The behavior of existing `handler` declarations does not change, in any phase. The new rule applies to a new form (`dyn handler`), so no program changes its meaning by enabling the feature.
  - While experimental: W4003 at each use in a `handler`, only in modules that enable `dyn-handler`, where the rewrite is available.
  - On stabilization: W4003 in all modules, for as long as the deprecated forms of `handler` are accepted.
  - When those forms are removed: the use is a compile error (E4301).
- How much code this concerns: on 2026-12-29, 8 of the 22 handlers with a body in the standard library (`TestConsole`, `TestClock` and the other `Test*` handlers, which record into `State`) and 58 of 119 handlers in 12 published libraries and applications use an effect other than a host effect by name in an operation. Of these, 8 and 24 are static `handler`s, which become `dyn handler`s and get parentheses at their opening sites; the others have fields, `init` or `release`, and are rewritten in any case. The other `handler`s of a static form are unaffected. W4003 also reports the `init` and `release` of an inner handler. That does not change the numbers: none of these 141 handlers is an inner handler that uses such an effect by name in its `init` or `release` only.
- On stabilization, existing `handler`s with fields/`init`/`release`, parenthesis-form `handler` members, and handler member expressions in `init` are deprecated with warnings for one minor version and removed in the next minor version, together with `[data.type]` field/update rules for handlers with fields, and `[trait.decl]` `Self(...)` handler values. The declarations of the built-in handlers and of the handler members of the built-in effects change to the dynamic form first ("Built-in `dyn handler`"). No program that uses them changes.
- Mechanical rewrites (LSP quick fix candidates):
  - `handler H(f: T): E { init(a) { S; Self(f: e) } release { R } fn op(...) { B } }` -> `dyn handler H(a) -> E { S; f = e; provide { fn op(...) { B[self.f := f] } release { R[self.f := f] } } }` (when `init` returns `Self(...)` across branches, bind the branch result or place `provide` in each branch; a fieldless `handler H: E { release { R } fn op(...) { B } }` without `init` rewrites to `dyn handler H() -> E { provide { fn op(...) { B } release { R } } }`).
  - `handler M(a): E` in `effect` and its inner handler -> `dyn handler M(a) -> E` and `dyn handler M(a) { ... }`. An effect that the inner handler uses by name, in its `init`, an operation or its `release`, is bound by the outer handler, as the item on an effect `X` used by name describes.
  - `r = E.M(a)` inside `init` -> `with r = E.M(a) { ... }` enclosing `provide`. Removing handler member expressions in `init` also eliminates the lifetime bugs emela#1071 and emela#946 structurally. The rewrite to a `with` applies when the handlers to open are fixed in the source, one `with` item for each.
  - An effect `X` that the operations or the inner handlers use by name -> `with x = X` around the setup and `provide` of the top-level handler, `x <- X` in the operations and the members removed, and `with X by x { ... }` around a call of a function that uses `X` by name and around a `with` that opens a handler that requires `X`. A static `handler` that does this becomes a `dyn handler` without parameters, so its opening sites change from `with H` to `with H()`. The parentheses are required from the start: `with H` is E4108.
  - If `generic-effects-by-capability` (emela-lang/spec#57) is adopted, an effect with type parameters cannot be bound by its name (`with s = State[Int]`), and the handler takes the capability as a parameter instead: `dyn handler TestConsole(out: use State[List[String]], err: use State[List[String]]) -> Console`. The `Test*` handlers of std then change once, to the arguments that emela-lang/spec#57 gives them, and are written as `dyn handler`s with the same parameters.
  - Other static `handler` declarations (no fields, `init`, or `release`, and no effect used by name in the operations or the inner handlers) require no change.
- **Handlers opened in `init` whose number is decided at run time** have no mechanical rewrite. Today an `init` can open them in an anonymous function and keep them in a field: `files = paths.map(|p| Files.Open(p))`, then `Self(files:)` with `files: List[use Reader]`. In a `dyn handler`, a handler member is opened only as an item of a `with`, `layer` or on the right of `by`, and the body of an anonymous function, a local `fn` or a `loop` is not a provide position, so a handler opened there is released before the `provide`. The rewrite is a `dyn handler` that opens itself, with one `with` for each handler to open:

  ```emel
  dyn handler Loaded(paths: List[String], files: List[use Reader]) -> Config {
    paths match {
      [] -> provide {
        fn text() { files.reverse().map(|f| f.read()).join(",") }
      }
      [p, ..rest] -> {
        with f = Files.Open(p) {
          with c = Loaded(rest, [f, ..files]) {
            provide { fn text by c.text }
          }
        }
      }
    }
  }
  ```

  All of them stay open until the `with` that opens `Loaded(paths, [])` ends, and are released in the reverse order of opening, after the `release` of the innermost `provide`, as today. If opening one of them fails, the ones already open are released. The costs are a parameter for the handlers opened so far, and a delegation of every operation at each level. A form that opens such handlers directly is the subject of emela-lang/spec#11 and is not part of this proposal.
- If adopted, this proposal replaces `init-provide` (emela-lang/spec#36) and `handler-implicit-init` (emela-lang/spec#38).

## Implementation

- **No general continuations required**: Because every `provide` is in a provide position, a `dyn handler` body lowers to `acquire(args) -> (handler_instance, finish)`. Inner `with` items enclosing `provide` are opened in `acquire` and released in `finish`, after the `provide`'s `release` block. The same lowering works on the JS, WASM, and native targets.
- **Lambda lifting of `provide`**: Each `provide { ... }` is lambda-lifted at compile time into an anonymous handler (vtable + captured-environment record). Its run-time representation matches existing handler instances. Multiple `provide`s across branches return distinct vtables; nested `dyn handler` and static `handler` members inherit needed bindings from outer environments.
- **Operations need no evidence from the caller**: Every capability that an operation inside `provide` uses is in its captured environment, so `emela-core`'s `Callee::Op` keeps passing none. A static `handler` keeps capturing the evidence at `with` until the by-name uses in its operations become an error; from then on it captures no environment (`[target.impl-hint]`).
- **Crates to change**:
  - `emela-syntax`, `emela-fmt`: `dyn handler`, `provide { ... }`, `release { ... }` inside `provide`, static `handler` members, and formatting (`[fmt.decl]`, `[fmt.block]`).
  - `emela-resolve`: top-level and member `dyn handler` and static `handler` member resolution, lexical capture inside `provide`, `self` scoping.
  - `emela-types`: provide-position checking, nested `requires` collection, E4405 exception for `with`s enclosing `provide`, E4407 restricted to handler bodies / `provide`, optional top-level `fails` and W3003/W3203, the closed `R` of operations inside `provide` (E4301), `[type.fn]` empty-by-default function types in `dyn handler` parameters, `E`, `requires` and E4303 across the whole setup (paths without `provide` included) and the `release` blocks, W4003 on `handler`, and removing handler-field special cases.
  - `emela-core` and codegen backends (JS, WASM, native): lambda lifting of `provide`, `acquire` / `finish` lowering.
  - `emela-driver`, `emela-ide`: new diagnostics, hover (`[lsp.hover]`), completion (`[lsp.completion]`), and quick fixes (`[lsp.code-action]`).

## Alternatives

- **Adopting `init-provide` (emela-lang/spec#36) as-is**: Solves wrapping the `with` body, but keeps handler fields, `Self(...)`, `handler-implicit-init` (emela-lang/spec#38), capability-field special rules, the restriction against nested resources accessing outer state, rigid single-declaration inner handlers, mixed stateless/stateful `handler` syntax, and implicit by-name capture at `provide`.
- **Including `Outcome` (`release(outcome)`) and failable cleanup in this proposal**: Widens the scope with `Std.Scope.Outcome` and error-merging tables. Keeping `release` argumentless and infallible (E4007) keeps this proposal focused; both `release(outcome)` and failable cleanup can be added backwards-compatibly in follow-up proposals.
- **Splitting multi-effect `provide` into separate blocks (`provide E1 { ... } + E2 { ... }`) or repeating effect names (`provide E { ... }`)**: The implemented effects are fixed by the enclosing `dyn handler` declaration, so repeating them is redundant (just as `fn` operation implementations do not repeat signatures). A single `provide { ... }` block matches `handler H: E1 + E2 { ... }`, keeps `release` contextual inside the block, and avoids effect-list mismatch errors.
- **Using `:` instead of `->` on `dyn handler`**: Static `handler H: E` declares a static satisfaction with no parameters or errors, whereas `dyn handler H(params) -> E [fails ...]` takes parameters, executes setup code, and may fail. Using `->` makes the static/dynamic distinction immediate and matches `fn`.
- **Making omitted `fails` on top-level `dyn handler` force `E = ∅` (as on `fn ... -> T`), or forbidding `fails` on top-level `dyn handler` altogether**: Unlike `fn`, a `dyn handler` cannot omit `-> E` to opt into inference. Forcing `E = ∅` adds friction to private helper `dyn handler`s, while forbidding `fails` prevents pinning the public error signature in source. Making `fails` optional with inference and reporting W3003 (with automatic quick fix) on `pub dyn handler` balances both and simplifies mechanical migration from `init`.
- **Treating omitted `fails`/`uses` in function types inside `dyn handler` parameters as hidden set variables (as on `fn` parameters)**: Would introduce hidden set type parameters on user handlers in tension with E4009, and calling such a function inside `provide` operations or `release` would immediately trigger E3201, E4303, or E4007 unless `fails {} uses {}` were written every time. Treating them as empty (matching declarations and current handler fields) is sound, matches existing `TestServer`/`TestCommand` patterns, and can be relaxed later without breaking code.
- **Naming the two forms `capability` and `resource`**: Collides with Emela's established term "capability" for values of type `use E` (`[glossary]`, `[effect.use]`), and labels pure configuration handlers such as `FixedClock(at:)` as resources. `handler` / `dyn handler` preserves every stateless `handler` declaration unchanged and gives a clean 2x2 symmetry with static and dynamic `effect` members.
- **Returning first-class uninitialized resource values (`alloc { ... }` as an expression)**: Reintroduces an uninitialized-handler type, leak rules when dropped without `with`, and a mismatch with `escape` on the creating expression (`handler-member`, Alternatives).
- **Resolving by-name effects in operations at the call site**: Matches `fn`, but the declaration of an operation cannot tell the caller what to provide, so the check has to be made at the opening `with` while the provider is chosen at the call. A capability of a private `with` item can then reach an operation whose effect nobody provides (the counterexample in the review of emela-lang/spec#111). It also changes existing programs without a diagnostic: `TestConsole` would write into a `State[List[String]]` that the code under test opens for itself, and a handler that wraps the outer provider of its own effect would call itself.
- **Letting an enclosing `with` provide its effects to the operations by name**: Sound as well, and needs no names. It keeps the implicit capture described in Motivation 5: the same `log <- Logger` would be captured when a `with` that encloses `provide` provides `Logger`, and resolved at the call otherwise.
- **A `uses` clause on operations in an `effect`**: Would let an operation use an effect of its caller by name, since each call would add it to its `R`. It does not replace the binding before `provide`: `Console` cannot declare the `State` that only `TestConsole` needs, because every user of `Console` would have to provide it. It can be added later without breaking code, because it only accepts more programs. Left to a separate proposal.
- **Accepting `with H` for a `dyn handler` without parameters for a while**: Needs no second declaration of the same name; the compiler could open it as `H()` with a warning, as W4101 did. Not done, because the `Test*` handlers, the most widely used of the handlers concerned, get arguments with emela-lang/spec#57 in any case, and the quick fix of E4108 inserts the parentheses.
- **Making by-name effects in the operations of existing `handler`s an error at once**: Breaks about half of the handlers of published code in one release. Keeping the behavior with a warning lets each handler be rewritten separately.
- **Whole-member delegation (`handler Clock by SystemClock`)**: Left to a separate proposal, matching `fn-delegation-by`, which kept delegation at the operation level first.
- **Only allowing inner handlers to read outer `self`**: Addresses multi-level nesting only, leaving fields, `Self(...)`, branching, and `init-provide` / `handler-implicit-init` unsolved.

## Prior art

- **Lexically scoped resource management (bracket / acquire-release)**: Acquiring resources in a block and lexically capturing their handles inside both operations and cleanup, tied to the scope's lifetime (Effect-TS `Scope` / `acquireRelease`, Koka `finally`). Unlike first-class resource values, restricting `dyn handler` to `with` items and requiring `provide` in provide positions prevents both dropped-resource leaks and catching body errors in setup `escape` blocks statically.
- **Lexically closed anonymous handlers**: Constructing an operation table inline inside an initialization block instead of packing local state into fields of a named record type. Lambda lifting each `provide` to a static vtable plus captured environment preserves Emela's lightweight run-time representation.
- **Generator-based context managers**: Python's `contextlib.contextmanager` suspends once at `yield` to run the body and resumes for cleanup, checking zero/multiple yields at run time and letting `try` around `yield` suppress body exceptions. Syntactic provide positions enforce exactly one `provide` and exclude `escape` targets at compile time.

## Open questions

## Decision

Approved by Allianaab2m.
