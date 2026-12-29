---
title: "Dynamic handlers (`dyn handler` and `provide`)"
authors: [somnicattus]
status: draft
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
  - target.impl-hint
  - grammar.decl
  - grammar.expr
  - fmt.decl
  - fmt.block
  - lsp.hover
  - lsp.completion
  - lsp.code-action
  - diag.list
requires: []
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
  - remove-labels
  - experimental-features
  - ensure
---

# Dynamic handlers (`dyn handler` and `provide`)

## Summary

- Split effect providers into two symmetric forms, available both at the top level and as members of an `effect`:
  - **Static `handler`**: has no parameters, fields, `init`, or `release`, and is opened without parentheses in `with`, `layer`, and on the right of `by`.
  - **Dynamic `dyn handler`**: takes parameters (even when empty), runs setup code, may have a `release`, and is opened with parentheses (`dyn handler H(params) -> E [fails ...]`).
- Every *provide position* of a `dyn handler` body ends with `provide { ... }` (containing the operations, member implementations, and an optional `release { ... }` block) or an expression of type `Never`. The body of the `with` runs at the `provide`, followed by the `release` block and then the releases of the inner `with` expressions that enclose the `provide`. `release` keeps empty `E` (E4007); receiving an `Outcome` and allowing `release` to fail are left to separate proposals.
- Operations, nested members, and `release` inside `provide { ... }` lexically capture the parameters, local bindings, and capabilities from enclosing `with` expressions. Operations resolve effects used by name at the call site rather than at the opening `with`, eliminating implicit capture while keeping `requires(H)` satisfied at the `with`.
- Introduced as the experimental feature `dyn-handler` (`[intro.experimental]`). Once stable, handler fields, `init`, `release` on `handler`, `Self(...)`, handler value types, parenthesis-form `handler` members, and handler member expressions inside `init` are deprecated and then removed, replacing `init-provide` (emela-lang/spec#36) and `handler-implicit-init` (emela-lang/spec#38).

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
5. **By-name effect resolution in operations is an exception to `[effect.use]`**: Operations currently capture the opening `with`'s handlers implicitly, unlike functions and effect aliases, which resolve by name at the call site. Moving that implicit capture to `provide` (emela-lang/spec#36) deepens the exception. With lexical capture of named `with` items and `X by S` (`[effect.label]`), hiding a dependency is explicit and needs no implicit capture.

Inverting the nesting — placing `provide { ... }` inside a `dyn handler` setup block — removes fields, `init`, `Self(...)`, handler value types, and inner handler declarations in one stroke while making multi-level nesting, branching, and state encapsulation fall out of ordinary lexical scoping.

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

# Wrapping a capability with by-delegation (no fields, no self.inner)
dyn handler LoggingRepo(inner: use Repo) -> Repo {
  provide {
    fn query by inner.query
    fn execute by inner.execute
    fn get(id) {
      log <- Logger
      log.info("get #{id}")
      inner.get(id)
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

Built-in containers (`State`, `Queue`, `Semaphore`, `Tasks`) keep their existing names (the same name as their effect, distinguished by parentheses in `[module.resolution]`) and are declared as `@intrinsic` top-level `dyn handler`s without a body:

```emel
@intrinsic
pub dyn handler State[S](initial: S) -> State[S]
```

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

supply            = type_ref [ "." type_name ] [ "[" type { "," type } "]" ] [ "(" [ args ] ")" ]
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

- **Static `handler`** (top-level and `effect` member): has no parameters, fields, `init`, or `release`. It MUST be written without parentheses in `with`, `layer`, and on the right of `by` (`with SystemFiles`, `with Platform.Clock`, `with ro = sb.ReadOnly`; E4104 with parentheses).
  - A static `handler` member declaration in an `effect` (`handler ReadOnly: ReadFiles`) has no `suspend`, no parameters, and no `fails`; opening it neither suspends nor fails.
  - Its implementation omits `: E` (`handler ReadOnly { ... }`), inheriting its implemented effects from the `effect` declaration.
  - When a module and an effect of the same name are both in scope, `X.M` follows the existing rule of `[module.resolution]`: it names the member `M` of the effect if it has one, and otherwise the definition `M` of the module.
  - Static `handler` members can be listed without parentheses in a `layer` (`Platform.Clock`, `p.Clock`, `[effect.layer]`), are inherited by labels (`L.ReadOnly`, `[effect.label]`), can be bound with a name (`with ro = sb.ReadOnly`, NOT E4105 because it opens a member providing `effects(M)`), and cannot be opened through an effect alias (`sb <- Sandbox; sb.ReadOnly` is E4404, `[effect.use]`).
- **Dynamic `dyn handler`** (top-level and `effect` member): has a parameter list (empty `()` when taking no parameters) and a body. It MUST be written with parentheses in `with`, `layer`, and on the right of `by` (`with NodeServer(port: 8080)`, `with InMemoryFiles()`, `with f = Files.Open("a.txt")`, `with f = fs.Open("a.txt")`; E4104 / E4108 without parentheses).
  - `suspend` MAY appear only on a `dyn handler` member declaration inside an `effect`, never on a top-level `dyn handler` or an implementation (E4017).
  - A `dyn handler` member implementation (`dyn handler Open(path) { ... }`) inherits its parameter types, implemented effects, and `fails` from the `effect` declaration. Its parameters are patterns (`pat_param`), as for `fn` operation implementations: the number of parameters MUST match (E3101), any written parameter type MUST match the declared type (E3001), and named argument labels at opening sites are the parameter names of the `effect` declaration.
  - Implementing a static `handler` member as a `dyn handler`, or a `dyn handler` member as a static `handler`, is a compile error (E4011).
- Neither a `dyn handler` (top-level or member) nor a static `handler` member can be called as an ordinary expression (E4106); they are opened only as items of `with`, `layer`, or on the right of `by`.
- Handler fields, `Self(...)` constructors, and nominal handler value types (`self: PostgresUsers`, `[lsp.hover]`) are abolished under `dyn-handler` (deprecated and removed once stable). `[module.resolution]` removes "handlers with fields" from `Constructors`, `[data.type]` removes them from field access and `..` record update, and `[trait.decl]` removes `Self(...)` as a handler constructor value.

#### 2. Provide positions

The *provide positions* of a `dyn handler` body are:

- the last expression of the body,
- the last expression of each branch of an `if` or a `match` in a provide position,
- the last expression of the body of a `with` in a provide position,
- the last expression of the rest and of the `instead` block of an `ensure` statement whose block is in a provide position (`[fn.ensure]`),
- the last expression of a block expression in a provide position.

Every provide position MUST be a `provide` expression or an expression of type `Never` (`fail`, `panic`, a call returning `Never`, or a non-breaking `loop`). A `provide` anywhere else is a compile error (E4018), and a provide position that is neither `provide` nor of type `Never` is a compile error (E4019). In particular, the target and arms of an `escape`, the right-hand side of `&&` and `||`, the bodies of anonymous functions, local `fn`s, and `loop` expressions, and the bodies of `fn` operations, `release` blocks, and static `handler` members inside a `provide` are NOT provide positions. The body of a nested `dyn handler` member inside a `provide` starts its own provide positions for that inner `dyn handler`.

As a result, on every normal path through a `dyn handler` body, exactly one `provide` runs. On any path ending with an error, defect, or interruption before reaching a `provide`, neither `provide` nor its `release` runs. Excluding the target of `escape` ensures that a `dyn handler` cannot catch errors raised by the body of the enclosing `with`.

#### 3. `provide { ... }`, `self`, capability-bound types, and `by` delegation

- `provide { ... }` implements the effects declared after `->` of the enclosing `dyn handler` (or the `effect`'s `dyn handler` member declaration); the effect names are not repeated at `provide`. Listing the same effect twice or two effects with an operation or member of the same name remains E4012.
- Inside `provide { ... }`, every operation and member of those effects MUST be implemented exactly once (E4001, E4002, E2102). At most one `release { ... }` block MAY appear inside `provide { ... }` (more than one is E4020).
- Operations, nested members, and `release` inside `provide { ... }` lexically capture parameters, local bindings, capabilities created by `with` items enclosing the `provide`, and outer `dyn handler` bindings.
- Different branches of `if` or `match` MAY end in different `provide { ... }` expressions, selecting different implementations and `release` blocks at run time.
- **`self`**: `self` is in scope only inside handler bodies — the operation bodies of a static `handler`, and the operation bodies and `release` block inside a `provide { ... }` of a `dyn handler`. Its type is the capability type `use E1 + ... + En` directly (there is no nominal handler value type and no handler field access; `self.x` is an operation lookup, or E4401). Writing `self` in the setup part of a `dyn handler` (before `provide`) is E2108. Inside a nested member (`handler M { ... }` or `dyn handler M(a) { ... }`), the outer `self` is not in scope: setup of an inner `dyn handler` has no `self` (E2108), and inside an inner `handler M` or inner `provide { ... }`, `self` refers to the inner handler's capability. Outer state is reached by lexical capture of outer bindings.
- **Capability-bound types (E4407, `[type.rules]`)**: A value of a capability-bound type of `E` (`type EnemyId uses Engine`) can be constructed only inside an operation body of a static `handler` implementing `E`, or inside a `provide { ... }` (its operation bodies, its `release` block, and anonymous functions inside them) of a `dyn handler` implementing `E`. Constructing one in the setup before `provide` is E4407, because `self` does not exist yet before `provide`.
- **`fn name by e` delegation (`[effect.handler]`, `fn-delegation-by`)**: With handler fields removed, no special rule is needed for reading capability fields or value fields through `self` in `by e`. `fn query by inner.query` and `fn find by conn.find_user` follow the ordinary rules for capability operations and method references on lexically captured bindings, and `fn op by self.other_op` is an ordinary capability operation on `self`.

#### 4. Running a `with` item

`with x = H(a) { body }` (and unnamed `with H(a) { body }`, `E.M(a)`, `c.M(a)`, and `X by H(a)` / `X by E.M(a)` / `X by c.M(a)`) runs in this order:

1. Evaluate the arguments `a` outside the `with`.
2. Run the body of the `dyn handler` until it reaches a `provide`. At that point, all inner `with` items enclosing the `provide` have been initialized.
3. Run the body of the `with` (`body`).
4. Run the `release` block inside that `provide`, if any.
5. Release the inner `with` items that enclose the `provide`, from the inside out (`[dyn.with]`).
6. The result of `body` (a value, an error, a defect, or an interruption) is the result of the `with`, unless step 4 or 5 ends with a defect (`[dyn.defect]`).

In a `with` of several items, the `body` of an item in steps 3 to 6 is the remaining items initialized after it together with the `with` body.

#### 5. `release`

- A `provide { ... }` block MAY contain at most one `release { ... }` block (E4020).
- The `E` of `release` MUST be empty (E4007): cleanup that can fail handles errors with `escape` or turns them into defects with `panic`.
- `release` MAY suspend, is not interrupted (`[task.interrupt]`), runs under the conditions of `[dyn.with]`, discards its value, and MUST NOT use a capability of `Yield` (E4016).
- Defects in `release` follow `[dyn.defect]` unchanged.
- Receiving `Outcome` (`release(outcome)`) and relaxing E4007 to allow failable cleanup are left to separate future proposals.

#### 6. By-name effect resolution in operations

- Effects used by name inside operation bodies (of static `handler`s and inside `provide { ... }`) and member bodies are resolved at the **call site** to the innermost provider of that effect at the time of the call, matching ordinary `fn`s and effect aliases (`[effect.use]`).
- `requires(H)` is still satisfied at the `with` that opens the handler (`[type.rules]`). Because capabilities cannot leave the `with` that created them (`[effect.escape]`), a provider for every required effect is statically guaranteed to exist at every call site.
- An unnamed `with` inside a `dyn handler` that encloses `provide` (for example `with Retry3 { provide { ... } }`) provides its effects by name to the setup code and to `release`, NOT to the operation bodies inside `provide` — the same rule as a local `fn` inside a `with` (`[effect.with]`). To fix or hide a dependency for operations, bind it with a named `with` item (`with retry = Retry3 { provide { ... } }`) and capture it lexically; when calling a function that expects that effect by name, supply the captured capability with `with RetryPolicy by retry { ... }` (`[effect.label]`).
- As a result, a static `handler` captures no runtime environment at `with`.
- **Warning on self-effect use by name (W4003)**: Using an effect `E` implemented by the handler itself by name inside an operation or member body is NOT an error, because it works validly when the handler is bound to a name without providing `E` by name (`with p = Prefixed`), when plugged into a different label (`with SystemConsole, AuditLog by Prefixed`), or when an inner `with` overrides `E`. However, providing it as `E` by name (directly with `with Prefixed`, or indirectly via `with Console by p`) causes unintended self-recursion. The compiler therefore emits warning W4003 at the declaration where the operation or member uses `E` by name, with a help pointing to passing the wrapped provider as a `use` parameter of a `dyn handler`, or using a label, when wrapping is intended. (If `bind-by-name-provider`, emela-lang/spec#37, is adopted, a `dyn handler` will also be able to capture the outer by-name provider directly before `provide` via `with inner = Console { provide { ... } }` without changing the caller's wiring.)

#### 7. Suspension (`suspend`) and `Immediate`

- For a `dyn handler` member declared without `suspend` in an `effect`, every path to a `provide` and every `release` block inside its `provide`s MUST satisfy the non-suspending condition of `fn` operations (E4303, `[effect.decl]`). An `effect` with a `suspend dyn handler` member is not `Immediate` (`[type.effect-bound]`).
- Opening a static `handler` member does not suspend.
- Opening a top-level `dyn handler` may suspend at entry if any path to a `provide` fails the non-suspending condition, and at exit if any `release` block inside its `provide`s fails it (matching top-level `handler` `init` and `release` in `[effect.decl]`).
- Suspension and `Immediate` checks on calls through lexically captured capabilities follow the ordinary rules for capability variables (`[effect.use]`, `[effect.decl]`); no capability-field special case is needed.

#### 8. Type parameters and function types in parameters

- Top-level `handler` and `dyn handler` declarations MAY declare type parameters (`dyn handler Memory[S](initial: S) -> State[S]`). Type parameters are limited to ordinary types (E4009) and MUST appear in the implemented effects or parameter types (E4013).
- Member implementations (static `handler` and `dyn handler`) cannot declare type parameters of their own (E1213) and MAY use the type parameters of their enclosing `handler` or `dyn handler`.
- **Function types in `dyn handler` parameters (`[type.fn]`)**: A function type written inside a parameter of a `dyn handler` (top-level or `effect` member declaration) treats omitted `fails` and `uses` clauses as **empty** (`fails {} uses {}`), as in `type`, `enum`, `error`, and `effect` declarations — no hidden set variables are introduced. This preserves E4009 (only built-in handlers have set type parameters, `[task.group]`) and keeps handlers such as `dyn handler TestServer(respond: fn(Request) -> Response) -> Server` usable inside operations and `release` without E3201, E4303, or E4007. A `dyn handler` that accepts a failing or effectful function writes `fails` and `uses` explicitly.

#### 9. `Tasks` enclosing `provide`

When a `Tasks` `with` inside a `dyn handler` body encloses a `provide`, the body of the group is the body of the outer `with` that opened the `dyn handler`. A failure of a task interrupts that outer body without being caught by an `escape` inside it, and becomes the failure of the group `with` and thus of the item that opened the `dyn handler`.

### Typing rules

- **`requires`**:
  - For a static `handler`, `requires(H)` is the union of the `R`s of all its operation and member bodies, minus the module's `External` (`[effect.external]`) and the capability of `self`.
  - For a top-level `dyn handler`, `requires(H)` is the union, over all its `provide`s, of:
    - the `R` of the setup up to each `provide` (minus effects provided by name by `with` items enclosing that expression),
    - the `R` of each `release` block (minus effects provided by name by `with` items enclosing that `provide`),
    - the `R` of each operation and nested member body inside `provide`,
    minus:
    - the module's `External`,
    - the capability sets of the `dyn handler`'s parameters (recorded as `captures(H)` at each opening item, `[type.rules]`),
    - the capability of `self`,
    - the capabilities created by named `with` items enclosing that `provide`.
  - Requirements of nested static `handler` and `dyn handler` members (to any nesting depth) are collected into `requires(H)` of the outermost top-level `handler` or `dyn handler`, so replacing a provider never changes the caller's `R` (`[effect.decl]`).
- **`External` removal (`[effect.external]`)**: The `External` of module `M` is removed from the `R` of the bodies of top-level `handler`s and `dyn handler`s declared in `M` (including setup, `provide` operations, `release`, and nested static `handler` and `dyn handler` members), and is NOT removed from the types of anonymous functions and local `fn`s written inside them.
- **Errors `E`**:
  - For a `dyn handler` member declaration in an `effect`, or a bodyless `@intrinsic` top-level `dyn handler`, omitting `fails` declares `E = ∅`. The union of the `E`s up to every `provide` of a member implementation MUST be contained in the member's declared `fails` (E3201).
  - For a top-level `dyn handler` with a body, `fails` is optional:
    - When `fails` is omitted, the `E` of opening the `dyn handler` is inferred as the union of the `E`s up to every `provide`.
    - When `fails Err` (including `fails {}`) is written, the union of the `E`s up to every `provide` MUST be contained in `Err` (E3201), and the `E` of opening the `dyn handler` is `Err`.
    - When a top-level `pub dyn handler` with a body omits `fails` and its inferred `E` is non-empty, `W3003` (`[module.pub-signature]`, `[cmd.lint]`) is reported at its name, with an automatic quick fix that inserts `fails ...` (`[lsp.code-action]`). `W3203` (`[error.fails]`) also applies to the `E` of a `pub dyn handler`.
  - The `E` of `release` MUST be empty (E4007).
  - `provide` has no value type of its own and is checked by the provide-position rule.
- **Capability escape (`[effect.escape]`, E4405)**:
  - Capabilities created by a `with` inside a `dyn handler` that **encloses** a `provide` MAY be lexically captured by the operations, nested members, and `release` of that `provide` (the enclosing `with` outlives the outer `with` body).
  - Capabilities created by a `with` that closed **before** a `provide` cannot be captured (E4405).
  - Operation return types still cannot contain capability types or capability-bound types of other effects (E4406).

## Diagnostics

- E4018 (new, experimental `dyn-handler`): `provide` outside a `dyn handler` body or outside a provide position of it (`[effect.dyn-handler]`)
- E4019 (new, experimental `dyn-handler`): a provide position of a `dyn handler` body is neither `provide` nor of type `Never` (for a `loop` expression, help says to bind its value and write `provide` after it)
- E4020 (new, experimental `dyn-handler`): more than one `release` block in the same `provide { ... }` block
- W4003 (new, experimental `dyn-handler`): an operation or member body of a handler (or `provide`) uses an effect provided by the handler itself by name; help suggests passing the wrapped provider as a `use` parameter of a `dyn handler`, or using a label, when wrapping is intended
- E1109: `dyn handler`, `provide`, or a static `handler` member written in a module that does not enable `dyn-handler`, with the experimental feature note and help
- E4007: `release` inside `provide { ... }` can fail (existing code)
- E4011: extended for mismatch between static `handler` member and `dyn handler` member (`dyn handler` member parameter count mismatch uses E3101 and written type mismatch uses E3001, matching `fn` operations)
- E4016: `release` inside `provide { ... }` uses a capability of `Yield` (existing code)
- E4017: extended to `suspend` written on a top-level `dyn handler` or a `dyn handler` member implementation
- E4104 / E4108: parentheses on a static `handler` or static `handler` member (E4104); missing parentheses on a `dyn handler` or `dyn handler` member (E4104 / E4108)
- E4106: opening a `dyn handler` or static `handler` member outside `with`, `layer`, or the right of `by`
- W3003 (`[module.pub-signature]`): extended to a top-level `pub dyn handler` with a body that omits `fails` when its inferred `E` is non-empty, with an automatic quick fix
- W3203 (`[error.fails]`): extended to the `E` of a `pub dyn handler`
- Retired upon stabilization (after one minor version of deprecation warnings): E4005, E4006, E4014, E4015, and deprecation warnings then errors for `handler` with fields/`init`/`release`, parenthesis-form `handler` members in `effect`, and handler member expressions in `init`

## Compatibility

- Released first as the experimental feature `dyn-handler` (`[intro.experimental]`). While experimental, existing `handler` declarations (with fields, `init`, `release`, `Self(...)`, and inner handlers) and handler member expressions inside `init` keep working without warnings, even in modules that enable `dyn-handler`.
- `dyn` is a contextual keyword only immediately before `handler`, and `release` is already a contextual keyword, so neither breaks existing identifiers. `provide` is reserved only in modules that enable `dyn-handler` while experimental, and becomes globally reserved on stabilization. Neither `dyn` nor `provide` is used as an identifier in any `.emel` file of `emela-lang/emela`.
- **Call-site resolution of by-name effects in operations**: Changing operation bodies from `with`-site capture to call-site resolution changes the behavior of programs where an inner `with` overrides a handler's requirement (`with NameA { with Greet { with NameB { g.greet() } } }` evaluates to `"B"` instead of `"A"`). While experimental, call-site resolution applies only to handlers declared in modules that enable `dyn-handler`; modules that do not enable it are unaffected. On stabilization (a minor release), it applies to all handlers. Existing self-wrapping handlers (such as `Prefixed: Console`) are caught by W4003 at their declaration and rewritten as `dyn handler`s that take the wrapped capability as a `use` parameter (or with a label, or via `with inner = Console` once `bind-by-name-provider`, emela-lang/spec#37, is adopted).
- On stabilization, existing `handler`s with fields/`init`/`release`, parenthesis-form `handler` members, and handler member expressions in `init` are deprecated with warnings for one minor version and removed in the next minor version, together with `[data.type]` field/update rules for handlers with fields, `[trait.decl]` `Self(...)` handler values, and nominal handler value types (`[lsp.hover]`).
- Mechanical rewrites (LSP quick fix candidates):
  - `handler H(f: T): E { init(a) { S; Self(f: e) } release { R } fn op(...) { B } }` -> `dyn handler H(a) -> E { S; f = e; provide { fn op(...) { B[self.f := f] } release { R[self.f := f] } } }` (when `init` returns `Self(...)` across branches, bind the branch result or place `provide` in each branch; a fieldless `handler H: E { release { R } fn op(...) { B } }` without `init` rewrites to `dyn handler H() -> E { provide { fn op(...) { B } release { R } } }`).
  - `handler M(a): E` in `effect` and its inner handler -> `dyn handler M(a) -> E` and `dyn handler M(a) { ... }`.
  - `r = E.M(a)` inside `init` -> `with r = E.M(a) { ... }` enclosing `provide`. Removing handler member expressions in `init` also eliminates the lifetime bugs emela#1071 and emela#946 structurally.
  - Stateless `handler` declarations (no fields, `init`, or `release`) require no change.
- If adopted, this proposal replaces `init-provide` (emela-lang/spec#36) and `handler-implicit-init` (emela-lang/spec#38).

## Implementation

- **No general continuations required**: Because every `provide` is in a provide position, a `dyn handler` body lowers to `acquire(args) -> (handler_instance, finish)`. Inner `with` items enclosing `provide` are opened in `acquire` and released in `finish`, after the `provide`'s `release` block. The same lowering works on the JS, WASM, and native targets.
- **Lambda lifting of `provide`**: Each `provide { ... }` is lambda-lifted at compile time into an anonymous handler (vtable + captured-environment record). Its run-time representation matches existing handler instances. Multiple `provide`s across branches return distinct vtables; nested `dyn handler` and static `handler` members inherit needed bindings from outer environments.
- **Call-site resolution (`Callee::Op`)**: Operation calls pass the caller's evidence table to operation bodies (`emela-core`'s `Callee::Op` currently passes none because effects were fixed at `with`). Static `handler`s then capture no environment at `with` (`[target.impl-hint]`).
- **Crates to change**:
  - `emela-syntax`, `emela-fmt`: `dyn handler`, `provide { ... }`, `release { ... }` inside `provide`, static `handler` members, and formatting (`[fmt.decl]`, `[fmt.block]`).
  - `emela-resolve`: top-level and member `dyn handler` and static `handler` member resolution, lexical capture inside `provide`, `self` scoping.
  - `emela-types`: provide-position checking, nested `requires` collection, E4405 exception for `with`s enclosing `provide`, E4407 restricted to handler bodies / `provide`, optional top-level `fails` and W3003/W3203, `[type.fn]` empty-by-default function types in `dyn handler` parameters, E4303 across all `provide` paths and `release` blocks, W4003 self-effect warning, and removing handler-field special cases.
  - `emela-core` and codegen backends (JS, WASM, native): lambda lifting of `provide`, `acquire` / `finish` lowering, passing the caller's evidence table on `Callee::Op`.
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
- **Emitting W4003 only on unnamed `with` items instead of declarations**: With `X by c` (`[effect.label]`), a capability bound by `with p = Prefixed` can be passed to another function and served by name via `with Console by p`, where the opening site no longer knows statically that `p` came from `Prefixed`. Warning at the declaration catches both direct and indirect re-provision.
- **Whole-member delegation (`handler Clock by SystemClock`)**: Left to a separate proposal, matching `fn-delegation-by`, which kept delegation at the operation level first.
- **Only allowing inner handlers to read outer `self`**: Addresses multi-level nesting only, leaving fields, `Self(...)`, branching, and `init-provide` / `handler-implicit-init` unsolved.

## Prior art

- **Lexically scoped resource management (bracket / acquire-release)**: Acquiring resources in a block and lexically capturing their handles inside both operations and cleanup, tied to the scope's lifetime (Effect-TS `Scope` / `acquireRelease`, Koka `finally`). Unlike first-class resource values, restricting `dyn handler` to `with` items and requiring `provide` in provide positions prevents both dropped-resource leaks and catching body errors in setup `escape` blocks statically.
- **Lexically closed anonymous handlers**: Constructing an operation table inline inside an initialization block instead of packing local state into fields of a named record type. Lambda lifting each `provide` to a static vtable plus captured environment preserves Emela's lightweight run-time representation.
- **Generator-based context managers**: Python's `contextlib.contextmanager` suspends once at `yield` to run the body and resumes for cleanup, checking zero/multiple yields at run time and letting `try` around `yield` suppress body exceptions. Syntactic provide positions enforce exactly one `provide` and exclude `escape` targets at compile time.

## Open questions

## Decision
