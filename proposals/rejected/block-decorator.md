---
title: "Block decorator `do` expressions"
authors: [somnicattus]
status: rejected
issue:
touches: [intro.experimental, kw.reserved, kw.future, grammar.expr, fn.do (new), fn.pipe, fn.loop, dyn.order, fmt.block, lsp.completion, diag.list]
requires: []
related: [ensure, loop-expression, future-reserved-words, closure-syntax, option-error-operators]
pr: 40
decided: 2026-12-30
---

# Block decorator `do` expressions

## Summary

A prefix `do` expression `do callee lambda_params body` desugars right-associatively into calling `callee` with `lambda_params body` appended as its last positional argument, giving stacked higher-order wrappers a flat outside-to-inside form alongside `[fn.pipe]` (`|>`). Requiring explicit `lambda_params` (`||` or `|params|`) keeps closure boundaries visible, restricting `body` to another `do_expr` or a `block` keeps every chain closed by `}`, and placing `do_expr` in `primary` lets postfix `|>`, `match`, `escape`, `!`, and `?` attach directly to the outermost result. It lands as the experimental feature `block-decorator` (`[intro.experimental]`) using `do` (already reserved in `[kw.future]`), adds no typing rules or run-time mechanisms, and defers convenience relaxations (named arguments before the body, bare `with` bodies, optional `||`, and LSP parameter hiding) to future proposals.

## Motivation

### Stacking higher-order wrappers nests closures

Because Emela has error polymorphism (`fails E`), effect polymorphism (`uses { R }`), and quantified capability parameters (`fn(use C) -> A`), control-flow and scoping wrappers—such as `Task.timeout`, `Exit.attempt`, `Dynamic.attempt`, `State.run`, retry loops, and tracing spans—are ordinary higher-order functions.

A single wrapper hugs cleanly (`[fmt.wrap]`), and handler-based lifecycles such as `sem.Permits` or `Task.Group` flatten inside `with` (`[effect.with]`). Multi-layer stacks arise when application code combines policy wrappers that `std` does not provide (below, where `with_retry` and `with_span` are helper functions and `Log` is a user effect), or when tests combine `State.run`-backed `Test*` handlers (`TestClock`, `TestHttp`, `TestConsole`) with `Exit.attempt` or `Task.timeout`. Stacking those higher-order wrappers adds an indentation level and a closing `})` line per layer, and adding, removing, or reordering a wrapper re-indents the entire body and shifts its closing delimiters:

```emel
fn send_with_policy(sem: use Semaphore, url: String, payload: String) -> Response
  fails InvalidUrl | ConnectionFailed | ResponseNotText | TimedOut
  uses { Clock, Async, Log, Http } {
  Task.timeout(5000, || {
    with_retry(3, |attempt| {
      with_span("attempt #{attempt}", || {
        with _held = sem.Permits(2) {
          Http.post(url, payload)
        }
      })
    })
  })
    |> Option.or_fail(TimedOut)
}
```

With `do`, the same wrappers stack flatly in outside-to-inside order without extra `})` lines, every closure boundary remains explicit via `||` or `|params|`, the single `{ ... }` block closes the chain so postfix `|>` attaches directly after `}`, and, in statement position, adding, removing, or reordering a wrapper changes only its `do` line without re-indenting the body (on the right of `=`, adding a second layer re-indents the body once; see Alternatives):

```emel
fn send_with_policy(sem: use Semaphore, url: String, payload: String) -> Response
  fails InvalidUrl | ConnectionFailed | ResponseNotText | TimedOut
  uses { Clock, Async, Log, Http } {
  do Task.timeout(5000) ||
  do with_retry(3) |attempt|
  do with_span("attempt #{attempt}") || {
    with _held = sem.Permits(2) {
      Http.post(url, payload)
    }
  }
    |> Option.or_fail(TimedOut)
}
```

This chain stays flat because `Task.timeout`, whose `Option` result is converted, is the outermost layer. With a timeout on each attempt instead (`Task.timeout` inside `with_retry`), the conversion comes between two layers and the chain is split by a block (the example "Intermediate return-type transformation between layers" in Syntax).

### How often wrappers stack today

The repository emela-lang/emela at `c6ac1a9` (432 `.emel` files in `std`, examples and tests) has few such stacks. Counted by the indentation of lines that open an anonymous function, so the numbers are approximate:

- 218 calls end a line by opening a multi-line anonymous function as their last argument. 204 of them do not directly contain another such call.
- Of the other 14, 10 are test programs of the C backend (`crates/emela-codegen-c/tests/programs`) that open a `with` between the wrappers (`Exit.attempt` → `with tasks = Task.Group` → `tasks.start`). A `do` chain cannot continue through a `with` (`do_body` is a `do_expr` or a `block`), so `do` removes no layer there, except in `task_unwinding.emel`, where `tasks.start` directly contains `Exit.attempt`. The remaining 4 nest collection functions (`map`) or bind the inner result (`(value, last) = State.run(...)`).
- 8 lines of one test program (`task_semaphore.emel`) nest two wrappers on one line (`tasks.start(|| Semaphore.with_permit(s, || ...))`), where a `do` chain would take two lines.

The motivation therefore rests on application code that the repository does not contain, which is what the experimental phase is to measure (see Evaluation as an experimental feature).

### Three shapes of composition

1. **One-sided composition (before or after)**: sequential statements, `|>`, postfix `match`/`escape`/`!`/`?`, and element-transforming functions (`List.map`, `Option.and_then`). Existing flat syntax already covers this.
2. **Linear before-and-after scoping (single-shot, return-type-preserving)**: `with` (`[effect.with]`) owns effect provisioning and capability lifecycles (`init`/`release`). Order-sensitive non-effectful wrappers such as `with_span` or `with_timing` share this single-shot shape, but encoding them as a dummy `effect` and `handler` pulls everyday callback composition into the effect pillar (`[intro.pillars]`) and clashes with `with`'s dependency-sorted semantics (`[dyn.with]`).
3. **Non-linear or type-transforming wrapping (0–N invocations, racing, catching, or changing return types / `fails E`)**: `Task.timeout`, `Exit.attempt`, `Dynamic.attempt`, `State.run`, `with_retry`, and `Semaphore.try_with_permits`. Under `[intro.premises]` (one-shot continuations only; errors are not effects), reusable abstractions for multi-shot execution, task racing, return-type transformation, and first-class wrapper values permanently remain higher-order functions.

`do` addresses two-sided wrapping (layer 3, plus order-sensitive non-effectful layer-2 wrappers) without overloading `with` or extending the type system.

### What the current specification allows

Two-sided wrapping runs both on entry (setup) and on exit (cleanup and return-value transformation), so flattening it picks one reading direction:

| Direction | Form | Status |
|---|---|---|
| **Outside-in** (entry top-to-bottom; return values rise to the outermost call) | Direct nested calls (`f(a, \|\| g(b, \|\| ...))`; single layer hugged by `[fmt.wrap]`) | Current (indents per layer) |
| **Outside-in** | `do callee lambda_params` | Proposed (flat) |
| **Inside-out** (return values flow top-to-bottom into trailing `\|>`; entry bottom-to-top) | Rebinding `f` (`f = \|\| ...`, `f = \|attempt\| with_span(..., f)`, `f = \|\| with_retry(3, f)`, `Task.timeout(5000, f)`) | Current (flat) |
| **Inside-out** | Piping with `\|>` via `(\|f\| ...)` stages, or `fn(fn() -> A) -> fn() -> B` thunk transformers | Current (flat) |

- Because `=` in Emela is rebinding with a new type (`[fn.block]`), rebinding `f` or piping `(|f| ...)` can flatten wrappers inside-out without changing `std` signatures. However, reading entry order bottom-to-top is inverted relative to control flow, and when an inner layer uses a parameter bound by an outer wrapper, intermediate stages must forward it explicitly:

```emel
f = || with _held = sem.Permits(2) { Http.post(url, payload) }
f = |attempt| with_span("attempt #{attempt}", f)
f = || with_retry(3, f)
Task.timeout(5000, f) |> Option.or_fail(TimedOut)
```

  If the innermost block also referenced `attempt`, `f` would have to become `|attempt| ...` and the `with_span` stage would forward it explicitly (`|attempt| with_span("attempt #{attempt}", || f(attempt))`).
- Extracting a helper function (like `send_with_policy`) isolates a fixed policy, and middleware over `fn(Request) -> Response` composes with `|>` or `List.fold`, but ad-hoc wrapper stacks at call sites still nest closures.
- `with` (`[effect.with]`) solves a different problem: its items are dependency-sorted and effect-overridable (`[dyn.with]`, `[effect.layer]`), evaluate arguments once up front, preserve return type and call count, and prevent capabilities from leaking out of their `with` (`[effect.escape]`).

## Proposal

The expression lands as the experimental feature `block-decorator` (`[intro.experimental]`). The syntax, meaning, and formatting rules below apply only to a Pome or run that enables it. `do` is already reserved in `[kw.future]` for every program and moves to `[kw.reserved]` (Expressions) when the feature is enabled.

### Syntax

In `[grammar.expr]`, `do_expr` is added as a `primary` alternative alongside `block`, `if_expr`, `with_expr`, and `loop_expr`, sharing `lambda_params` with `lambda`:

```ebnf
primary        = literal | lower_name | upper_name | type_ref | "self" | "Self"
               | "(" ")"
               | "(" expr ")"
               | "(" expr "," expr { "," expr } ")"
               | "[" [ expr { "," expr } [ "," ".." expr ] ] "]"
               | block | if_expr | with_expr | loop_expr | do_expr

do_expr        = "do" postfix lambda_params { NL } do_body
do_body        = do_expr | block
lambda         = lambda_params expr
lambda_params  = "||" | "|" [ lambda_param { "," lambda_param } ] "|"
```

Examples:

```emel
# Single-line block body
exit = do Exit.attempt || { risky_work() }

# Binding a stacked `do` expression (continuation lines indented one level)
result = do Task.timeout(5000) ||
  do State.run(0) || {
    s <- State[Int]
    s.set(s.get() + 1)
    s.get()
  }

# Postfix `match`, `escape`, `|>`, `!`, `?`, and comparisons attach to the outermost result
do Exit.attempt || { risky_work() } match {
  Success(v) -> v
  Failure(_) -> fallback()
}

assert do Task.timeout(50) || { Tcp.read_exact(conn, 10) } == None

# `escape` outside the retry loop (wrap inside `{ ... }` to keep it inside)
do with_retry(3) |attempt|
do with_span("attempt #{attempt}") || {
  with _held = sem.Permits(2) {
    Http.post(url, payload)
  }
} escape {
  ConnectionFailed(..) -> fallback()
}

# Intermediate return-type transformation between layers
do with_retry(3) |attempt|
do with_span("attempt #{attempt}") || {
  do Task.timeout(1000) || {
    with _held = sem.Permits(2) {
      Http.post(url, payload)
    }
  }
    |> Option.or_fail(TimedOut)
}

# Calling a wrapper factory (parenthesized; inner calls MAY use named arguments)
do (make_retry(max: 3)) || { risky_work() }
```

- **Explicit `lambda_params`**: Every `do` header MUST end with `||` or `|params|` on the same line as the `postfix` callee: a line break MUST NOT precede `lambda_params` (outside brackets, `|` and `||` at the start of a line already start a new statement per `[lex.continuation]`; inside `(` or `[`, this forbids `do f ⏎ || { ... }` just as `[fn.operator]` forbids a line break before postfix `!` and `?`). Requiring `lambda_params` keeps every closure boundary visible, distinguishes `do` from built-in control flow (`with`, `if`, `loop`), and leaves no ambiguity with binary `||` (because `postfix` cannot consume `|` or `||`).
- **Block-delimited body (`do_body`)**: `do_body` MUST be another `do_expr` or a `block`, keeping every `do` chain explicitly closed by `}` and preventing postfix `match`, `escape`, or `|>` after a wrapped `with` from reading as attached to the inner `with`.
- **Callee (`postfix`)**: Reusing `postfix` (as `[fn.pipe]` reuses `or_expr`) accepts identifiers, module-qualified names (`do Exit.attempt ||`), method calls (`do client.with_session(id) |s|`, `do users.each |u|`), chained calls (`do get_wrapper()() ||`), parenthesized expressions (`do (make_retry(3)) ||`), and postfix `!`/`?` (`do opt_wrapper! ||`) without introducing extra callee grammar rules. Because `primary` includes `block`, `if_expr`, `with_expr`, `loop_expr`, and `do_expr`, those forms are also syntactically accepted as `postfix` callees (for example `do if cond { f } else { g } || { ... }`, or `do do f || { g } || { ... }` as `do (do f || { g }) || { ... }`). A `do` that no `postfix` follows (`do || { ... }`, `do = 1`) does not start a `do_expr`; it is E1102 at `do`, as a reserved word where an expression is expected.
- **Line breaks**: Zero or more `NL` tokens (including blank lines and comment-only lines) are consumed between `lambda_params` and `do_body`. `do` does not continue a previous line (`[lex.continuation]`), so a binding places the first `do` on the `=` line.
- **Positional-only arguments in the injected call**: When the `postfix` callee is a call expression `f(a1, ..., an)`, the trailing anonymous function is appended as its last positional argument. Therefore, a named argument in `a1, ..., an` is a compile error (E1107, positional arguments cannot follow named arguments) and `..expr` in `a1, ..., an` is a compile error (E1104, `..` must come last). Calls inside `a1, ..., an` or inside a parenthesized callee (`do (make_retry(max: 3)) || { ... }`) are ordinary calls and MAY use named arguments as usual.
- **Precedence**: As a `primary`, `}` closes the entire `do` chain, so any following postfix or binary operator, `|>`, `match`, or `escape` attaches to the outermost result. Place them inside `{ ... }` to apply them to the inner computation. On the right of `|>` (`[fn.pipe]`), a `do` expression (`x |> do f || { ... }` or `x |> do f(a) || { ... }`) is not a call expression in the source grammar, so `|>` calls the value returned by the `do` expression with `x` (`(do f(a) || { ... })(x)`) rather than injecting `x` into `f`.

### Meaning

A `do_expr` is purely syntactic sugar that desugars right-associatively into nested calls whose trailing anonymous function fills the **last positional argument**, matching `std`'s callback-last convention (`State.run`, `Task.timeout`, `Exit.attempt`, `Dynamic.attempt`, `Semaphore.with_permits`, `List.each`, `Map.update`).

For `do d |p| e` (where `|p|` is `||` or `|params|` and `e` is the desugared `do_body`):

- When `d` is a call expression `f(a1, ..., an)` (not enclosed in parentheses), `do d |p| e` is the same as `f(a1, ..., an, |p| e)` (including `f()` → `f(|p| e)`).
- Otherwise, `do d |p| e` is the same as `d(|p| e)`.

For a chain `do d_1 |p_1| ... do d_k |p_k| { B }`, the innermost `do_expr` desugars first and each outer `do_expr` wraps the result.

| Written | Same as |
|---|---|
| `do Exit.attempt \|\| { risky_work() }` | `Exit.attempt(\|\| { risky_work() })` |
| `do State.run(0) \|\| { work() }` | `State.run(0, \|\| { work() })` |
| `do Task.timeout(5000) \|\| do State.run(0) \|\| { work() }` | `Task.timeout(5000, \|\| State.run(0, \|\| { work() }))` |
| `do client.with_session(id) \|s\| { work(s) }` | `client.with_session(id, \|s\| { work(s) })` |
| `do users.each \|u\| { log(u) }` | `users.each(\|u\| { log(u) })` |
| `do (make_retry(3)) \|\| { work() }` | `(make_retry(3))(\|\| { work() })` |

When `d` is a field or method access `x.m`, `d(|p| e)` is the call `x.m(|p| e)` (so method lookup applies as in an ordinary method call, rather than evaluating `x.m` as a value first). As in `[fn.pipe]` (where `x |> make_fn(3)` passes `x` to `make_fn`), `do make_retry(3) || { work() }` passes the anonymous function to `make_retry`. To call a factory that returns a wrapper, parenthesize it (`do (make_retry(3)) || { work() }`) or apply empty parentheses to the returned wrapper (`do get_wrapper()() || { work() }`).

#### Evaluation order, typing rules, and tail position

The rewrite gives all of them; no rule is added to `[fn.args]` or `[type.rules]`.

- **Evaluation order (`[dyn.order]`)**: Each desugared call evaluates its callee/receiver and explicit arguments left to right before calling. An outer `do`'s callee and arguments run once before the outer call; an inner `do` lives inside the outer anonymous function and evaluates its callee and arguments 0, 1, or many times, whenever the outer wrapper invokes its callback (unlike `[dyn.with]`, which evaluates all item arguments once up front).
- **Typing rules (`[type.rules]`)**: Checking arguments in parameter order (so earlier arguments determine parameter types inside `body` without E3005), expected-type propagation, error and effect polymorphism, quantified capability parameters, and capability leak checking (`[effect.escape]`) follow directly from the desugared calls.
- **Tail position (`[fn.loop]`)**: Because `do_body` is inside an anonymous function passed to a call, `do_body` is not a tail position of an enclosing `fn` or `loop` (calling a loop's name inside `do_body` is E3111). Conversely, a `do` expression itself in tail position of `loop go` (`do go(a) || { ... }`) desugars to a tail call `go(a, || { ... })`, whereas `x |> do go || { ... }` desugars to `(go(|| { ... }))(x)` and is not a tail call to `go` (E3111).

### Formatting

In `[fmt.block]`, when `block-decorator` is enabled:

- A `do` header uses single spaces (`do callee |params|`), with `lambda_params` formatted per `[fmt.closure]`. Empty `()` on the callee (`do Exit.attempt() ||`) is kept as written.
- The formatter does not break before `lambda_params` (a line break there is E1101 inside brackets and starts a new statement outside them): they stay on the line where the callee ends, after its `)` or, for a callee that ends with a block (`do if ready { f } else { g } ||`), after its `}`. Long callees break inside their parentheses.
- Blank lines between `lambda_params` and the body are removed, as blank lines inside a sequence are (`[fmt.space]`). Comment-only lines there are kept, each on its own line.
- A single `do` expression with a `block` body stays on one line if it was written on one line and fits in the width, keeping the braces of the block (unlike `[fmt.closure]`).
- A stacked `do` chain always places each `do` header on its own line. The `{` of the final `block` is attached to the last `do` header after one space, unless a comment comes between them (a trailing comment of that header or a comment-only line), in which case `{` is placed on its own line after the comments. The final `block` follows the first item of `[fmt.block]` (staying on one line if written on one line and fitting in the width, and multiline otherwise).
- The lines after the first line of a `do` expression (the other `do` headers, the comment-only lines between headers and body, a `{` on its own line, and the closing `}` of the final `block`) align with the start of the line when the first `do` starts the line, and are indented one level relative to the line's indentation when it does not (such as after `=`, `->`, `assert`, or `fail`). When the `{` stays on the line of the first `do`, the block is formatted as any block, with its `}` at the line's indentation. Trailing `|>`, `match`, and `escape` follow `[fmt.wrap]`.

```emel
exit = do Exit.attempt || {
  risky_work()
}

exit = do Exit.attempt || # trailing comment
  {
    risky_work()
  }

result = do Task.timeout(5000) ||
  do State.run(0) || {
    work()
  }
```

### Evaluation as an experimental feature

A later proposal makes `block-decorator` stable or removes it (`[intro.experimental]`). That proposal reports:

- where `do` chains of two or more wrappers appear in Pomes that enable the feature (`std`, examples, tests and application code), and whether each replaced nested calls, rebinding or a helper function;
- misreadings found in review or issues: a postfix operator, `|>`, `match` or `escape` read as attached to an inner layer, a header's trailing `||` read as a logical or, and closure boundaries overlooked (capability capture under `[effect.escape]`, E3111 under `[fn.loop]`, repeated evaluation of inner arguments);
- how often `do` is used on collection functions (`do List.map(xs) |x| { ... }`, `do users.each |u| { ... }`) rather than on wrappers;
- whether the formatter (`[fmt.block]`) and editor support are complete.

If chains of two or more wrappers stay rare, or the misreadings above recur, that is a reason to remove the feature.

## Diagnostics

- E1102: in a module that does not enable `block-decorator`, a `do` expression written there is E1102 (`expected expression`) at `do`, with ``= note: experimental feature `block-decorator` `` and ``= help: enable it with `block-decorator = true` in the `[experimental]` of `Pome.toml`, or with `--experimental-block-decorator` ``. Without the feature, `do` is a reserved word of `[kw.future]`, so the grammar without the feature stops at `do`, where it expects an expression.
  - A `do` followed by a `postfix` expression counts as a `do` expression here, even when its `lambda_params` or its body is missing or misplaced (`do f { 1 }`, `do f ||` at the end of a block, `g(do f ⏎ || { 1 })`).
  - E1102 is reported once for each `do` expression that no other `do` expression contains (`do A || do B || { work() }` gets one, at the first `do`). The only other diagnostics reported for it or for anything inside it are syntax errors that do not depend on the feature (such as an unclosed `(` in its callee): not the E1101, E1104 and E1107 that the feature gives a `do` expression, not the nested `do` expressions, and not the diagnostics of name resolution or type checking, because it is not checked further.
- E1102: a `do` that no `postfix` expression follows (`do = 1`, `x = do`, `do || { 1 }`) is not a `do` expression, with or without the feature. It is E1102 (`expected expression`) at `do` without the feature note, as a reserved word where an expression is expected (and `fn do()` is E1101).
- E1101: a `do` expression missing `lambda_params` (`||` or `|...|`), breaking across a line before `lambda_params`, or missing `do_body` (`do` or `{`).
- E1107: a named argument written in the outermost argument list of a `do` call (`do State.run(initial: 0) || { work() }`), at the named argument, because the trailing anonymous function is appended as a positional argument.
- E1104: `..expr` written in the outermost argument list of a `do` call, at `..expr`, because the trailing anonymous function follows `..`.
- Per `[intro.experimental]`, diagnostics produced specifically by `block-decorator` (E1102 at the `do` of a `do` expression when disabled, and E1101 / E1104 / E1107 on a `do` expression when enabled) carry ``= note: experimental feature `block-decorator` ``; E1102 for a `do` that no `postfix` follows does not. Other diagnostics (E3001, E3101, E3111, E3201, E4301, E4405) report through the desugared calls on the corresponding `do` header or body span.

## Compatibility

Fully non-breaking, both with and without the feature. `do` is already hard-reserved in `[kw.future]` (no program compiles with `do` as an identifier), and no `std` signatures change. Because `block-decorator` lands as an experimental feature (`[intro.experimental]`, `docs/release.md`), it can be introduced in a patch release and revised or removed without breaking stable programs.

## Implementation

- `emela-syntax`:
  - lex `do` unconditionally as `DO_KW` and parse `do_expr` as a `primary` when a `postfix` follows `do`, keeping `emela-syntax` and `emela-fmt` feature-agnostic as for `option-error-operators` (`do` is already hard-reserved in `[kw.future]`);
  - when no `postfix` follows `do` (`do = 1`, `x = do`, `do || { 1 }`), report E1102 at `do` and let `primary` yield no expression, as for another reserved word today. The `do` must not be wrapped in an `ERROR` or `DO_EXPR` node: `stmt` would read a following `=` as a binding, and `binding_target` (`validation.rs`) rejects both kinds with E1111;
  - forbid a line break before `lambda_params` (`!p.at_line_start()`; inside brackets, recover by reading the `lambda_params` after the line break as part of the `DO_EXPR`), and when `lambda_params` is missing, recover by reading a `block` or `do` that follows on the same line as the `do_body` (`do f { 1 }`), so that no diagnostic outside the marked ones below (such as E1109 on `{`) follows; consume `{ NL }` before `do_body` with lookahead so a missing `do_body` reports E1101 at the header end rather than on a following statement, and check the outermost `ARG_LIST` of a call callee for named arguments and `..expr`;
  - keep the diagnostics of a `DO_EXPR` (E1101 for missing or misplaced `lambda_params` and a missing `do_body`, E1104, E1107) apart from the other diagnostics of `Parse`, marked with the feature, because whether they are reported depends on the features of the module, which the parser does not know. `emela fmt` treats them as syntax errors (`[fmt.io]`).
- `emela-driver`:
  - register `block-decorator` in `crates/emela-driver/src/project/experimental.rs`;
  - `Frontend::parse` returns the marked diagnostics apart from the others in `Parsed`, and `pipeline::check` (`pipeline.rs`), which sets the features of each module before it parses the module, reports them with ``= note: experimental feature `block-decorator` `` when the module enables the feature and drops them otherwise (`emela_syntax::Diagnostic` carries no `note` field);
  - in `ide/signature.rs`, make `call_at` take the parentheses of a `do`-lowered `Call` from its written argument list (`[lsp.completion]`), and skip a `do`-lowered `Call` whose callee has none. Its span runs to the `}` of the body, so the current test (`open < offset` and `offset < range.end()`, with `open` at the end of the callee) would hold over the rest of the header and the whole body, with or without parentheses. Make `is_piped` use the shared pipe-target predicate;
  - in `ide/complete.rs`, offer no argument labels inside the argument list of a `do` call (`[lsp.completion]`), since each would be E1107;
  - in `ide/hints.rs`, make `call_effects` not pile the effect hints of stacked `do` calls onto the same closing `}`;
  - add `DO_KW` to keyword highlighting in `command/doc/html.rs`.
- `emela-resolve`:
  - in a module that does not enable `block-decorator`, report E1102 at the `do` of each `DO_EXPR` that no other `DO_EXPR` contains, with the feature note and help (as `check_operator_enabled` does for `option-error-operators`), and lower the whole `DO_EXPR` as `ExprKind::Missing` without lowering its parts, so nothing inside it is resolved or checked (`Missing` has the type `Ty::Error`, which keeps later checks quiet);
  - otherwise, lower `do_expr` right-associatively into nested `ExprKind::Call` nodes (inspecting the CST callee so `PAREN_EXPR` is called directly rather than injected into), keep the range of the written argument list of each lowered call for `call_at`, and mark lowered `do` calls behind a shared HIR predicate (e.g., `is_pipe_target_call`) so pipe-handling passes—including loop tail-position checking in `resolve/lower/loops.rs`—do not treat them as source call expressions.
- `emela-types`: use the shared pipe-target predicate at every check of whether the right side of `BinaryOp::Pipe` is a call: seven sites in five files (`body.rs::infer_pipe`, `body/effects.rs`, `body/errors.rs`, `body/operators.rs`, and three in `body/suspend.rs`). No changes to `assign_args` or type inference rules.
- `emela-core`: use the same pipe-target predicate in `lower/expr.rs` so `x |> do f || { ... }` lowers as `(do f || { ... })(x)` rather than injecting `x` into `f`.
- `emela-fmt`: add the `[fmt.block]` formatting rule for `do_expr`. Because `[cmd.fmt]` does not read `[experimental]`, `emela-fmt` formats syntactically valid `do` expressions unconditionally, matching `option-error-operators`.
- Editors: update the tree-sitter grammar and highlighting for `do`.
- Target backends (JS, native, WASM) require no changes.

## Alternatives

### Convenience relaxations deferred to future proposals

The following ergonomics are intentionally omitted from this proposal to keep `block-decorator` a minimal, purely syntactic change. Every one of them can be added later without breaking any compiling program:

- **Named arguments in `do` calls (`do State.run(initial: 0) || { ... }`)**: Allowing named arguments before the trailing body requires a special last-slot assignment rule in `[fn.args]` and `[type.rules]` (placing the body directly into slot `m - 1` and reporting E3104 if slot `m - 1` was already passed by name). Omitting it keeps `do` a pure syntactic rewrite with zero changes to argument assignment or type checking.
- **Bare `with_expr` (or `if_expr`/`loop_expr`) as `do_body`**: Allowing `do with_span(...) || with _held = sem.Permits(2) { ... }` saves one pair of braces when a `do` chain ends in `with`, at the cost of a special-case body rule and a visual trap where trailing `escape` or `|>` looks attached to `with` rather than the outer `do` chain. Restricting `do_body` to `do_expr | block` keeps every `do` chain closed by `}` and keeps `do` orthogonal to `with`.
- **Optional `||` for 0-argument callbacks (`do Exit.attempt { ... }`)**: Shorter for thunks, but hides closure creation behind flat control-flow syntax and encourages single-layer style drift against `Exit.attempt(|| ...)`. Keeping `lambda_params` mandatory preserves explicit closure boundaries.
- **Hiding the last parameter in signature help (`[lsp.completion]`)**: Signature help inside `do callee(...)` shows every parameter, including the last one, which the body fills. Hiding it (mirroring `[fn.pipe]`'s exclusion of the first parameter) is additive tooling polish that can follow separately if the feature proves itself. Label completion is not deferred: it shows no labels there, because every named argument there is E1107.

### No new syntax

Keeping the current language—direct calls with `[fmt.wrap]`, `with` for effect and resource lifecycles, and explicit rebinding or `|>` for inside-out flattening—avoids the following tensions with `[intro.pillars]` and costs:

1. **Narrow syntactic gain with flat-looking closure creation**: Unlike `[fn.pipe]` (`|>`), which reverses right-to-left nested calls (`f3(f2(f1(x)))`) into left-to-right flow with zero closures, nested HOF calls (`f1(|| { f2(|| { ... }) })`) already read top-to-bottom. With `lambda_params` mandatory, `do` replaces indentation and a closing `})` per layer with a leading `do` per line while still creating one closure per layer and visually flattening the nesting that governs capability capture (`[effect.escape]`), tail position (`[fn.loop]`), and repeated evaluation of inner arguments.
2. **Intermediate unwrapping between layer-3 wrappers**: Type-transforming wrappers (`Option[A]`, `Exit[A, E]`, `(A, S)`) often need intermediate transformations (such as `|> Option.or_fail(TimedOut)` between `Task.timeout` and `with_retry`), breaking a chain back into `{ ... }`. Most call sites in `std`, examples and tests are single-layer (How often wrappers stack today), where `[fmt.wrap]` hugging already avoids extra nesting. A single layer gains nothing from `do`: on one line, `do Exit.attempt || { risky_work() }` is longer than `Exit.attempt(|| risky_work())`.
3. **Style proliferation across callback-last functions**: Leaving `do` open to any callback-last callee adds another way to write collection calls (`do List.map(xs) |x| { ... }`, `do users.each |u| { ... }`) alongside direct calls, method calls, and `|>`, pushing against Emela's single-canonical-style discipline.
4. **Binding-RHS alignment and empty-parens asymmetry**: Value-returning wrappers (`State.run`, `Task.timeout`, `Exit.attempt`) commonly appear on the right of `=`. Because `[lex.continuation]` does not break after `=`, a stacked binding misaligns the first `do` and indents subsequent lines (so adding a second `do` layer to a single-layer binding re-indents the body and closing `}` by one level), and `do get_wrapper() || { ... }` vs. `do (get_wrapper()) || { ... }` shares `[fn.pipe]`'s empty-parentheses asymmetry (`x |> f()`).
5. **A header that ends in `||`**: A line that ends in `||` reads at first sight as a logical or continued on the next line, although `[lex.continuation]` never continues a line that way. A chain of `do Task.timeout(5000) ||` lines puts that shape at the end of every header but the last.
6. **Cost of the experiment**: Although the meaning is a rewrite, the feature touches the parser, the formatter, name resolution, the pipe-handling sites of type checking and Core lowering, the language server and the tree-sitter grammar (Implementation), before stacks of two or more wrappers are known to be common in application code.

This proposal's minimal design mitigates these tensions as far as syntax allows: mandatory `||`/`|params|` keeps closure allocation and capture boundaries visible, `block`-only bodies prevent postfix misreading around `with`, pure syntactic desugaring keeps the specification and compiler footprint tiny, and gating behind `[intro.experimental]` allows evaluating real-world use without committing to permanent syntax.

### Generalizing `with` to arbitrary single-shot decorators

Extending `with` to accept arbitrary single-shot non-effectful decorators avoids adding a new expression keyword, but creates deeper conflicts with the effect system:

1. **Blurs `[intro.pillars]` and `[intro.layers]`**: `with` belongs to the effect pillar (`effect`, `use`, `with`) and manages capability-backed resource lifecycles (`[effect.with]`, `[effect.escape]`). Pulling non-effectful callback wrappers into `with` mixes everyday function composition with effect provisioning.
2. **Conflicts with `with`'s declarative semantics (`[dyn.with]`, `[effect.layer]`)**: `with` items are sorted by static effect dependencies, override one another by provided effect, and evaluate arguments eagerly up front. Non-effectful decorators (`with_span("outer")` then `with_span("inner")`) have no effect key for sorting or overriding; their written order is their semantics.
3. **Function coloring and API duplication**: A `with`-only scoped wrapper is not a first-class function value and cannot be passed, stored, or composed in a list of wrappers, forcing libraries to maintain duplicate APIs.
4. **Leaves layer 3 outside `with` (`[intro.premises]`)**: Multi-shot wrappers (`with_retry`), task racing (`Task.timeout`), and return-type-transforming wrappers (`Exit.attempt`, `Dynamic.attempt`, `State.run`) permanently remain higher-order functions, leaving stacked wrappers split across two mechanisms.

### Other syntax and design alternatives

- **Custom `do_callee` / `do_head` grammar rules**: Restricting the callee to a bespoke subset of `postfix` adds two non-terminals to `[grammar.expr]` and artificially rejects valid expressions such as `do opt_wrapper! || { ... }`, whereas reusing `postfix` matches `[fn.pipe]`'s reuse of `or_expr`.
- **Prefix `@` (`@callee [|params|] body`)**: Collides with declaration attributes (`[kw.annotation]`), requires parser lookahead against `local_fn` (E1212) and unbalanced-brace recovery, evokes wrapper-factory application (`(f(a))(body)`), and diverges from Emela's lowercase-keyword block expressions (`if`, `with`, `loop`).
- **Prefix `<|` (`<| callee || body`)**: Reads as a binary operator missing its left operand (`result = <| ...`) and clashes with `[lex.continuation]` where a line-leading `|>` continues the previous statement.
- **Marked declarations (`around fn` / `decorator fn`)**: Prevents `do List.map` style drift, but splits higher-order functions into two nominal classes and excludes first-class `fn(fn() -> A) -> A` values and unmarked `std` functions.
- **Rest-of-block continuation desugaring**: Removes closing braces, but hides scope ends, complicates mid-block bindings such as `(res, s) = State.run(...)`, and breaks explicit brace-delimited scoping.
- **Callback-first desugaring (`f(|| body, a)`)**: Breaks `[type.rules]` parameter-order argument checking (causing E3005 inside `body`), fails on capability arguments, breaks `std`, and degrades direct-call hugging.
- **Lower (`expr`-level) precedence**: Forces extra parentheses or braces around `do Exit.attempt || { ... } match { ... }` and `do Task.timeout(5000) || { ... } |> Option.or_fail(TimedOut)`.
- **Another keyword** (`wrap`, `around`, `using`, `via`): A word that is not reserved breaks programs that use it as an identifier, and needs a period of W1001 before it is reserved (`[kw.future]`), as `ensure` and `instead` do. `do` is already hard-reserved, so the feature breaks nothing. Using `do` here takes it from any later syntax that would want it; if the feature is removed, `do` stays in `[kw.future]` and the word is free again. Of the other words in `[kw.future]`, `try` reads as error handling and `defer` as postponed cleanup. `with` is taken by `[effect.with]`.
- **Another feature name** (`do-expression`, `trailing-callback`): `block-decorator` is kept because it names the use: each `do` header decorates the block that closes the chain with one wrapper. The feature is an expression, not an attribute on a declaration (`[kw.annotation]`).

## Prior art

- **Declaration-level stacked decorators** (Python `@decorator`): stacks prefixes above a `def` or `class` (`name = expr(name)`). Emela's `do` operates on expressions, injects the body as the last positional argument rather than calling a wrapper factory, requires explicit `||`/`|params|`, and keeps a brace-delimited body.
- **Rest-of-block callback desugaring** (Gleam `use`, Koka `with`): desugars the remainder of the enclosing block into the last callback parameter without adding typing rules. Emela keeps explicit brace-delimited scopes (`do_body = do_expr | block`) and explicit closure parameters.
- **Trailing closure syntax** (Swift, Kotlin): places a `{ ... }` block after a call as its last argument. This cleans up a single call, whereas prefix `do` chains flatten stacked wrappers without increasing indentation.
- **Trailing block arguments** (Ruby `f(a) do |x| ... end`): passes a block written after the arguments, with its parameters after `do`, as the last argument of the call. Each call takes its own block and its own `end`, so stacked wrappers still nest. Emela's `do` comes before the callee, and a chain shares the one `block` that closes it.
- **Monadic `do` notation** (Haskell, Lean): `do` sequences statements in a monad. Emela's `do` sequences nothing; it builds one call whose last argument is an anonymous function. A reader who knows `do` notation may expect sequencing, and the mandatory `lambda_params` keep the anonymous function visible.

## Open questions

## Decision

Allianaab2m:

- The stacks of wrappers that `do` flattens are rare in the code that exists. By the count in this proposal, of the 218 calls in emela-lang/emela that open an anonymous function at the end of a line, `do` removes a level of indentation in one place.
- It gives every function that takes a function last a second way to be called. The gain is too small for that, and for the rules it adds to the grammar, the diagnostics, the formatter and the language server.
- A call that takes an anonymous function remains the way to write a wrapper that runs its body several times, later or not at all. `with` is not extended to these either: its body runs once, on the spot, and its items are released when it ends.
