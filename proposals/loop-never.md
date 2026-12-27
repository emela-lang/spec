---
title: The type of a self call in a loop expression is Never
authors: [somnicattus]
status: draft
issue:
touches: [fn.loop, type.rules]
requires: []
related: [loop-expression]
---

# The type of a self call in a loop expression is Never

## Summary

Inside the body of a loop expression, a call to the loop's name has type `Never`. When the return type is omitted and every tail position of the body is a call to the name or another expression of type `Never` (such as `fail`, `panic`, `break`, or an inner diverging loop expression), the type of the loop expression is inferred as `Never` rather than an undetermined type variable.

## Motivation

Under `[type.rules]`, a call to the name of a loop expression `loop f(x: a) { e }` inside `e` has the type being inferred for the loop expression itself. When the return type is omitted and every tail position of `e` is a self call or an expression of type `Never`, nothing constrains the return type. In a position without an expected type, the loop expression keeps an undetermined monomorphic type variable `?T` instead of `Never`.

```emel
pub fn loop_multi() {
  x = loop go() {
    go()
  }
  (String.length(x), Int.to_string(x))
}

pub fn loop_fail_arg() -> () {
  fail (loop go() {
    go()
  })
}

pub fn loop_divert() {
  (loop go() {
    go()
  })!
}
```

When `panic("...")` is written in the same positions, its type is `Never`, and all three functions pass type checking (`[type.rules]`, `[error.fail]`). With the diverging loop expression, `?T` remains undetermined and each fails:

- `loop_multi`: `x` is unified with `String` at `String.length(x)`, and `Int.to_string(x)` fails with E3001 (`expected Int, found String`).
- `loop_fail_arg`: `fail` adds `?0` to E instead of adding nothing as it does for `Never` (`[error.fail]`), failing with E3201 (`unhandled error ?0`).
- `loop_divert` (experimental `option-error-operators`): fails with E3204 (`cannot apply ! to value of type ?1`).

The same happens for a loop expression that can only exit through an error:

```emel
error Boom

loop go(n: 0) {
  if n > 10 { fail Boom } else { go(n + 1) }
}
```

No path returns a value from the loop expression, yet its type is an undetermined type variable rather than `Never`.

By `[fn.loop]`, the name of a loop expression can appear only as the callee of a call in tail position of its body (E3111) and cannot be used as a value (E3112). The result of a self call is therefore never consumed inside the body; the call transfers control directly to the next iteration. Giving a self call type `Never` matches its operational behavior and removes the leftover type variable.

## Proposal

### Syntax

No change.

### Meaning

No change. Run-time behavior is unchanged.

### Typing rules

In `[type.rules]`, the rule for `loop f(x: a) { e }` is updated:

- Inside `e`, a call to `f` has type `Never` and the E and R of the loop expression being inferred.
- When a return type `-> T` is written, the body is checked against `T` (`[type.inference]`), and the type of the loop expression is `T` even when the body has type `Never` (consistent with a function that declares `-> T` and always fails or panics).
- When the return type is omitted, the type of the loop expression is the type of `e`.

With the existing join rules for `Never` (`[type.rules]`):

- If at least one tail position produces a value of type `T` and other tail positions call `f` or diverge, their common type is `T`.
- If every tail position is a call to `f` or another expression of type `Never` (`fail`, `panic`, `break`, an inner diverging loop expression, or a call whose return type is `Never`), the type of `e` is `Never`, and so is the type of the loop expression.
- An `if` without `else` (`if c { go() }`) is evaluated as `if c { go() } else { () }` (`[fn.if]`), so its type is `()` (the common type of `Never` and `()`), not `Never`. Likewise, `c && go()` and `c || go()` have type `Bool` (`[fn.operator]`).
- In a position with an expected type (a function return type, an argument, a binding with a type annotation), `Never` fits the expected type at the top level (`[type.rules]`), so existing uses with an expected type continue to type check.
- When a top-level `fn` omits its return type and its body is a diverging loop expression (`fn f() { loop go() { go() } }`), its inferred type remains `∀ A. fn() -> A`, matching `fn f() { fail Boom }` (`[error.fail]`).

`[fn.loop]` states the same rule alongside the existing typing rules of loop expressions.

## Diagnostics

- No diagnostic is added, removed, or changed.

## Compatibility

A program that binds a diverging loop expression in a position without an expected type and relies on its type being an undetermined type variable `?T` instead of `Never` stops compiling with E3001:

```emel
p = (loop go() { go() }, 1)
ps = [p]
List.append(ps, [(2, 3)])
```

```emel
x = loop go() { go() }
x + 1
```

Previously, `p` had type `(?T, Int)` and `x` had type `?T`, so both unified `?T` with `Int` and compiled. Under this proposal, `p` has type `(Never, Int)` (which does not match `(Int, Int)` in `List.append`, `[type.rules]`) and `x` has type `Never` (which is not an arithmetic type for `+`, `[fn.operator]`), producing E3001. Both match the existing behavior when `fail Boom` is written in place of the loop expression.

Positions with an expected type (including list elements `[loop go() { go() }]`, constructor arguments `Some(loop go() { go() })`, and annotated bindings) and branch joins (`if c { 1 } else { loop go() { go() } }`) continue to compile unchanged.

Because this change can turn a previously compiling program into E3001, it lands in a minor release.

## Implementation

In `crates/emela-types/src/body/lambdas.rs` (`infer_loop`):

- While checking or inferring the body of a loop expression, a self call to the loop's name evaluates to type `Never` (with the loop's E and R). The type recorded for the lowered local fn itself keeps the loop expression's overall return type (`T` when written, or the inferred/checked type of the body) so `emela-core` lowering is unchanged.
- When a return type `-> T` is written, the body is checked against `T`, and the resulting type `T` of the loop expression is then checked against any enclosing expected type `U` (reporting E3001 if `T` does not match `U`).
- When `-> T` is omitted and an enclosing expected type `U` is present, `U` is passed into the body so that other branches can use it (for example, `fn f() -> List[Point] { loop onto(acc: []) { ... } }`).
- When neither a written return type nor an expected type is present, the body is inferred with `infer_expr`, yielding `Never` when every tail position is a self call or `Never`.

## Alternatives

| Alternative | Why not |
|---|---|
| Add a separate syntactic check for whether every tail position is a self call or `Never` | Duplicates the typing and desugaring rules of `if` (with and without `else`), `&&`, `||`, `match`, `ensure`, `escape`, `with`, and calls returning `Never`. Giving a self call type `Never` reuses the existing join rules with no separate analysis. |
| Keep the current rule (an undetermined `?T`) | A diverging loop expression can never return a value, yet fails with E3201 as the operand of `fail`, E3204 on postfix `!`, and E3001 when bound and used at two types, unlike `fail` and `panic`. |
| Also infer `Never` for diverging `local fn` and top-level `fn` recursion in this proposal | General functions permit non-tail self calls (`1 + f(n - 1)`), use as values, and mutual recursion, so a self call cannot simply have type `Never` (`Never + 1` is a type error). Diverging general recursion needs a separate rule; starting with loop expressions keeps the rule self-contained. |
| Make `loop go() -> T { go() }` have type `Never` even when `-> T` is written | Inconsistent with `[type.inference]` ("When written: T is checked") and with `fn f() -> Int { fail Boom }`, whose return type is `Int`. |

## Prior art

- Assigning the bottom (never) type to diverging loop expressions: Rust's `loop { ... }` expression has type `!` when it has no `break` with a value.

## Open questions

## Decision
