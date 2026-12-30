---
title: Tail position in escape arms
authors: [somnicattus]
status: implemented
issue:
touches: [fn.loop, diag.list]
requires: []
related: [loop-expression, escape-wildcard-arm, option-error-operators]
pr: 22
decided: 2026-12-28
implementation: emela-lang/emela#1374
---

# Tail position in escape arms

## Summary

The body of each arm of an `escape` expression in tail position becomes a tail position (`[fn.loop]`). Self tail calls in an `escape` arm are therefore guaranteed not to consume stack on every target (`[target.tail-call]`), and a `loop` expression MAY call its own name in an arm of an `escape` in tail position instead of being rejected with a compile error (E3111). The target expression of `escape` and the guards of its arms remain non-tail positions.

## Motivation

Retry and recovery loops naturally call themselves again from an `escape` arm after handling a transient error. With `fetch: fn() -> Int fails Timeout`, or `receive: fn() -> Message fails Timeout | Fatal uses { Mailbox }`:

```emel
fn retry(n: Int) -> Int {
  fetch() escape {
    Timeout -> if n > 0 { retry(n - 1) } else { 0 }
  }
}
```

```emel
fn poll(max_attempts: Int) -> Message fails Fatal | Exhausted uses { Mailbox } {
  loop next(attempts: 0) {
    receive() escape {
      Timeout -> if attempts < max_attempts { next(attempts + 1) } else { fail Exhausted }
    }
  }
}
```

Today, `[fn.loop]` lists only the body of a function or `loop` expression, the body of each arm of a `match` in tail position, and the last expression of a block in tail position (plus `if`, `&&`, and `||` through their `match` evaluation). The body of an `escape` arm is not in tail position:

- In a top-level `fn` or a local `fn`, a self call in an `escape` arm is not loopified, so `retry(1000000)` exhausts the call stack on JS and WASM (`proposals/loop-expression.md`, "Motivation").
- In a `loop` expression, calling the loop's name in an `escape` arm is rejected with E3111 (``call to `next` is not in tail position`` / ``it is in an arm of this `escape` ``).

To stay in tail position today, a writer has to wrap the result of the `escape` in an intermediate value such as `Option` or `Result` and `match` on it outside the `escape`:

```emel
fn poll(max_attempts: Int) -> Message fails Fatal | Exhausted uses { Mailbox } {
  loop next(attempts: 0) {
    result = Some(receive()) escape {
      Timeout -> None
    }
    result match {
      Some(msg) -> msg
      None      -> if attempts < max_attempts { next(attempts + 1) } else { fail Exhausted }
    }
  }
}
```

This adds boilerplate and an extra wrapper value on every iteration solely to move the call from an `escape` arm into a `match` arm.

There is no semantic reason for `escape` arms to differ from `match` arms once an error has been caught. Unlike the target expression of `escape`, whose failure may still be intercepted by the arms, the body of a matching arm runs after the `escape` has finished intercepting failures from its target. Nothing in the `escape` runs after the arm's body: both its value and any failure it raises pass directly out of the `escape`.

## Proposal

```emel
loop next(remaining: 5) {
  fetch() escape {
    Timeout where remaining > 0 -> next(remaining - 1)
    _                           -> 0
  }
}
```

### Syntax

No change.

### Meaning

When an `escape` expression is in tail position, the body of each of its arms is in tail position (`[fn.loop]`). This applies to every kind of `escape` arm: full error constructors, partial patterns (`NotFound(id: 1) -> ...`), arms with guards, and the wildcard arm `_` (`[error.escape]`). Once an arm's pattern and any guard match, nothing in `escape` runs after the arm's body (while any failure that matches no arm still propagates outward).

- The target expression of `escape` remains not in tail position, because the arms can run after it if it fails.
- The guard of an `escape` arm remains not in tail position, because later arms or the arm's body run after it.
- In a top-level `fn`, a local `fn`, or a `loop` expression, a tail call to itself in an arm of an `escape` in tail position is guaranteed not to consume stack on every target (`[fn.loop]`, `[target.tail-call]`), including when the function contains suspend operations.
- In a `loop` expression, a call to the loop's name in the body of an arm of an `escape` in tail position is allowed. When the `escape` itself is not in tail position (for example, inside the body of a `with`, inside the target of an outer `escape`, or as an operand of an operator), a call in its arm remains a compile error (E3111), with the label naming the construct that makes the `escape` non-tail.

Interactions with other constructs follow directly from the existing rules of `[fn.loop]`:

- **`with` inside the target of `escape`**: `with h = Conn { work(h) } escape { Retry -> next() }`. Any failure raised inside `work(h)` runs the `release` of `h` before control reaches the `escape` arm, so the tail call in the arm does not cross the `with`.
- **`escape` inside `with`**: `with h = Conn { work(h) escape { Retry -> next() } }`. The body of `with` is not a tail position, so the `escape` is not in tail position, and neither are its arms.
- **`with` inside an `escape` arm**: `work() escape { Retry -> with h = Conn { next() } }`. The body of `with` is not a tail position, so `next()` is not in tail position.
- **Nested `escape` inside the target of an outer `escape`**: `{ work() escape { Timeout -> next() } } escape { Fatal -> 0 }`. The target of the outer `escape` is not a tail position, so the inner `escape` is not in tail position, and neither are its arms.
- **Nested `escape` inside an arm of an outer `escape`**: `work() escape { Timeout -> fallback() escape { Fatal -> next() } }`. Both `escape` expressions are in tail position, so the arm of the inner `escape` is in tail position.
- **Postfix `?` and `?T?` (`option-error-operators`)**: The operand of `?` or `?T?` sits inside the target expression of the `escape` it stands for, not in an arm, so it remains not in tail position.

### Typing rules

No change.

## Diagnostics

- [ ] E3111 (changed): remove "an escape arm" from the list of non-tail positions in `[diag.list]`. The label ``it is in an arm of this `escape` `` is no longer emitted; a call in an arm of a non-tail `escape` reports the reason the `escape` itself is not in tail position.

## Compatibility

The change is additive and backward-compatible. No program that compiles today stops compiling or changes its observable result:

- Functions and local functions with self calls in `escape` arms keep their meaning and stop consuming stack.
- `loop` expressions with calls in arms of a tail-position `escape` change from E3111 to compiling and running in constant stack space.

The change can land in a patch release without an experimental feature period (`docs/release.md`).

## Implementation

No prototype yet. The compiler changes are localized to two places:

- `emela-core` (`src/tail.rs`): visit `arm.body` of `Expr::Escape` in `has_tail_self_call` and `rewrite_tail`, without visiting the target `body` or `arm.guard`.
- `emela-resolve` (`src/resolve/lower/loops.rs`, `src/diagnostic.rs`) and `emela-driver` (`src/diagnostic/resolve.rs`): pass the enclosing `Position` (`pos.clone()`) to `arm.body` of `ExprKind::Escape`, and remove `NotTail::EscapeArm`.

The rest of the pipeline already supports `Expr::Recur` / `Term::Recur` inside `escape` arms without structural changes:

- `emela-core` verifier and optimization passes (`ir/verify.rs`, `opt/loop/invariant.rs`, `opt/analysis/ranges.rs`, `opt/analysis/effect.rs`, `opt/reduce/bounds.rs`) already traverse `Expr::Escape` arm bodies (including `Expr::Recur` inside them).
- `emela-codegen-js` (`src/emit/errors.rs`) emits `escape` as two nested labeled blocks and pops `fail_targets` before emitting the arms, so `continue $L;` from an arm jumps directly to the enclosing `for (;;)` loop in both ordinary functions and suspending generators.
- `emela-lir` (`src/from_core/pat.rs`, `src/verify.rs`, `src/heap/rc.rs`, `src/heap/rc_check.rs`, `src/heap/live.rs`, `src/heap/suspend.rs`, `src/heap/defects.rs`) lowers `escape` to `Stmt::Block`, already permits `Term::Recur` across `Stmt::Block` while forbidding it across `Stmt::Protect` and cleanups, drops caught errors and pattern bindings before `Term::Recur`, and preserves liveness across suspension points.
- `emela-codegen-c` and `emela-codegen-wasm` (both direct and suspending state-machine emitters) already branch from `Term::Recur` inside `Stmt::Block` to the enclosing `Stmt::Loop`.

## Alternatives

| Alternative | Why not |
|---|---|
| Keep `escape` arms out of tail position and rely on wrapping (`Some(e) escape { ... -> None }` + `match`, or `?T?` + `match`) | Forces an intermediate wrapper allocation and an extra `match` on every retry iteration, even though nothing in `escape` runs after an arm body. |
| Also treat the body of a `with` whose handlers have no `release` as a tail position | Whether a handler defines `release` is an implementation detail, and `with` still bounds capability lifetimes (`[effect.escape]`). Making tail position depend on the absence of `release` would cause adding a `release` to a handler to break callers' `loop` expressions with E3111. |
| Also treat the body of a nested `loop` expression as a tail position of the enclosing function or `loop` | A `loop` expression is defined as a function of its own (`[fn.loop]`); a call inside it to an enclosing function or `loop` is a call to a different function, not a self call. |

## Prior art

Tail-position handler clauses in abortive exception-handling constructs — where the handler frame is uninstalled before the clause body runs, leaving the protected body non-tail and each handler clause in tail position — are standard in languages with guaranteed tail calls:

- Scheme (R6RS/R7RS): the clauses of `guard` are in tail context when the `guard` expression is in tail context.
- OCaml: the handler clauses of `try ... with` and the `exception` branches of `match ... with` run after removing the exception handler and are in tail position when the enclosing construct is in tail position.
- Erlang: the `catch` clauses of `try ... catch` (without an `after` clause) run outside the protected expression and are in tail position when the `try` expression is in tail position.

## Open questions

## Decision

Approved by Allianaab2m and kisepichu.
