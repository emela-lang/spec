---
title: provide and finally in the init of a handler
authors: [Alliana]
status: draft
issue:
touches: [intro.experimental, kw.reserved, kw.future, grammar.expr, effect.handler, effect.external, effect.provide (new), type.rules, task.group, task.interrupt, dyn.with, dyn.defect, lib.layers, api.std.scope (new), diag.list]
requires: []
related: [handler-member, capability-identity, handler-init-arguments, handler-value-by-self, experimental-features, ensure, future-reserved-words]
---

# provide and finally in the init of a handler

## Summary

- An init ends with `provide v` instead of returning the value of the handler. The body of the with runs at the `provide`, and then the init finishes: the `finally` block attached to the `provide` runs, and the withs inside the init that enclose the `provide` release their items.
- `provide` can be written only in a *provide position* (the tail of the init, followed through if, match, ensure, blocks and the bodies of withs), and every provide position is a `provide` or an expression of type Never. On every path that ends normally, `provide` runs exactly once, as a property of the syntax.
- `finally(outcome)` receives how the body of the with ended (`Done`, `Failed(kind)`, `Interrupted`), so a transaction can commit or roll back. A `finally` block MAY fail: when the body ended with a value, its error is the result of the with.
- The operations of a handler resolve the effects they use by name at the `provide`. An effect that the init provides around its `provide` is hidden from the with that opens the handler.
- It is an experimental feature, `scoped-fn`. When it becomes stable, `release`, an init without `provide`, and opening a handler member as an expression inside an init are deprecated.

## Motivation

### init and release cannot wrap the body

An init returns the handler value and a release runs when the with ends, but nothing runs *around* the body. Code that needs to see how the body ended, or that keeps something open for exactly the duration of the body, has no place to be written.

- A transaction commits when the body ends with a value and rolls back otherwise. The release does not know which happened (`[effect.handler]`).
- An init that opens a handler inside a with of its own cannot keep it: the capability made by that with cannot be recorded in `Self(...)` (E4405, `[effect.handler]`), because the with ends before the body of the outer with runs. The rules that let a handler member opened inside an init outlive the init (`[effect.handler]`, `[dyn.with]`) exist to work around this, and they have gaps (emela#1071, emela#946).

```emel
handler TxUsers(tx: use Tx): Users {
  init(url: String) {
    with db = Pg(url) { # db ends here, before the body of the outer with
      Self(tx: db.Begin()) # E4405
    }
  }
}
```

### Hiding what a handler needs

The requirements of a handler (requires(H), `[type.rules]`) are satisfied where the handler is opened, so every effect that its operations use appears in the R of the with that opens it. A handler that needs a retry policy or a clock of its own cannot provide it to itself. With `provide`, its init opens what it needs in a with around the `provide`, and only the rest reaches the with that opens it.

## Proposal

### Syntax

```emel
handler Pg(conn: Connection): Users {
  init(url: String) {
    conn = pg_connect(url)
    provide Self(conn:) finally { pg_close(conn) }
  }

  fn find(id) { ... self.conn ... }
}

handler PgTx(conn: Connection): Tx {
  init(conn: Connection) {
    pg_begin(conn)
    provide Self(conn:) finally(outcome) {
      outcome match {
        Outcome.Done -> pg_commit(conn)
        _            -> pg_rollback(conn)
      }
    }
  }

  ...
}
```

```ebnf
expr = ... | "provide" expr [ "finally" [ "(" lower_name ")" ] block ]
```

- `provide` becomes a reserved word (`[kw.reserved]`). `finally` is already in `[kw.future]` (emela#1057).

### Meaning

#### Provide positions

The provide positions of an init are:

- the last expression of its body,
- the last expression of each branch of an if or a match in a provide position,
- the last expression of the body of a with in a provide position,
- the last expression of the rest and of the instead block of an ensure statement whose block is in a provide position (`[fn.ensure]`),
- the last expression of a block expression in a provide position.

Every provide position MUST be a `provide` or an expression of type Never (`fail`, `panic`, a call that returns Never). A `provide` anywhere else is a compile error (E4016), and so is a provide position that is neither (E4017). In particular, the target and the arms of an `escape`, the right-hand side of `&&` and `||`, and the bodies of anonymous functions, local fns and loop expressions are not provide positions. The tail positions of `[fn.loop]` are a different notion: the body of a with is not a tail position, and it can be a provide position.

As a result, on every path through the init that ends normally, exactly one `provide` runs. On a path that ends with an error, a defect or an interruption before reaching a `provide`, no `provide` runs and no `finally` block runs.

The target of an `escape` is excluded because the body of the with runs inside the `provide`: an error of the body would leave through the `provide` and could be caught by an escape of the init, which the type of the body does not show.

#### Running an item

`with x = H(a) { body }` (and the same item without a name) runs in this order:

1. The arguments a are evaluated, outside the with.
2. The init of H runs until it reaches a `provide`. The withs of the init that enclose the `provide` have opened their items.
3. The body of the with runs.
4. The `finally` block of the `provide`, if any, runs with the outcome of the body.
5. The withs of the init that enclose the `provide` release their items, from the inside out (`[dyn.with]`).
6. The result of the body (a value, an error, a defect or an interruption) is the result of the with, unless step 4 or 5 fails or ends with a defect (below).

In a with of several items, the body of an item, in steps 3 to 6, is the rest of the with: the items opened after it, and the body.

#### finally

The outcome is a value of `enum Outcome { Done, Failed(CauseKind), Interrupted }` of `Std.Scope` (`[api.std.scope]`): the body ended with a value, with an error (`Failed(Fail)`) or a defect (`Failed(Die)`) (`CauseKind`, `[api.std.cause]`), or by unwinding as interrupted. It carries no value and no cause: the init cannot see or change the result of the body.

`finally { ... }` does not bind the outcome; `finally(o) { ... }` binds it to the name o. No other pattern can be written.

A `finally` block MAY suspend, is not interrupted (`[task.interrupt]`), and runs in the cases in which a release runs (`[dyn.with]`). Its value is discarded.

A `finally` block MAY fail, unlike a `release` (E4007). Its error or defect is merged with the result so far, which is the result of the body after the `finally` blocks and releases that ran before it:

| Result so far | The `finally` block fails with an error | The `finally` block ends with a defect (`[dyn.defect]`) |
|---|---|---|
| A value | The error is the result | The defect is the result |
| An error | The result stays; the error is added as a note | The defect is the result |
| A defect | The result stays; the error is added as a note | The result stays; the defect is added as a note |
| An interruption | The result stays; the error is added as a note | The defect is the result |

The remaining `finally` blocks and releases run in every case, and the outcome they receive is that of the result so far: after a `finally` block has failed, an enclosing one receives `Failed(Fail)`. The E of a `finally` block is a part of the E of the init, so the caller receives its error with an escape around the with:

```emel
with tx = PgTx(conn) { transfer(tx) } escape {
  CommitFailed -> retry_later()
}
```

#### The value of an init

- The value v of `provide v` is a value of the handler, made with `Self(...)`. The item provides the effects after the colon of the handler, as now (`[effect.with]`).
- An init that has no `provide` is the current form (it returns `Self(...)`, and the handler may have a `release`), and keeps its meaning. A handler whose init has a `provide` cannot have a `release` (E4018). The current form is deprecated when the feature becomes stable ("Compatibility").
- A handler without init is not changed.

#### Inner handlers and handlers opened in an init

- The init of an inner handler follows the same rules. It still MUST take the parameters of its handler member, with the same names and types (`[effect.handler]`). How a handler member is opened as an item (`E.M(a)`, `c.M(a)`) does not change, and the `fails` of its declaration covers its `finally` blocks.
- Opening a handler member as an expression inside an init (`r = E.M(a)`) cannot be written in an init that has a `provide` (E4019), and is deprecated with the current form. It is written as an item of a with that encloses the `provide`. The order of release is the same: the `finally` block runs first, and then the handler opened is released.

```emel
init {
  with r = Files.Open("a") {
    provide Self(inner: r)
  }
}
```

#### Operations resolve their effects at the provide

The effects that the operations of a handler use by name are resolved at the `provide`, in the environment of the init at that point: the handlers that the withs of the init enclosing the `provide` provide by name, and, outside them, those provided where the item is written. The same holds for the effects that a `finally` block uses.

```emel
handler Pg(conn: Connection): Users {
  init(url: String) {
    with Retry3 { # RetryPolicy, for the operations only
      conn = pg_connect(url)
      provide Self(conn:) finally { pg_close(conn) }
    }
  }

  fn find(id) {
    retry <- RetryPolicy # Retry3
    log <- Logger # from where Pg is opened
    ...
  }
}
```

#### Capabilities inside the value

A value provided by `provide` MAY record a capability made by a with of the init that encloses the `provide`. Those withs end after the body of the with that opened the handler (steps 3 to 5 above), so the capability outlives every use of the handler. The rule of `[effect.handler]` against recording, in `Self(...)`, a capability made by a with inside the init (E4405) no longer applies to a with that encloses the `provide`.

The body cannot reach that capability: the fields of a handler are read only through `self`, the result of an operation cannot contain a capability or a capability-bound type of another effect (E4406), and the `fails` of an operation and the types of its function parameters are fixed in the declaration of the effect.

#### Tasks

When the body of a `Task.Group` with inside an init contains the `provide`, the body of the group is the body of the with that opened the handler. A failure of a task reaches that body as an interruption, which no escape catches, and becomes the failure of the with of the group, and so of the item that opened the handler. The `finally` block receives `Interrupted`.

This is how a group already runs on every target (checked with 0.29.1 on js, native and wasm: an `_` arm of an escape in the body does not run when a task fails). `[task.group]` says that the body "fails there with that cause", which reads as a failure that an escape in the body could catch; its text is changed to say that the body is interrupted there.

### Typing rules

- requires(H) (`[type.rules]`) is the union of the R of the init up to each `provide`, the R of each `finally` block, and the R of the operations without the effects that the withs enclosing the `provide` provide by name. With several `provide`s, it is the union over them.
- The E of the init is the union of the E up to each `provide` and the E of each `finally` block.
- `provide` is checked by the rule of provide positions, and has no type of its own.
- The External of the module of H is removed from the R of a `finally` block, as it is from the init (`[effect.external]`).
- For E4303, the body of an init includes its `finally` blocks.

## Diagnostics

- [ ] E4016 (new): `provide` outside a provide position, or outside an init
- [ ] E4017 (new): in an init that has a `provide`, a provide position that is neither `provide` nor of type Never (help, for a loop expression: bind its value and `provide` after it)
- [ ] E4018 (new): `release` in a handler whose init has a `provide`
- [ ] E4019 (new): a handler member opened as an expression in an init that has a `provide`
- [ ] E1109 at `provide Self(...)` in a module that does not enable the feature, with the note and the help of an experimental feature
- [ ] When the feature becomes stable: warnings, and then errors, for an init without `provide`, for `release`, and for a handler member opened as an expression inside an init. Codes to be assigned

## Compatibility

- It is released first as the experimental feature `scoped-fn` (`[intro.experimental]`). Later proposals can add to the same feature. While it is experimental, the current form keeps its meaning without a warning, also in a module that enables the feature, and no program changes.
- `provide` becomes a reserved word when the feature becomes stable, without a period in `[kw.future]`. Before that it is reserved only in a module that enables it. No `.emel` source of emela-lang/emela uses it as an identifier.
- The current form is warned about from the minor version in which the feature becomes stable (0.30 at the earliest), and is an error from the next minor version. It is not changed before the warning has been out for one minor version.
- `init { S; Self(f) }` with `release { R }` is rewritten to `init { S; v = Self(f); provide v finally { R[self := v] } }`, for each tail expression of the init. `r = E.M(a)` in an init is rewritten to a with around the rest of the block. The language server offers these as quick fixes, except where R uses `self` other than to read a field, and where the handler opened leaves a branch of an if or a match.
- An init of the current form has its `provide` at its end and no with around it, so its operations resolve their effects as now.
- The change of the text of `[task.group]` is not experimental. It describes what every target does in 0.29.1.

## Implementation

- Because every `provide` is in a provide position, an init can be compiled without continuations, into a function `acquire(a) -> (value, finish)`, where finish takes the outcome. The withs of the init on the path to the `provide` are opened by acquire and their releases go into finish, after the `finally` block. An item becomes acquire, the body, then finish. The same lowering serves the js, wasm and native targets.
- In emela-core, the value of a handler already captures the evidence table where it is made (`Callee::Op`: "No evidence table is passed (the operation body's effects were fixed by `with`)"). It is made at the `provide` instead.
- The release of a `WithBind` takes the outcome, and MAY fail.

## Alternatives

- **A `finally` block that cannot fail, as a release, or a separate clause for the end with a value (`provide v then { commit } finally { ... }`).** Without errors, a failed commit is either hidden or a defect. A separate clause makes the two roles explicit, at the cost of one more concept; the outcome already tells them apart.
- **Allowing `provide` in the target of `escape`.** The init would catch the errors of the body of the with.
- **A separate named opener beside `init`, with `init` as it is.** It keeps two ways to write the same thing, and the name of the opener gets a meaning by convention.

## Prior art

Checked on 2026-12-18.

- **Python, `contextlib.contextmanager`.** The generator "must yield exactly one value", bound by `as`. An exception of the body "is reraised inside the generator at the point where the yield occurred", so a `try` around the `yield` can suppress it. Yielding zero or two times is detected at run time (`RuntimeError`: "generator didn't yield", "generator didn't stop", "generator didn't stop after throw()" in `Lib/contextlib.py`). A provide position makes exactly one `provide` a property of the syntax, and keeps `provide` out of the target of an escape, so that an init cannot suppress an error of the body. <https://docs.python.org/3/library/contextlib.html#contextlib.contextmanager>
- **Java, try-with-resources.** "Resources are closed in the reverse order from that in which they were initialized"; an exception of `close()` while another propagates is added with `addSuppressed` (JLS 14.20.3.1). An error of a `finally` block is the result when the body ended with a value, and a note otherwise. <https://docs.oracle.com/javase/specs/jls/se21/html/jls-14.html#jls-14.20.3>
- **Kotlin, `use`.** Closes the resource "whether an exception is thrown or not"; on the JVM a `close()` exception is added as suppressed when the block threw (`closeFinally` in the standard library). The resource is an object with a `close` method; acquiring is outside `use`. <https://kotlinlang.org/api/core/kotlin-stdlib/kotlin.io/use.html>
- **Effect-TS, `acquireRelease`.** The release receives the resource and the `Exit` of the scope, and its type has no error (`Effect<unknown, never, R2>`). `Outcome` carries less than `Exit`: no value and no cause. <https://effect.website/docs/resource-management/scope/>
- **Koka, `finally` and `initially`.** `finally(fin, action)` runs `fin` "when either returning normally, or when unwinding for a non-resuming operation"; `initially` runs again each time a resumption is resumed more than once. Emela has one-shot continuations only, so a `finally` block runs at most once. <https://koka-lang.github.io/koka/doc/book.html#sec-resource>

## Open questions

## Decision
