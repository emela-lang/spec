---
title: A lint for self calls that only look like tail calls
authors: [Alliana]
status: implemented
issue: emela-lang/emela#1551
touches: [fn.loop, diag.list]
requires: []
related: [lint-command, loop-expression, escape-arm-tail-position, option-error-operators]
pr: 121
decided: 2026-12-30
implementation: emela-lang/emela#1572
---

# A lint for self calls that only look like tail calls

## Summary

`emela lint` reports a call of a function to itself that looks like a tail call but is inside the target of an `escape` or the body of a `with`, where it is not guaranteed not to consume stack (W3102). `[fn.loop]` already says that the linter warns about it, but gives neither a code nor a definition of "looks like a tail call". This proposal adds both.

## Motivation

`[fn.loop]` says:

> The linter warns that a call to the function itself that looks like a tail call inside the target of an escape or the body of a with is "not guaranteed".

`[diag.list]` has no code or message for it, and no command reports anything. The two functions below pass `emela check` and `emela lint` without a diagnostic:

```emel
fn count(n: Int) -> Int fails Stop {
  if n < 0 { fail Stop }
  if n == 0 { 0 } else { count(n - 1) escape { Stop -> 0 } }
}

fn walk(n: Int) -> Int {
  if n == 0 { 0 } else { with Quiet { walk(n - 1) } }
}
```

In each, the call is the last thing written in its block, so it reads as a loop. Each call in fact leaves a frame, for the arms of the `escape` or the release of the `with`. With 0.30.0-dev, `count(1000000)` exhausts the call stack on JS, native and WASM, and `walk(1000000)` does on JS and WASM. Small inputs in a test do not show it.

A loop expression checks this at compile time (E3111), but only for a recursion that is written as one. The mistake is made by a writer who believes that the recursion already is a loop.

## Proposal

### Syntax

No change.

### Meaning

No change. The tail positions stay as they are.

A call to the function itself *looks like a tail call* when it would be in tail position if the target of an `escape` were in the position of the `escape`, and the body of a `with` in the position of the `with`, at any depth of nesting. `emela lint` reports a call that looks like a tail call and is not in tail position.

| Position of the call, in a function body that ends with the expression | W3102 |
|---|---|
| The target of an `escape` | reported |
| The body of a `with`, whether or not its handlers have a release, and also when it opens no handler (`with x = E`) | reported |
| An `escape` or a `with` inside another one | reported once, with the label at the innermost |
| The body of an arm of an `escape` in tail position | a tail call |
| The body of an arm of an `escape` that is itself in the body of a `with` or the target of another `escape` | reported, with the label at that `with` or `escape` |
| Inside these, the arms of a `match`, both branches of an `if`, the right-hand side of `&&` and `\|\|`, the last expression of a block, the rest and the instead block of an ensure statement | reported |
| Inside these, a scrutinee, a condition, a guard, an operand, an argument, the right-hand side of a binding, a statement that is not the last | not reported |
| The arguments of an item of a `with` | not reported |
| The operand of postfix `!`, `?` and `?T?` | not reported |
| The body of an anonymous function, a local fn or a loop expression inside the function | not a call to the function itself |

- The function is a top-level fn or a local fn. The body of a local fn is examined for calls to that local fn, wherever the local fn is declared.
- The call is written with the name, with a pipe into the name (`n - 1 |> walk`), or as a method call that calls the function (`b.walk(n - 1)`).
- A call to the name of a loop expression in these positions stays E3111. A program with an error has no lints (`[cmd.lint]`), so the two are never reported together.
- A call inside a function of an impl or a handler to the trait function or the operation that it implements is not reported.

`[fn.loop]` also says that the linter treats a call in the operand of postfix `?` as a call inside the target of an escape. No program has such a call: the operand has the type `A` of the result of the function, and the whole has the type `Option[A]` or `Result[A, T]`, so the whole cannot be the result of the function (E3001, or E3002 when the return type is inferred). The sentence is replaced with one that says so.

### A recursion that is meant to nest

A recursion can be meant to open one `with` in each call, and its depth is then small:

```emel
fn nested(depth: Int, f: fn() -> Int) -> Int {
  if depth == 0 {
    f()
  } else {
    with Quiet {
      result = nested(depth - 1, f)
      result
    }
  }
}
```

Binding the result says that something can run after the call, and the call no longer looks like a tail call. No attribute or setting is added. The binding can look redundant, so a later lint about redundant bindings must not report one that has this effect.

### Typing rules

No change.

## Diagnostics

- W3102, new, a lint: a call of a function to itself that looks like a tail call, inside the target of an `escape` or the body of a `with`.
  - Message: ``self call to `walk` is not guaranteed to run in constant stack space``. It is reported at the call.
  - Label, at the innermost `escape` or `with`: ``the arms of this `escape` can run after it``, or ``the body of a `with` is not in tail position``. E3111 uses the same labels. The label of a `with` does not name the release, because a `with` can have none (`x = E`, or a handler without a release).
  - Help: ``= help: write the `with` outside the recursion, or bind the result of the call to a name if the recursion is not meant as a loop``, or the same with `escape`.
  - No quick fix. Writing the `escape` or the `with` outside the recursion changes what the program does, and only the writer knows whether the recursion is a loop.

The code is in E31xx, calls and patterns, with E3111. It is not E3111 itself: a warning code and an error code are different codes.

## Compatibility

No program stops compiling or changes meaning, so the lint can be released in a patch. `emela lint` exits with 1 for a project in which it reports the lint, so a CI job that runs it can start to fail.

The prototype reports nothing in the bundled core, Std and Rootstock (49 modules), in the examples and in the laws of emela-lang/emela. In the 215 test programs of the C backend it reports one call, in a test that nests a `with` on purpose.

## Implementation

- emela-driver (`check/lints.rs`): a walk over the HIR of each function, after type checking, which gives the method calls. The labels are shared with E3111. The lints of a file are ordered by position.
- No change in the other crates.

## Alternatives

| Alternative | Why not |
|---|---|
| A warning of `emela check`, also shown by `emela build` and `emela run` | The program is correct for small inputs, and every recursion that nests on purpose would be reported on every build. The cost of a lint is that a writer who does not run `emela lint` and does not see the reports of the language server learns of the problem only when the stack is exhausted. |
| Make every such call a compile error | It is a correct program, and a recursion of small depth is fine. A loop expression is how a writer asks for the error. |
| Report only a `with` whose handlers have a release | The body of a `with` is not a tail position for any handler (`[fn.loop]`), and adding a release to a handler would then add warnings to its users. |
| Report every self call that is not a tail call | `1 + length(rest)` and a recursion over a tree do not look like loops, and the reports about them would hide the others. |
| An attribute that turns the lint off for a function | Binding the result does it without new syntax, at the call that it is about. An attribute would be a way to turn off lints in general, which is a decision of its own, and it can still be added when other lints need it. |
| Report a call inside an impl or a handler to the function that it implements | `[fn.loop]` does not say whether such a call is a call to the function itself. With 0.30.0-dev it consumes stack on JS even in tail position, so moving the `with` outside the recursion, as the help says, would not remove the problem. Whether the guarantee covers it is decided first, separately; this lint can then be extended. |
| Point the label at the outermost `escape` or `with` | E3111 points at the innermost. Once that is moved out, the next one is reported. |
| Report tail calls between mutually recursive functions in the same proposal | `[fn.loop]` has a separate sentence for them, and they need a definition of their own (emela-lang/emela#265). |

## Prior art

An annotation or a call form that makes the compiler check for a tail call is common in languages that eliminate them: `@tailrec` in Scala, `tailrec` in Kotlin, and `[@tailcall]` in OCaml. The counterpart here is the loop expression. This lint is for the recursions on which nothing is written.

## Open questions

## Decision

Adopted by Allianaab2m without the approval of the language's author or of two members of the Core team.
