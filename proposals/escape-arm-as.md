---
title: Naming the error of an escape arm with as
authors: [somnicattus]
status: draft
issue:
touches: [grammar.expr, kw.reserved, error.escape, module.resolution, fmt.space, fmt.block, diag.list]
requires: []
related: [escape-wildcard-arm, match-guard-where, implementation-param-patterns]
---

# Naming the error of an escape arm with as

## Summary

The error constructor of an escape arm can be followed by `as name`. The arm matches as before, and the error value it handles is also bound to the name, with the type of that one error: `DecodeError(..) as e -> fail one(e)`. `as` can be written only there. It is not added to the patterns of match arms, of bindings or of parameters, and `_ as e` cannot be written, so no name gets a value of one of several errors.

## Motivation

### The error value of an escape arm

An escape arm cannot be a variable, because a value of one of several errors has no type (`[error.decl]`, `[error.escape]`). The decision of `escape-wildcard-arm` kept the variable arm an error for this reason, and points to the constructors for looking at the error. An arm that needs the error as a value (to fail with it inside another error, to pass it to a function, to show it) rebuilds it from its fields:

```emel
# Today (crates/emela-core/lib/std/dynamic.emel)
fn one_of[A](f: fn() -> A fails DecodeError) -> A fails DecodeErrors {
  f() escape {
    DecodeError(expected:, actual:, path:) -> fail one(DecodeError(expected:, actual:, path:))
  }
}

# With this proposal
fn one_of[A](f: fn() -> A fails DecodeError) -> A fails DecodeErrors {
  f() escape {
    DecodeError(..) as e -> fail one(e)
  }
}
```

An arm that logs the error and fails with it again rebuilds it twice:

```emel
# Today
fn load(id: Int) -> String fails DbError uses { Logger } {
  log <- Logger
  fetch(id) escape {
    DbError(message:, code:) -> {
      log.warn("load #{id}: #{DbError(message:, code:)}")
      fail DbError(message:, code:)
    }
  }
}

# With this proposal
fn load(id: Int) -> String fails DbError uses { Logger } {
  log <- Logger
  fetch(id) escape {
    DbError(..) as e -> {
      log.warn("load #{id}: #{e}")
      fail e
    }
  }
}
```

An error is identified by its tag, and its fields are values (`[error.decl]`), so the rebuilt value equals the one handled. But every field is written again wherever the error is rebuilt, `..` cannot shorten the rebuilding, and a field added to the error has to be added to every arm that rebuilds it.

### Why only escape arms

In the other places that take a pattern, the whole value is already within reach, or a pattern cannot take it apart:

- In an arm of match, the value matched is the scrutinee. When it is a variable, the arm refers to it. A variant is not a type, so a name bound to the whole would have the type of the scrutinee and tell nothing more. Only a part inside a pattern (`Some(Circle(..) as c)`) has no name of its own. Without `as`, the arm rebuilds the part from the names its pattern bound, or binds the part to a variable and matches it again in the body. In the second form, the values the inner match does not take no longer reach the arms below, so their bodies are written again inside the inner match. The search below found no arm that rebuilds a part inside its pattern, and `as` inside patterns can be added later without changing the meaning of `C(..) as e` ("Compatibility").
- A parameter that is taken apart can only take a pattern that always matches, so a parameter of an enum type cannot be taken apart by a variant. The parameter of a declared fn also needs its name, which is the label of the named argument (`[fn.decl]`). The body takes the parameter apart in its first line.
- In an escape arm, no other form gives the value: a variable is E3203, and `_` discards the error.

A search of the `.emel` files of emela-lang/emela (std, core, the examples and the tests, without build output; heuristic, one-line arms only) found 210 escape expressions and about 1,470 arms of match and escape. One arm rebuilds a value it took apart: the arm of `one_of` above. No arm rebuilds a part inside its pattern (`Some((a, b)) -> f((a, b))`). An earlier search of std, core, the examples and `tests/laws` found no match arm whose body matches its variable again, and 5 fns whose body starts by taking a parameter apart, none of which uses the parameter afterwards.

## Proposal

### Syntax

`[grammar.expr]`:

```ebnf
arm        = pattern [ "as" lower_name ] [ "where" expr ] "->" expr
```

- `as lower_name` is written only in an arm of escape whose pattern is an error constructor (`[error.escape]`). After the pattern of an arm of match it is a syntax error (E1117).
- `as` is not part of `pattern`: `Some(x as y)`, and `as` written twice, are syntax errors (E1101), as today.

`[kw.reserved]`: `as` moves from "Reserved, not used yet" to the category Expressions, and the row "Reserved, not used yet" is removed. The sentence below the table becomes: "`as` names the error of an escape arm (`[error.escape]`). It is written only after the error constructor of an escape arm, and it is not an operator. It is also reserved for import aliases."

`[fmt.space]`: one space is placed before and after `as`. `[fmt.block]`: the head of an arm, by which the alignment of `->` is decided, includes the `as` and its name.

### Meaning

In `[error.escape]`:

- An arm whose pattern is an error constructor MAY name the error: `NotFound(..) as e`, `NotFound(id: 0) as e`, `Unauthorized as e`. The arm matches the errors its pattern matches. When it matches, the names of the pattern are bound, and the error value is bound to the name after `as`, with the type of that error (`NotFound`).
- The guard of the arm can refer to the name, as it refers to the names of the pattern (`NotFound(..) as e where e.id > 0`).
- `as` changes nothing else of the arm. The tags removed from E, W3201 and W3101 are decided by the pattern alone, as today.
- `_` cannot be followed by `as` (E3203), and a variable cannot be written, as today. So the name always has the type of one error. A type parameter for a single error type and a set variable are not error constructors, so they cannot be written before `as`, and no name gets a set of errors as its type.
- The name after `as` and a name bound by the pattern are bound in the same arm: the same name in both is E2109.

### Typing rules

No new typing rules. The name after `as` has the error type of the constructor of the arm.

## Diagnostics

- [ ] `as` after the pattern of an arm of match: a syntax error at `as`, "`as` can only follow the error constructor of an escape arm", with the help ``= help: refer to the value matched, or bind it to a name before `match` ``. E1117 (new). E1114 and E1115 are left for `option-type-suffix` (emela-lang/emela#989), as `ensure` left them.
- [ ] `_ as e` in an escape arm: E3203 at `as`, with the message ``a `_` escape arm cannot be named with `as` `` and the help ``= help: handle the error by its constructor: `NotFound(..) as e` ``.
- [ ] `as` inside a pattern, or written twice: E1101, as today.
- [ ] The same name after `as` and in the pattern: E2109. The name after `as` counts as bound in the pattern of its arm (`[diag.list]`, `[module.resolution]`).
- [ ] When the pattern of the arm is itself an error (E2106, E3203), the name after `as` gets no diagnostic of its own. It is still bound, so its uses in the arm are not reported as undefined (E2101).

## Compatibility

`as` is already a reserved word, and every program that writes it today is a syntax error (E1101, E1102 or E1109, by position). No program that compiles now stops compiling or changes meaning. The proposal adds one form in one position, so it is stable from the start and can be released in a patch.

If `as` is later allowed after other patterns, `C(..) as e` in an escape arm keeps its meaning.

Or patterns are not expected to be added. A proposal that adds them has to decide `(NotFound(..) | DbError(..)) as e` in an escape arm, which would name a value of one of several errors. It would forbid `as` on an or pattern in an escape arm, or allow it only when every alternative is the same error.

## Implementation

- Parser: `arm` (`crates/emela-syntax/src/parser/grammar/expressions.rs`) reads an optional `as lower_name` after the pattern and before the guard, into a node of its own. It reads it in arms of match too, and validation reports it there (E1117), as it reports a guard written after `if` (W1401).
- Names: the lowering of arms (`crates/emela-resolve/src/resolve/lower/exprs.rs`) adds the name to the arm's HIR, binds it with the names of the pattern in the same binder (which reports E2109), and makes it visible in the guard and the body.
- Checker: `infer_escape` (`crates/emela-types/src/body.rs`) binds the name to the same type as the pattern, the one made by `fresh_hidden_caps`, so that an error with a field of a capability type keeps its check (E4405), and reports `_ as e` as E3203. The computation of E (`crates/emela-types/src/body/errors.rs`) treats `_ as e` as it treats `_` with a guard, so that E3201 does not follow.
- Code generation: the name is one more binding of the error value the arm matched.
- fmt: one space on each side of `as`.
- Editors: `editors/tree-sitter-emela/grammar.js` adds `as` to `RESERVED` and an optional `as` with a name to `match_arm`, and its highlight queries color `as` as a keyword (`editors/zed/languages/emela/highlights.scm` is copied from them by `editors/zed/sync-queries.sh`). `editors/emela.sublime-syntax`, `editors/nvim/syntax/emela.vim` and `editors/vscode/syntaxes/emela.tmLanguage.json` move `as` from the reserved words without syntax to the keywords.
- The language server shows the type of the name on hover, as for any other binding, and offers it in the completion of the arm (`pat_locals` in `crates/emela-driver/src/ide/complete.rs`).
- The completion list of the language server keeps leaving out `as` (`[lsp.completion]`): it can be written only after the error constructor of an escape arm, where the name that follows is new.

## Alternatives

| Alternative | Reason not taken |
|---|---|
| `as` after every pattern, inside patterns too, and `pattern as name` for the parameters of declarations and loop expressions | The section "Why only escape arms": in match the scrutinee is within reach and a variant is not a type, no arm was found that rebuilds a part inside its pattern, and a parameter can only be taken apart by a pattern that always matches. It would also change the grammar of patterns, of parameters and of the left-hand side of bindings, which the parser reads as an expression (`[grammar.expr]`). It can still be proposed later without changing the meaning of `C(..) as e` |
| A variable with a type, `e: NotFound -> ...` | Cannot also take the fields apart or compare them (`NotFound(id: 0) as e`), and a variable arm is E3203 today |
| One name for the error of every arm, `f() escape e { DecodeError(..) -> fail one(e) }` | `e` would have a different type in each arm (`DecodeError` in one, `NotFound` in another), decided by the arm; no other name in the language gets its type narrowed that way, and a variant is not a type in match either. In an `_` arm `e` would be a value of one of several errors, so a further rule would forbid it there, while the name is still in scope. The arms of escape and match would no longer share one grammar (`[grammar.expr]`). It saves writing the name in each arm, but the search found one arm that rebuilds the error. With `as`, the name follows the constructor that decides its type |
| Allow `_ as e` | `e` would be a value of one of several errors, which has no type. To log any error and fail with it again, the expression is wrapped in a function and run with `Exit.attempt`, the cause is shown with `Cause.to_string`, and `Cause.raise` raises it again (`[task.cause]`); this also receives a defect, which `Cause.raise` raises again as a defect |
| The name first, `e @ NotFound(..)` | Needs a new symbol, and `@` is used by attributes |
| `of` instead of `as` | `of` is the contextual keyword of label declarations (`effect L of E`, `[kw.contextual]`), where it means "L as one of E" |
| An experimental feature first | It adds one form in one position, and no program that compiles now changes |

Using `as` in items of with was rejected before. `capability-identity` rejected it for every named item, because every `with x = ...` would have been rewritten. `named-item-not-by-name` considered it only for a named item that also provides its effect by name, which rewrites no other item, and added no form because no program needed one. Both concerned the form of with items, not the word. `as` here follows the constructor of an escape arm, which is never in an item of a with, and rewrites nothing.

## Prior art

- The pattern first, `p as x`: OCaml, F#, Gleam, Python's match.
- The name first, `x @ p`: Haskell, Rust, Scala.

## Open questions

- Is one arm in std (found by counting one-line arms only) enough reason to add the form, or should the count be extended to arms written on several lines and to programs outside this repository?

## Decision
