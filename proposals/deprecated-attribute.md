---
title: Warn at the uses of a deprecated declaration, and reject unknown attributes
authors: [Allianaab2m]
status: draft
issue:
touches: [kw.annotation, diag.list, lsp.hover, lsp.completion, fmt.decl]
requires: []
related: [lint-command, state-handler, method-call]
---

# Warn at the uses of a deprecated declaration, and reject unknown attributes

## Summary

- A use of a declaration with `@deprecated("...")` is reported as the warning W2103.
- The argument is one string literal, and it is required. The attribute can be written on top-level declarations except impl, on fields and on variants.
- An attribute that is not built in is a compile error (E1305).

## Motivation

All that `[kw.annotation]` says about `@deprecated(...)` is "Warns at each use site". It does not give the form of the argument, what a use is, or a diagnostic code, and `emela check` of 0.30.0-dev reports nothing for this program (emela-lang/emela#685):

```emel
@deprecated("use `fresh`")
fn stale() -> Int { 1 }

@deprecated
fn no_reason() -> Int { 1 }

@deprcated("a typo")
fn typo() -> Int { 1 }

fn main() {
  _ = dbg(stale() + no_reason() + typo())
  _ = dbg(String.join(["a"], ","))
  ()
}
```

- `String.join`, `State.run` and seven functions of `Std.Http` are `@deprecated` and remain for one minor version. Without a warning, their users learn of it only when the functions are gone and the build fails.
- The same section says that only built-in attributes can be used, but no diagnostic reports another one. A misspelling such as `@deprcated` is ignored without a word.

## Proposal

### Syntax

The grammar does not change. The argument of `@deprecated` is one string literal without interpolation, which says what to use instead.

It can be written on:

- top-level declarations, except impl (E1207, as now)
- fields of types, errors and variants
- variants of enums

Any other argument list, any other position, and a second `@deprecated` on the same declaration are E1301.

### Meaning

- Each name that refers to a deprecated declaration is reported as W2103: in an expression, a pattern, a type, `uses`, `with`, a method call, and where a field is read, constructed, updated or matched by its name.
- The warning does not change the meaning of the program.
- It is not reported:
  - in an import. The uses of the name are reported, so the import would say the same thing twice.
  - inside a declaration that is itself deprecated. The two are removed together.
  - inside dependency Pomes, core and std. The user of a Pome cannot fix them.
- For a deprecated enum, a use of one of its variants is reported too. A program that names only the variants also breaks when the enum is removed.
- It is not a lint: `emela check`, `build`, `run`, `test` and the language server report it.

### Language server

- Hover shows `Deprecated: <message>` before the documentation comment.
- A completion candidate has the tag `CompletionItemTag.Deprecated`.

### Unknown attributes

An attribute whose name is neither in the table of `[kw.annotation]` nor `@borrowed` (`[ext.boundary]`) is E1305 wherever it is written, with a "did you mean" candidate if there is a close name.

## Specification changes

### `[kw.annotation]`

Replace the row of `@deprecated(...)`:

> | `@deprecated("message")` | Top-level declarations except impl, fields, and variants | Each use of the declaration is reported as W2103 |

Replace "Only attributes built into the compiler can be used. Users cannot define new attributes." with:

> Only the attributes in the table below and `@borrowed` (`[ext.boundary]`) can be used. Any other name is a compile error (E1305). Users cannot define new attributes.

Add after the table:

> The argument of `@deprecated` is one string literal without interpolation, which says what to use instead. Any other argument list, `@deprecated` in any other position where an attribute can be written, and a second `@deprecated` on one declaration are compile errors (E1301). On an impl it is E1207, and on a local fn E1212.
>
> A name that refers to a deprecated declaration is reported as W2103, whether it is written in an expression, a pattern, a type, or a clause. For a deprecated enum, so is a name that refers to one of its variants. A field that is read, constructed, updated or matched by its name is a use of the field. The warning does not change the meaning of the program. It is not reported:
>
> - in an import. The uses of the imported name are reported.
> - inside a declaration that is itself deprecated.
> - inside dependency Pomes, core and std.

### `[diag.list]`

Extend E1301 with: "For `@deprecated`: an argument list other than one string literal without interpolation, a position where it cannot be written, or a second one on the same declaration (3.5)", with the message ``expected `@deprecated("message")` ``.

Add:

> | E1305 | | An attribute that is not built in (3.5). At the name. The help is a "did you mean" candidate, if there is one | ``unknown attribute `@deprcated` `` |
>
> | W2103 | | A use of a declaration with `@deprecated` (3.5). At the name. The help is the argument of the attribute: ``= help: use `List.join` `` | `` `String.join` is deprecated `` |

### `[lsp.hover]`

> - If the definition has `@deprecated`, `Deprecated: ` followed by its argument is shown after the code block, before the documentation comment.

### `[lsp.completion]`

> - A candidate whose definition has `@deprecated` has the tag `CompletionItemTag.Deprecated`.

### `[fmt.decl]`

The example `@json("n") name: String` uses an attribute that does not exist. Replace it with `@key("n") name: String`.

## Diagnostics

- W2103 (new): a use of a deprecated declaration
- E1305 (new): an unknown attribute
- E1301 (extended): a malformed or misplaced `@deprecated`

W2103 has no quick fix. The message is free text, so it does not determine a rewrite.

## Compatibility

- `@deprecated` without an argument, with a malformed one or written twice, and unknown attributes compile now and become compile errors. This is a breaking change, so the whole proposal lands in the minor release 0.30, without an experimental feature.
- W2103 is first reported in 0.30, so `String.join`, `State.run` and the deprecated functions of `Std.Http` are removed in 0.31 at the earliest. Each then has a minor version in which its uses are reported.
- In the `.emel` files of emela-lang/emela, all nine uses of `@deprecated` have one string. The only unknown attributes are `@bench` and `@json`, in the test data of the parser and the formatter.

## Implementation

- emela-resolve: keep the message of `@deprecated` on the declaration, and report W2103 where a name is resolved. Fields and method calls are resolved by type checking, which reports theirs.
- E1305 is reported by a check after parsing, so that the test data of the parser and the formatter, which read only the syntax, need not change.
- emela-lsp: hover and completion.
- `emela doc` shows that a declaration is deprecated, with the message. No section of the specification defines its output, so the specification does not change for it.
- Test programs of emela-lang/emela that use `State.run` and `String.join` begin to give warnings.

## Alternatives

- An optional argument. A warning that does not say what to use instead cannot be acted on.
- Arguments for versions, such as `since` or `remove_in`. The message can say it, and no rule for comparing versions is needed.
- A lint. Removing the declaration breaks the build, so the warning has to reach those who only build. `lint-command` decided the same for W1401 and W4401.
- Allowing it on functions of traits and operations of effects. The grammar has no attributes there. Another proposal can add them.
- A warning for unknown attributes. The specification already says that they cannot be used.
- Landing W2103 in a patch release and the errors in 0.30. It would split one change over two releases.

## Prior art

## Open questions

## Decision
