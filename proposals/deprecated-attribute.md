---
title: Warn at the uses of a deprecated declaration, and reject unknown attributes
authors: [Allianaab2m]
status: draft
issue: emela-lang/emela#685
touches: [kw.annotation, diag.list, lsp.diagnostics, lsp.hover, lsp.completion, fmt.decl, effect.state, api.string, api.std.state, api.std.http, open.next]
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

- top-level declarations, except impl
- fields of types, errors and variants
- variants of enums

Any other argument list, a string that is empty or has only whitespace, any other position (a field of a handler or a parameter, for example), and a second `@deprecated` on the same declaration, field or variant are E1301. The exceptions are an impl (E1207) and a local fn (E1212), where every attribute is an error already.

### Meaning

- Each name that refers to a deprecated declaration, field or variant is reported as W2103, wherever the name is written. A field that is read, constructed, updated or matched by its name is a use of the field.
- For a deprecated enum, a use of one of its variants is reported too. A program that names only the variants also breaks when the enum is removed. A variant is reported once, at its name, with the message of its own `@deprecated` if it has one and of the enum otherwise.
- For a deprecated trait, a method call of one of its functions is reported too, at the name of the function, and so is a method reference on the right of `by`. Such a call breaks when the trait is removed, but the name of the trait is not in it:

  ```emel
  import Dep.{Pp, Tr}

  fn main() {
    _ = dbg(Pp(x: 1).tr()) # W2103 at `tr`, when the trait Tr is deprecated
    ()
  }
  ```

- The warning does not change the meaning of the program.
- It is not reported:
  - in an import, if the module has another use of the same declaration. That use is where the program is fixed, so the import would say the same thing twice. An import without another use is reported, because it breaks when the declaration is removed.
  - inside a declaration, field or variant that is itself deprecated. The two are removed together.
  - inside an impl, for the type or the trait of the impl, if it is declared in the same Pome. The impl has to stay as long as the declaration does, and it cannot have `@deprecated` itself. An impl for a deprecated type or trait of another Pome is reported.
  - in the Pome that declares it, for a variant in a pattern and for a field in a construction. As long as the variant or the field exists, a match has to cover it and a construction has to give it.
  - inside dependency Pomes, core and std. The user of a Pome cannot fix them.
- It is not a lint: `emela check`, `build`, `run`, `test` and the language server report it.

### Language server

- Hover shows `Deprecated: <message>` directly after the code block. The horizontal rule and the documentation comment follow it.
- A completion candidate has the tag `CompletionItemTag.Deprecated`.
- Both apply to the variants of a deprecated enum and to the functions of a deprecated trait, whose uses are reported.
- The diagnostic W2103 has the tag `DiagnosticTag.Deprecated`.
- Completion after `@` offers `key`, `tag` and `borrowed` too, so that it offers every attribute a user can write.

### Unknown attributes

An attribute whose name is neither in the table of `[kw.annotation]` nor `@borrowed` (`[ext.boundary]`) is E1305, with a "did you mean" candidate if there is a close name. On an impl and on a local fn only E1207 and E1212 are reported, as now: the attribute has to be removed whatever its name is.

## Specification changes

### `[kw.annotation]`

Replace the row of `@deprecated(...)`:

> | `@deprecated("message")` | Top-level declarations except impl; variants of enums; fields of types, errors and variants | Each use of the declaration is reported as W2103 |

Replace "Only attributes built into the compiler can be used. Users cannot define new attributes." with:

> Only the attributes in the table below and `@borrowed` (`[ext.boundary]`) can be used. Any other name is a compile error (E1305), except on an impl and on a local fn, where every attribute is E1207 and E1212. Users cannot define new attributes.

Add after the table:

> The argument of `@deprecated` is one string literal without interpolation, which says what to use instead. Any other argument list, a string that is empty or has only whitespace, `@deprecated` in any other position where an attribute can be written (a field of a handler or a parameter, for example), and a second `@deprecated` on one declaration, field or variant are compile errors (E1301). On an impl it is E1207, and on a local fn E1212.
>
> W2103 is reported at each use of a deprecated declaration, field or variant. The warning does not change the meaning of the program. A use is:
>
> - a name that refers to it, wherever the name is written. A field that is read, constructed, updated or matched by its name is a use of the field.
> - for an enum, also a name that refers to one of its variants.
> - for a trait, also a method call that calls one of its functions (`[type.rules]`), and a method reference to one on the right of `by` (`[trait.impl]`, `[effect.handler]`). It is reported at the name of the function.
>
> A variant is reported once, at the name of the variant, also when it is written after the name of its enum (`Color.Red`). If the variant itself has `@deprecated`, the message and the help are those of the variant, and otherwise those of the enum.
>
> W2103 is not reported:
>
> - at a name in an import, if the module has another use of the same declaration, reported or not. Otherwise it is reported at the name in the import.
> - inside a declaration, field or variant that is itself deprecated.
> - inside an impl, its head included, for the type or the trait of the impl, if that type or trait is declared in the same Pome as the impl.
> - in the Pome that declares it, at the name of a variant in a pattern and at the name of a field in a construction.
> - inside dependency Pomes, core and std.

### `[diag.list]`

Extend E1301 with: "For `@deprecated`: an argument list other than one string literal without interpolation, a string that is empty or has only whitespace, a position where it cannot be written, or a second one on the same declaration, field or variant (3.5)", with the messages ``expected `@deprecated("message")` ``, ``` `@deprecated` can only be placed on a top-level declaration, a variant, or a field of a type, an error or a variant ``` and ``` `@deprecated` can only be placed once ```.

Add:

> | E1305 | | An attribute that is not built in, except on an impl (E1207) and on a local fn (E1212) (3.5). At the name. The help is a "did you mean" candidate, if there is one | ``unknown attribute `@deprcated` `` |
>
> | W2103 | | A use of a declaration, a field or a variant with `@deprecated` (3.5). At the name; for a method call of a function of a deprecated trait, at the name of the function. The help is the argument of the attribute: ``= help: use `List.join` `` | `` `String.join` is deprecated `` |

### `[lsp.diagnostics]`

> - W2103 has the tag `DiagnosticTag.Deprecated`.

### `[lsp.hover]`

> - If the definition has `@deprecated`, `Deprecated: ` followed by its argument is shown as a Markdown paragraph after the code block, without a horizontal rule between them. The documentation comment follows it after its horizontal rule. For a variant without `@deprecated` of a deprecated enum, the argument is that of the enum, and for a function of a deprecated trait, that of the trait.

### `[lsp.completion]`

> - A candidate has the tag `CompletionItemTag.Deprecated` if its definition has `@deprecated`, or if it is a variant of a deprecated enum or a function of a deprecated trait.

The attribute names offered right after `@` become `external`, `export`, `entry`, `test`, `deprecated`, `key`, `tag` and `borrowed`.

### `[fmt.decl]`

The example `@json("n") name: String` uses an attribute that does not exist. Replace it with `@key("n") name: String`.

### `[open.next]`

Replace the item of `State.run` with:

> - [ ] 0.32 at the earliest, so that W2103 is reported for at least one minor version before: `State.run` (8.8), `String.join` (`[api.string]`), and `request`, `add_header`, `header`, `headers`, `encode_query`, `require_ok` and `response` of `Std.Http` (`[api.std.http]`) are removed

### `[effect.state]`, `[api.string]`, `[api.std.state]`, `[api.std.http]`

These say that the deprecated functions remain "for one minor version". They remain "until the version in `[open.next]`" instead.

## Diagnostics

- W2103 (new): a use of a deprecated declaration
- E1305 (new): an unknown attribute
- E1301 (extended): a malformed or misplaced `@deprecated`

W2103 has no quick fix. The message is free text, so it does not determine a rewrite.

## Compatibility

- `@deprecated` without an argument, with a malformed one or written twice, and unknown attributes compile now and become compile errors. This is a breaking change, so the whole proposal lands in the minor release 0.31, without an experimental feature.
- W2103 is first reported in 0.31, so `[open.next]` says that `String.join`, `State.run` and the deprecated functions of `Std.Http` are removed in 0.32 at the earliest. Each then has a minor version in which its uses are reported.
- In the `.emel` files of emela-lang/emela, all nine uses of `@deprecated` have one string. The only unknown attributes are `@bench` and `@json`, in the test data of the parser and the formatter.

## Implementation

- emela-resolve: keep the message of `@deprecated` on the declaration, and report W2103 where a name is resolved. Fields and method calls are resolved by type checking, which reports theirs.
- E1305 is reported by a check after parsing, so that the test data of the parser and the formatter, which read only the syntax, need not change.
- emela-lsp: hover and completion.
- `emela doc` shows that a declaration is deprecated, with the message. No section of the specification defines its output, so the specification does not change for it.
- std itself uses `String.join`: three times in `std/command.emel` and once in `std/process.emel`. Nothing reports these, so they are rewritten with `List.join` in the same change.
- Test programs of emela-lang/emela that use `State.run` and `String.join` begin to give warnings.

## Alternatives

- An optional argument, or an empty string. A warning that does not say what to use instead cannot be acted on.
- Arguments for versions, such as `since` or `remove_in`. The message can say it, and no rule for comparing versions is needed.
- A lint. Removing the declaration breaks the build, so the warning has to reach those who only build. `lint-command` decided the same for W1401 and W4401.
- Reporting every import. A program that uses the name would get the warning twice, and a method call in the module that defines the trait would still get none.
- Reporting nothing in any impl. An impl for a deprecated type or trait of another Pome would break without a warning.
- Not reporting a variant in a pattern or a field in a construction in any Pome. In a Pome that uses the declaration, the warning cannot be removed without `_` or an argument given by position until the variant or the field is gone. It is still reported there, because the program breaks at that point, and nothing else announces it.
- Reporting them in the declaring Pome too. `emela lint` would fail there from the deprecation until the removal, and the ways to avoid it (`_`, arguments by position) lose the check that a match covers later variants.
- Allowing it on functions of traits and operations of effects. The grammar has no attributes there. Another proposal can add them.
- A warning for unknown attributes. The specification already says that they cannot be used.
- Landing W2103 in a patch release and the errors in 0.31. It would split one change over two releases.

## Prior art

## Open questions

## Decision
