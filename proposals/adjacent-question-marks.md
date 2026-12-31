---
title: Two adjacent `?` are a syntax error
authors: [Alliana]
status: accepted
issue:
touches: [grammar.expr, fmt.space, diag.list]
requires: [option-error-operators]
related: []
pr: 192
decided: 2026-12-31
implementation: emela-lang/emela#1792
---

# Two adjacent `?` are a syntax error

## Summary

Two `?` with nothing between them (`e?Boom??Late?`, `e??`) become a syntax error, E1118. Whitespace or a parenthesis separates them (`e?Boom? ?Late?`), and `emela fmt` writes one space there. This is decided before `option-error-operators` becomes stable, so that `??` stays free for a later operator.

## Motivation

A postfix `?` can follow another. The first `?` below ends `?Boom?`, and the second begins `?Late?`:

```emel
error Boom derive Show

error Late derive Show

fn risky(n: Int) -> Int fails Boom | Late {
  if n == 1 { fail Boom } else if n == 2 { fail Late } else { n }
}

fn both(n: Int) -> Result[Result[Int, Boom], Late] { risky(n)?Boom??Late? }
```

This compiles today, also when it is written `risky(n)?Boom? ?Late?`, which `emela fmt` rewrites to the form above (checked with `0.30.0-dev+9f70b09`).

- The form is hard to read: `??` looks like one symbol, and which `?` belongs to which name is found only by counting from the left.
- emela-lang/spec#14 proposes an operator `??`. Tokens are split by longest match (`[grammar.lex]`), so with such a token `e?Boom??Late?` no longer reads as two postfix operators. While `option-error-operators` is experimental, this can change in any version. Once it is stable, it is a breaking change, and it would hit the form that the formatter itself writes.

Whether to add `??` is not decided here. The rule is worth having without it, for the first reason.

## Proposal

### Syntax

- Two `?` MUST NOT be adjacent in an expression. It does not matter whether each is a postfix `?` or the opening or closing `?` of `?T?`. Whitespace or a parenthesis separates them: `e?A? ?B?`, `e?A? ?`, `e? ?`, `(e?A?)?B?`.
- The rule is about `?` only. `e?A?!` and `e!?` are unchanged.
- A line break still MUST NOT precede a postfix `?` (`[fn.operator]`), so the whitespace is on the same line.

`emela fmt` writes one space between a `?` and the postfix `?` or `?T?` after it, and no space before the other postfix operators, as today.

### Meaning

Unchanged. `e?A? ?B?` is `(e?A?)?B?`.

### Typing rules

Unchanged.

## Diagnostics

- E1118 (new, experimental `option-error-operators`): two adjacent `?`. It points at both. ``two `?` cannot be adjacent``, with ``= help: write a space between them: `? ?` ``. It is reported once for a run of `?`, and the operators are still read as postfix operators, so no other syntax error follows from it. In a module that does not enable the feature, only the E1109 of the feature is reported.

## Compatibility

Only programs that enable `option-error-operators` are affected, and experimental features are outside the compatibility guarantees (`[intro.experimental]`). A program with adjacent `?` stops compiling, and adding a space restores its meaning. No program changes meaning silently.

The change is released no later than the version in which `option-error-operators` becomes stable. That is planned for 0.30.0.

## Implementation

- `emela-syntax`: E1118 in the validation of the postfix operators. The tree does not change.
- `emela-fmt`: a space between a `?` and the postfix `?` or `?T?` after it.
- The tree-sitter grammar reads both forms and does not change.

## Alternatives

- **Leave the form as it is.** If an operator `??` is added later, programs that the formatter wrote stop compiling in a stable language.
- **Change only the formatter.** The output would be readable, but a source with adjacent `?` would still compile, and an operator `??` would still break it.
- **Forbid a postfix `?` after another without parentheses**, so that only `(e?A?)?B?` is written. Whitespace is enough to keep `??` free, and the parentheses add no information, since postfix operators apply from the left.
- **Have the formatter rewrite adjacent `?`**, as it does for E1406. The form is rare: no Emela source of emela-lang/emela contains it. A help is enough, and a rewrite would have to be removed if `??` became a token.

## Prior art

Longest-match tokenization: a sequence of short tokens is read as one longer token as soon as that token exists. Requiring a separator between the short tokens keeps the longer one free.

## Open questions

## Decision

Adopted by Allianaab2m without the approval of the language's author or of two members of the Core team.
