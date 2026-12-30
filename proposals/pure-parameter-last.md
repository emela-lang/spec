---
title: A Pure set type parameter receives an element last
authors: [Alliana]
status: accepted
issue: emela-lang/emela#1593
touches: [type.rules, open.list]
requires: [set-parameter-choice]
related: []
pr: 141
decided: 2026-12-30
implementation: emela-lang/emela#1601
---

# A Pure set type parameter receives an element last

## Summary

When an element can go into one of several set type parameters, those that have to be `Pure` are now taken after those that have to be `Immediate`, whatever the order of declaration. An effect that is Immediate no longer goes into a `Pure` parameter when an `Immediate` one can take it.

## Motivation

`set-parameter-choice` takes the parameters that have to be `Immediate` or `Pure` after the others, but keeps the order of declaration among them. A correct program is then rejected:

```emel
effect Log {
  fn info(text: String) -> ()
}

type Node[M](mount: fn() -> () fails {} uses { M })

fn parts[Q: Pure, R: Immediate](node: Node[{ Q, R }]) -> () {
  ()
}

fn give(node: Node[Log]) -> () {
  parts(node)
}
```

`Log` goes into `Q` and is E4302, although `R` can take it. With `[R: Immediate, Q: Pure]` the program is accepted. The specification lists this as a limit of the approximation.

## Proposal

### Syntax

No change.

### Meaning

No change.

### Typing rules

The parameters are taken in the order in which they are declared, except that those that have to be `Immediate` come after the others, and those that have to be `Pure` last. The rest of the rule stays.

A set that is Pure is Immediate (`[type.effect-bound]`), so this is the order from the weakest constraint to the strongest. What a parameter cannot take because of its constraint, no later one can take either. The choice therefore does not have to look at whether an element is Immediate or Pure, and the limit is removed from `[type.rules]`.

| Declaration | Passed to `Node[{ Q, R }]` | Now | Before |
|---|---|---|---|
| `[Q: Pure, R: Immediate]` | an effect that is Immediate | `R` | `Q`, and E4302 |
| `[R: Immediate, Q: Pure]` | an effect that is Immediate | `R` | `R` |
| `[Q: Pure, R: Immediate]` | an effect that may suspend | `R`, and E4302 | `Q`, and E4302 |

## Diagnostics

No code is added, changed or removed. E4302 is reported for fewer programs. When no parameter can take an effect, it can name the `Immediate` parameter instead of the `Pure` one.

## Compatibility

Only sets with both a `Pure` and an `Immediate` set type parameter are affected, where the `Pure` one is declared first. There, a host kind, which either can take, goes into the `Immediate` parameter unless a limit prevents it, so inferred types can differ. `set-parameter-choice` is not in a release yet; both can be in the same one.

## Implementation

`emela-types` (`body/errors.rs`): the parameters are sorted by constraint. A prototype exists, with a test for both orders of declaration and for an effect that neither can take.

## Alternatives

| Alternative | Why not |
|---|---|
| Keep the order of declaration, and say so in the specification | Exchanging two type parameters should not decide whether a call is accepted. |
| Check for each element whether it satisfies the constraint of the parameter | It gives the same result as the order, with another condition in the rule. |

## Prior art

None. The order follows from the inclusion of the two built-in constraints of Emela.

## Open questions

## Decision

Adopted by Allianaab2m without the approval of the language's author or of two members of the Core team.
