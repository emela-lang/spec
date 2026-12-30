---
title: Which set type parameter receives an element
authors: [Alliana]
status: implemented
issue:
touches: [type.rules, open.list]
requires: []
related: []
pr: 139
decided: 2026-12-30
implementation: emela-lang/emela#1594
---

# Which set type parameter receives an element

## Summary

When a set with two or more set type parameters (`Node[{ M, R }]`, `fails E | F`) has to contain an element that is not written out in it, the element goes into the first parameter whose limits allow it, unless another constraint already puts it into one, and not always into the first one. This decides `[open.list]` #28 and accepts correct programs that are now rejected with E3201, E4301 or E4302.

## Motivation

`[type.rules]` puts everything that is not written out into the first set type parameter, and says that later checks can then report a compile error. `[open.list]` #28 records that this rejects correct programs:

```emel
type Node[M](mount: fn() -> () fails {} uses { M })

fn widen[M, R](node: Node[M]) -> Node[{ M, R }] {
  Node(mount: || (node.mount)())
}

fn widened[M, R](node: Node[M]) -> Node[{ M, R }] {
  same = widen(node)
  same
}
```

The argument decides the `M` of `widen`, so what the result has besides it can only be its `R`. Putting it into `M` is E4301, although an assignment that satisfies every constraint exists. The same happens when the first parameter has to be `Immediate` and the element may suspend (E4302), and with sets of errors (E3201).

A type for a tree of components needs such a set: one parameter for the effects of the children and one for those of the component itself.

## Proposal

### Syntax

No change.

### Meaning

No change at run time. Sets are not values.

### Typing rules

The rule applies wherever a set has to be contained in one with two or more set type parameters: a function passed to a parameter, and the type arguments of a named type.

A set type parameter is *limited* by a set when it has to be contained in it, directly or through other set type parameters, and that set has no set that is still to be determined. The type arguments of an argument, a written return type and a written annotation give such limits.

An element that is not written out goes into one parameter, chosen in this order:

1. If the other constraints already put the element into one of the parameters, it goes into no other.
2. Otherwise it goes into the first parameter all of whose limits contain it. The parameters are taken in the order in which they are declared, those that have to be `Immediate` or `Pure` after the others.
3. If there is none, it goes into the first parameter in that order, and the constraint that does not hold is reported.

A set that is itself still to be determined is one element here. It goes into one parameter as a whole, and a limit of the parameter contains it when the limit contains one of the limits of that set, without the elements that are written out.

| Declaration | Passed | Goes to |
|---|---|---|
| `[E, F]`, `Try[E \| F]` or `Try[F \| E]` | `Missing`, no limits | `E` |
| `[E, F]`, `Try[E \| F]` | `Missing`, `E` limited by `{}` | `F` |
| `[E, F]`, `fn() -> Int fails F` and `fn() -> Int fails E \| F` | `Missing` to both | `F` only |
| `[R: Immediate, M]`, `Node[{ R, M }]` | an effect, no limits | `M` |
| `[Q: Immediate, R: Immediate]`, `Node[{ Q, R }]` | an effect that may suspend | `Q`, and E4302 |

The rule is still an approximation, in two ways.

Whether an element is `Immediate` or `Pure` is not looked at when a parameter is chosen. With `[Q: Pure, R: Immediate]`, an effect that is Immediate goes into `Q` and is E4302, although `R` could take it. With `[R: Immediate, Q: Pure]` it goes into `R` and is accepted.

A set that is still to be determined is not divided:

```emel
error Missing

error Late

type Try[E](run: fn() -> Int fails E uses {})

type Split[A, B](first: Try[A], second: Try[B])

fn same[E](run: fn() -> Int fails E uses {}) -> Try[E] {
  Try(run: run)
}

fn split[E, F](t: Try[E | F]) -> Split[E, F] {
  Split(first: Try(run: || 1), second: Try(run: || 2))
}

fn direct(t: Try[Missing | Late]) -> Split[Missing, Late] {
  split(t)
}

fn inferred(late: Bool) -> Split[Missing, Late] {
  t = same(|| if late { fail Late } else { fail Missing })
  split(t)
}
```

`direct` is accepted. `inferred` is E3201, because the errors of `t` are still to be determined at the call of `split`. Writing the type of `t` (`t: Try[Missing | Late] = ...`) makes it accepted.

## Diagnostics

No code is added, changed or removed. E3201, E4301 and E4302 are reported for fewer programs.

## Compatibility

A set with one set type parameter is not affected. With two or more, an element can go into another parameter than before, so inferred types, and what the language server displays, can differ.

No program is known to stop compiling. The author of emela-lang/emela#1364 reports a comparison with 0.29.3 on 2,000 generated programs with set type parameters: all 486 that 0.29.3 accepts are accepted, and 23 more are.

## Implementation

Implemented in emela-lang/emela#1364 (`emela-types`, `body/errors.rs`), merged before this proposal and not in a release yet. Nothing else is to be changed.

## Alternatives

| Alternative | Why not |
|---|---|
| Keep the first parameter | It rejects correct programs, and declaring the parameters in another order only moves the problem to other calls. |
| Try every assignment | It accepts every correct program, but the number of assignments grows exponentially with the elements, and the reported error would depend on which failed assignment is shown. |
| Put the element into every parameter that can take it | An effect or an error would appear in sets that do not need it, and has to be provided or handled there. |
| Make the call ambiguous and require type arguments | Programs that compile now would stop compiling. |

## Prior art

Row polymorphism usually allows one row variable in a row, which makes this choice unnecessary. Systems that allow a union of several set variables solve inclusion constraints, where a union on the larger side has no single least solution; a fixed preference among the solutions is a common approximation.

## Open questions

## Decision

Adopted by Allianaab2m without the approval of the language's author or of two members of the Core team.
