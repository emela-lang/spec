---
title: A type given to an external function is determined
authors: [Allianaab2m]
status: accepted
issue:
touches: [ext.decl, diag.list]
requires: []
related: [remove-callbacks]
pr: 180
decided: 2026-12-30
implementation: emela-lang/emela#1747
---

# A type given to an external function is determined

## Summary

A type variable that is still undetermined after inference is not a boundary type, so giving one to a type parameter of an external function is a compile error (E5006) that asks for a type annotation. The help of E5006 also changes in two forms where it could not be followed: a type parameter made by generalization, and `Self` in a trait.

## Motivation

`[ext.decl]` requires the type given to each type parameter of an external function to be a boundary type, and checks it after inference. It says that a type parameter of the definition with the reference is not one. It does not say what a type is that nothing in the definition determines:

```emel
@external(js, "./h.mjs", "stash")
fn stash[A](x: A) -> ()

@external(js, "./h.mjs", "makeAny")
fn make_any[A]() -> A

fn f() { stash(make_any()) }
```

Both references in `f` give the same type variable. It does not appear in the type of `f`, so it is not generalized either.

The implementation of `remove-callbacks` (emela-lang/emela#1736) accepts this program, and the output uses `()` for the type without a diagnostic. When `makeAny` returns `7` and `stash` prints its argument, the JS target prints `undefined`, since the value returned by an external function that returns `()` is discarded (`[ext.boundary]`). With `n: Int = make_any()` before `stash(n)`, it prints `7`. For `stash(Array.from_list([]))`, the native target reports E5204 for `Array[()]`, a type that the program does not write.

The help of E5006 cannot be followed in two forms:

```emel
const STASH = stash

trait Sneaky {
  fn sneak(self) -> () uses { External, Io } { stash(self) }
}
```

- For `STASH`, the message names the type parameter `A` that generalization made, and the help says ``write a boundary type in place of `A` ``. The definition has no `A` to replace.
- For `sneak`, the help says ``write a boundary type in place of `Self` ``. `Self` is the type of each impl, and nothing can be written in its place.

## Proposal

### Meaning

A type variable that is undetermined after the inference of `[ext.decl]`, and that is not generalized to a type parameter of the definition with the reference, is not a boundary type. An Array whose element type is such a variable is not one either, by the rule for `Array[A]` (`[ext.boundary]`).

```emel
fn f() { stash(make_any()) } # E5006, at `stash` and at `make_any`

fn g() { stash(Array.from_list([])) } # E5006

fn h() {
  n: Int = make_any()
  stash(n)
}
```

- No type is chosen in place of the undetermined one. An annotation determines it.
- A literal or an operand that is an Int when nothing else determines it (`[lex.literal]`, `[fn.operator]`) is determined: `stash(1)` gives Int.
- An `@external type` is a boundary type whatever its type arguments are (`[ext.boundary]`), so an undetermined type argument of one is not an error by itself. With `fn make_handle[A]() -> Handle[A]`, `stash(make_handle())` is E5006 at `make_handle`, whose `A` is undetermined, and not at `stash`, which is given a `Handle`.

## Diagnostics

- E5006 is also reported at a reference that gives an undetermined type, or an Array of one. The message is ``cannot infer the type given to type parameter `A` of external function `stash` ``, and the help is ``= help: add a type annotation``.
- E5006 for a type parameter made by generalization: the help becomes ``= help: add a type annotation with a boundary type``. For a type parameter that is written, it stays ``= help: write a boundary type in place of `B` ``.
- E5006 for `Self` in a trait: the help becomes ``= help: convert the value to a boundary type, and pass that``.

## Compatibility

A program that gives an undetermined type to an external function stops compiling. A type annotation repairs it. E5006 is not in a release yet; when this change lands in the release that brings E5006, no release has the check without it. The other two changes are of the text of a help.

No bundled source declares an external function with a type parameter.

## Implementation

- `emela-types`: `is_boundary` counts a type variable as a boundary type; at a reference it no longer does. The check already runs after generalization, and knows which type parameters generalization made (`body/boundary.rs`).
- `emela-driver`: the message and the helps.

## Alternatives

- Count an undetermined type as a boundary type, as the implementation does. The output then needs some type, and `()` discards what the host returned without a diagnostic.
- Report it with E3307, the code of a Self that is not determined. That code is about the choice of an impl (`[trait.call]`). The rule broken here is that of `[ext.decl]`, and E5006 is its code.
- Report one diagnostic for all references that give the same undetermined type. None of them is the cause more than the others, and one annotation removes them all.

## Prior art

An ambiguous type is a type variable that a constraint mentions and that neither the context nor the type of the definition determines. A type system either rejects it or chooses a default. Emela rejects it for a Self (E3307, `[trait.call]`) and for the type arguments of a handler (E4107, `[effect.with]`).

## Open questions

## Decision

Adopted by Allianaab2m without the approval of the language's author or of two members of the Core team.
