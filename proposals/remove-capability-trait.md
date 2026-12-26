---
title: Remove the built-in trait Capability
authors: [Allianaab2m]
status: draft
issue:
touches: [trait.builtin, effect.use, diag.list, open.next]
requires: []
related: [capability-trait, capability-type, capability-identity]
---

# Remove the built-in trait Capability

## Summary

The built-in trait `Capability`, which only the types `use E` satisfy, is removed.

## Motivation

- `capability-trait` added it to give types to built-in functions that take a capability of any effect, as those of regions (emela-lang/emela#651). That proposal was withdrawn. No function of core or std uses the trait, and no program in the repositories of emela-lang does, except the tests of the compiler.
- A function with `[C: Capability]` cannot call an operation of the capability, because it does not know the effect. The constraint only rejects other values. `fn keep[C](c: C) -> C` accepts a capability as well.
- It is an exception in two places: a trait that is determined automatically and that users cannot implement, and the only trait that `use E` satisfies.

## Proposal

### Syntax

Nothing changes.

### Meaning

The change is made in 0.30, without a deprecation.

- `Capability` is no longer a built-in trait. The name is free for programs.
- No trait is satisfied by `use E`.

### Typing rules

- A type parameter without a constraint accepts a capability type, as today.

## Diagnostics

- E4408 is retired.
- E3312 is reported only for an impl of `Immediate`.
- `[C: Capability]` is E2101, as any other trait name that is not found.

## Compatibility

A breaking change, in 0.30. There is no deprecation before it: the trait is not used in the repositories of emela-lang outside the tests of the compiler. A program that uses it is fixed by removing the constraint, and the error points at it.

## Implementation

- `emela-resolve`: the entry of `Capability` in the table of built-in traits (`builtins.rs`).
- `emela-types`, `emela-driver`: the check of whether a type satisfies it, and E4408.

## Alternatives

- **Keep it for resources whose number is decided at run time** (emela-lang/spec#11). A function that closes a capability of any effect may need the constraint. Whether there will be such a function is not decided. If there is, its proposal adds the trait back together with the first function that uses it, and adding it breaks few programs.

## Prior art

## Open questions

## Decision
