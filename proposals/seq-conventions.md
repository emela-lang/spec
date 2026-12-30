---
title: Std.Seq follows the API conventions, and takes only pure functions
authors: [Alliana]
status: accepted
issue:
touches: [api.std.seq]
requires: []
related: [generator]
pr: 177
decided: 2026-12-30
implementation: emela-lang/emela#1743
---

# Std.Seq follows the API conventions, and takes only pure functions

## Summary

In `Std.Seq`, the function argument of `filter` and `find` is named `f`, the initial value of `scan` and `fold` is named `from`, and `find` and `fold` accept only pure functions, as `map`, `filter` and `scan` already do. `Std.Seq` is not in a release yet, so the change lands with it in 0.30.

## Motivation

`[api.std.seq]`, added by `generator`, contradicts itself and `[lib.api-rules]`.

- Its text says that the functions passed to `Std.Seq` are pure. The signatures of `find` and `fold` leave out `fails` and `uses` on the function type, which in a parameter means that any function is accepted (`[type.fn]`). The implementation follows the signatures, so this program compiles with 0.30.0-dev and prints `"effect"` twice:

  ```emel
  import Std.Seq

  fn main() {
    _ = dbg(Seq.fold(Seq.from_list([1, 2]), init: 0, f: |s, x| {
      _ = dbg("effect")
      s + x
    }))
  }
  ```

- `[lib.api-rules]` names an argument that takes a function `f`, and the initial value of a fold `from` (`List.fold(xs, from: 0, f: add)`). `Std.Seq` has `keep`, `matches` and `init`.

The name of a parameter is part of the public API (`[fn.args]`), and narrowing the functions that are accepted rejects programs. After 0.30 is released, both would be breaking changes.

## Proposal

| Function | Signature |
|---|---|
| `filter` | `filter[A, E, R](seq: Seq[A, E, R], f: fn(A) -> Bool fails {} uses {}) -> Seq[A, E, R]` |
| `scan` | `scan[A, S, E, R](seq: Seq[A, E, R], from: S, f: fn(S, A) -> S fails {} uses {}) -> Seq[(S, A), E, R]` |
| `find` | `find[A, E, R](seq: Seq[A, E, R], f: fn(A) -> Bool fails {} uses {}) -> Option[A] fails E uses { R }` |
| `fold` | `fold[A, S, E, R](seq: Seq[A, E, R], from: S, f: fn(S, A) -> S fails {} uses {}) -> S fails E uses { R }` |

`from_list`, `map`, `take` and `to_list` do not change. No result changes for a program that is still accepted.

## Diagnostics

None added. A label with an old name is E3103. A function with errors or effects passed to `find` or `fold` is E3201 or E4301.

## Compatibility

No release has `Std.Seq`: 0.29.3 does not have it. No program that compiles with a release stops compiling. The change has to be in 0.30.0.

## Implementation

- `emela-core`: `lib/std/seq.emel`.

A prototype of the bundled library with this change, read through `EMELA_LIB_DIR`, was run with a program that calls the four functions. The results are the same on js, native and wasm, and are the expected ones. The program of the Motivation, still written with `init:`, is rejected with E3103 for the label and E4301 for the effect.

## Alternatives

- **Change the text, and let `find` and `fold` accept any function**, as `List.find` and `List.fold` do. The errors and effects of the function would go to the caller. The implementation already does this. Accepting more functions later breaks no program, and accepting fewer does, so the narrower rule is the one that can still be changed after 0.30.
- **Keep `keep` and `matches`.** They say what True means, but the functions of `List` and `Array` with the same role name it `f`.

## Prior art

Folds and filters over lazily produced sequences are common in functional languages. The proposal changes only names and accepted functions.

## Open questions

## Decision

Adopted by Allianaab2m without the approval of the language's author or of two members of the Core team.
