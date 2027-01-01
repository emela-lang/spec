---
title: Square root of Float
authors: [Nyanziba]
status: draft
issue: emela-lang/spec#42
touches: [intro.experimental, data.basic, api.float, target.number]
requires: []
related: [cc-args-outside-target]
---

# Square root of Float

## Summary

Add `Float.sqrt`, the correctly rounded square root. It gives the same bits on every target. The square root of a negative value is a NaN, not a defect. The name lands as the experimental feature `float-math`. A module that does not enable the feature does not find it. `[target.number]` also states that each arithmetic operation of `Float` is rounded once.

## Motivation

A program that moves points between coordinate systems needs lengths. `Float` can subtract, multiply and add coordinates (`[api.float]`), but it has no square root, so the length of a vector cannot be written. Open question 44 asks whether the current functions of `Float` are enough.

`sqrt` is the last step of a length, of a distance, and of making a vector or a quaternion have length 1. The inverse sine and cosine, and the decompositions of a matrix, use it too.

Among the elementary functions, `sqrt` is the one that belongs in core.

- Every target has a correctly rounded square root, the squareRoot operation of IEEE 754. The targets therefore agree on every argument, as `[target]` requires.
- A library can only reach that operation through the compiler. An `@external` function is a boundary to the host of one target, and a library that uses one needs `[external] allow` in every program (`[module.pome]`).
- A library can compute a square root with the arithmetic of `Float`, but it takes several divisions, and a program that normalizes many vectors pays for them each time.

The other elementary functions can be written in Emela over the arithmetic of `Float`. They give the same bits on every target if each operation is rounded once, which the specification does not say yet, so this proposal adds that rule ("Rounding of arithmetic"). They can start in a library ("Later proposals"), and core stays small (`[lib.layers]`).

## Proposal

| Function | Signature | Result |
|---|---|---|
| `sqrt` | `sqrt(x: Float) -> Float` | The square root |

- `sqrt` is correctly rounded (roundTiesToEven). It MUST give the same bits on every target for the same argument, including the sign of a zero. The sign and the payload of a NaN are not fixed.
- `sqrt(-0.0)` is `-0.0`. `sqrt` of a negative finite value, and of `-Infinity`, is NaN. `sqrt(+Infinity)` is `+Infinity`. `sqrt` of a NaN is a NaN.
- `sqrt` is not a defect for any argument. A result outside the mathematical domain is a NaN, as division of `Float` already gives an infinity or a NaN (`[target.number]`).

### Experimental feature

The feature is `float-math`. In a module whose Pome does not enable it, `sqrt` of `Float` is not found, as if it were not declared (`[data.basic]`). This holds for the name `Float.sqrt` and for the method call `x.sqrt()` (`[type.rules]`).

```emel
fn distance(dx: Float, dy: Float, dz: Float) -> Float {
  Float.sqrt(dx * dx + dy * dy + dz * dz)
}
```

### Rounding of arithmetic

The result of each `+`, `-`, `*` and `/` of `Float` is rounded once (roundTiesToEven). A multiplication and an addition or a subtraction MUST NOT be joined into one operation with a single rounding, since that changes the bits. The rule is in `[target.number]`. It holds on every target and in every module, and is not part of `float-math`. As with the rest of `[target]`, a native executable built with some flags of `EMELA_CC_ARGS` (`[target.native.cc]`) or of a build tool (`[cmd.compiler]`) is an exception.

### Later proposals

The integer power, the trigonometric functions and `PI`, then `exp` and `log`, the power with a `Float` exponent, the other roots and the hyperbolic functions, are first written in a Pome. So are the traits that several numeric types share. Once their names, the bounds of their errors and the traits have been tried in programs that use them, a proposal can move them to a module of std, such as `Std.Math`. `Dynamic`, `Json` and `Shape` took that way.

A module cannot define two functions with the same name, even for different parameter types (E2103, `[module.resolution]`), so `Std.Math` could not hold both a `sin` of `Float` and a `sin` of `Float32`. The proposal that moves the functions has to decide how to arrange them, for example with a module for each type or with a trait.

`Float32`, a type for binary32, needs the compiler, so it is a separate proposal for core.

Open question 44 stays open. It also asks about `Int`, and neither the integer power nor the functions above are decided here.

## Diagnostics

- [ ] No new code. A module that does not enable `float-math` gets E2102 for `Float.sqrt(x)` (``module `Float` has no `sqrt` ``) and E3107 for `x.sqrt()`.

## Compatibility

- While the feature is experimental, a program that compiles now still compiles, because a module that does not enable `float-math` finds `sqrt` neither by name nor by a method call.
- Making the feature stable can stop a program from compiling. A method call looks up both the functions of the module `Float` and the functions that take `self` of the visible traits (`[type.rules]`). When a trait with a function `sqrt` is implemented for `Float`, `x.sqrt()` then finds two candidates and is E3110:

  ```emel
  trait Root {
    fn sqrt(self) -> Float
  }

  impl Float: Root {
    fn sqrt(self) {
      self
    }
  }

  fn f(x: Float) -> Float {
    x.sqrt() # E3110 once `float-math` is stable: `Float.sqrt` and `Root.sqrt`
  }
  ```

  Writing `Root.sqrt(x)` fixes it, and compiles both before and after the change. Because of this conflict, `sqrt` starts as an experimental feature, and becomes stable in a minor release, after a patch release that warns about such calls (`docs/release.md` of emela-lang/emela).
- The feature is outside the compatibility guarantees (`[intro.experimental]`). It can land in a patch release (`docs/release.md` of emela-lang/emela).
- The result is fixed by the rounding, so a later implementation cannot change its bits.
- The rule on the rounding of arithmetic changes no result. The compiler already follows it with its default flags.

## Implementation

- `sqrt` is a built-in function: `Math.sqrt` on JS, `f64.sqrt` on WASM, and `sqrt` of the C library on the native target.
- Each of them is correctly rounded by its own specification. ECMAScript requires `Math.sqrt` to return the exact square root rounded to the nearest Number, WebAssembly rounds `f64.sqrt` to nearest, ties to even, and Annex F of C binds `sqrt` to the squareRoot operation of ISO/IEC 60559. Processors differ in the sign of the NaN that they give for a negative value, and WebAssembly leaves it open. So the tests compare the bits of the targets with each other, except that one NaN is as good as another.
- Unless `float-math` is enabled, `sqrt` is hidden both from name resolution and from the lookup of a method call. emela-lang/emela#1173 did this for the experimental functions of 0.29. No experimental feature of 0.30.0 adds a function, and emela-lang/emela#1793 removed the code, so the implementation has to bring it back before the feature is released.
- The rule on the rounding of arithmetic needs no change to the compiler. The native target writes each operation as a separate statement, and passes `-ffp-contract=off` to the C compiler (emela-lang/emela#1184), which keeps them apart also when `EMELA_CC_ARGS` selects another `-std`.

## Alternatives

- Add the integer power, the trigonometric functions and `PI` to `Float` in the same proposal, as an earlier version of this one did. They do not need the compiler. Whether they belong in the module `Float`, which errors are acceptable, and how they reach `Float32` are easier to decide after they have been used, and a Pome can change them without a release of the compiler.
- Leave `sqrt` to a library as well. A correctly rounded version written in Emela took about 45 ns on the native target, and the built-in one about 4 ns (x86-64, the mean of 20 million calls in a loop). Every program that uses it would also depend on that library for a single operation of IEEE 754.
- Add `sqrt` as a stable function at once. In a patch release, it would break the programs that get E3110 ("Compatibility"), and a patch release does not break stable programs. As an experimental feature, only a Pome that enables `float-math` meets the conflict, and the switch to stable can wait for a minor release.
- Make a negative argument a defect. Division of `Float` already gives a NaN rather than a defect, and a NaN lets a later `is_nan` decide what to do. A defect would stop a pass over a point cloud at the first invalid coordinate.
- Add `hypot(x, y)`, the length of a vector of two coordinates that does not overflow when a square does. It does not give the length of a vector of three coordinates. A length belongs with the type of the vector, in a library.

## Prior art

- C (ISO/IEC 9899:2024, draft N3220): Annex F binds `sqrt` to the squareRoot operation of ISO/IEC 60559 (F.3), which is correctly rounded.
- WebAssembly: `f64.sqrt` is an instruction, and there is none for the trigonometric functions.
- Java: `Math.sqrt` is correctly rounded, while `Math.sin` may differ from the exact value by 1 ulp.

## Open questions

## Decision
