---
title: Square root, integer power and trigonometric functions of Float
authors: [Nyanziba]
status: draft
issue: emela-lang/spec#42
touches: [intro.experimental, data.basic, api.float, target.number]
requires: []
related: []
---

# Square root, integer power and trigonometric functions of Float

## Summary

Add `Float.sqrt`, `Float.pow_int`, `Float.sin`, `Float.cos`, `Float.tan`, `Float.asin`, `Float.acos`, `Float.atan`, `Float.atan2` and the constant `PI` of `Float`. Each function gives the same bits on every target and has a stated greatest error. A result outside the domain of a function is a NaN, not a defect. The names land as the experimental feature `float-math`. A module that does not enable the feature does not find them.

## Motivation

A program that moves points between coordinate systems needs lengths and rotations. `Float` can subtract, multiply and add coordinates (`[api.float]`), and `compare` gives a total order that puts NaN last. It has no square root and no trigonometric function, so neither a length nor a rotation can be written. Open question 44 asks whether the current functions of `Float` are enough.

- `sqrt` is the last step of a length, of a distance, and of making a vector or a quaternion have length 1. Newton's method can approximate a square root, but every program would then choose the approximation, the stopping rule, and the behavior on subnormals and infinities.
- `pow_int` raises a value to an integer power. `x * x` is enough for a square. A higher power, or one whose exponent is a variable, needs a loop, and every program would then choose what a zero or negative exponent means.
- `sin` and `cos` turn an angle into the two coordinates of a unit direction. Those two values are the entries of a rotation in the plane.
- `tan` is the slope of that direction, the sine divided by the cosine.
- `atan2(y, x)` is the angle of the point `(x, y)`. Both coordinates are arguments, so the four quadrants and the signed zeros stay distinct. `atan(y / x)` loses the sign of `x`.
- `atan` is the angle of a slope when the quadrant is already known.
- `asin` recovers an angle from a sine, and `acos` recovers an angle from a cosine. The angle between two unit directions is `acos` of their dot product, after that product is kept inside `[-1, 1]`.
- `PI` is the half turn. The arguments of these functions are radians, and a quarter turn and the conversion to and from degrees are written with `PI`.

`[target]` requires the same program to give the same observable result on every target. `sqrt` of IEEE 754 is correctly rounded, so that requirement can be met. IEEE 754 does not require the trigonometric functions to be correctly rounded, and the host libraries of the targets do not agree on every argument. The specification therefore has to say what "the same result" means for them, and how far from the exact value that result may be.

## Proposal

### Functions

| Function | Signature | Result |
|---|---|---|
| `sqrt` | `sqrt(x: Float) -> Float` | The square root |
| `pow_int` | `pow_int(x: Float, n: Int) -> Float` | `x` raised to the integer power `n` |
| `sin` / `cos` / `tan` | `(x: Float) -> Float` | The sine, cosine and tangent of `x` radians |
| `asin` / `acos` / `atan` | `(x: Float) -> Float` | The inverse sine, cosine and tangent, in radians |
| `atan2` | `atan2(y: Float, x: Float) -> Float` | The angle of the point `(x, y)`, in radians, in `(-PI, PI]` |
| `PI` | `const PI: Float` | The binary64 value nearest to π |

- Arguments are in radians. Conversion to and from degrees is multiplication by `PI / 180.0` and by `180.0 / PI`.
- A const name is an uppercase name (`[data.const]`), so the constant is `PI`. A qualified value ends in a lower name (`[grammar.expr]`), so `PI` is used through `import Float.{PI}`, not as `Float.PI`.
- `sqrt(-0.0)` is `-0.0`. `sqrt` of a negative finite value, and of `-Infinity`, is NaN. `sqrt(+Infinity)` is `+Infinity`. `sqrt` of a NaN is a NaN.
- `pow_int(x, 0)` is `1.0` for every `x`, including a NaN. For a negative `n`, the result is `1.0` divided by `x` raised to the magnitude of `n`, so it is a zero when that power overflows to an infinity. With any other `n`, a NaN `x` gives a NaN. An odd `n` keeps the sign of a zero or an infinity `x`: `pow_int(-0.0, 3)` is `-0.0`, and `pow_int(-0.0, -1)` is `-Infinity`.
- `sin` and `tan` of `±0.0` keep the sign of the argument, and `cos(±0.0)` is `1.0`. An infinite argument gives a NaN. A NaN argument gives a NaN.
- `asin` and `acos` of an argument whose magnitude is greater than 1, and of an infinity, are NaN. `asin(±0.0)` is `±0.0`. `acos(1.0)` is `+0.0`.
- `atan(±0.0)` is `±0.0`. `atan(+Infinity)` is `PI/2`, and `atan(-Infinity)` is `-PI/2`.
- `atan2` follows the IEEE 754 `atan2` cases for signed zeros, infinities and NaNs. `atan2(+0.0, +0.0)` is `+0.0`, and `atan2(+0.0, -0.0)` is `PI`.
- None of these functions is a defect for any argument. A result outside the mathematical domain is a NaN, as division of `Float` already gives an infinity or a NaN (`[target.number]`).

### Same result on every target

All of these functions MUST give the same bits on every target for the same arguments, including the sign of a zero. The payload of a NaN is not fixed.

### Accuracy

The error of a result is its distance from the exact mathematical value, measured in units in the last place (ulp). One ulp of a nonzero real number is the distance between adjacent binary64 values in the range `[2^e, 2^(e+1))` that contains its magnitude, and `2^-1074` when its magnitude is less than `2^-1022`.

| Function | Greatest error |
|---|---|
| `sqrt` | Correctly rounded (roundTiesToEven), so at most 0.5 ulp |
| `sin`, `cos`, `tan`, `asin`, `acos`, `atan` | 1 ulp |
| `atan2` | 2 ulp |
| `pow_int` | The magnitude of `n`, in ulp, when `x` raised to that magnitude neither overflows nor is less than `2^-1022` in magnitude |

- The bounds hold for every finite argument in the domain, including a large argument of `sin`, `cos` and `tan`.
- The trigonometric functions need not be correctly rounded.
- `pow_int` rounds once for each multiplication, so its error grows with `n`. A small power is close to exact: `pow_int(x, 2)` is `x * x`, which is correctly rounded.

### Experimental feature

The feature is `float-math`. In a module whose Pome does not enable it, the names above are not found (`[data.basic]`). Only the names are hidden.

```emel
import Float.{PI}

fn distance(dx: Float, dy: Float, dz: Float) -> Float {
  Float.sqrt(dx * dx + dy * dy + dz * dz)
}

fn yaw(x: Float, y: Float) -> Float {
  Float.atan2(y, x)
}

fn radians(degrees: Float) -> Float {
  degrees * PI / 180.0
}
```

### Later proposals

This proposal is the first two of four steps: the square root and the integer power, then the trigonometric functions. Each later step is a proposal of its own.

- A type for binary32, `Float32`, with the functions of this proposal in its own module. Many microcontrollers have hardware arithmetic for binary32 only.
- `exp` and `log` of `Float`, then the power with a `Float` exponent, the other roots, and the hyperbolic functions.

Code that is written once for several numeric types needs a trait that these types share, with the arithmetic as well as these functions, because an operator cannot be used on a type parameter (`[fn.operator]`). That trait is a separate proposal. The functions of this proposal stay in the module of the type, and an implementation of the trait for `Float` calls them. If the functions of the trait do not take `self`, the method call `x.sin()` finds only `Float.sin` and is not ambiguous (E3110, `[type.rules]`).

An operator for the power is a separate decision. It needs a precedence, an associativity, and rules for its operand types.

## Diagnostics

- [ ] No new code. A name that the feature hides is the existing "not found" diagnostic of `[module]`.

## Compatibility

- The change only adds names. A program that compiles now still compiles, because a module that does not enable `float-math` does not find the new names.
- The feature is outside the compatibility guarantees (`[intro.experimental]`). It can land in a patch release (`docs/release.md` of emela-lang/emela).
- A better algorithm changes some of the bits of a result, even when both algorithms are within the bounds. While the feature is experimental, a patch release may do so.

## Implementation

- `sqrt` is a built-in function: `Math.sqrt` on JS, `f64.sqrt` on WASM, and `sqrt` of the C library on the native target. Each of those is correctly rounded for binary64.
- The other functions are written in Emela, so that every target evaluates the same IEEE 754 operations. The generated code MUST NOT join a multiplication and an addition into one operation with a single rounding, since that changes the bits.
- The bounds can be met with binary64 arithmetic and integer operations on the bits of a value. The routines that musl takes from FreeBSD msun use nothing else. They were compared with binary128 on x86-64, with 700,000 or more random arguments for each range. The greatest errors found were 0.89 ulp for the functions of one argument and 1.45 ulp for `atan2`. The arguments of `sin`, `cos` and `tan` went up to `e^700`. The notice of these routines permits copying and modification when it is kept.
- `sin`, `cos` and `tan` reduce their argument with enough digits of π for the greatest binary64 value. One binary64 value of 2π is not enough: the error then grows with the argument.
- The tests compare each function with values computed in a higher precision, and compare the bits of the targets with each other.
- Name resolution hides the new names unless `float-math` is enabled.

## Alternatives

- Leave the functions to each host library. JS, the C library and a software implementation on WASM would then disagree on some arguments, and `[target]` would not hold.
- Leave the accuracy implementation-defined. A program could not tell whether an angle is good enough for its use, and a wrong coefficient would not be a violation of the specification.
- Require correctly rounded trigonometric functions. The result would then be fixed without naming an algorithm, but the implementation needs arithmetic wider than binary64 for some arguments, and the feature would wait for it. The bounds of this proposal can be tightened later.
- Put the functions in a module of their own, such as `Std.Math`. A module cannot define two functions with the same name, even for different parameter types (E2103, `[module.resolution]`), so it could not hold both a `sin` of `Float` and a `sin` of `Float32` under that name. A module for each numeric type already holds the functions of that type.
- Declare the functions only in a trait, so that `sin` is chosen by the type of its argument (`[trait.call]`). `Float` is the only type that would implement it now, and code that uses only `Float` would have to know the trait. The other functions of `Float`, such as `floor` and `abs`, are in its module. A trait can be added over the functions of this proposal without changing them ("Later proposals").
- Add `hypot(x, y)`, the length of a vector of two coordinates that does not overflow when a square does. It does not give the length of a vector of three coordinates. A length belongs with the type of the vector, in a library.
- Make an argument outside the domain a defect. Division of `Float` already gives a NaN rather than a defect, and a NaN lets a later `is_nan` decide what to do. A defect would stop a pass over a point cloud at the first invalid coordinate.
- Add `exp`, `log` and the power with a `Float` exponent in the same proposal. A length and a rotation do not use them.

## Prior art

Accuracy of the functions of the mathematics library:

- C (ISO/IEC 9899:2024, draft N3220): the accuracy of most functions of `<math.h>` is implementation-defined, and an implementation may state that it is unknown (5.2.5.3.3). Annex F binds `sqrt` to the squareRoot operation of ISO/IEC 60559 (F.3). It does not require correct rounding of the functions that correspond to the other recommended operations, and names that begin with `cr_` are potentially reserved for correctly rounded versions (7.33.8).
- C++: `<cmath>` takes its contents and meaning from `<math.h>` (`[c.math]` of the working draft), and adds no requirement on accuracy.
- The GNU C Library: `sqrt` is correctly rounded. The manual gives a few ulp as the goal for the other functions, and its test suite reports an error above 9 ulp. In the comparison above, the errors of version 2.39 were at most 0.56 ulp for the functions of this proposal.
- ECMAScript: the results are approximations that the implementation chooses, and the algorithms of fdlibm are recommended.
- Java: `Math` requires 1 ulp for `sin`, `cos`, `tan`, `asin`, `acos` and `atan`, and 2 ulp for `atan2`. `StrictMath` fixes the results to those of fdlibm 5.3.

The special cases:

- IEEE 754 defines the cases for zeros, infinities and NaNs, and an integer power whose exponent 0 gives 1 for every base.
- Arguments in radians, and a two-argument inverse tangent that takes the ordinate first, are the usual mathematical convention.

## Open questions

- Whether `pow_int` is the right name, and whether `Int` and `Int64` need an integer power too.
- Whether the bounds of 1 ulp and 2 ulp are the right ones for the feature to become stable.
- Whether the const `PI`, used through `import Float.{PI}`, is enough, or a later change should also give a function so that the value can be written qualified.
- Whether open question 44 is decided by this proposal together with `float-bits`, or remains open for the later proposals.

## Decision
