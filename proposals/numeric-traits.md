---
title: Traits shared by the numeric types
authors: [Nyanziba]
status: draft
issue: emela-lang/spec#47
touches: [intro.experimental, lib.layers, api.std.numeric]
requires: [float-math]
related: [remove-compare, unsigned-int]
---

# Traits shared by the numeric types

## Summary

Add the module `Std.Numeric` with two traits. `Num` is a number that can be added, subtracted and multiplied. `Real` is a `Num` that also has negation, division, comparison, the square root and the trigonometric functions. Every integer type and `Float` satisfy `Num`, and `Float` satisfies `Real`. A library writes a computation once, for every type that satisfies the trait. They are the experimental feature `numeric-traits`.

## Motivation

- An operator cannot be used on a value of a type parameter (`[fn.operator]`). A coordinate transformation is written for `Float`, and has to be written again for a second type such as `Float32`.
- The same computation is needed for numbers that are not in the standard library: a fixed-point number on a microcontroller without floating-point hardware, or a value kept together with its derivative, which the optimisation in robot localisation and mapping uses.
- A program or a library can declare such a trait itself today. Two libraries that each declare their own do not work together: a type has to implement both, and a generic function of one cannot call a generic function of the other. One of them has to be shared.
- The relation between a function of a type's module and a function of a trait should be settled before more functions are added. `Int.compare` was removed because it had the same name as `Ord.compare` (`remove-compare`).

## Proposal

### Declarations

```emel
pub trait Num {
  fn zero() -> Self
  fn one() -> Self
  fn add(self, other: Self) -> Self
  fn sub(self, other: Self) -> Self
  fn mul(self, other: Self) -> Self
}

pub trait Real: Num {
  fn from_int(n: Int) -> Self
  fn from_float(x: Float) -> Self
  fn neg(self) -> Self
  fn div(self, other: Self) -> Self
  fn less_than(self, other: Self) -> Bool
  fn sqrt(x: Self) -> Self
  fn sin(x: Self) -> Self
  fn cos(x: Self) -> Self
  fn tan(x: Self) -> Self
  fn asin(x: Self) -> Self
  fn acos(x: Self) -> Self
  fn atan(x: Self) -> Self
  fn atan2(y: Self, x: Self) -> Self
  fn pi() -> Self
}
```

| Type | `Num` | `Real` |
|---|---|---|
| `Int`, `Int64`, `UInt8`, `UInt`, `UInt64` | Yes | No |
| `Float` | Yes | Yes |
| A type of a user | With an impl | With an impl |

A rotation, for every type that satisfies `Real`:

```emel
import Std.Numeric.{Num, Real}

type Vec2[A](x: A, y: A)

fn rotate[A: Real](p: Vec2[A], angle: A) -> Vec2[A] {
  c = Real.cos(angle)
  s = Real.sin(angle)
  Vec2(x: c.mul(p.x).sub(s.mul(p.y)), y: s.mul(p.x).add(c.mul(p.y)))
}
```

### Meaning

- For the integer types and `Float`, `add`, `sub` and `mul` are the operators `+`, `-` and `*`. Integer results wrap around. For `Float`, `neg`, `div` and `less_than` are unary `-`, `/` and `<`, so a comparison with NaN is `False`.
- For `Float`, `sqrt`, the trigonometric functions, `pi` and `from_int` are the functions of the same names and `PI` in `[api.float]`, with the same bits and the same bounds on the error. `from_float` returns its argument.
- The traits promise no algebraic law and no bound on the error. Each type states its own.
- The operators do not change. They do not go through these traits.

### What each trait holds

- An integer type does not satisfy `Real`. The sine of an integer is not an integer, and a trait has no associated type to name another result type (`[trait.not]`). An `Int` is converted first, with `Real.from_int` or `Float.from_int`.
- `neg` is in `Real`, because the unsigned types have no unary `-` (`[fn.operator]`).
- `div` is in `Real`, because `/` on integers drops the remainder. In `Num`, one generic function would mean two different computations.
- `less_than` is in `Real`, because `Float` does not satisfy Ord (`[trait.builtin]`). Integers have Ord. `Float` satisfies Eq, so a function that also needs `<=` takes `[A: Real + Eq]` and combines `less_than` with `==`.
- `Num` has `zero` and `one` and no conversion from `Int`, because an unsigned type cannot hold every `Int`. `from_int` is in `Real`.

### Functions of the module of the type

- `Float.sin` and the other functions of `[api.float]` stay. Code that uses only `Float` does not need the traits.
- A function of the traits whose name is also in the module of a numeric type (`sin`, `sqrt`), or that has no value of the type to be called on (`zero`, `from_int`, `pi`), does not take `self`. A method call finds only trait functions that take `self` (`[type.rules]`), so `x.sin()` with `x: Float` is `Float.sin` and not E3110, also where `Real` is imported. The generic form is `Real.sin(x)`.
- `add`, `sub`, `mul`, `neg`, `div` and `less_than` take `self`. No numeric module has a function with one of these names, and the operators already do this work for a known type. Generic code can write `a.mul(b).add(c)`. It imports `Num` as well as `Real` for this, because a method call finds the functions of the traits that are imported by name.

### Placement

- The traits are in std and not in core: they are written in Emela, and no syntax uses them (`[lib.layers]`). They are used through an import, and are not in the Prelude.
- An impl is in the module of the type or of the trait (E3306). `Std.Numeric` holds the impls of the bundled numeric types, and a user's type has its impl in its own module.

### Experimental feature

- The feature is `numeric-traits`. In a module whose Pome does not enable it, `Std.Numeric` is not found (E2004).
- `numeric-traits` does not need `float-math` or `unsigned-int` to be enabled. Those features hide names of modules, and the impls are not names.
- A function added to `Real` breaks every impl of it (E3301). The feature does not become stable before the exponential and logarithm functions of `Float` are decided, since `Real` should hold them too.

## Diagnostics

No new diagnostic.

- Calling a generic function with a type that does not satisfy the bound is E3302 (`sqrt` of an `Int`, through `[A: Real]`).
- An impl that lacks a function is E3301.
- An import of `Std.Numeric` in a module that does not enable the feature is E2004.

## Compatibility

- The change only adds a module. A program that compiles now still compiles.
- The feature is outside the compatibility guarantees (`[intro.experimental]`). It can land in a patch release (`docs/release.md` of emela-lang/emela).

## Implementation

- The module is written in Emela. The compiler changes only to hide the module.
- A prototype with these declarations, in a module of a program, was compiled for JS, WASM and native with the implementation of `float-math` (emela-lang/emela#1166). The three outputs were the same. It covered a sum of `Int`, of `UInt8` and of `Float`, an integer power of `Int64`, and the rotation above with `Float` and with a type that holds a value and its derivative. `Real.sin(x)` and `Float.sin(x)` were equal, and `x.sin()` was not ambiguous.
- A generic function is compiled for each type, so a call through the trait is a direct call. 200,000,000 rotations by a fixed angle on x86-64 took 0.91 s written with operators and 0.95 s through the traits on the native target, and 2.66 s and 2.84 s on JS (the least of three runs).

## Alternatives

- Keep only the functions of each module. Nothing is added, and generic numeric code stays impossible to share between libraries.
- Publish the traits as a Pome outside std. It can be tried first, but the trait is useful only when libraries agree on one, and an impl for `Float` can be written only in the module of the trait or of `Float` (E3306).
- Remove `Float.sin` and keep only the trait. The overlap disappears, but code that uses only `Float` then needs an import and a trait, and `Float.floor` and `Float.abs` stay in the module.
- One trait. An integer type cannot satisfy a trait that has `sqrt`, so either the integers or the functions are left out.
- More traits, such as one for addition and one for the trigonometric functions. Each bound becomes longer, and no use needs the parts alone yet.
- Let the operators go through the traits. This changes `[fn.operator]` and the meaning of every arithmetic expression in a generic function. It is a separate decision, and `[trait.not]` excludes it today.
- Traits of vectors and matrices. Their shape should come from a library that has been used.
- An integer power in `Num`. It can be written with `one` and `mul`, and a negative exponent has no meaning for the integers.

## Prior art

- Rust: the operators of the standard library go through traits such as `Add`. The standard library has no trait that the numeric types share, and `sin` is a method of `f32` and of `f64`. The `num-traits` crate has `Num` and `Real`. The integer types and the floating-point types satisfy `Num`, and `f32` and `f64` satisfy `Real`. Its `Num` requires zero, one, the four operations and the remainder, but not negation. Its `Real` requires negation and a partial order. Unlike in this proposal, division is in `Num`.

## Open questions

- Are the names `Std.Numeric`, `Num` and `Real` right?
- Is `less_than` enough, or should `Real` also have the comparison that includes equality?

## Decision
