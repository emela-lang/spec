---
title: Fused multiply-add for Float (Float.fma)
authors: [Nyanziba]
status: draft
issue:
touches: [intro.experimental, data.basic, api.float]
requires: []
related: []
---

# Fused multiply-add for Float (Float.fma)

## Summary

Add `Float.fma(a: Float, b: Float, c: Float) -> Float` to core as the experimental feature `float-fma` (`[intro.experimental]`, `[data.basic]`, `[api.float]`). It computes the IEEE 754-2019 `fusedMultiplyAdd` operation in binary64 with a single `roundTiesToEven` rounding and gradual underflow (subnormals). Subject to the existing compiler-flag exception of `[target.native.cc]` and `[cmd.compiler]`, for every non-NaN result it MUST return the exact same bits (including signed zeros) on every target as `[target]` requires, and when the result is NaN every target MUST return a NaN whose sign and payload are unspecified.

## Motivation

Numerical algorithms such as dot products, matrix products, polynomial evaluation, compensated summation (error-free transformations), and argument reduction for elementary functions rely on fused multiply-add to compute `a * b + c` without an intermediate rounding error on `a * b`.

Compilers cannot fuse `a * b + c` automatically into a single rounding because doing so changes floating-point bits across targets, violating `[target]` (as seen when C compiler flags enable contraction in `emela-lang/emela#1170`; `[open.list]` #44 also remains open for broader `Float` math operations). Without an explicit `Float.fma` function, Emela programs cannot request single-rounding fused multiply-add without implementing multi-word arithmetic in user code or calling non-portable `@external` functions (which require `[external] allow` when placed in dependency Pomes, `[module.pome]`).

Exposing `Float.fma` as an explicit core intrinsic lets everyday and library code opt into single-rounding accuracy only where intended, while keeping `a * b + c` reproducible across JS, WASM, and native. Note that on the JS and WASM targets, `Float.fma` uses a correctly rounded software implementation and is slower than hardware FMA on native, in exchange for identical single-rounding results across all three targets.

## Proposal

```emel
fn poly_step(acc: Float, x: Float, coeff: Float) -> Float {
  Float.fma(acc, x, coeff)
}

fn two_prod_err(a: Float, b: Float, prod: Float) -> Float {
  Float.fma(a, b, -prod)
}

@test
fn float_fma_basics() {
  assert Float.fma(2.0, 3.0, 4.0) == 10.0
  a = 1.0 + 1.0 / 134217728.0
  assert Float.fma(a, a, -(a * a)) == 1.0 / 18014398509481984.0
  neg_zero = Float.fma(-1.0e-200, 1.0e-200, 0.0)
  assert 1.0 / neg_zero == -(1.0 / 0.0)
  assert Float.is_nan(Float.fma(0.0, 1.0 / 0.0, 1.0))
  assert Float.is_nan(Float.fma(1.0 / 0.0, 1.0, -(1.0 / 0.0)))
}
```

### Syntax

No syntax changes.

### Meaning

- In a module where `float-fma` is not enabled (neither in its Pome's `[experimental]` nor via `--experimental-float-fma`), `fma` of `Float` (`[api.float]`) does not exist, as if it were not declared: `Float.fma` and `import Float.{fma}` are E2102, and method lookup (`a.fma(b, c)` and `by a.fma`, `[type.rules]`, `[trait.impl]`) does not find it (E3107 unless a visible trait provides `fma` for `Float`). Only the name is hidden (`[module.pome]`): a module without `float-fma` can still call functions of another Pome that use `Float.fma` internally.
- Experimental (`float-fma`). `Float.fma(a: Float, b: Float, c: Float) -> Float` computes the IEEE 754-2019 `fusedMultiplyAdd` operation in binary64 with a single `roundTiesToEven` rounding and gradual underflow (subnormals). It is not a defect for any arguments.
- Experimental (`float-fma`). Subject to the existing compiler-flag exception of `[target.native.cc]` and `[cmd.compiler]`, for every non-NaN result `fma` MUST produce the exact same IEEE 754 binary64 bits (including the sign of a zero) on every target for the same arguments as `[target]` requires, and when the result is NaN every target MUST return a NaN whose sign and payload are unspecified.
- Experimental (`float-fma`). Special values follow IEEE 754-2019 clause 6 (using mathematical notation for `±0.0`, `±Infinity`, and `+0.0` to show signs):
  - Returns a NaN if any of `a`, `b`, or `c` is NaN, if one of `a`, `b` is `±0.0` and the other is `±Infinity` (regardless of `c`), or if the exact product `a * b` and `c` are infinities of opposite sign.
  - For finite `a` and `b`, the exact mathematical product `a * b` is finite even if it exceeds binary64 range (for example, `fma(1.0e308, 1.0e308, -Infinity)` is `-Infinity`, `fma(1.0e308, 2.0, -1.0e308)` is `1.0e308`, and `fma(1.0e308, 1.0e308, 0.0)` overflows to `+Infinity`). If the exact product `a * b` is an infinity (with sign `sign(a) XOR sign(b)`) and `c` is finite or an infinity of the same sign, the result is that infinity; if `a` and `b` are finite and `c` is `±Infinity`, the result is `c`.
  - If the exact mathematical value `a * b + c` is nonzero and rounds to zero, the result is a zero with the sign of `a * b + c` (for example, `fma(-1.0e-200, 1.0e-200, 0.0)` is `-0.0` and `fma(1.0e-200, 1.0e-200, -0.0)` is `+0.0`).
  - If the exact mathematical value `a * b + c` is zero, the result is `-0.0` if and only if the IEEE 754 product `a * b` is `-0.0` (at least one of `a`, `b` is zero and `a`, `b` have opposite signs) and `c` is `-0.0`; otherwise the result is `+0.0` (including exact cancellation such as `fma(1.0, 1.0, -1.0)` and `fma(-0.0, -0.0, -0.0)`).

### Typing rules

No new typing rules. `fma` is an ordinary function in the core module `Float`.

## Diagnostics

- None. In a module that does not enable `float-fma`, `Float.fma` and `import Float.{fma}` produce the existing error E2102, and `a.fma(b, c)` produces E3107 when no visible trait provides `fma` for `Float`.

## Compatibility

- While `float-fma` is experimental, no program that compiles today stops compiling or changes meaning, because modules that do not enable the feature cannot see `fma` by name or through method lookup.
- Stabilizing the feature adds a method candidate for `Float` named `fma`. Because method lookup matches by name only (`[type.rules]`), any trait visible by name in the calling module that declares `fn fma(self, ...)` (with any arity or signature) and is implemented for `Float` will receive E3110 (ambiguous method call) on `a.fma(...)` and `by a.fma` delegation (`[trait.impl]`), resolved by qualifying the call. In addition, `a.fma` without a call changes from E3107 to E3106 when no trait provides `fma`. Stabilization therefore belongs in a minor release (with a preceding warning where required by the release policy).

## Implementation

- `emela-core` (`core/float.emel`) and name resolution: declare `@intrinsic pub fn fma(a: Float, b: Float, c: Float) -> Float`, gated by the experimental feature `float-fma` in both qualified lookup and method lookup.
- Native backend: lower to hardware or standard-library binary64 `fma` under default `roundTiesToEven` rounding where the platform provides a conforming implementation (and otherwise to the shared software implementation). Verify that flags disabling implicit multiply-add contraction do not affect explicit calls, and note the existing `[target.native.cc]` / `[cmd.compiler]` exception when custom compiler flags alter floating-point rounding or conformity.
- JS backend: implement a correctly rounded software `fma` using exact scaled integer mantissas (exact 106-bit product, exponent alignment, sticky bit, and single `roundTiesToEven` rounding with subnormal handling — not naive splitting or double-double arithmetic, which can overflow or double-round).
- WASM backend: core WebAssembly has no deterministic scalar fused multiply-add instruction, and relaxed SIMD fused multiply-add is forbidden because its rounding varies by host engine (`[target]`). Emit the same exact integer-mantissa software algorithm using pure 64-bit integer operations.
- Verification tests validate all three backends against an independent arbitrary-precision reference implementation covering normal values, fused-vs-unfused cancellation (`two_prod_err` and `a = 1 + 2^-27`), finite products exceeding binary64 range (`fma(1.0e308, 1.0e308, -Infinity)` and `fma(1.0e308, 2.0, -1.0e308)`), subnormal products and sums, nonzero underflow to signed zero, exact cancellation to `+0.0`, `(-0.0) * (+0.0) + (-0.0)`, `(-0.0) * (-0.0) + (-0.0)`, infinities, and NaNs.

## Alternatives

- **Allow compilers to fuse `a * b + c` automatically.** Automatic contraction changes floating-point bits between targets and violates `[target]` (as seen when C compiler flags enable contraction in `emela-lang/emela#1170`).
- **Require identical NaN sign and payload bits across targets.** Fixing a canonical NaN payload adds overhead on hardware backends with no numeric benefit, since NaN equality and display do not distinguish payloads (`[trait.builtin]`). Specifying bit-identity for all non-NaN results keeps hardware fast and portable.
- **Use WebAssembly relaxed SIMD FMA on the WASM target.** Relaxed SIMD leaves whether the intermediate product is rounded to the host engine, which violates `[target]` determinism.
- **Bundle `Float.fma` with elementary math functions such as `Float.sqrt`.** `Float.sqrt` maps directly to a deterministic native IEEE 754 instruction on every target, whereas `Float.fma` requires an exact software implementation on JS and WASM. Keeping `Float.fma` separate allows independent review, benchmarking, and stabilization.
- **Implement `fma` in an external Pome instead of core.** Core already owns `Float` and can select hardware `fma` on targets where it is conforming while keeping the same bit-exact contract on JS and WASM.
- **Add `Float.fma` without an experimental feature.** Method lookup on `Float` can introduce E3110 ambiguities, preventing delivery in a patch release.

## Prior art

- Explicit IEEE 754 `fusedMultiplyAdd` as a named library function separate from arithmetic operators: C11 `fma`, Rust `f64::mul_add` (on platforms with conforming libm or software emulation), Go `math.FMA`, and Julia `fma`.
- Software-emulated `fma` on targets lacking a scalar instruction (such as JavaScript, which has no built-in `Math.fma`, and core WebAssembly).

## Open questions

## Decision
