---
title: IEEE bit patterns of Float, and binary32 and binary64 in Bytes
authors: [Nyanziba]
status: draft
issue: emela-lang/spec#43
touches: [intro.experimental, data.basic, lib.api-rules, api.float, api.std.bytes, target.number]
requires: []
related: []
---

# IEEE bit patterns of Float, and binary32 and binary64 in Bytes

## Summary

Add `Float.to_bits`, `Float.from_bits`, `Float.to_f32_bits` and `Float.from_f32_bits`, which carry the bits as `UInt64` and `UInt`, and add functions of `Std.Bytes` that read and write IEEE 754 binary32 and binary64 values in little-endian and big-endian order. The functions that return bits give the same bits for every NaN. The names land as the experimental feature `float-bits`, in 0.30.0 or later. A module that does not enable the feature does not find them.

## Motivation

`Float` is IEEE 754 binary64 (`[target.number]`), but a program cannot observe the bits of a value, and cannot build a value from bits. Packed binary data therefore cannot be read or written as floating-point numbers.

- A point-cloud record stores coordinates as little-endian binary32. `Bytes.get` returns each byte as an `Int` from 0 to 255 (`[api.std.bytes]`), and `Float` has no conversion from those bits (`[api.float]`). A program that publishes a point cloud or a laser scan has to write such records too.
- Integer bit patterns already have `from_*_bits` and `to_*_bits` (`[lib.api-rules]`). `Float` has no corresponding pair, so a hash of a floating-point value goes through `to_string`. A hash made from the bits has to give the two zeros the same bits first, to agree with `Float.compare` (`[api.float]`). The sign of a zero can be tested with `1.0 / x < 0.0`, but the sign bit says it directly.
- Issue emela-lang/emela#1101 asks for conversion between `Int64` and `Float` as numbers. That conversion is a different operation: `Float.from_int` already converts an `Int`, and a numeric conversion of `Int64` would round. This proposal reinterprets bits and does not convert numeric values.

A workaround that rebuilds a binary32 value from its sign, exponent and fraction in `Float` arithmetic can be written today, but it has to handle subnormals and infinities by hand, and every reader of packed data would repeat it.

## Proposal

### Bit patterns of binary64

| Function | Signature | Result |
|---|---|---|
| `Float.to_bits` | `to_bits(x: Float) -> UInt64` | The 64 bits of `x`. `0x7ff8000000000000` for every NaN |
| `Float.from_bits` | `from_bits(bits: UInt64) -> Float` | The binary64 value whose bits are `bits` |

- The sign bit is the highest bit. `Float.to_bits(-0.0)` is `0x8000000000000000`, and `Float.to_bits(0.0)` is 0.
- `from_bits` gives a NaN for every pattern of a NaN. Which pattern it was cannot be observed.
- The two functions are inverses except for NaN. `Float.from_bits(Float.to_bits(x))` is `x`, with the sign of a zero, for every `x` that is not a NaN. `Float.to_bits(Float.from_bits(bits))` is `bits` for every `bits` that is not a pattern of a NaN.

A NaN does not keep its payload, because the targets do not agree on it. ECMAScript leaves the bits of a NaN to the implementation: Bun turns a NaN made from any pattern into `0x7ff8000000000000`, and Node keeps the pattern. WASM does not fix the bits of a NaN that an operation or a conversion makes, and in C those of `0.0 / 0.0` depend on whether the compiler folds it. `Float.compare` already treats all NaNs as equal.

### Bit patterns of binary32

| Function | Signature | Result |
|---|---|---|
| `Float.to_f32_bits` | `to_f32_bits(x: Float) -> UInt` | The 32 bits of `x` converted to binary32. `0x7fc00000` for every NaN |
| `Float.from_f32_bits` | `from_f32_bits(bits: UInt) -> Float` | The binary32 value whose bits are `bits`, converted to binary64 |

- Every binary32 value is a binary64 value, so `from_f32_bits` is exact. It gives a NaN for every pattern of a NaN.
- `to_f32_bits` converts with roundTiesToEven, the default rounding of IEEE 754. A finite value that rounds to a magnitude above the largest finite binary32 becomes an infinity of the same sign.
- `Float.from_f32_bits(Float.to_f32_bits(x))` is `x` when `x` is a binary32 value other than a NaN, including infinities and signed zeros. It need not be `x` when `x` is a binary64 value that binary32 cannot represent.
- `Float.to_f32_bits(Float.from_f32_bits(bits))` is `bits` for every `bits` that is not a pattern of a NaN, including subnormals, signed zeros and infinities.

### Bytes

| Function | Signature |
|---|---|
| `get_f32_le` / `get_f32_be` | `(b: Bytes, offset: Int) -> Option[Float]` |
| `get_float_le` / `get_float_be` | `(b: Bytes, offset: Int) -> Option[Float]` |
| `from_f32_le` / `from_f32_be` | `(x: Float) -> Bytes` |
| `from_float_le` / `from_float_be` | `(x: Float) -> Bytes` |
| `set_f32_le` / `set_f32_be` | `(b: Bytes, offset: Int, x: Float) -> Option[Bytes]` |
| `set_float_le` / `set_float_be` | `(b: Bytes, offset: Int, x: Float) -> Option[Bytes]` |

- `get_*` reads the 4 bytes (binary32) or 8 bytes (binary64) at a 0-based byte offset, with `Float.from_f32_bits` or `Float.from_bits`. It returns `None` when the offset is negative or fewer bytes remain.
- `from_*` gives the 4 bytes of `Float.to_f32_bits(x)`, or the 8 bytes of `Float.to_bits(x)`.
- `set_*` returns `b` with the bytes at the offset replaced by those of `from_*`, and `None` in the same cases as `get_*`.
- Little-endian puts the least significant byte first. Big-endian puts the most significant byte first.
- `get_*` and `from_*` are O(1). `set_*` is O(n) in the size of `b`, because it copies `b`. It is for changing a few values, such as a field of a header. A sequence of many values is written by joining the results of `from_*` with `Bytes.concat`, which copies each byte once.

```emel
import Std.Bytes.{Bytes}

fn x_of(record: Bytes) -> Option[Float] {
  Bytes.get_f32_le(record, 0)
}

fn pack(points: List[(Float, Float, Float)]) -> Bytes {
  Bytes.concat(
    points.flat_map(|(x, y, z)| [
      Bytes.from_f32_le(x),
      Bytes.from_f32_le(y),
      Bytes.from_f32_le(z),
    ]),
  )
}
```

Because every NaN is written with one pattern, a NaN that is read and written back may have other bytes than before.

### Names

`[lib.api-rules]` gets an item of its own for this feature. The conversions are in `Float`, although `UInt` and `UInt64` were added later, because the bits describe the representation of `Float`: `to_bits` of `UInt64` would not say which type the bits belong to. The functions of `Std.Bytes` for binary64 are named after the type, `Float`. No type of Emela is binary32 yet, so `f32` in a name refers to the binary32 encoding, not to a type.

### Experimental feature

The feature is `float-bits`. In a module whose Pome does not enable it, the names above are not found, as if they were not declared (`[data.basic]`). A method call does not find them either.

It lands in 0.30.0 or later, when `unsigned-int` is stable. In 0.29, a module that enables only `float-bits` would get a `UInt64` without the module `UInt64`, so it could not take the bits apart.

### After `Float32`

A type for binary32, `Float32`, is planned (emela-lang/spec#47). `Float.to_f32_bits(x)` is then the same as rounding `x` to `Float32` and taking its bits, and a reader of binary32 records wants a `Float32`. The proposal of `Float32` replaces the binary32 functions of this proposal with functions that take and return `Float32`, and names them after the type, as in `get_float32_le`. The binary64 functions are already named after `Float`, so they do not change. `float-bits` stays experimental until that replacement, so only a program that enables it is affected. If it became stable first, the replacement would be an incompatible change to stable functions.

## Diagnostics

- [ ] No new code. In a module that does not enable `float-bits`, `Float.to_bits` is E2102 (``module `Float` has no `to_bits` ``), and `x.to_bits()` is E3107 when no trait in scope gives `to_bits`.

## Compatibility

- The change only adds names. While `float-bits` is experimental, a program that compiles now still compiles, because a module that does not enable it does not find the new names, by name or by a method call.
- In a module that enables `float-bits`, and in every module once it is stable, a method call to a trait function of the same name becomes ambiguous (E3110). This applies to `to_bits` and `to_f32_bits` on `Float`, and to `get_*` and `set_*` on `Bytes`. The fix is to name the trait: `Trait.to_bits(x)`.
- The feature is outside the compatibility guarantees (`[intro.experimental]`).

## Implementation

- `Float.to_bits`, `Float.from_bits`, `Float.to_f32_bits` and `Float.from_f32_bits` are built-in functions. JS reinterprets bits with a `DataView`, WASM with `i64.reinterpret_f64` and `f64.reinterpret_i64` and a conversion between binary32 and binary64, and C with a copy between `double` and an integer and a conversion through `float`. `to_bits` and `to_f32_bits` test for a NaN first.
- The functions of `Std.Bytes` are written in Emela over `Bytes.get`, `Bytes.from_list`, `Bytes.slice`, `Bytes.concat` and the bit functions of `Float`.
- Name resolution and the lookup of a method call both hide the new names unless `float-bits` is enabled. The compiler now hides experimental names only in name resolution (emela-lang/emela#1172). That fix lands before this feature or with it.

## Alternatives

- Keep the payload of a NaN. Bun does not keep it, so `[target]` would not hold, or the bits of a NaN would have to be an exception to it.
- Carry the bits as `Int64` and `Int`. A literal is not reinterpreted as two's complement (`[lex.literal]`), so a mask of the sign bit, `0x8000_0000_0000_0000`, could not be written. Adding the unsigned forms later would give two sets of the same functions.
- Land in 0.29 with the rule that a Pome that enables `float-bits` also enables `unsigned-int`. One feature would then depend on another, for a short time only.
- Leave binary32 to the proposal of `Float32`. No function would be replaced later, but point clouds and laser scans could not be read until then.
- Keep the binary32 functions that use `Float` next to those that use `Float32`. No program would break, but there would be two ways to read a binary32 value.
- Make `set_*` a built-in that writes in place when `b` is not used again, as `Array.set` does. Writing a whole record would still handle a `None` for each value and need bytes to start from. The rule can be added later without changing a result.
- Put the bit functions on `UInt64` (`UInt64.from_float_bits`), as the rule for conversions says. See "Names".
- Name the binary64 functions of `Std.Bytes` after the encoding (`get_f64_le`). They would either be renamed when `Float32` lands, or stay next to `get_float32_le` with another way of naming. Keeping `f32` and `f64` for both would differ from the functions of `Std` that are named after a type, such as `Dynamic.uint64`.
- Read and write integers in `Std.Bytes` in the same feature. They do not depend on the bits of `Float`, and there is no 16-bit integer type yet, so what those functions take and return has to be decided first. A separate proposal can add them, named after their types, as in `get_uint_le`.
- Add only the `Bytes` functions, and keep the bit patterns private. A program that hashes a value or takes its exponent apart would have no way to see the bits.

## Prior art

- Reinterpreting the bits of a floating-point value as an unsigned integer of the same width: `f64::to_bits` of Rust, `math.Float64bits` of Go, `Double.bitPattern` of Swift.
- One pattern for every NaN: `Double.doubleToLongBits` of Java returns `0x7ff8000000000000L` for every NaN, and `doubleToRawLongBits` is the form that keeps the pattern.
- Reading a floating-point value from a byte sequence at an offset, with an explicit byte order: `DataView` of ECMAScript.

## Open questions

## Decision
