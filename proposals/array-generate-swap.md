---
title: Array.generate, Array.swap, and in-place Array updates on JS
authors: [Nyanziba]
status: draft
issue:
touches: [api.std.array, target.impl-hint]
requires: [array]
related: [each]
---

# Array.generate, Array.swap, and in-place Array updates on JS

## Summary

Add `Array.generate` and `Array.swap` to `Std.Array` (`[api.std.array]`), and remove the statement that the JS target always copies on `Array.set` so every target MAY update an unshared array in place (`[api.std.array]`, `[target.impl-hint]`).

- `Array.generate[A](count: Int, f: fn(Int) -> A) -> Array[A]` builds an array of length `count` directly from positions `0` to `count - 1`.
- `Array.swap[A](a: Array[A], i: Int, j: Int) -> Array[A]` exchanges two positions in one O(1) in-place operation when `a` is uniquely held, without touching element reference counts.
- On the JS target, `Array.set` and `Array.swap` MAY update in place when the compiler proves that the array is not shared, matching the permission already given to other targets without changing observable behavior.

## Motivation

Three gaps affect programs that build and update arrays in loops:

1. **Building an array by position requires a list round-trip in source.**
   Constructing an `Array[A]` whose element at position `i` is computed from `i` currently requires writing `Array.from_list(List.map(List.range(0, n), f))` (or `Array.repeat` followed by a loop of `Array.set`, which needs a dummy initial value of type `A`). Every table, permutation array, or indexed buffer has to spell out `List.range` and `List.map` even though the caller wants an array of length `count` directly.

2. **Exchanging two elements requires two reads and two writes.**
   Swapping positions `i` and `j` of an array today is written:

   ```emel
   a = Array.get(arr, i) |> Option.or(default)
   b = Array.get(arr, j) |> Option.or(default)
   arr1 = Array.set(arr, i, b)
   Array.set(arr1, j, a)
   ```

   This requires a dummy `default` value (or two nested `match` expressions) even when `i` and `j` are known to be in range, performs four bounds checks instead of two, and for arrays of reference-counted values increments and decrements the reference counts of both elements even though the array's ownership of those elements has not changed. Permutation algorithms, in-place reversals, heaps, and partition loops repeat this pattern on every step.

3. **The specification forbids in-place array updates on the JS target.**
   `[api.std.array]` states:

   > In other cases, a target MAY still update in place when it can determine that the array is not shared. The JS target always copies.

   A loop that threads an array through `Array.set` or `Array.swap` has no observable aliasing of the old array. Copying the entire array on every iteration turns O(n) loops (such as `n-body` force accumulation or permutation stepping) into O(n²) on JS, even when static ownership analysis proves the array is exclusively held by the loop. Allowing JS to update unshared arrays in place preserves Emela's immutable value semantics (`[dyn.memory]`) while bringing JS loops from O(n²) to O(n).

## Proposal

```emel
import Std.Array.{Array}

@test
fn array_generate_and_swap() {
  a = Array.generate(5, |i| i * 10)
  assert Array.to_list(a) == [0, 10, 20, 30, 40]
  assert Array.to_list(Array.generate(0, |i| i)) == []
  assert Array.to_list(Array.generate(-3, |i| i)) == []

  swapped = Array.swap(a, 1, 3)
  assert Array.to_list(swapped) == [0, 30, 20, 10, 40]
  assert Array.to_list(a) == [0, 10, 20, 30, 40]
  assert Array.to_list(Array.swap(a, 2, 2)) == [0, 10, 20, 30, 40]
}
```

### Meaning

- **`Array.generate[A](count: Int, f: fn(Int) -> A) -> Array[A]`**
  - Returns an array of length `count` (or empty if `count <= 0`) whose element at position `i` (`0 <= i < count`) is the result of `f(i)`.
  - Calls `f` in ascending order of position (`0, 1, ..., count - 1`), once per position. If `count <= 0`, `f` is not called.
  - Because `f` is a function parameter whose error set and effect set are omitted, its errors and effects are hidden set variables (`[type.fn]`): `generate` propagates the errors and effects of `f`. When `f` fails or raises a defect, `f` is not called on the remaining positions and the failure or defect propagates (`[lib.api-rules]`).
  - `generate` is O(n) plus the calls to `f`, where `n` is `max(0, count)`.

- **`Array.swap[A](a: Array[A], i: Int, j: Int) -> Array[A]`**
  - Returns an array with the same length and elements as `a`, except that the element at position `i` is the element of `a` at position `j`, and the element at position `j` is the element of `a` at position `i`.
  - Both `i` and `j` MUST be in `0 <= index < size(a)`, including when `i == j`. Position `i` is checked before position `j`. If `i` is out of range or negative, it is a defect with the message ``Array.swap was given position <i> in an array of size <size>``; otherwise, if `j` is out of range or negative, it is a defect with the message ``Array.swap was given position <j> in an array of size <size>``.
  - `swap` is O(n), where `n` is `size(a)`, except that on the WASM and native targets it MUST be O(1) under the same sole-reference condition as `set`, and any target MAY swap in place when it can determine that `a` is not shared.

- **In-place updates on the JS target**
  - `[api.std.array]` no longer states that the JS target always copies. The existing permission — a target MAY update in place when it can determine that the array is not shared, with the same observable result in every case — applies to all targets, including JS.
  - The mandatory O(1) guarantee remains on the WASM and native targets, because the JS target relies on static ownership analysis rather than runtime reference counts and still copies when sharing cannot be ruled out statically.

### Typing rules

No new typing rules. `generate` and `swap` are ordinary generic functions in `Std.Array`.

## Specification changes

### `[api.std.array]`

Add two rows to the table of `Std.Array`:

- After `repeat`:

  > | `generate` | `generate[A](count: Int, f: fn(Int) -> A) -> Array[A]` | Emela | An array of `count` elements, calling `f` with each position from 0 to `count - 1`. Empty if `count` is not positive |

- After `set`:

  > | `swap` | `swap[A](a: Array[A], i: Int, j: Int) -> Array[A]` | intrinsic | The elements of `a` with the ones at `i` and `j` exchanged. A defect if `i` or `j` is out of range or negative (`i` is checked first) |

Update the bullets below the table:

- The first bullet becomes:

  > - The defect message of `set` is ``Array.set was given position <index> in an array of size <size>``. The defect message of `swap` is ``Array.swap was given position <index> in an array of size <size>``, checking `i` before `j`.

- The fourth bullet becomes:

  > - `size`, `get` and `is_empty` are O(1). `set` and `swap` are O(n), where n is `size(a)`, except as below. `slice` is O(`to - from`) or less. `append`, `concat`, `repeat`, `generate`, `from_list`, `to_list`, `reverse`, `map`, `fold` and `find_index` are O(n) in the number of elements of the result or of the argument, and `sort` and `sort_by` are O(n log n).

- The fifth bullet becomes:

  > - On the WASM and native targets, `set` and `swap` MUST be O(1) when the argument `a` is a variable (a parameter or a local binding) that is not used after the call on any path, and no other variable or value that is still in use refers to the same array (a closure that captured it, a tuple, a record or a list that holds it, the state of State, or another variable bound to it). In other cases, a target MAY still update in place when it can determine that the array is not shared. The result is the same in every case.

### `[target.impl-hint]`

Update the `Array.set` row in the table:

> | `Array.set`, `Array.swap` (`[api.std.array]`) | Updates in place when a loop owns the array exclusively; copies otherwise | Updates in place when the reference count of the argument is 1 | Same as WASM |

## Diagnostics

- [x] None.

## Compatibility

- Removing "The JS target always copies" changes no observable result: an array updated in place is provably unshared, so no program can observe the mutation.
- `Array.generate` takes `Int` as its first parameter, so it cannot clash with a method call on an `Array[A]`.
- Adding `swap` to `Std.Array` adds a method candidate for `a.swap(...)` when `a` has type `Array[A]`. A module that imports `Std.Array`, defines its own function `fn swap(a: Array[T], ...)` in scope, and calls `a.swap(...)` as a method call will receive `E3110` (ambiguous method call), fixed by writing a qualified call such as `Root.swap(...)`. Because of this method-call resolution rule, `swap` lands in a minor release (or behind an experimental feature if shipped in a patch release).

## Implementation

- `emela-core/lib/std/array.emel`:
  - Define `pub fn generate[A](count: Int, f: fn(Int) -> A) -> Array[A]` as `from_list(List.map(List.range(0, count), f))`. The existing list-to-array fusion lowers pure calls directly to `ArrayMapRange` (one allocation, no intermediate list), and elementwise fusion merges `Array.generate |> Array.map |> Array.fold` into a single loop without allocating an array at all, while preserving full effect and error polymorphism when `f` has effects or fails.
  - Declare `@intrinsic pub fn swap[A](a: Array[A], i: Int, j: Int) -> Array[A]`.
- `emela-core` and `emela-lir`:
  - Add `Builtin::ArraySwap`, mark it as defect-capable, size-preserving (`size(Array.swap(a, i, j)) == size(a)`), and consuming `args[0]` while borrowing `args[1]` and `args[2]` (`heap::rc` and `analysis::borrow`).
- `emela-codegen-c` and `emela-codegen-wasm`:
  - Implement `ArraySwap` in place when `rc == 1` (swapping 1-word elements or multi-slot inline aggregates without altering element reference counts) and copying when `rc != 1`. When `i == j` and both indices are in bounds, return `a` directly without copying.
- `emela-codegen-js`:
  - Extend the loop linear array ownership analysis to cover `ArraySet` and `ArraySwap` across linear `let` chains, nested loops, non-escaping read loops, and constructor-packed loop exits, using copy-on-first-write per loop flag and in-place `$arrayPut` / `$arraySwapInPlace` thereafter.

## Alternatives

- **Make `Array.generate` an `@intrinsic` instead of Emela.**
  An intrinsic cannot be polymorphic over arbitrary effects and failures of `f` without special-casing higher-order suspending intrinsics in every backend. Defining `generate` in Emela as `from_list(List.map(List.range(0, count), f))` automatically supports arbitrary effects and failures while still fusing pure calls to `ArrayMapRange` with zero intermediate list allocation.
- **Name `generate` as `tabulate`, `init`, or `from_fn`.**
  `generate` is clear and readable without abbreviations (`from_fn` uses `fn` as an identifier fragment; `tabulate` is less familiar outside ML). `generate` pairs naturally with `repeat`.
- **Keep `Array.swap` as a pure Emela helper over `Array.get` and `Array.set`.**
  A pure Emela `swap` requires two `Option` matches, cannot perform an in-place swap without bumping reference counts for reference elements, and performs two separate bounds checks and two separate array-ownership checks instead of one.
- **Require O(1) in-place updates on JS as a `MUST`.**
  JS has no runtime reference counts. Requiring O(1) as a `MUST` would force JS to either wrap every array in a reference-counted box or specify a fixed static ownership analysis in the language specification. Allowing in-place updates with `MAY` lets the JS backend optimize proven linear loops without locking the specification to one static analysis.

## Prior art

- `Array.generate` / `tabulate` / `init`: Dart `List.generate`, OCaml `Array.init`, Rust `std::array::from_fn`, Lean 4 `Array.ofFn`.
- Immutable functional in-place `swap`: Lean 4 `Array.swap` / `Array.swapIfInBounds`, Roc `List.swap`.
- Static copy-on-first-write / uniqueness-guided mutation in garbage-collected backends: Perceus-style linear array updates and linear loop ownership analysis.

## Open questions

## Decision
