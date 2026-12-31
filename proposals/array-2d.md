---
title: Dense two-dimensional array (Std.Array2d)
authors: [Nyanziba]
status: draft
issue:
touches: [intro.experimental, lib.layers, api.std.array2d (new), target.impl-hint]
requires: [array]
related: [each]
---

# Dense two-dimensional array (Std.Array2d)

## Summary

Add `Std.Array2d` (`std/array2d.emel`) to the value layer as the experimental feature `dense-array` (`[intro.experimental]`, `[lib.layers]`, `[api.std.array2d]`). `Array2d[A]` is an immutable, opaque rectangular two-dimensional array backed by a single flat row-major `Array[A]`, with checked dimensions (rejecting negative dimensions and exact `rows * cols` overflow past 32-bit `Int`), O(1) indexed access, and on the WASM and native targets, on normal return, sole-reference O(1) `set` and `update` (excluding `f` and memory reclamation/deallocation; requiring `f`'s instantiated effect set to be `Immediate` for `update`) when both the wrapper and backing `Array` are unshared.

## Motivation

Representing a rectangular grid, image, dynamic-programming table, or matrix in Emela today requires choosing between two awkward encodings:

1. **Nested arrays (`Array[Array[A]]`).** Each row is a separate heap allocation and indirection. Nothing guarantees that every row has the same length, updating a cell requires nested ownership handling to avoid copying the inner row, and scanning rows traverses scattered allocations.
2. **A manual flat array plus dimensions (`Array[A]`, `rows: Int`, `cols: Int`).** Every caller recomputes `row * cols + col`, repeats bounds checks to distinguish negative indices from out-of-range indices (because a flat index check alone allows `(row: 1, col: -1)` or `(row: 1, col: cols)` to wrap into another row), and guards `rows * cols` against 32-bit `Int` overflow.

`Std.Array2d` encapsulates the rectangular invariant and flat row-major indexing in a single immutable value type while staying within the value layer (`[lib.layers]`) and requiring no foundation-level concepts in everyday code (`[intro.layers]`).

## Proposal

```emel
import Std.Array2d.{Array2d}

@test
fn array2d_basics() {
  grid = Array2d.generate(2, 3, |r, c| r * 10 + c)
  assert Array2d.rows(grid) == 2
  assert Array2d.cols(grid) == 3
  assert Array2d.size(grid) == 6
  assert Array2d.get(grid, 1, 2) == Some(12)
  assert Array2d.get(grid, 0, 3) == None
  updated = Array2d.set(grid, 0, 1, 99)
  assert Array2d.get(updated, 0, 1) == Some(99)
  assert Array2d.get(grid, 0, 1) == Some(1)
  bumped = Array2d.update(updated, 1, 0, |x| x + 5)
  assert Array2d.to_rows(bumped) == [[0, 99, 2], [15, 11, 12]]
}
```

### Syntax

No syntax changes.

### Meaning

- In a module where `dense-array` is not enabled (neither in its Pome's `[experimental]` nor via `--experimental-dense-array`), `Std.Array2d` does not exist (E2004 on import), and method calls to functions of `Std.Array2d` (such as `g.rows()` or `g.get(0, 0)`) are unavailable (failing under the existing lookup rules of `[type.rules]` and `[module.opaque]` unless a visible trait provides the method). Only the module and function names are hidden (`[module.pome]`): a module without `dense-array` can still call functions of another Pome that use `Std.Array2d` internally, and an `Array2d[A]` value received from another Pome keeps its type and its `Eq`, `Ord`, and `Show` implementations, so it can be bound, passed, returned, compared, and formatted.
- Experimental (`dense-array`). The feature is named `dense-array` (lower-case English words joined by `-`, `[intro.experimental]`), and the module is `Std.Array2d` (`std/array2d.emel`), conforming to `[module.name]` and `[lex.name]`.
- Experimental (`dense-array`). An `Array2d[A]` is an immutable opaque value storing `rows >= 0`, `cols >= 0`, exact mathematical product `rows * cols <= 2147483647`, and a flat `Array[A]` of length `rows * cols` in row-major order (position `row * cols + col`).
- Experimental (`dense-array`). Dimension checks test negative dimensions before checking overflow, computing `rows * cols` as its exact mathematical product without 32-bit `Int` wraparound:
  - `repeat` and `generate` are defects on negative dimensions (``Array2d.<fn> was given negative dimensions: rows <rows>, cols <cols>``) or when `rows * cols > 2147483647` (``Array2d.<fn> size <rows> * <cols> exceeds the maximum Int``).
  - `from_flat` returns `None` for negative dimensions, `rows * cols > 2147483647`, or `rows * cols != Array.size(data)`; `from_flat(0, 5, Array.empty())` returns `Some(0 x 5)`.
  - `from_rows` returns `Some(empty())` (`Some(0 x 0)`) for `[]`, `Some(1 x 0)` for `[[]]`, `Some(2 x 0)` for `[[], []]`, and `None` for ragged rows (such as `[[], [1]]`) or when `rows`, `cols`, or the exact mathematical product `rows * cols` exceeds `2147483647`.

  | Expression | Result |
  |---|---|
  | `from_rows([])` | `Some(0 x 0)` (`Some(empty())`) |
  | `from_rows([[]])` | `Some(1 x 0)` |
  | `from_rows([[], []])` | `Some(2 x 0)` |
  | `from_rows([[], [1]])` | `None` |
  | `from_flat(0, 5, Array.empty())` | `Some(0 x 5)` |

  `from_flat(rows(a), cols(a), to_flat(a))` always returns `Some` of an `Array2d` with the same `rows`, `cols`, and elements in row-major order as `a`. `from_rows(to_rows(a))` preserves `rows`, `cols`, and elements when `rows(a) > 0`, and collapses `0 x cols` (`cols > 0`) to `Some(0 x 0)` (not equal to `0 x cols` under `Eq`).
- Experimental (`dense-array`). `to_rows` returns `[]` when `rows == 0`, and `rows` empty lists `[]` when `rows > 0` and `cols == 0`.
- Experimental (`dense-array`). `get` returns `None` when `row < 0`, `row >= rows`, `col < 0`, or `col >= cols`.
- Experimental (`dense-array`). `row(a, index)` returns `None` when `index < 0` or `index >= rows` (so `row(0 x 5, 0)` is `None`), and otherwise returns `Some` of an `Array[A]` of length `cols` (so `row(1 x 0, 0)` is `Some(Array.empty())`).
- Experimental (`dense-array`). `repeat` and `generate` check dimensions first (before `generate` calls `f`); `set` and `update` check coordinates first (before `update` calls `f`). Out-of-range coordinates are defects with messages ``Array2d.set was given position (<row>, <col>) in a <rows>x<cols> array`` and ``Array2d.update was given position (<row>, <col>) in a <rows>x<cols> array``.
- Experimental (`dense-array`). `generate` calls `f` once per coordinate in row-major order (and does not call `f` when `rows == 0` or `cols == 0`). `update` calls `f` once when `(row, col)` is in range. `generate`, `update`, `map`, `fold`, and `each` propagate the errors and effects of `f` (`[type.fn]`). `generate`, `map`, `fold`, and `each` stop immediately on the first failure, defect, or interruption without calling `f` on remaining positions, propagating that failure, defect, or interruption. If `f` fails, raises a defect, or is interrupted during `update`, no observable `Array2d` value is modified.
- Experimental (`dense-array`). Complexity:
  - `empty`, `from_flat`, `to_flat`, `rows`, `cols`, `size`, `is_empty`, `get`: O(1).
  - `row`: O(`cols`).
  - `to_rows`: O(`rows + rows * cols`).
  - `from_rows`: O(input rows + input elements), including ragged inputs.
  - `repeat`, `generate`, `map`, `fold`, `each`: O(`rows * cols`) (excluding calls to `f`, and O(1) when `rows == 0` or `cols == 0`).
  - `set` and `update`: O(`rows * cols`) (excluding `f` and memory reclamation/deallocation, `[target.unspecified]`), except that on the WASM and native targets, on normal return, they MUST be O(1) (excluding `f` and memory reclamation/deallocation) when both `a` and its backing flat `Array` satisfy the sole-reference condition (in particular: `a` is a variable not used after the call on any path, and no other live variable or value — including any `Array` passed to `from_flat` or returned by `to_flat`, or another `Array2d` — refers to `a` or its backing `Array`), and for `update`, `f` does not capture `a` or its backing array and the instantiated effect set of `f` at that call is `Immediate` (`[type.effect-bound]`). Under those conditions for `update`, `a`'s own slot does not count as a live alias when determining uniqueness inside `f`, so when no other cell of `a` and no other live reference holds that element, `f`'s parameter is the sole live reference upon entry to `f` (`a`'s own reference does not prevent an inner `Array.set`, `Array2d.set`, or `update` from satisfying its own sole-reference condition when `f` does not keep another reference to its parameter live across the inner call or use it afterward). On the JS target, `set` always copies (matching `Array.set` in `[api.std.array]`), while `update` MAY update in place when it can determine that the backing array is unshared. On the WASM and native targets, outside the guaranteed cases above, either `set` or `update` MAY update in place when it can determine that the backing array is unshared, with the same observable result in every case.
- Experimental (`dense-array`). Traits:
  - `impl Array2d[A: Eq]: Eq` compares `rows`, `cols`, and elements in row-major order (so `0 x 5` is not equal to `0 x 0`).
  - `impl Array2d[A: Ord]: Ord` compares `rows`, then `cols`, then elements lexicographically in row-major order.
  - `impl Array2d[A: Show]: Show` uses the descriptive display form `Array2d(rows: 2, cols: 3, data: [1, 2, 3, 4, 5, 6])` (not a callable constructor expression, since `Array2d` is opaque), preserving `rows` and `cols` even when empty (`Array2d(rows: 0, cols: 5, data: [])`), with elements formatted as in `[trait.builtin]` (a String in `"`) and nested arrays formatted the same way (`[Array2d(rows: 1, cols: 2, data: [1, 2])]`).
  - `Encode`, `Decode`, and `Shaped` are not implemented in this initial experimental feature.

### Typing rules

No new typing rules. `Array2d[A]` is an ordinary opaque generic type in `Std.Array2d`.

## Diagnostics

- None. When `dense-array` is not enabled, importing `Std.Array2d` produces E2004, and method calls on a received `Array2d` (such as `g.rows()`) fail under the existing lookup rules of `[type.rules]` and `[module.opaque]` unless a visible trait provides the method.

## Compatibility

- While `dense-array` is experimental, no program that compiles today stops compiling or changes meaning, because `Std.Array2d` is invisible unless `dense-array` is enabled.
- Even after stabilization, modules under `Std` do not reserve file names (`[module.name]`, `[lib.layers]`), so user files and types named `Array2d` continue to work.

## Implementation

- `std/array2d.emel`: define `pub opaque type Array2d[A](row_count: Int, col_count: Int, cells: Array[A])` (avoiding `rows` and `cols` field names, which would collide with `pub fn rows` and `pub fn cols` under E3109, `[data.type]`). Gate visibility of `Std.Array2d` behind the experimental feature `dense-array`.
- Dimension multiplication checks convert `rows` and `cols` to `Int64` before multiplying and compare against `2147483647` (other overflow-free strategies such as division checks are equally valid).
- `set` computes `row * cols + col` after verifying `0 <= row < a.row_count` and `0 <= col < a.col_count`, and calls `Array.set(a.cells, index, value)` while constructing `Array2d(row_count: a.row_count, col_count: a.col_count, cells:)`. LIR field-read hoisting moves the reads of `a.row_count` and `a.col_count` before `a.cells` is consumed, so a uniquely held `Array2d` whose `cells` array is also unshared passes `a.cells` with reference count 1 and updates in place on WASM and native.
- `update` uses a standalone bundled-only `Rootstock` slot-transfer primitive / Core IR–LIR lowering gated on `f`'s instantiated effect set being `Immediate` (independent of whether the separate `array-update` draft proposal is merged; if `array-update` is merged, both can share the same internal mechanism). Field-read hoisting ensures both `a` and `a.cells` transfer cleanly with reference count 1 when neither is shared. Tests MUST include `dense-array` enabled with `array-update` disabled.
- `row` calls `Array.slice(a.cells, start, start + a.col_count)` after bounds checking.
- `to_flat` and `from_flat` share the immutable `Array[A]` without copying; callers that keep the flat array live relinquish sole-reference O(1) updates on the `Array2d` until the other reference ends.

## Alternatives

- **Name the experimental feature `array-2d`.** `[intro.experimental]` specifies feature names as lower-case English words joined by `-`. `dense-array` follows that convention cleanly while keeping the module name `Std.Array2d` (`[module.name]`).
- **Name the module `Std.Array2D` instead of `Std.Array2d`.** Under `[module.name]`, `array2d.emel` and `array_2d.emel` both map to `Array2d`, whereas `Array2D` would require splitting the trailing capital `D` into its own segment (such as `array2_d.emel` or `array_2_d.emel`). `Std.Array2d` matches the repository naming rule directly.
- **Name the type `Grid` or `Matrix`.** `Matrix` implies linear-algebra operations (multiplication, transpose, inversion) that belong in domain libraries (`emela-lang/spec#47`). `Array2d` clearly signals a general-purpose dense rectangular array.
- **Ship in `emela-lang/x` first instead of `Experimental` in `std`.** Because `Array2d.update` relies on bundled-only support unavailable to external Pomes, this proposal records a `Std.Array2d`-specific experimental exception in `[lib.layers]` without changing the general `emela-lang/x` policy for other pure Emela components.
- **Return `Option` from `repeat`/`generate` or defect from `from_flat`.** `repeat` and `generate` take computed dimensions directly (mirroring `set`/`update` index checks where invalid coordinates are programming errors). Unlike `Array.repeat` (which returns empty for a negative count), in two dimensions a negative `rows` or `cols` paired with a positive other dimension is almost always a shape-computation bug, whereas `from_flat` validates an existing buffer against dimensions (returning `None` on mismatch just as `Array.get` returns `None`).
- **Include arbitrary N-dimensional arrays (`ArrayNd`).** Higher-rank arrays require shape lists, stride arithmetic, and runtime rank checks that add cost and complexity for everyday 2D tables, grids, and images. Higher-rank tensors can be built separately when needed.
- **Include linear-algebra operations, `transpose`, `slice_2d`, or `Encode`/`Decode`/`Shaped` in the initial surface.** Keeping the initial experimental module focused on core construction, indexing, update, and traversal lets usage inform which derived operations and codec implementations belong in `Std.Array2d` before stabilization.
- **Collapse empty shapes so all arrays with `size == 0` are equal.** Treating `0 x 5` as equal to `0 x 0` breaks `Eq` substitutivity with `cols(a)` (`a == b` would no longer imply `cols(a) == cols(b)`).

## Prior art

- Immutable or flat row-major dense 2D array wrappers storing `(rows, cols, data)` with checked coordinates and O(1) flat conversion: dense matrix and grid containers across functional and systems standard/ecosystem libraries (such as Haskell `repa`/`massiv` shapes, Rust `ndarray` row-major buffers, and OCaml flat array wrappers).

## Open questions

## Decision
