---
title: Updating an Array element through a function (Array.update)
authors: [Nyanziba]
status: draft
issue:
touches: [intro.experimental, api.std.array, target.impl-hint]
requires: [array]
related: [each]
---

# Updating an Array element through a function (Array.update)

## Summary

Add `Array.update[A](a: Array[A], index: Int, f: fn(A) -> A) -> Array[A]` to `Std.Array` as the experimental feature `array-update` (`[intro.experimental]`, `[api.std.array]`). It checks the index before calling `f`, propagates the errors and effects of `f`, and keeps observable immutability if `f` fails, raises a defect, or is interrupted. On the WASM and native targets, on normal return, when `a` is uniquely held and `f`'s instantiated effect set is `Immediate`, `update` MUST run in O(1) (excluding `f` and memory reclamation/deallocation) and `a`'s own slot does not count as a live alias inside `f` — so nested updates such as `Array[Array[Int]]` are O(1) at both levels when no duplicate slot, external live reference, or alias kept live across the inner update shares the element.

## Motivation

Updating an element inside a nested array, such as `grid: Array[Array[Int]]`, currently requires reading the inner array with `Array.get`, modifying it with `Array.set`, and writing it back with another `Array.set`:

```emel
fn set_cell(grid: Array[Array[Int]], r: Int, c: Int, v: Int) -> Array[Array[Int]] {
  Array.get(grid, r) match {
    None      -> panic("row out of range")
    Some(row) -> Array.set(grid, r, Array.set(row, c, v))
  }
}
```

In this code, `grid` stays live across the inner `Array.set(row, c, v)` because the outer `Array.set` still needs `grid`. Therefore `grid` still holds a reference to `row` while the inner `Array.set` runs, so nested O(1) updates are not guaranteed under the current specification.

Relying on an automatic compiler rewrite that fuses an arbitrary `Array.get` and `Array.set` pair is fragile: the read and write may be separated by branches, error handling, helper calls, or other reads, and any heuristic rewrite remains implementation-defined (`[target.unspecified]`). Programs need an explicit API boundary that states when nested updates are guaranteed to run in O(1) without exposing reference counts or mutation in everyday code (`[intro.layers]`).

Constructing an array from indices (`Array.generate`) and exchanging two elements (`Array.swap`) are separate operations addressed in a separate draft pull request (`emela-lang/spec#131`).

## Proposal

```emel
import Std.Array.{Array}

error BadCell(value: Int)

fn set_cell(grid: Array[Array[Int]], r: Int, c: Int, v: Int) -> Array[Array[Int]] {
  Array.update(grid, r, |row| Array.set(row, c, v))
}

fn bump_cell(grid: Array[Array[Int]], r: Int, c: Int) -> Array[Array[Int]] {
  Array.update(grid, r, |row| Array.update(row, c, |x| x + 1))
}

fn checked_update(a: Array[Int], i: Int) -> Array[Int] fails BadCell {
  Array.update(a, i, |x| if x < 0 { fail BadCell(value: x) } else { x + 1 })
}

@test
fn array_update_basics() {
  grid = Array.from_list([Array.from_list([1, 2]), Array.from_list([3, 4])])
  updated = bump_cell(grid, 1, 0)
  assert Array.to_list(Array.get(updated, 1) |> Option.or(Array.empty())) == [4, 4]
  assert Array.to_list(Array.get(grid, 1) |> Option.or(Array.empty())) == [3, 4]
  a = Array.from_list([10, 20])
  shared = Array.update(a, 0, |x| x + (Array.get(a, 1) |> Option.or(0)))
  assert Array.to_list(shared) == [30, 20]
  assert Array.to_list(a) == [10, 20]
  bad = Array.from_list([5, -1])
  kept = checked_update(bad, 1) escape { BadCell(..) -> bad }
  assert Array.to_list(kept) == [5, -1]
}
```

### Syntax

No syntax changes.

### Meaning

- In a module where `array-update` is not enabled (neither in its Pome's `[experimental]` nor via `--experimental-array-update`), `update` of `Std.Array` does not exist, as if it were not declared: `Array.update` and `import Std.Array.{update}` are E2102, and a method call `a.update(...)` does not find it (E3107 unless a visible trait provides `update` for `Array[A]`, `[type.rules]`). Only the name is hidden (`[module.pome]`): a module without `array-update` can still call functions of another Pome that use `Array.update` internally.
- Experimental (`array-update`). `Array.update[A](a: Array[A], index: Int, f: fn(A) -> A) -> Array[A]` returns an array with the same length and elements as `a`, except that the element at `index` is replaced by the result of calling `f` on the element at `index`.
- Experimental (`array-update`). Argument expressions (including `f`) are evaluated left-to-right (`[dyn.order]`), then `0 <= index < size(a)` is checked before `f` is called. If `index` is out of range or negative, `f` is not called, and it is a defect with the message ``Array.update was given position <index> in an array of size <size>``.
- Experimental (`array-update`). `f` is called exactly once when `index` is in range. Because the error and effect sets of the function parameter `f` are omitted, they are hidden set variables (`[type.fn]`), so `update` propagates the errors and effects of `f`.
- Experimental (`array-update`). If `f` fails, raises a defect, or is interrupted, `update` ends with that failure, defect, or interruption. No array value that remains observable in the program is modified. When `a` is shared, or when `f` captures `a` in a closure, `a` does not satisfy the sole-reference condition and remains unchanged if `f` exits abnormally or returns normally. The observable result is the same on every target.
- Experimental (`array-update`). `update` is O(n) (excluding the call to `f` and memory reclamation/deallocation, `[target.unspecified]`), where n is `size(a)`, except as follows. On the WASM and native targets, when `update` returns normally, it MUST be O(1) (excluding the call to `f` and memory reclamation/deallocation) when `a` satisfies the sole-reference condition of `Array.set` (in particular, `f` does not capture `a`) and the instantiated effect set of `f` at that call is `Immediate` (`[type.effect-bound]`; `Io` and `State` are `Immediate`, `Clock` and `Async` are not, and `fails` is unrestricted, including when called through a polymorphic wrapper whose instantiated `f` is `Immediate`).
- Experimental (`array-update`). Under those conditions, `a`'s own slot does not count as a live alias when determining uniqueness inside `f`. Therefore, when no other slot of `a` (for example from `Array.repeat`) and no other variable or value still in use refers to that element, `f`'s parameter is the sole live reference to that value upon entry to `f`: `a`'s own reference does not prevent an inner `Array.set`, `Array.update`, or another operation requiring uniqueness on that parameter from satisfying its own sole-reference condition when `f` itself does not use that parameter after the inner call (so `Array.update(grid, r, |row| Array.set(row, c, v))` and `Array.update(grid, r, |row| Array.update(row, c, g))` MUST be O(1) at both levels on normal return). If `f` keeps another reference to its parameter live across an inner update or uses it after the inner update, the O(1) guarantee does not apply to that inner call.
- Experimental (`array-update`). On the JS target, or when the conditions above do not hold (including when `f` may suspend), a target MAY still update in place when it can determine that the array is not shared, with the same observable result in every case. (The existing rule that the JS target always copies applies to `Array.set`.)

### Typing rules

No new typing rules. `update` is an ordinary generic function in `Std.Array` whose function parameter `f` carries hidden error and effect set variables (`[type.fn]`).

## Diagnostics

- None. In a module that does not enable `array-update`, `Array.update` and `import Std.Array.{update}` produce the existing error E2102, and `a.update(...)` produces E3107 when no visible trait provides `update` for `Array[A]` (`Array` has no fields).

## Compatibility

- While `array-update` is experimental, no program that compiles today stops compiling or changes meaning, because modules that do not enable the feature cannot see `update` by name or through method lookup.
- Stabilizing the feature adds a method candidate for `Array[A]` named `update` (`[type.rules]`). Free top-level functions named `update` in the caller's scope are not method candidates and are unaffected. E3110 (ambiguous method call) occurs only when a trait visible by name in the calling module declares `fn update(self, ...)` (with any signature) and is implemented for `Array[A]` (even when `Std.Array` is not imported, including `by a.update` delegation; and `a.update` without call changes from E3107 to E3106 when no trait provides `update`). Ambiguity is resolved by qualifying the call (such as `MyTrait.update(a, ...)` or `Array.update(a, ...)`). Stabilization therefore belongs in a minor release (with a preceding warning where required by the release policy).

## Implementation

- `emela-core` / `emela-types` / name resolution: declare `Array.update` in `std/array.emel` gated by the experimental feature `array-update`, so both qualified lookup and method lookup ignore it when the feature is disabled.
- Lowering strategy: lower `Array.update` directly in Core IR / LIR (or via internal `Rootstock` slot-take and slot-put primitives) gated on the monomorphized/instantiated effect set of `f` being `Immediate`, preserving full error, effect, and suspension polymorphism of `f` without adding a higher-order suspending intrinsic to every backend.
- `emela-codegen-wasm` and `emela-codegen-c`: when the array reference count is 1 and `f`'s instantiated effect set is `Immediate`, move the element at `index` out of its slot and (for reference-counted element representations) write a non-colliding sentinel value into the slot while `f` executes. Scalar non-reference-counted elements need no sentinel drop tracking. The moved-out element enters `f` with `a`'s reference transferred to `f` (count 1 when no other slot or live reference held it). On normal return (including when `f` returns its input element unchanged), write the returned value into the slot. If `f` fails (including when the moved-out element is placed inside the error value) or raises a defect, the unwind drop path skips the sentinel slot and frees the remaining non-sentinel elements and array header without double-freeing the moved-out value. When the reference count is greater than 1 or `f` may suspend, read the element, call `f`, and copy on write (`Array.set`). If a suspending `MAY` path is ever updated in place, suspension/cancellation frames must drop only non-sentinel slots.
- `emela-codegen-js`: evaluate `get`, `f`, and `set` with immutable semantics (or update in place when static ownership analysis proves the array is unshared).
- Implementation tests should cover: duplicate-slot aliasing (`Array.repeat(row, 2)`), `f` capturing `a`, `f` aliasing its own parameter before an inner `Array.set`, `f` returning its parameter unchanged, `f` failing with an error carrying the moved-out element, inner defects, scalar non-RC elements, and polymorphic wrapper calls instantiated with both `Immediate` and non-`Immediate` callbacks.

## Alternatives

- **Rely on automatic compiler fusion of `Array.get` and `Array.set`.** Fusion across arbitrary control flow, error edges, and function boundaries is brittle and cannot be made normative without fixing compiler analyses in the specification (`[target.unspecified]`).
- **Use a dummy-element swap (`rest = Array.set(grid, r, Array.empty()); Array.set(rest, r, Array.set(row, c, v))`).** While this avoids keeping `grid` alive for nested arrays, arbitrary generic types `A` have no cheap dummy value, it performs an extra write and clutters call sites, and forgetting the swap silently regresses to O(width).
- **Return `Option[Array[A]]` when `index` is out of range.** A caller writing `Array.update(a, i, f) |> Option.or(a)` keeps `a` live across the call, forcing a silent copy on every step for the same reason `Array.set` rejects `Option` (proposal `array`).
- **Pass `Option[A]` to `f`, following `Std.Map.update`.** `Std.Map` can insert or remove keys, whereas `Array` has a fixed length (`[api.std.array]`). Passing `Option[A]` would add an unnecessary branch for valid indices and could not express insertion or removal.
- **Declare `Array.update` directly as an `@intrinsic`.** An intrinsic would require special-casing higher-order error, effect, and suspension polymorphism in every backend. Lowering in Core IR / LIR or over internal primitives preserves polymorphism automatically.
- **Require O(1) in-place updates even when `f` may suspend.** A suspending `f` can be interrupted or discarded while a slot is temporarily empty, forcing suspension frames and cancellation paths to track partially initialized arrays. Keeping suspending calls as `MAY` keeps the runtime simple while preserving the guarantee for the common non-suspending case.
- **Add `Array.update` without an experimental feature.** Method-call lookup could trigger E3110 for existing traits implementing `fn update(self, ...)` for `Array[A]`, which prevents shipping in a patch release. Landing behind `array-update` allows early testing and iteration before stabilization.

## Prior art

- Functional in-place element modification with temporary slot ownership extraction: Lean 4 `Array.modify` and `Array.uset`, Roc `List.update`, and Perceus-style linear updates.
- Standard-library `update` naming for transforming an entry at a key or position through a function: Emela's own `Std.Map.update` (`[api.std.map]`).

## Open questions

## Decision
