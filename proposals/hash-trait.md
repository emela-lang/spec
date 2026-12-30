---
title: Deterministic value hashing trait and derive Hash (Std.Hashing)
authors: [Nyanziba]
status: draft
issue:
touches: [intro.experimental, trait.derive, lib.layers, api.std.hashing (new), diag.list]
requires: []
related: [derive-encode-decode-shaped, unsigned-int]
---

# Deterministic value hashing trait and derive Hash (Std.Hashing)

## Summary

Add `Std.Hashing` (`std/hashing.emel`) with `opaque type Hasher`, `trait Hash: Eq`, primitive writers, and compiler-owned `derive Hash` as the experimental feature `hash-trait` (`[intro.experimental]`, `[trait.derive]`, `[lib.layers]`, `[api.std.hashing]`, `[diag.list]`). The module is named `Std.Hashing` (rather than `Std.Hash`) so `import Std.Hashing.{Hash, Hasher}` introduces module `Hashing` and trait `Hash` without an E2107 name collision. `Std.Hashing` stays outside the Prelude, preserving the Prelude decision of `[open.list]` #36. For a given compiler version, `Hasher` and all standard `Hash` implementations produce the exact same `Int64` across JS, WASM, and native.

## Motivation

`Std.Map` and `Std.Set` are balanced trees ordered by `K: Ord` (`[lib.layers]`, `[open.list]` #36). When `Hash` was removed from the Prelude on 2026-10-19, there remained no standard trait or derivation for computing deterministic non-cryptographic value hashes.

Even without a standard hash map in `std`, a shared `Std.Hashing` contract serves standalone use cases: string and symbol interning, content fingerprints for caches and deduplication, Bloom filters, memoization keys, deterministic sharding, and interoperability across independent Pomes (including libraries in `emela-lang/x`).

Hand-writing hash functions for every composite record, enum, and error duplicates field lists (drifting when a field is added) and risks subtle bugs such as delimiter collisions when hashing adjacent strings or omitting variant tags in enums. Keeping `Std.Hashing` outside the Prelude provides one deterministic contract without imposing `Hash` on everyday code (`[intro.layers]`) or altering the Prelude.

## Proposal

```emel
import Std.Hashing.{Hash, Hasher}

type Point(x: Int, y: Int) derive Eq, Hash

enum Token {
  Word(String)
  Number(Int)
} derive Eq, Hash

type Tag(label: String, note: String)

impl Tag: Eq {
  fn eq(self, other) {
    self.label == other.label
  }
}

impl Tag: Hash {
  fn hash(self, state) {
    Hash.hash(self.label, state)
  }
}

fn hash_pair(p: Point, t: Token) -> Int64 {
  Hashing.hash_value((p, t))
}

@test
fn hash_basics() {
  assert Hashing.hash_value(Point(x: 1, y: 2)) == Hashing.hash_value(Point(x: 1, y: 2))
  assert Hashing.hash_value(Tag(label: "a", note: "x"))
    == Hashing.hash_value(Tag(label: "a", note: "y"))
  h1 = Hashing.new() |> Hashing.write_string("ab") |> Hashing.write_string("c")
  h2 = Hashing.new() |> Hashing.write_string("ab") |> Hashing.write_string("c")
  assert Hashing.finish(h1) == Hashing.finish(h2)
}
```

### Syntax

No syntax changes. `derive Hash` uses the existing `derive` syntax (`[trait.derive]`).

### Meaning

- In a module where `hash-trait` is not enabled (neither in its Pome's `[experimental]` nor via `--experimental-hash-trait`), `Std.Hashing` does not exist (E2004 on import), `Hash` in `derive` is resolved as if the feature did not declare it (E2101 when no `Hash` is in scope, E2106 if `Hash` resolves to a non-trait type name, and E3302 for a user-defined trait named `Hash`), and method calls to functions of `Std.Hashing` or `Hash.hash` are unavailable.
- Cross-Pome rule (`[module.pome]`): only the names declared by `hash-trait` (`Std.Hashing` and its exports) and `derive Hash` are hidden when disabled. Standard and derived `Hash` implementations exist program-wide, so a module without `hash-trait` can call functions of another Pome that carry a `Hash` bound, and values of type `Hasher` received from another Pome keep their type and can be bound, passed, and returned (though method calls to `Std.Hashing` functions or `Hash.hash` remain unavailable where `hash-trait` is disabled).
- Experimental (`hash-trait`). `Std.Hashing` is in the value layer (`[lib.layers]`) and is not added to the Prelude (`[lib.prelude]`).
- Experimental (`hash-trait`). `Hasher` is an immutable opaque type that does not implement `Eq`, `Ord`, or `Show`.
- Experimental (`hash-trait`). `trait Hash: Eq { fn hash(self, state: Hasher) -> Hasher }` requires `Eq` as its supertrait.
- Experimental (`hash-trait`). `new`, `finish`, `hash_value`, and the `write_*` functions feed typed primitive values into a `Hasher` and finalize it into an `Int64`. `write_uint8`, `write_uint`, and `write_uint64` additionally require `unsigned-int` to be enabled (`[intro.experimental]`, `[data.basic]`).
- Experimental (`hash-trait`). `write_string` and `write_bytes` are length-delimited (prefix-free), so concatenating adjacent strings or byte sequences such as `("ab", "c")` and `("a", "bc")` feeds distinct sequences into `Hasher`. Whether `write_string(h, s)` and `write_bytes(h, Bytes.encode_utf8(s))` yield the same `Hasher` state is unspecified.
- Experimental (`hash-trait`). Determinism and collision quality: for a given compiler version, the same sequence of `write_*` calls MUST produce the exact same `Int64` from `finish`, and `Hashing.hash_value` MUST produce the exact same `Int64` for equal values of all standard `Hash` types, on JS, WASM, and native (`[target]`). The mixing function SHOULD distribute distinct input sequences well across 64-bit outputs so distinct sequences rarely collide. Exact outputs are implementation-defined across compiler versions and are not cryptographic hashes; programs MUST NOT rely on exact numeric outputs across compiler versions or for security (such as resisting adversarial hash flooding).
- Experimental (`hash-trait`). Observational consistency invariant: for any two values `a` and `b` of a type implementing `Hash` with `Eq.eq(a, b) == True`, for every initial `Hasher` `h`, and for every finite sequence `w` of zero or more `write_*` calls, `Hashing.finish(w(Hash.hash(a, h)))` MUST equal `Hashing.finish(w(Hash.hash(b, h)))`. Implementations MUST NOT reset or discard `state` differently for equal values (such as returning `Hashing.new()` on one branch and `state` on another). Pairing `derive Hash` with a hand-written `Eq` that disagrees with structural field equality can violate this invariant; if a type with a non-structural `Eq` also implements `Hash`, its author MUST write a matching hand-written `Hash` implementation rather than `derive Hash`. Violating this invariant is a bug in the type's trait implementations; hash-based collections have unspecified lookup results for inconsistent keys without violating memory safety or cross-target determinism.
- Experimental (`hash-trait`). `derive Hash`:
  - Compiler-owned `Fold` derivation (`[trait.derive]`), putting `[T: Hash]` bounds on every type parameter by the existing derive rule.
  - Requires `Eq` on the type (E3302 if missing).
  - For a `type` declared with an empty field list (such as `type UnitBox()`), a `type` with fields, or an `error` (`[error.decl]`), threads `Hasher` through each field in declaration order with `Hash.hash` (leaving `state` unchanged when there are no fields).
  - For an `enum`, writes the variant's 0-based declaration index with `Std.Hashing.write_int`, then threads `Hasher` through each field of the variant in declaration order with `Hash.hash` (a variant without fields returns the state after writing its tag).
  - Allowed on opaque types (exposing their contents to the hash, matching `derive Eq`, `derive Ord`, `derive Show`, `derive Encode`, and `derive Shaped`).
  - Forbidden on `@external type` without fields (E3308, taking precedence over missing-`Eq` E3302).
  - Under W3301 (`[trait.derive]`), calling `Hash.hash` directly or using a field's `Hash` implementation when deriving `Hash` for another type counts as requiring the derived `Hash` implementation (existing W3301 rules for other traits remain unchanged).
- Experimental (`hash-trait`). Standard implementations exist program-wide (so a module with `hash-trait` enabled and `unsigned-int` or `option-error-operators` disabled can still hash values of `UInt8`, `UInt`, `UInt64`, or `Result[A, E]` received from another Pome) with exact writer steps defined in `[api.std.hashing]`: `Bool`, `Int`, `Int64`, `UInt8`, `UInt`, `UInt64`, `String`, `Bytes`, `()`, `Ordering` (`Less` = 0, `Equal` = 1, `Greater` = 2), `Instant`, `Duration`, tuples, `Option[A: Hash]` (`Some` = 0, `None` = 1), `Result[A: Hash, E: Hash]` (`Ok` = 0, `Err` = 1), `List[A: Hash]`, `Array[A: Hash]`, `Map[K: Hash, V: Hash]` (ascending `Ord` key order), and `Set[A: Hash]` (ascending `Ord` order).
- Experimental (`hash-trait`). `Float` does not implement `Hash` (IEEE 754 `Float` does not form an equivalence relation because `NaN != NaN`, mirroring its exclusion from `Ord`, `[trait.builtin]`). Function types do not implement `Eq` (`[trait.builtin]`) and therefore cannot implement `Hash`. An `@external type` without fields has no built-in `Eq` or `Hash` and cannot use `derive Hash` (E3308), though its defining module MAY write hand-written `Eq` and `Hash` implementations. Other std types such as `Dynamic`, `Number`, `Shape`, and platform-layer types are intentionally omitted from this initial experimental feature and may be added later.

### Typing rules

No new typing rules. `Hash` is an ordinary trait with supertrait `Eq`, and `derive Hash` follows the existing derivation rules (`[trait.derive]`).

## Diagnostics

- Experimental (`hash-trait`). E3302 covers `derive Hash` when `Eq` or a field's `Hash` implementation is missing.
- Experimental (`hash-trait`). E3308 covers `derive Hash` on an `@external type` without fields, taking precedence over missing-`Eq` E3302.
- When `hash-trait` is disabled, importing `Std.Hashing` produces E2004, and `Hash` in `derive` is resolved as if the feature did not declare it (E2101 when no `Hash` is in scope, E2106 if `Hash` resolves to a non-trait type name, and E3302 for a user-defined trait named `Hash`).

## Compatibility

- While `hash-trait` is experimental, no program that compiles today stops compiling or changes meaning.
- Because `Std.Hashing` lives under `Std`, even after stabilization it adds no reserved file names (`[module.name]`, `[lib.layers]`) and adds nothing to the Prelude (`[lib.prelude]`).
- Existing `Eq`/`Hash` rules do not change `[trait.impl]`: `@external type` remains free to define hand-written `Eq` and `Hash`.

## Implementation

- `std/hashing.emel`: implement `Hasher` in pure Emela using 64-bit mixing arithmetic (for example, `Int64` wrapping multiplication and XOR shifts) so JS, WASM, and native agree bit-for-bit without target-specific intrinsics. Gate module name visibility behind `hash-trait`, and gate `write_uint8`, `write_uint`, and `write_uint64` names behind both `hash-trait` and `unsigned-int` while keeping standard `Hash` impls program-wide.
- `emela-core` / `emela-types`: register `Std.Hashing.Hash` in the compiler-owned derivation table behind `hash-trait`, generating a `Fold` implementation for `type`, `error`, and `enum` matching `[trait.derive]`, rejecting `@external type` without fields with E3308 before checking `Eq` (E3302), and counting derived trait field requirements in `W3301`.
- Note that `Map` and `Set` already traverse in ascending `Ord` key order (`[api.std.map]`, `[api.std.set]`), so `impl Map[K: Hash, V: Hash]: Hash` and `impl Set[A: Hash]: Hash` hash canonically without requiring an extra `Ord` bound on `K` or `A`.

## Alternatives

- **Name the module `Std.Hash`.** Importing `import Std.Hash.{Hash, Hasher}` brings both module `Hash` and trait `Hash` into scope, causing E2107 on `Hash.hash(...)` and `Hash.hash_value(...)`, while `Std.Hash.hash_value(...)` is invalid under `[module.resolution]`. Naming the module `Std.Hashing` matches `Std.Shape` with `Shaped` and eliminates the collision.
- **Restore `Hash` to the Prelude.** `[open.list]` #36 removed `Hash` from the Prelude on 2026-10-19 so everyday code stays centered on `Eq`, `Ord`, and `Show`. Placing `Hash` in `Std.Hashing` preserves that decision while supporting opt-in hashing and hash-based collections.
- **Define `trait Hash: Eq { fn hash(self) -> Int64 }` without a `Hasher`.** Returning a single `Int64` forces every composite type to manually mix field hashes, risking weak avalanche, order symmetry (`h(a) ^ h(b)`), and length-prefix collisions. Threading an explicit `Hasher` keeps composition uniform and prefix-free.
- **Use a randomized per-process seed for `Hasher`.** A randomized seed produces different hashes across runs and targets, breaking `[target]` determinism for hash-dependent structures or tests. Making `Hasher` deterministic while explicitly stating it is non-cryptographic keeps tests and cross-target execution reproducible.
- **Reject `derive Hash` whenever `Eq` is hand-written.** A hand-written `Eq` can still agree with structural field equality (for example, to avoid derived recursion limits or add custom behavior). Allowing `derive Hash` while explicitly documenting the consistency invariant (and leaving a potential future lint open) matches the trust model of hand-written `impl`s.
- **Implement `Hash` for `Float`.** IEEE 754 `Float` does not form an equivalence relation (`NaN != NaN`) and `0.0 == -0.0` would require canonicalization. Excluding `Float` matches `Ord` (`[trait.builtin]`) and keeps hash keys predictable.
- **Forbid `derive Hash` on opaque types.** `derive Eq`, `derive Ord`, `derive Show`, `derive Encode`, and `derive Shaped` are all allowed on opaque types (`[trait.derive]`) because the author of the module opts in; only construction traits (`Decode`, `ObjectKey`) are rejected (E3308).

## Prior art

- Explicit incremental state-threading hash trait separate from standalone hash values: Rust `std::hash::{Hash, Hasher}`, Swift `Hashable` and `Hasher`, and Zig `std.hash.Hasher`.
- Requiring structural equality as a precondition/supertrait of hashing: Java `hashCode`/`equals` contract and Rust `Hash` with `Eq`.
- Prefix-free length-delimited encoding for variable-length strings and byte slices to prevent concatenation collisions in composite hashing.

## Open questions

## Decision
