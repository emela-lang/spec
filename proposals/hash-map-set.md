---
title: Unordered hash-based collections (Std.HashMap and Std.HashSet)
authors: [Nyanziba]
status: draft
issue:
touches: [intro.experimental, trait.builtin, lib.layers, api.std.hash-map (new), api.std.hash-set (new)]
requires: [] # Pending hash-trait (draft PR). Add hash-trait once merged.
related: [map-set-any-all, array]
---

# Unordered hash-based collections (Std.HashMap and Std.HashSet)

## Summary

Add `Std.HashMap` (`std/hash_map.emel`) and `Std.HashSet` (`std/hash_set.emel`) to the value layer as the experimental feature `hash-collections` (`[intro.experimental]`, `[trait.builtin]`, `[lib.layers]`, `[api.std.hash-map]`, `[api.std.hash-set]`). Enabling `hash-collections` also enables `hash-trait` (`Std.Hashing`). Both provide expected O(1) immutable lookup and update for keys implementing `Std.Hashing.Hash` while sealing iteration and `Show` non-determinism: unordered traversal functions (`to_list`, `fold`, `each`, `any`, `all`, `keys`, `values`, `map_values`, `filter`) are omitted, ordered exports (`to_map`, `to_set`, `to_sorted_list`) and `Show` emit stored entries in ascending `Ord` order, and `dbg` prints `<hash_map>` or `<hash_set>` when `Show` is not satisfied without exposing internal layout.

## Motivation

`Std.Map` and `Std.Set` are weight-balanced trees ordered by `K: Ord` with O(log n) lookup and update (`[lib.layers]`, `[open.list]` #36). For hot lookup tables, symbol interning, deduplication of large string or composite-key sets, and graph adjacency maps, O(log n) tree walks with full key comparisons can be a bottleneck compared to expected O(1) hash-based lookup.

In `[open.list]` #36 (2026-10-20), `Map` and `Set` chose key order over hash order so that equal values always display and iterate identically across targets and tests remain stable, and `Hash` was removed from the Prelude. Reintroducing hash-based collections must not leak hash-bucket ordering into everyday side effects, errors, or display output (`[target]`).

Because hashing itself has measurable cost — especially on JS, where `Int64` uses `BigInt` (`[target.js.value]`) and `Array.set` copies (`[api.std.array]`) — introducing `Std.HashMap` and `Std.HashSet` as an `Experimental` feature in `std` (rather than starting in `emela-lang/x`, `[lib.layers]`) lets us benchmark prototypes across JS, WASM, and native and adopt internal `Rootstock` backing helpers if needed before stabilization while keeping `[target]` identical.

## Proposal

```emel
import Std.HashMap.{HashMap}
import Std.HashSet.{HashSet}

@test
fn hash_collections_basics() {
  m = HashMap.from_list([("b", 2), ("a", 1)])
  assert HashMap.get(m, "a") == Some(1)
  assert HashMap.size(m) == 2
  m2 = HashMap.update(m, "a", |v| Some((v |> Option.or(0)) + 10))
  assert HashMap.to_sorted_list(m2) == [("a", 11), ("b", 2)]
  assert inspect(m2) == "HashMap.from_list([(\"a\", 11), (\"b\", 2)])"

  s = HashSet.from_list([3, 1, 2, 1])
  assert HashSet.contains(s, 2)
  assert HashSet.to_sorted_list(s) == [1, 2, 3]
}
```

### Syntax

No syntax changes.

### Meaning

- In a module where `hash-collections` is not enabled (neither in its Pome's `[experimental]` nor via `--experimental-hash-collections`), neither `Std.HashMap` nor `Std.HashSet` exists (E2004 on import), and method calls to their module functions are unavailable. Only the module and type names are hidden (`[module.pome]`): a `HashMap[K, V]` or `HashSet[A]` received from another Pome keeps its type, retains its `Eq` and `Show` implementations when its type arguments satisfy their respective bounds (so it can be bound, passed, returned, compared with `==`, and formatted with `Show`), and is shown by `dbg` as in `[trait.builtin]` (`<hash_map>` or `<hash_set>` on every target, in every module, when `Show` is not satisfied, without exposing internal layout).
- Enabling `hash-collections` (in `Pome.toml` `[experimental]` or via `--experimental-hash-collections`) also enables `hash-trait` for that Pome or run (`[intro.experimental]`, `Std.Hashing`). This proposal depends on `Std.Hashing.Hash` and `Std.Hashing.Hasher` from the separate `hash-trait` draft proposal (not yet merged into `main`).
- Experimental (`hash-collections`). `HashMap[K, V]` and `HashSet[A]` are immutable opaque types in the value layer (`[lib.layers]`).
- Experimental (`hash-collections`). Operations without a `Hash` or `Ord` bound: `empty`, `size`, and `is_empty` on both `HashMap` and `HashSet`.
- Experimental (`hash-collections`). Operations requiring `Hash` (which implies `Eq`) with explicit representative retention on equal-key collisions:
  - `HashMap`:
    - `insert(m, key, value)`: if an equal key is already present, replaces both the stored key and value with `key` and `value`.
    - `from_list(pairs)`: inserts pairs from left to right (as repeated `insert`), retaining the last equal pair's key and value.
    - `update(m, key, f)`: calls `f` once with the current value (`None` if absent); `Some(v)` inserts `(key, v)` or replaces both the stored key and value with `key` and `v`, and `None` removes the key. Propagates the errors and effects of `f` (`[type.fn]`).
    - `remove`, `get`, `contains`.
    - `union(a, b)`: for a key present in both, retains both the key and value from `a`.
  - `HashSet`:
    - `insert(s, x)`: if an equal element is already present, replaces it with `x`.
    - `from_list(xs)`: inserts elements from left to right (as repeated `insert`), retaining the last equal element.
    - `remove`, `contains`.
    - `union(a, b)` and `intersection(a, b)`: for an element present in both, retains the element from `a`.
    - `difference(a, b)`: retains elements of `a` not in `b`.
- Experimental (`hash-collections`). Unordered traversal functions (`to_list`, `fold`, `each`, `any`, `all`, `keys`, `values`, `map_values`, `filter`) are intentionally omitted to prevent hash-bucket ordering from leaking into effects, failures, or output during normal use. A non-total or panicking `Eq`, `Hash`, or `Ord` implementation can still observe internal comparison order through which defect triggers first; within one compiler version that order is deterministic across JS, WASM, and native, while remaining unspecified across compiler versions.
- Experimental (`hash-collections`). Ordered conversions require `Ord` and emit stored entries in ascending `Ord` order:
  - `HashMap.to_map[K: Ord, V](m: HashMap[K, V]) -> Map[K, V]`
  - `HashMap.to_sorted_list[K: Ord, V](m: HashMap[K, V]) -> List[(K, V)]`
  - `HashSet.to_set[A: Ord](s: HashSet[A]) -> Set[A]`
  - `HashSet.to_sorted_list[A: Ord](s: HashSet[A]) -> List[A]`
- Experimental (`hash-collections`). Key implementation requirements: keys' (and `HashSet` elements') `Eq` implementation MUST form an equivalence relation (reflexive, symmetric, and transitive), in addition to the `Hash`/`Eq` consistency invariant (`Std.Hashing`). For keys or elements whose `Eq` violates equivalence or `Hash`/`Eq` consistency, lookup, update, equality, and set-operation results are unspecified without violating memory safety or cross-target determinism (no runtime check is required; violations are bugs in the trait implementation).
- Experimental (`hash-collections`). Traits and `dbg`:
  - `impl HashMap[K: Hash, V: Eq]: Eq` and `impl HashSet[A: Hash]: Eq` perform order-independent content equality.
  - `impl HashMap[K: Hash + Ord + Show, V: Show]: Show` renders `HashMap.from_list([...])` and `impl HashSet[A: Hash + Ord + Show]: Show` renders `HashSet.from_list([...])` in ascending `Ord` key order, with elements formatted as in `[trait.builtin]` (a String in `"`), pasteable back as a valid expression whenever the element `Show` outputs are valid expressions and the required imports and type context are in scope (requiring `Hash` in the `Show` bound ensures empty collections do not fail with missing `Hash` when pasted back).
  - When `Eq.eq(a, b)` holds if and only if `Ord.compare(a, b) == Equal`, and equal keys and values produce identical `Show` output, two `Eq`-equal collections yield equal ordered conversions and identical `Show` strings regardless of insertion order or hash values.
  - In every module (whether or not `hash-collections` is enabled), when a `HashMap` or `HashSet` does not satisfy `Show`, `dbg` prints `<hash_map>` or `<hash_set>` on every target without exposing internal layout (`[trait.builtin]`). When it satisfies `Show`, `dbg` displays its `Show` form.
  - Neither type implements `Ord` or `Hash`.
- Experimental (`hash-collections`). Complexity counts collection operations excluding `Hash.hash`, `Eq.eq`, `Ord.compare`, `Show.show`, formatted output length, and callback `f`; expected bounds assume well-distributed hashes:
  - `empty`, `size`, `is_empty`: O(1).
  - `get`, `contains`, `insert`, `remove`, `update`: expected O(1), worst-case O(n) under hash collisions.
  - `from_list`: expected O(n), worst-case O(n²).
  - `union`, `intersection`, `difference`: expected O(|a| + |b|), worst-case O(1 + |a| + |b| + |a| * |b|).
  - `Eq` (`==`): O(1) when sizes differ; otherwise expected O(n), worst-case O(n²).
  - `to_map`, `to_set`, `to_sorted_list`, `Show`: O(n log n).
- Experimental (`hash-collections`). Hash flooding note: because `Std.Hashing.Hasher` is deterministic and non-cryptographic (`Std.Hashing`), untrusted external keys can trigger O(n) per-operation collisions; prefer `Std.Map` or `Std.Set` (guaranteed O(log n) worst-case) for untrusted keys.

### Typing rules

No new typing rules. `HashMap[K, V]` and `HashSet[A]` are ordinary opaque generic types in `Std.HashMap` and `Std.HashSet`.

## Diagnostics

- None. When `hash-collections` is not enabled, importing `Std.HashMap` or `Std.HashSet` produces the existing error E2004.

## Compatibility

- While `hash-collections` is experimental, no program that compiles today stops compiling or changes meaning.
- Because both modules live under `Std`, even after stabilization they add no reserved file names (`[module.name]`, `[lib.layers]`). `Std.Map` and `Std.Set` remain unchanged as the default ordered collections (`[open.list]` #36).

## Implementation

- `std/hash_map.emel` and `std/hash_set.emel`: implement `HashMap[K, V]` as a persistent fixed-branching hash array mapped trie (HAMT) over `Array` with collision buckets storing `(K, V)` pairs; implement `HashSet[A]` as `HashMap[A, ()]` (matching how `Std.Set` wraps `Std.Map[A, ()]`). Fixed branching bounds the node-copy cost even on JS where `Array.set` copies (`[api.std.array]`); on WASM and native, sole-reference `Array.set` can update unshared nodes in place as an additional optimization.
- **Stabilization gate (performance validation)**: because `Int64` uses `BigInt` on JS (`[target.js.value]`) and hashing itself takes measurable time before trie lookup, benchmarking a prototype of `get`, `insert`, and `from_list` against `Std.Map` across JS, WASM, and native is required before graduating `hash-collections` out of `Experimental`. If needed, internal `Rootstock` backing helpers may be introduced while preserving identical cross-target behavior (`[target]`), which is why the experimental feature lives in `std` rather than starting in `emela-lang/x` (`[lib.layers]`).
- `Eq` checks matching `size` and looks up every key of one map in the other (for `HashMap`, also comparing values with `Eq.eq`) in a deterministic internal order.
- `to_sorted_list` collects all entries and sorts them with `List.sort_by` using `Ord.compare` on keys (`to_map` and `to_set` insert into `Std.Map` and `Std.Set`).
- `Show` delegates to `to_sorted_list` so its output is strictly canonical for consistent keys and values.
- `dbg` special-cases `HashMap` and `HashSet` without `Show` to print `<hash_map>` and `<hash_set>` (`[trait.builtin]`).

## Alternatives

- **Expose unordered `fold`, `each`, `filter`, `map_values`, and `to_list` in fixed hash order.** Even if hash order is deterministic across targets for one compiler version, changing the hash algorithm in a later compiler version changes observable side effects, failure order, and test output. In Emela, callbacks passed to `filter` and `map_values` can also carry effects, fail (`[type.fn]`), or raise defects, which would expose bucket order. Omitting unordered traversal keeps everyday use independent of hash layout.
- **Maintain insertion order (linked hash map).** Preserving insertion order increases memory usage and complicates persistent immutable removal and `union`, and two maps with identical contents inserted in different orders would still iterate and display differently (contradicting the reason `[open.list]` #36 chose key order).
- **Replace `Std.Map` and `Std.Set` with hash tables.** `Std.Map` and `Std.Set` already provide deterministic ordered traversal, `Show` without extra sorting, and guaranteed worst-case O(log n) performance (important for untrusted keys). Keeping both lets everyday code stay on `Std.Map`/`Std.Set` while hot lookup paths opt into `Std.HashMap`/`Std.HashSet`.
- **Keep `HashMap.Show` without an `Ord` or `Hash` bound.** Sorting by formatted string order disagrees with `Ord` (for example `"10"` before `"2"`), and omitting `Hash` lets an empty `HashMap` of non-`Hash` keys format as `HashMap.from_list([])` which fails to compile with E3302 when pasted back.
- **Implement `Hash` for `HashMap` and `HashSet`.** An order-independent hash without requiring `Ord` would need a commutative combiner (such as XOR or modular addition), which has weaker collision resistance and would differ from `Std.Map`/`Std.Set` canonical hashing.
- **Drop `Eq` unless `K: Ord`.** Content equality (`a == b`) is order-independent whenever `K: Hash` (since `Hash: Eq`), so requiring `K: Ord` for `Eq` would needlessly block equality checks on unordered key types.

## Prior art

- Persistent immutable hash array mapped tries (HAMT) with structural sharing across functional collections (Clojure persistent hash maps, Scala `HashMap`, Haskell `unordered-containers`).
- Preventing accidental reliance on hash iteration order by omitting unordered traversal or requiring an explicit ordering step when converting to sequences or displays.

## Open questions

## Decision
