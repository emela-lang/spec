---
title: any and all for Map and Set
authors: [Alliana]
status: implemented
issue:
touches: [api.std.map, api.std.set]
requires: [each]
related: [array]
pr: 28
decided: 2026-12-17
implementation: emela-lang/emela#1141
---

# any and all for Map and Set

## Summary

`Map.any`, `Map.all`, `Set.any` and `Set.all` tell whether some element, or every element, of the collection satisfies a predicate. They stop as soon as the result is decided. The predicate of Map takes the key and the value.

```emel
ready = jobs.all(|_, job| job.done)
has_admin = users.any(|name, _| name.starts_with("admin"))
```

## Motivation

- List has `any` and `all` (`[api.list]`); Map and Set do not. Today the question is asked through a List:

  ```emel
  m.values().any(|v| v > 2)
  m.to_list().all(|(k, v)| k != "" && v > 0)
  s.to_list().any(is_even)
  ```

  These build a List of every element before the first call of `f`, so the answer costs O(n) memory and O(n) time even when the first element decides it. `fold` (`m.fold(from: False, f: |acc, _, v| acc || v > 2)`) allocates nothing, but visits every element and hides the intent.
- `[lib.api-rules]` already names `any` and `all` among the functions that stop when the result is decided, and already gives Map and Set their order (key order). Only the functions are missing.

## Proposal

Four functions are added. All are written in Emela.

```emel
## Whether `f` is True for some pair. Stops at the first True. False if empty.
pub fn any[K, V](m: Map[K, V], f: fn(K, V) -> Bool) -> Bool

## Whether `f` is True for every pair. Stops at the first False. True if empty.
pub fn all[K, V](m: Map[K, V], f: fn(K, V) -> Bool) -> Bool

## Whether `f` is True for some element. Stops at the first True. False if empty.
pub fn any[A](s: Set[A], f: fn(A) -> Bool) -> Bool

## Whether `f` is True for every element. Stops at the first False. True if empty.
pub fn all[A](s: Set[A], f: fn(A) -> Bool) -> Bool
```

### Meaning

- `any(c, f)` is True when `f` gives True for at least one element of `c`, and False otherwise, including when `c` is empty.
- `all(c, f)` is False when `f` gives False for at least one element of `c`, and True otherwise, including when `c` is empty.
- `f` is called by the rule of `[lib.api-rules]`: in key order, at most once per element, and not on the elements after the one that decides the result (the first True for `any`, the first False for `all`) or after `f` fails.
- The fails and uses of `f` are hidden set variables (`[type.fn]`), so the errors and effects of `f` are those of the call.

### The predicate of Map

The predicate of `Map.any` and `Map.all` takes the key and the value, `fn(K, V) -> Bool`.

- Every function of `Std.Map` that calls `f` once per pair and is not about the values alone takes both: `fold` (`fn(B, K, V) -> B`), `each` (`fn(K, V) -> ()`) and `filter` (`fn(K, V) -> Bool`). `map_values` takes the value alone, and its name says so.
- A condition on the key alone or the value alone is written with `_` for the other parameter: `m.any(|_, v| v > 2)`.
- A condition on the values alone can also be asked through `Map.values` and `List.any`. A condition on both has no such way: it needs `to_list` and a pattern on the pair.

### Typing rules

No new rules.

## Specification changes

### `[api.std.map]`

Add the rows, after `each`:

| `any` | `any[K, V](m: Map[K, V], f: fn(K, V) -> Bool) -> Bool` | Emela | Whether some pair gives True, in key order (stops when one is found) |
| `all` | `all[K, V](m: Map[K, V], f: fn(K, V) -> Bool) -> Bool` | Emela | Whether all pairs give True, in key order (stops at False) |

### `[api.std.set]`

Add the rows, after `each`:

| `any` | `any[A](s: Set[A], f: fn(A) -> Bool) -> Bool` | Emela | Whether some element gives True, in order (stops when one is found) |
| `all` | `all[A](s: Set[A], f: fn(A) -> Bool) -> Bool` | Emela | Whether all give True, in order (stops at False) |

## Diagnostics

- None.

## Compatibility

Additive. A user module that defines its own `any` or `all` is not affected, because these are reached through the module of the type (`Map.any`, `m.any(f)`). A method call `m.any(f)` on a Map or a Set that is an error today (no such function) becomes valid.

## Implementation

- `emela-core/lib/std/map.emel`: walk the tree as `each` does, left subtree, then the node, then the right subtree, joined with `||` for `any` and `&&` for `all`, so that the walk stops at the deciding pair. The depth of the recursion is the height of the tree, O(log n).
- `emela-core/lib/std/set.emel`: through the inner Map, as `each` and `filter` do (`s.inner.any(|x, _| f(x))`).
- Tests: for each of the four functions, an empty collection, a collection where the result is decided at the first, a middle and the last element, and one where it is never decided; programs under `emela-codegen-c/tests/programs/` that record the calls of `f` to check the key order and where the walk stops, and that fail inside `f`, also in `wasm_parity.rs`.

## Alternatives

- **The value alone for Map, `fn(V) -> Bool`.** A predicate on values could be passed by name (`m.any(is_even)`), without `|_, v|`. Rejected because it differs from `filter`, `fold` and `each`, so the parameters of `f` in `Std.Map` would depend on the function and not on whether the name says "values"; and because a condition on the values alone is already reached by `m.values().any(f)`, while a condition on the key and the value is not.
- **Both, as `any` with the pair and `any_value` with the value.** Four more names for a case that `|_, v|` already covers.
- **Leave them out, and ask through `to_list` or `values`.** This is what `[api.std.array]` does for Array, where the functions that read from the front are reached through `to_list` (`array`). Map and Set differ: they are read as a whole, not by position, so asking whether some element satisfies a condition is one of their own questions, and going through a List gives up stopping early in memory.

## Prior art

- Rust: `Iterator::any` and `Iterator::all`; a `HashMap` is iterated as `(&K, &V)` pairs, and a predicate on values alone goes through `values()`.
- Kotlin: `Map.any` and `Map.all` take a `Map.Entry`.
- Scala: `Map.exists` and `Map.forall` take a `(K, V)` pair.
- Haskell: `Data.Map` is `Foldable` over its values, so `any` and `all` see the values alone; the keys are reached through `foldrWithKey`.

## Open questions

## Decision

Approved by kisepichu and somnicattus.

kisepichu:

LGTM です！

somnicattus:

LGTM です！

提案内容・仕様の差分ともに，既存の `List` の `any` / `all` や `each` の設計と揃っていて分かりやすいと思います．`Map` の述語を `fn(K, V) -> Bool` にする判断も `fold` / `each` / `filter` と一貫しており賛成です．

1 点だけ将来の方向性についての所感（この PR を止めるものではありません）

`fold` / `each` / `filter` / `any` / `all` とコレクションごとに同型の走査関数が増えてきているので，いつかは共通の trait のデフォルト実装でまとめて提供できると嬉しいなと感じました．関連型やエラー・効果多相，メソッド名の衝突，`Map` の 2 引数規約など前提の論点が多いので今すぐではないと思いますが，別件として気になっています．
