---
title: Remove postfix ! and ? on Bool
authors: [somnicattus]
status: implemented
issue:
touches: [intro.experimental, fn.operator, error.escape, error.fails, type.rules, lib.prelude, lib.api-rules, api.bool, diag.list]
requires: [option-error-operators]
related: [ensure]
pr: 27
decided: 2026-12-17
implementation: emela-lang/emela#1139
---

# Remove postfix `!` and `?` on `Bool`

## Summary

Removes `Bool` from the experimental feature `option-error-operators` (`[intro.experimental]`): postfix `!` applies only to `Option` and `Result`, `expr?` converts only `Option.Missing` into `Option`, and the error `Bool.Unmet` is removed, with E3206 and E3207, which exist only for it. A condition that fails with a given error is written with `if` (`if !cond { fail e }`) or an ensure statement (`ensure cond instead { fail e }`), and a conjunction with `&&` or `List.all`.

## Motivation

`option-error-operators` gave postfix `!` and postfix `?` to `Bool` so that the pair covers the four shapes of a two-branch type, by whether each branch carries data (`Result[A, E]`, `Option[A]`, `Result[(), E]` and `Bool`). On `Bool`, the pair does nothing that the language cannot already write in a form as short or shorter.

### `cond!` is a statement, and `if` writes it

On `True`, `cond!` produces `()`. It passes no value on to what follows: it is a statement that fails when `cond` is `False`. Such a statement is `if` (`[fn.if]`), and in a module that enables `ensure`, an ensure statement (`[fn.ensure]`).

`Bool.Unmet` has no fields and W3203 keeps it out of the `fails` of public declarations (`[error.fails]`), so before it leaves the module it is turned into a named error with `escape`. That is longer than `if`:

```emel
fn check_age(age: Int) -> () fails OutOfRange {
  (age >= 0)! escape { Bool.Unmet -> fail OutOfRange(value: age) }
}
```

```emel
fn check_age(age: Int) -> () fails OutOfRange {
  if age < 0 { fail OutOfRange(value: age) }
}
```

`cond || (fail e)` also fails when `cond` is `False`, but it is a `Bool`: as the last expression of a function that returns `()` it is E3001, and as a statement its value `True` is dropped. `if` has the type `()`.

### `?` on `Bool.Unmet` rejoins only what `!` on a `Bool` raised

`expr?` with `Bool.Unmet` requires `expr` to have type `()` or `Never` (E3207), so its operand is a block of `cond!` statements, or a call that lets through the `Bool.Unmet` of such statements. A block of them is a conjunction, and a function value that applies `cond!` to each element is `List.all`:

```emel
fn in_range(x: Int, lo: Int, hi: Int) -> Bool {
  {
    (x >= lo)!
    (x <= hi)!
  }?
}

fn all_positive(xs: List[Int]) -> Bool {
  xs.each(|x| (x > 0)!)?
}
```

```emel
fn in_range(x: Int, lo: Int, hi: Int) -> Bool {
  x >= lo && x <= hi
}

fn all_positive(xs: List[Int]) -> Bool {
  xs.all(|x| x > 0)
}
```

A name bound between two conditions is bound in a block that is the right operand of `&&`. Without `!` on a `Bool`, nothing raises `Bool.Unmet` for `?` to rejoin, so `?` on `Bool.Unmet` goes with it.

### What `Bool` costs the pair

- The operand of `!` on a `Bool` is usually a comparison or a negation, which binds more loosely than postfix `!` (`[fn.operator]`). It needs parentheses (`(count > 0)!`, `(!is_empty)!`), `count > 0!` reads as `count > (0!)` (E3204), and `!flag!` mixes unary negation and postfix `!` on the same type. The help of E3204 for a comparison, and the helps of E3001 for `!flag!` and for `x == opt!`, exist for these forms.
- `expr?` has two results, `Option` or `Bool`, chosen by which of two errors the operand raises. A block that raises both is E3206, and a `Bool` result requires an operand of type `()` (E3207).
- Because that choice depends on the error set of the operand, the type of `expr?` is known only once the error sets of the definition are solved, after its types are inferred. An expression that needs the type earlier cannot see it: `xs.map(|x| x!)?.is_some()` is E3005 in the current implementation, and needs a type annotation. Without `Bool`, an operand of type `A` gives `expr?` the type `Option[A]` at once.

## Proposal

### Syntax

Unchanged. Postfix `!` and `?` keep their grammar and precedence (`[grammar.expr]`, `[fn.operator]`). `[fn.operator]` drops the example `count > 0!`, which parses as `count > (0!)`: it showed a reading to avoid when `(count > 0)!` was a form that typed, and without `!` on a `Bool` it is only `!` on an `Int` (E3204). The examples on `Option` (`!flag_opt!`, `x == opt!`) stay, and the one reading left to avoid, `?T?` after a pipeline (`s |> Int.parse?ParseError?`), gets a sentence of its own with the form to write.

### Meaning

- Postfix `!` on `Option[A]` or `Result[A, E]` is unchanged. On a value of type `Bool`, it is E3204, as on any other type that is not `Option`, `Result` or `Never`, with no help: `!` on a `Bool` leaves an experimental feature, so no help leads programs from it to `if`.
- `expr?` catches `Option.Missing` when it is a concrete tag in the error set `E` of `expr`, and wraps normal completion in `Some(v)` and `Option.Missing` in `None` (`[error.escape]`). Otherwise it is E3205. `expr?T?` is unchanged.
- The module `Bool` no longer declares `Unmet` (`[api.bool]`). `Bool.Unmet` is not found (E2102).
- W3203 looks only for `Option.Missing` (`[error.fails]`).
- The divert operator and the rejoin operator are named by where the absence of a value (`None` or `Err(e)`) ends; `False` is not an absence that they move.

### Typing rules

In `[type.rules]`:

| Expression | Type | E | R |
|---|---|---|---|
| `e!` (Experimental `option-error-operators`) | `A` for `Option[A]` or `Result[A, F]`, `Never` for `Never` (otherwise, or if still an undetermined type variable after inference of the definition finishes, E3204) | Ee ∪ `{ Option.Missing }` / `{ F }` (unchanged for `Never`) | Re |
| `e?` (Experimental `option-error-operators`) | `Option[A]`, when `Option.Missing` is a concrete tag in Ee (`[error.escape]`; otherwise E3205) | Ee ∖ `{ Option.Missing }` | Re |

## Diagnostics

- `E3204`: the operand of postfix `!` is not `Option`, `Result` or `Never`. The help for `!` on the right operand of a comparison (`count > 0!`), which suggested `(count > 0)!`, is removed: that form applies `!` to a `Bool`. E3204 has no help
- `E3205`: the operand of postfix `?` does not have `Option.Missing` as a concrete tag in its error set. Its help for `?T?` is unchanged
- `E3206`, `E3207`: retired. Their numbers are not reused (`[diag]`), and their rows stay in `[diag.list]`, marked retired: they are the last codes of E32xx, so a table without them would not show that the numbers are taken
- `W3203`: only `Option.Missing`. The help is ``= help: return `Option`, or turn it into a named error with `escape` ``
- `E3001`: the help that suggests `(!flag)!` for `!flag!` is removed. The help for a comparison whose right operand is a postfix operator suggests the parenthesized comparison only for `?` and `?T?` (`(x == e)?T?`), since `(x == opt)!` applies `!` to a `Bool`
- `E2101`, `E2102`: in a module that does not enable `option-error-operators`, the names not found are `Result`, `Ok`, `Err` and `Option.Missing` (the item on E1109 under the table of `[diag.list]`)

## Compatibility

- Programs that enable `option-error-operators` and apply postfix `!` to a `Bool` (E3204), apply `?` to an expression whose only absence is `Bool.Unmet` (E3205), or name `Bool.Unmet` (E2102) stop compiling. The feature is experimental, so any version, a patch release included, may change it (`[intro.experimental]`), and when this proposal was written no release had it (0.29.2 adds it; the latest release was 0.29.1).
- A program that does not enable the feature is unchanged.
- A program that declares its own error named `Unmet` is unchanged: the name was in the module `Bool`, not in the Prelude.

## Implementation

- `core/bool.emel`: remove `pub error Unmet`.
- Name resolution (`emela-resolve`) and lowering (`emela-core`): remove the built-in name `Bool.Unmet` and the lowering of `!` on a `Bool` and of `?` on `Bool.Unmet`.
- Type checker (`emela-types`): `!` on a `Bool` is E3204; `e?` has the type `Option[A]` as soon as `e` has the type `A`, so the result of `e?` is no longer deferred until E is solved, and the E3005 above goes away; `?` looks only for `Option.Missing`; remove E3206 and E3207; W3203 looks only for `Option.Missing`.
- Driver (`emela-driver`): remove the codes and the messages of E3206 and E3207; remove the help of E3204 and the helps of E3001 as above, and change the help of W3203; drop `Bool.Unmet` from the summary of `option-error-operators` in the list of experimental features.
- Tests: replace the cases with `Bool.Unmet` in `emela-types` (operators), `emela-core` (lowering) and `emela-driver` (diagnostics and Wasm parity), their snapshots, and the C program of `option-error-operators`, with cases that `!` on a `Bool` and `Bool.Unmet` are rejected.
- `fallback-operators` (emela-lang/spec#14), under review, refers to `Bool.Unmet` and E3206 in its text, and changes the help of W3203 and the row of `option-error-operators` in `[intro.experimental]`, which this proposal also changes. Whichever of the two lands later revises those passages.

## Alternatives

1. **Keep `Bool` in the pair**:
   - Rejected for the reasons in Motivation: every use is a statement that `if` or an ensure statement writes, or a conjunction that `&&` or `List.all` writes, and the pair pays for it with E3206, E3207, the helps for parenthesized comparisons, and a type of `expr?` that is known only once error sets are solved (E3005 in the current implementation).
2. **Keep `!` on a `Bool` and remove only `?` on `Bool.Unmet`**:
   - Rejected because `Bool.Unmet` would then only be turned into a named error by `escape`, which is longer than `if` (Motivation), and W3203 would still keep it out of public declarations.
3. **`??` on a `Bool` (`flag ?? fail e`)**, with `fallback-operators`:
   - Rejected for the reasons of that proposal (its Alternative 6): taking `False` as an absence, `flag ?? d` with `d: Bool` is `flag || d`, and `flag ?? fail e` has the type `()`, which makes it the statement `if !flag { fail e }`.
4. **`Bool` as `Option[()]`, with `!` on `False` raising `Option.Missing`**:
   - Rejected in `option-error-operators` (Alternatives) because a block could then mix an absent value and an unmet condition, which would silently become the same `None`. Removing `!` on a `Bool` leaves no such mix.

## Prior art

None specific to this change.

## Open questions

## Decision

Approved by Allianaab2m and kisepichu.

kisepichu:

いくつか例考えたんですが確かにどれもよりきれいな代替の書き方あるんだなとなりました(キャッチーな `False!?!?` が消えてしまい悲しい...(`None!?!?` ならある))

blocker ではありませんが `Map`/`Set`/`Array` に `all`/`any` がないようなので別で追加したいですね

before
```emel
all_valid = map.each(|k, v| is_valid(k, v)!)?
```

after こう書きたい
```emel
all_valid = map.all(is_valid)
```
