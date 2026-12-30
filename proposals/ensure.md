---
title: ensure statements
authors: [somnicattus]
status: accepted
issue:
touches: [intro.experimental, grammar.expr, lex.continuation, kw.reserved, kw.future, fn.block, fn.ensure (new), fn.loop, dyn.order, fmt.block, diag.list]
requires: []
related: [loop-expression, match-guard-where, guard-type, future-reserved-words]
pr: 15
decided: 2026-12-16
implementation: emela-lang/emela#1130
---

# ensure statements

## Summary

`ensure c instead { B }` and `ensure P = v [where g] instead { B }` are statements: the pattern form is a binding whose pattern need not match, with `instead` giving the value of the block in place of its rest, and the Bool form checks a Bool condition in the same way. Defined by a rewrite into an if or a match whose body is the rest of the block, an ensure statement guarantees its condition to the rest (the reach of a binding's names), leaves only the block it is written in (no `return`), and adds no typing rule or run-time mechanism. It lands as the experimental feature `ensure`. `ensure` and `instead` are added to `[kw.future]` (W1001 until 0.30, reserved from 0.30) and are reserved words immediately when the feature is enabled.

## Motivation

A check that ends the work early, followed by the main work, is written today as an if or a match whose other branch holds everything after the check. Each check moves the main work one level deeper, and the branch that ends early has the same weight on the page as the main work.

`build` in `std/map.emel` makes two such checks:

```emel
fn build[K, V](pairs: List[(K, V)], count: Int) -> (Map[K, V], List[(K, V)]) {
  if count <= 0 {
    (Empty, pairs)
  } else {
    left_count = (count - 1) / 2
    (left, rest) = build(pairs, left_count)
    rest match {
      [(key, value), ..after] -> {
        (right, remaining) = build(after, count - 1 - left_count)
        (node(key, value, left, right), remaining)
      }
      # `from_sorted` asks for no more pairs than there are.
      [] -> panic("Map: build ran out of pairs")
    }
  }
}
```

With ensure statements, the main work stays at the left edge, one statement per line, and each early end is on the line of its check:

```emel
fn build[K, V](pairs: List[(K, V)], count: Int) -> (Map[K, V], List[(K, V)]) {
  ensure count > 0 instead { (Empty, pairs) }
  left_count = (count - 1) / 2
  (left, rest) = build(pairs, left_count)
  ensure [(key, value), ..after] = rest instead { panic("Map: build ran out of pairs") }
  (right, remaining) = build(after, count - 1 - left_count)
  (node(key, value, left, right), remaining)
}
```

The shape is common. A count over the sources of core, std, `examples` and `tests` (a heuristic over indentation that finds only an if or a match that is the last statement of its block, with one short branch and one branch of two or more statements) finds 37 places:

| Shape | Places | Examples |
|---|---|---|
| An if whose short branch ends the work, with a value or a failure | 16 | `std/map.emel` (`build`), `std/tcp.emel` (`read_onto`), `core/list.emel`, `std/http/request.emel` |
| A match whose main arm takes the value apart and whose other arm (`_`, `None`, `[]`) ends the work | 14 | `std/dynamic.emel`, `std/json.emel`, `std/instant.emel`, `std/duration.emel` (with a guard) |
| Recursion over an enum, both arms of the same weight (`Empty -> ()` and `Node(..) -> { .. }`) | 7 | `std/map.emel` (`each`, `map_values`) |

The first two shapes are the ones an ensure statement is for. The third stays a match: neither arm is the main work.

### What the current specification allows

- A binding `P = e` followed by the rest `S` of its block has the same meaning as `e match { P -> { S } }`. `[fn.block]` limits the pattern of a binding to patterns that always match (E3108), because there is no arm for a value that does not match. An ensure statement is a binding that supplies that arm.
- A local fn per check, or a helper function, keeps the nesting out of one body but moves the main work away from the check and adds a name.
- `Option.or_fail` and escape end the work early only through an error, which changes the function's E.

## Proposal

The statement lands as the experimental feature `ensure` (`[intro.experimental]`). The syntax, meaning and formatting rules below apply only to a Pome or a run that enables it; `ensure` and `instead` are also added to `[kw.future]` for every program (W1001 until 0.30, reserved from 0.30).

### Syntax

```ebnf
stmt       = binding | effect_alias | local_fn | ensure_stmt | expr
ensure_stmt = "ensure" ( pattern "=" expr [ "where" expr ] | expr ) "instead" block
```

- `ensure` and `instead` are reserved words (`[kw.reserved]`) in a Pome that enables the feature. Written as an identifier, in any position, either is a syntax error, as any reserved word is (E1101 or E1102, by position). Without the feature, both are in `[kw.future]`: identifiers with W1001 until 0.30, and reserved words from 0.30.
- A statement that starts with `ensure` is an ensure statement. It has the pattern form when a sequence that reads as a pattern follows `ensure` and is immediately followed by `=` or `:`, as a binding is told from an expression (`[grammar.expr]`). Otherwise it has the Bool form. A left side that does not read as a pattern (`ensure a + b = 1 instead { B }`) is E1111, as for a binding.
- An if in the condition, the value or the guard takes the `else` that follows its block, as an if always does, and never takes `instead`: `ensure if a { b } else { c } instead { B }` reads as written.
- `instead` and its block are required. Rule 3 of `[lex.continuation]` is extended to continue a line that starts with `instead`, as it does one that starts with `else`; `instead` is reserved and never starts a statement, so the reading of no program changes. `instead` MAY therefore be written on the next line. A line that starts with `where` does not continue the previous line: a long pattern form is split inside brackets.
- A type annotation on the pattern (`ensure P: T = v`) cannot be written: the `:` is a syntax error (E1101, expected `=`). Allowing it later changes no program that compiles.

### Meaning

`[fn.block]` states a uniform reading for every statement that is not the last of its block: the statements after it in the same block are its rest `S`, and the statement and `S` are a match on its value, with the statement deciding which arms hold `S`. An expression is `e match { _ -> { S } }` and a binding is `e match { P -> { S } }`, so `S` always runs after them. An ensure statement is the one statement whose match has an arm without `S`: the pattern form is a binding whose pattern need not match, with `instead` giving the value of the block in place of `S`, and apart from the expected type Bool of `c` (`[fn.if]`), the Bool form is the pattern form with the pattern `True`. The rest that an ensure statement guarantees and that `B` replaces is thus the part of the block that the names of a binding written in its place would reach.

Concretely, an ensure statement and its rest `S` are the same as the following expression, which becomes the last statement of the block, where `c`, `P`, `v` and `g` are as written and `B` is the contents of the instead block:

| Form | Same as |
|---|---|
| `ensure c instead { B }` | `if c { S } else { B }` |
| `ensure P = v instead { B }` | `v match { P -> { S } ⏎ _ -> { B } }` |
| `ensure P = v where g instead { B }` | `v match { P where g -> { S } ⏎ _ -> { B } }` |

- A block with several ensure statements is rewritten from the last one to the first, which gives nested if and match expressions.
- An ensure statement leaves only the block it is written in. It can be written in any block, for example the body of any function (a fn, a local fn, a fn of an impl or a handler, an init), of a loop expression or of a with, an anonymous function or an arm whose body is a block, the blocks of an if, the instead block of another ensure statement, and a block expression. In the outermost block of a function body, ending the block ends the call of the function. In any other block, the statements after that block run: in an arm of a match whose value is bound, the bound value is `B`.
- An ensure statement in the outermost block of the body of a loop expression ends the loop expression with `B`, as the branch `{ acc }` does in `if to <= from { acc } else { onto(to - 1, [to - 1, ..acc]) }` (`[fn.loop]`), which can be written `ensure to > from instead { acc }` followed by the call. It is the same rewrite, not a new way to leave a loop.
- The names bound by `P` are visible in `g` and in the rest. They are not visible in `v` or in `B`. A name of `P` hides the same name from then on, as a binding does (`[fn.block]`).
- The rewrite gives the following rules, as it does for if (`[fn.if]`):
  - The condition `c` is a position with the expected type Bool (`[type.rules]`), so its type is Bool or Never. So is the guard `g` (`[fn.match]`).
  - `B` and the rest are the branches of the same if or match, so both have the type of the block. Either MAY have type Never (`fail`, `panic`). `B` does not give a value to the names of `P`: `ensure Some(x) = opt instead { 0 }` ends the block with `0`, and does not bind `x` to `0`.
  - `c` or `v` is evaluated first. In the pattern form, `g` is evaluated only when `v` matches `P`. Only one of the rest and `B` is evaluated (`[dyn.order]`).
  - When the block is in tail position, the last expression of the rest and the last expression of `B` are in tail position (`[fn.loop]`). A call to the name of a loop expression as the last expression of the rest is therefore a call in tail position.
  - The match of the pattern form is exhaustive by its `_` arm. When `P` always matches and there is no guard, the `_` arm is redundant (W3101). With a guard it is not: `ensure n = count(xs) where n > 0 instead { B }` binds and checks at once.

### Formatting

- `emela fmt` writes `instead` on the line where the condition, or the value and the guard, end, after one space (`[fmt.block]`). If that line ends with a trailing comment, `instead` is placed on the next line. The instead block follows the rules of blocks: it stays on one line when it was written on one line and the statement fits in the width.
- A long ensure statement is broken only by the rules of `[fmt.wrap]` inside the condition, the value or the guard, and inside the instead block. The formatter does not break before `where` or `instead`, or after `=`.

### Typing rules

The rewrite gives all of them (above). No rule is added to `[type.rules]`.

## Diagnostics

- E1116 (new): an ensure statement written as the last statement of its block (`[fn.ensure]`). It has no rest to run. ``this `ensure` has nothing after it`` with ``= help: write after it the statements that run when the condition holds``.
- W3101: for the `_` arm of the pattern form without a guard, it points at the `instead` and its block, and adds ``= help: the pattern always matches; write it as a binding``.
- E3108: when the feature is enabled, the help also names the ensure statement: ``= help: use `match` or `ensure ... instead` to handle the other cases``.
- E1109: in a module that does not enable `ensure`, an ensure statement written there is E1109 at `ensure`, with ``= note: experimental feature `ensure` `` and ``= help: enable it with `ensure = true` in the `[experimental]` of `Pome.toml`, or with `--experimental-ensure` `` (and not W1001 on its `ensure` or `instead`).
- W1001: until 0.30, in a module that does not enable `ensure`, `ensure` or `instead` written as an identifier is W1001 (`[kw.future]`), except on an ensure statement reported with E1109 above.
- E1101, E1102, E1111: `ensure` or `instead` written as an identifier (when reserved), a missing `instead` or block after an ensure statement, a `:` after its pattern, and a left side that does not read as a pattern use the existing messages.

## Compatibility

Until 0.30, a Pome that does not enable the feature keeps compiling programs that use `ensure` or `instead` as identifiers, with W1001 at each use; an ensure statement written there is E1109 with the note of the feature and the help to enable it. From 0.30, `ensure` and `instead` are reserved by `[kw.future]` for every program, so programs that use either as an identifier stop compiling in 0.30 (`docs/release.md`, `future-reserved-words`). There is no edition system for adding reserved words per Pome (`[module.pome]`, `[open.list]` #12), so reserving both through `[kw.future]` before 0.30 avoids a breaking change when the feature becomes stable; if either word is changed or the feature is removed while experimental, removing a word from `[kw.future]` breaks no program (as when `await` was removed).

In a Pome that enables the feature before 0.30, `ensure` and `instead` are reserved immediately (`[kw.reserved]`), so a program that uses either as an identifier stops compiling, and so does a use of a name `ensure` or `instead` that a dependency declares (a function, a field, a parameter label), since the name cannot be written. No `.emel` file of emela-lang/emela (std, core, examples, tests) uses either as an identifier.

## Implementation

- `emela-syntax`: add `ensure` and `instead` to `RESERVED_FROM_0_30` in `validation.rs` (moving them to `keyword` in 0.30, as for `future-reserved-words`). When the feature is enabled, lex `ensure` and `instead` as keywords, continue a line that starts with `instead`, and parse `ensure_stmt` as its own statement node, keeping the spans of `ensure`, the pattern or condition, the guard and the `instead` block for diagnostics. When the feature is disabled, ordinary uses as identifiers (`ensure = 1`, `ensure(x)`, `fn ensure()`, and so on) keep their meaning with W1001 until 0.30, and only a statement in the form of an ensure statement (`ensure ... instead { ... }`) is reported with E1109 at `ensure` with the feature note and the `Pome.toml` / `--experimental-ensure` help (and without W1001 on its `ensure` and `instead`).
- `emela-resolve`: when a block is lowered (`block_body` in `resolve/lower/exprs.rs`), lower an ensure statement and its rest into an `ExprKind::If` or `ExprKind::Match` whose branch holds the rest as a nested block, keeping the spans of the statement so that diagnostics point at it as written.
- `emela-fmt`: `[fmt.block]`.
- Editors: the tree-sitter grammar and the highlighting of `ensure` and `instead` as keywords.

## Alternatives

### `return` or `break`

`return`, `break` and `continue` are reserved (`[kw.future]`) and are not added. A loop expression and an anonymous function are functions, so `return` inside them would raise the question of which function it returns from: the loop expression or anonymous function, or the fn it is written in. An ensure statement leaves the block it is written in, so where it goes is fixed by where it is written. It never crosses a with or an escape, so nothing has to be unwound. Leaving across an anonymous function (a non-local exit) is not part of this proposal.

### A match or an if

A match writes both branches with the same weight and at the same depth. An ensure statement is for a branch where one side is the main work and the other ends early. Two branches that join again are still written with if/else.

### A statement that requires `B` to leave

The instead block could be required to have type Never. Emela has no `return` or `break`, so the instead block could then only fail or panic. A block could not end early with a value of its own, and `build` above could not end with `(Empty, pairs)`.

### A rule against ensure statements in inner blocks

Inside an arm or the block of an if, an ensure statement ends only that block, and the function goes on. A writer who means to return from the function could be warned. The type of the block does not catch it. In

```emel
fn total(xs: List[Int], n: Int) -> Int {
  first = xs match {
    [x, ..] -> {
      ensure x > 0 instead { 0 }
      x * n
    }
    [] -> 0
  }
  first + 1
}
```

`first` is `0` when `x <= 0`, and `total` returns `1`. Where the value of the inner block is discarded (a match or an if with `else` written as a statement), `B` is discarded with it. Only the body of an if without `else` MUST have type `()` or `Never` (`[fn.if]`), so only there is a `B` meant as the value of the function a type error.

No rule is added. The block that an ensure statement ends is the part of the block that the names of a binding reach (`[fn.block]`): the `x` of the arm above is not visible after the match, and `x > 0` is not guaranteed there either. A rule on the position of ensure statements would be a second rule for the same reach. A warning on a discarded value of an if, a match or a block whose type is neither `()` nor `Never` would catch the discarded case for ensure statements and for any other branch alike; it is outside this proposal. A `B` that fails or panics does what its writer means in any block: the failure propagates as it does from any other expression.

### A fallback value in place of ending the block

`Option.or`, `Option.or_fail` and the operators of `fallback-operators` (`opt ?? d`) give the name a value, or fail, and the work goes on. They do not end the block with a value. `x = opt ?? 0` and `ensure Some(x) = opt instead { 0 }` differ: the first goes on with `x` bound to `0`, the second ends the block with `0`. A help that suggests `??` on a type mismatch in `B` can be added once `??` is adopted.

### `else` in place of `instead`

The first version of this proposal wrote `ensure c else { B }`. `else` names the other branch of the rewritten if, but not what `B` stands for. `ensure` states what the rest may assume; `instead` states that `B` is the value of the block in place of the rest, which is the one thing that a reader has to know about `B`. With `else`, `B` reads as the branch of a statement that has to leave the function, and `total` above reads as an early return. `instead` costs a second reserved word (`[kw.reserved]`, `[kw.future]`) and an addition to `[lex.continuation]`, and removes the conflict between the `else` of an if in the condition and the `else` of the statement.

### Another word

- `guard` is the name of the condition of an arm (`where`, `[fn.match]`), and would give the word two meanings.
- `assert` is an expression that fails with an `AssertionError`.
- `let ... else` needs `let`, which is reserved (`[kw.future]`) and would read as a binding keyword that Emela does not otherwise have.
- `require` names what the rest needs rather than what the statement establishes for it. An ensure statement guarantees the condition to the rest (or ends the block with `B` when the condition does not hold), which applies both at the start of a block on its parameters and after earlier statements. In widely used libraries and languages `require` also names a check whose failure is an error or aborts, or the loading of a module (Prior art), and `B` is neither: it is the value of the block. `ensure` is also used for a check that leaves with an error and for a postcondition, but less widely, and keeps its sense of guaranteeing a condition to what follows.

### A contextual keyword

`ensure` could stay an identifier everywhere except at the start of a statement, decided by the token after it. The rule has to keep `ensure = 1`, `ensure.f()`, `ensure(x)` and `ensure |> f` as they are, and reads `ensure (x)`, with whitespace, as an ensure statement, so the meaning of a call depends on whitespace. A reserved word needs no such rule, and reserving `ensure` and `instead` through `[kw.future]` (W1001 until 0.30, reserved from 0.30) avoids a breaking change after 0.30; no `.emel` file of emela-lang/emela uses either as an identifier. `instead` is reserved for a reason of its own: a line that starts with it continues the previous line, which holds only if `instead` never starts a statement.

## Prior art

- Passing the rest of the current block as a callback so a guard ends only that block and not the enclosing function: Gleam's `use <- bool.guard(when: c, return: b)`, which ends the block with `b` when `c` is `True` (the Bool form with the condition negated).
- Early-exit binding and guard forms whose fallback branch must leave the enclosing scope (`return`, `break`, `continue`, `throw`, or a diverging call, so the branch has type `!` / `Never`): Rust's `let ... else` and Swift's `guard ... else`. Their `else` is a reason for `instead` here (Alternatives).
- A check that leaves an enclosing scope with an error is named `ensure` in Kotlin's Arrow (`Raise.ensure`) and Rust's anyhow (`ensure!`).
- A postcondition is named `ensure`/`ensures` and a precondition `require`/`requires` in Eiffel and Dafny. A check that throws or reverts is named `require` in Kotlin and Scala (`IllegalArgumentException`) and in Solidity (reverting the transaction); loading a module is named `require` in CommonJS, Ruby, Lua and PHP.

## Open questions

## Decision

Approved by Allianaab2m and kisepichu.

kisepichu:

LGTM です！
