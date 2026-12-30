---
title: scoped with, a with whose body is the rest of its block
authors: [bea4dev]
status: implemented
issue:
touches: [intro.experimental, grammar.expr, kw.contextual, fn.block, fn.loop, effect.with, fmt.block, diag.list]
requires: []
related: [ensure, state-handler]
pr: 107
decided: 2026-12-30
implementation: emela-lang/emela#1695
---

# scoped with, a with whose body is the rest of its block

## Summary

A statement `scoped with items`, whose body is the rest of its block. It lands as the experimental feature `scoped-with`.

```emel
fn main() {
  scoped with hits = State(0), ConsoleLogger
  log <- Logger
  hits.update(|n| n + 1)
  scoped with misses = State(hits.get() * 10)
  log.info("#{hits.get()} #{misses.get()}")
}
```

means

```emel
fn main() {
  with hits = State(0), ConsoleLogger {
    log <- Logger
    hits.update(|n| n + 1)
    with misses = State(hits.get() * 10) {
      log.info("#{hits.get()} #{misses.get()}")
    }
  }
}
```

## Motivation

- A with often holds all that follows in its block: a fn opens what it needs, and then does its work. Each with adds a level of indentation for the work, though nothing comes after it. The items of one with can be listed side by side only when none of them needs what another gives, as `misses` above needs `hits`.
- Adding or removing such a with indents the rest of the fn again, so the diff has every line of it.
- `[fn.block]` already describes a statement as an operation on its rest: a binding is a match whose arm holds the rest. `ensure` gave the same form to a check that ends the block early, for the same reason: "the main work stays at the left edge". A with is the remaining construct whose body is, in many blocks, the rest.
- In a program that shows a user interface, each state, computed value and animation of a part of the screen is an item of a with. A part with three of them that depend on each other starts four levels deep.

### What the current specification allows

- Items that do not depend on each other go into one with.
- A fn for each level keeps the indentation small, and moves what belongs together apart.

## Proposal

### Syntax

```ebnf
stmt        = binding | effect_alias | local_fn | ensure_stmt | scoped_with | expr
scoped_with = "scoped" "with" ( with_items | "(" with_items ")" )
```

- `scoped` is a contextual keyword: it has a meaning only at the start of a statement, directly followed by `with` on the same line. It stays an identifier everywhere else. A lower name followed by `with` on the same line is a syntax error today, so no program changes. With a line break between them, `scoped` is an expression and the `with` starts the next statement, as today.
- The items are those of a with expression, in both forms.
- It has no block of its own, and no value. It cannot be the last statement of its block (E1117).

### Meaning

In the terms of `[fn.block]`, a scoped with and its rest `S` are the same as `with items { S }`, which becomes the last expression of the block.

- The releases run when the block ends, in the reverse order of the scoped withs in it: a later one is inside an earlier one.
- Every rule of with follows from the rewriting. The value of the block is that of `S`. The names of the items are visible in `S`, and a capability does not leave the block (E4405, `[effect.escape]`).
- It ends with the block it is written in, which can be any block: the body of a fn, a block that is an expression, an arm, the body of a `for`.
- The rest is not in tail position, as the body of a with is not (`[fn.loop]`).

### Formatting

`emela fmt` writes the items as those of a with (`[fmt.wrap]`), with the end of the statement in place of the `{`: on one line without parentheses when they fit. Two or more items that do not fit, or that a comment breaks, are put into parentheses, one on each line, whether or not they were written in parentheses. A single item that does not fit is broken inside its arguments.

### Typing rules

None of its own.

## Diagnostics

- [ ] E1117 (new): a scoped with that is the last statement of its block. The message is ``this `scoped with` has nothing after it``, and the help ``= help: write after it the statements that use what it opens``.
- [ ] E1109: in a module that does not enable the feature, a `scoped with` is E1109 at `scoped`, with the note of the feature and ``= help: enable it with `scoped-with = true` in the `[experimental]` of `Pome.toml`, or with `--experimental-scoped-with` `` (`[intro.experimental]`).

## Compatibility

Adds a form. No program that compiles now changes.

## Implementation

- `emela-syntax` (the statement and E1117), `emela-resolve` (the rewriting, with that of `ensure`), `emela-fmt`.
- It is implemented in `calyx-reloaded` of bea4dev/emela, without the experimental feature, and with the code E1511.

## Alternatives

- **Another word than `scoped`.** `open with` and `using` name the start only. `scoped` names what the statement decides, which is where the items end, and it is no reserved word, so a name `scoped` stays valid.
- **`with items` without a block.** No new word. Leaving out a block by mistake would then not be a syntax error at that place, and whether a with holds the rest would show only at the end of its line. `scoped` says it at the start.
- **`x <- Item`.** `x <- E` is an effect alias, which opens nothing (`[effect.use]`). The same form would mean both.
- **`use x = Item`.** `use` is a reserved word of Emela with another meaning, which 0.30 removes from expressions.
- **Release at the end of the innermost with or fn**, and not of the block. The end would not be visible at the block.
- **`do` (spec#40).** It flattens calls that take a function, and its body is a block. It does not cover the rest of a block, nor a with.

## Prior art

`using` in C# and JavaScript and `defer` in Go and Swift end something with the block or the function. `let*` in OCaml and `use` in Gleam give the rest of a block to a function.

## Open questions

## Decision

Adopted by Allianaab2m without the approval of the language's author or of two members of the Core team.
