---
title: "Bind an effect in a with: `X = S` in place of label items"
authors: [Allianaab2m]
status: draft
issue: emela-lang/spec#19
touches: [module.resolution, effect.decl, effect.use, effect.with, effect.handler, effect.layer, effect.state, effect.label, type.rules, trait.builtin, dyn.with, kw.contextual, grammar.decl, grammar.expr, glossary.terms, lsp.hover, lsp.completion, lsp.inlay-hint, diag.list, open.next]
requires: []
related: [named-item-not-by-name, handler-member-gaps, item-parentheses, layer-parameters]
---

# Bind an effect in a with: `X = S` in place of label items

This proposal replaces its earlier form, "Remove effect labels" (emela-lang/spec#74 at `ce117dc`). Labels stay. Their items, `default` and `by` are replaced by one item.

## Summary

- An item of a with can be written `X = S`, where X is an effect or a label. It provides X by name with the handler that S denotes. S is a handler or a handler member to open, an effect or a label, or a capability.
- The three label items (`L`, `L by P`, `x = L by P`), `default`, and `by` in a with are removed. Each is written with `X = S`, except `default`, which is written out at the with.
- A capability can now be provided by name (`with Console = log`). This is item 1 of emela-lang/spec#19.
- The declaration of a label, `effect L of E`, stays. `default` is removed from it.
- `use L` is no longer a type: nothing makes a capability of a label.

```emel
effect AuditLog of Console
effect DebugLog of Console

fn report() -> () uses { AuditLog, DebugLog } {
  with Console = AuditLog { audit() } # was: with AuditLog { audit() }
  with Console = DebugLog { debug() }
}

fn main() {
  with SystemConsole, AuditLog = FileLog(path: "audit.log"), DebugLog = Console {
    report()
  }
}
```

## Motivation

**Labels have rules of their own.** A label is a second way to provide an effect, with:

- three items (`L`, `L by P`, `x = L by P`), each with its own provision and requirements, and none of which can be listed in a layer
- a precedence of its own: `L by P` wins over `default` regardless of order
- a provision that is not written: an item that provides E also provides the `default` labels of E, to the body only
- three contextual keywords (`of`, `default`, `by`) and five diagnostics (E4201 to E4204, W4201)

**Removing labels loses programs.** The earlier form of this proposal replaced a label by an effect with the same operations and a handler that forwards. The review of emela-lang/spec#74 found where that fails:

- An effect whose operations take or return a capability-bound type of it (`type EnemyId(n: Int) uses Engine`) cannot be forwarded to: the copy of the effect cannot declare the same operations (E4406), and the forwarding handler cannot make the value again (E4407). With a label, `with Named(prefix: "live"), Backup by Named(prefix: "backup")` uses one handler of Engine in two places (checked with `0.30.0-dev+b002db8`).
- `L by H` where H requires its own effect needs a handler that keeps a capability, and three nested withs.
- emela-lang/docs teaches labels in a page of the guide.

**An effect with type parameters is told apart by a type argument that stands for a name.** In std and the sibling repositories (compiler tests left out, counted with regular expressions), State and Queue are used by name on about 150 lines, and on about 130 of them the type argument is a type declared for that state or queue: `State[Model]` 42, `State[Bench]` 30, `State[TestFiles]` 9, `State[Memory]` 7, `State[TestDatabase]` 6, `Queue[Board]` 5, `Queue[Node]` 4. std declares StdinLines, StdoutText and StderrText only to tell three states apart. emela-lang/spec#57 makes these uses compile errors and names labels as the way to keep using such an effect by name. Without labels, each of them becomes a capability passed through every function between the with and the use.

**A capability cannot be provided by name.** A function that holds `log: use Console` and calls a function with `uses { Console }` has to declare a handler that forwards (emela-lang/spec#19, item 1):

```emel
handler Via(inner: use Console): Console {
  init(inner: use Console) {
    Self(inner:)
  }

  fn print_line(text) {
    self.inner.print_line(text)
  }
}

fn main() {
  with log = Prefixed(prefix: "[a] ") {
    with Via(inner: log) { say() }
  }
}
```

`with AuditLog by log` and `with Console by log` are syntax errors today (E1101, checked with `0.30.0-dev+b002db8`).

One item covers the three label items and the missing case, with the rules that an item without a name already has.

## Proposal

The change is made in 0.30.

### Syntax

```ebnf
effect_decl = "effect" type_name [ type_params ] "{" { effect_member NL } "}"
            | "effect" type_name "of" type_ref [ "[" type { "," type } "]" ]   (* label; 8.9 *)

with_item   = [ lower_name "=" ] supply
            | type_ref [ "[" type { "," type } "]" ] "=" source             (* 8.9 *)
source      = supply | cap_path
cap_path    = ( lower_name | "self" ) { "." lower_name }
```

- `default` is no longer a contextual keyword. `of` stays one, and `by` stays one for `fn name by e` only.
- A layer does not list items `X = S`, as it does not list label items today. Listing them is left to the proposal that makes the items of a layer items of a with (the local draft `with-items-nest`), where it needs no rule of its own.

### Meaning

- `effect L of E` declares a label L of the effect E, as today. `default` cannot be written after it. The rules of `[effect.label]` on what a label is stay: L has the operations and the handler members of E, L and E are different elements of R, labels are told apart by name, a label has no body, and the underlying effect MUST be a user effect that is not a label (E4201).
- In an item `X = S`, X is an effect, with its type arguments, or a label. Let E be X when X is an effect, and the underlying effect of X when X is a label. S is the source, one of:
  - **A handler** `H(arguments)` or `H` that implements E. The item opens H as an item of a handler does: it runs the init at the start of the with and the release at the end. H serves X through E. The item requires requires(H).
  - **A handler member** `F.M(arguments)` or `c.M(arguments)` whose effects(M) contain E. The item opens it, and requires { F } or { c }.
  - **An effect or a label** Y that is E or a label of E. X is provided by the handler that provides Y by name at the item: that of an outer with, or of an item initialized earlier in the same with. No handler is made. The item requires { Y }.
  - **A capability**: a variable, `self`, or a field reached from one of them, whose type is `use E` or `use E + ...`. X is provided by the handler of that capability. No handler is made, and nothing is released at the end of the with. The capabilities in the type of the source are in the R of the with.
- The item provides X by name, and only X: a handler that implements several effects provides only X through this item, and the item does not provide effects(M).
- A source that does not provide E is a compile error (E4203).
- An item `X = S` is an item without a name for every rule of `[effect.with]`: it is listed with commas, a later item that provides X takes precedence over it and it over an earlier one, it can meet the requirements of the other items of the same with, the arguments of its source are evaluated outside the with, and its type arguments are inferred as for the right of `by` today (from the arguments of init and from E). Two items `X = S` for the same X in one with are a compile error (E4204).
- A capability used as a source comes from outside the with, as the arguments of an item do. A named item of the same with cannot be the source.
- A with that provides X by name with `X = S` counts the name X in types as its own capability (`[effect.escape]`), whatever S is.
- A label item without a source (`L`), `L by P`, a named label item (`x = L by P`) and `default` are removed.
- `use L`, where L is a label, is not a type (E2106). A capability is a capability of the effect that its handler implements.

What each form becomes:

| Today | With this proposal |
|---|---|
| `effect L of E` | unchanged |
| `effect L of E default` | `effect L of E`, and `L = E` in the with that provides E |
| `with L by H(a)` | `with L = H(a)` |
| `with L by F.M(a)`, `with L by c.M(a)` | `with L = F.M(a)`, `with L = c.M(a)` |
| `with L by E`, `with L by L2` | `with L = E`, `with L = L2` |
| `with L` | `with E = L` |
| `with x = L by H(a)` | `with x = H(a)`, and x is a capability of E |
| (a handler that forwards to a capability) | `with E = c`, `with L = c` |

### Typing rules

In `[type.rules]`, the sentences on label items are replaced by:

- An item `X = S` adds { X } to provides(H) of its with. It adds to the R of the with requires(H) and captures(H) when S opens a handler H, { F } or { c } and the captures when S opens a handler member, { Y } when S is an effect or a label Y, and the capabilities in the type of S when S is a capability.
- The E of the with has the E of the init when S opens a handler or a handler member, and nothing for the other sources.
- Whether X is Immediate is decided by E (`[type.effect-bound]`). An item whose source is an effect, a label or a capability does not suspend at the start or at the end of the with.

The elements of R do not change: effects, declared labels, capabilities and host kinds.

## Diagnostics

- E4202 is retired: an effect can be written on the left of `=`. An effect or a label written as an item on its own is E2106, with ``= help: list a handler of `Console`, or bind it with `Console = ...` `` for an effect, and ``= help: write `Console = AuditLog` to make `AuditLog` serve `Console` `` for a label.
- E4203: the source of `X = S` provides an effect other than the effect of X.
- E4204: two items `X = S` for the same X in one with.
- E4105: a label bound to a name (`x = L`), with ``= help: write `audit <- AuditLog` in the body``. Its case for `x = L by P` goes with that item.
- W4201 is reported for an item `X = S` that appears neither in the R of the body nor in the requirements of the other items.
- E2106 for `use L`, with ``= help: write `use Console` ``.
- E1101 for `default` after the declaration of a label, with ``= help: remove `default`, and write `L = E` in the with that provides `E` ``, and for `by` in an item of a with, with ``= help: write `L = P` `` (``= help: write `x = H` `` for `x = L by H`).
- E4201 and E4003 are reported as today; their helps name `with L = H` in place of `with L by H`. E4104, E4107, E4108 and the note of E4301 name the source of an item `X = S` where they named the right of `by`.

## Compatibility

A breaking change, in 0.30, without a deprecation before it. Every form but `default` has a rewrite that changes one item (the table above), and the syntax errors name it. The declaration of a label without `default` does not change. What uses labels is the tests of the compiler and emela-lang/docs, both rewritten with the release; no use was found in public repositories outside emela-lang (the review of emela-lang/spec#74).

- `default` has no rewrite of one place: each with that provides E, and whose body uses L, gets an item `L = E`.
- A named label item loses its label: `x = L by H` is written `x = H`, and x has the type `use E`. A parameter of type `use L` is written `use E`.
- emela-lang/docs (`guide/labels.md`, and the pages of the reference that describe labels) and `editors/tree-sitter-emela` are rewritten with the release.
- The tests of the compiler that use labels are rewritten. No other program in the repositories of emela-lang declares a label.

Other proposals:

- emela-lang/spec#57 (effects with type parameters only through capabilities) names labels as the way to use such an effect by name. Its forms are written with this item (`with Hits = State(0)`). Its rule for `default` labels (E4206) is not needed, and its rule on the right of `by` applies to a source that is an effect with type parameters.
- emela-lang/spec#17 (a label is not a capability type) is covered by this proposal.
- emela-lang/spec#37 (`x = E` binds the capability that provides E by name) and emela-lang/spec#100 (an effect alias as an argument) go the other way, from a name to a capability, and are not affected. `x = L` of #37 stays as it is written there.
- emela-lang/spec#19, item 1 (`E by c`), is this item with a capability as the source.

## Implementation

- Parser: the item `X = S`, and the helps for the removed forms.
- Resolver and type checker: the items of a with. The provision and requirements of the three label items and of `default` are replaced by those of `X = S`. A source that is a capability is new: the entry of X in the evidence table is taken from the capability.
- Formatter, language server (hover, completion after `= H[`, inlay hints), `editors/tree-sitter-emela`, emela-lang/docs.
- No prototype yet. What was checked with `0.30.0-dev+b002db8` on js: the label forms of the table run as described under "Today"; `L by c` and `E by c` are E1101; the forwarding handler of Motivation runs; a label of Queue is E4201; a label item in a layer is E1101.

## Alternatives

- **Remove labels** (the earlier form of this proposal). It removes more rules, and loses the programs of Motivation: the effect with a capability-bound type, and every use by name of an effect with type parameters after emela-lang/spec#57.
- **Keep `by`, and let a capability stand on its right** (`E by c`, emela-lang/spec#19). The item `L` and `default` stay, an effect that is not a label still cannot stand on the left without a second change, and a with has two shapes of items that provide by name.
- **Keep `default`.** It is the provision that is not written, and the reason for the precedence that does not follow the order. One item `L = E` at the with says the same.
- **Keep the named label item** (`x = L by H`). A named item provides nothing by name, so the label only changes the type of x, to one that a capability of E cannot be passed as.
- **Declare a label with a colon** (`effect L: E`). It removes the contextual keyword `of` and no rule, every declaration of a label is rewritten, and the colon elsewhere says that the left side satisfies the right side (`handler H: E`, `[A: Ord]`). The items are what this proposal changes.
- **Labels of built-in effects** (lifting E4201 for Queue, Semaphore, Tasks and the others). `Queue[Node]` and `Queue[Board]` are used by name in cidery, and after emela-lang/spec#57 a label would be the only way to keep that. It is a change of its own: Tasks, Spawn, Generator and Yield have set type parameters or operations with type parameters, which the rule that a label writes concrete types does not cover. In std and the sibling repositories, built-in effects are used by name on 17 lines (Queue 14, Spawn 3); the states used by name can be labels under the rule as it stands.
- **Items `X = S` in a layer, in this proposal.** `layer-parameters` left label items out of layers because of `default`, E4204 and W4201 under expansion and overriding. `default` goes here, but the rules of a layer that remain (the order has no meaning, the arguments are pure, two providers of one effect are E4102) would each need a case for an item that makes no handler, and `with-items-nest` replaces those rules.
- **Deprecate the label items in the patch versions of 0.29 first**, as `use E` written as an expression was (W4401). Those versions would accept `by` and `X = S` side by side, with `default` and its precedence, and nothing outside the tests of the compiler and the docs would see the warning.
- **Keep E4202, so that only a label stands on the left.** The item `L` then has no rewrite (`E = L`), and a capability cannot be provided as an effect without declaring a label for it.

## Prior art

- Rebinding a dynamically scoped name for the extent of a block (`parameterize` in Scheme, SRFI 39). An item `X = S` gives X a provider for the body of the with, and the calls made in the body find it by name.
- Named handlers, where a handler is reached through a value, beside handlers reached through the name of the effect (Xie et al., "First-class names for effect handlers", 2022). A source that is a capability lets the second kind be found as the first.

## Open questions

## Decision
