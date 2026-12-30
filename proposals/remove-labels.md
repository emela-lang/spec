---
title: "Provide an effect or a label in a with: `X by S`"
authors: [Allianaab2m]
status: implemented
issue: emela-lang/spec#19
touches: [module.resolution, effect.use, effect.with, effect.layer, effect.label, type.rules, trait.builtin, kw.contextual, grammar.decl, grammar.expr, glossary.terms, lsp.hover, lsp.completion, diag.list, open.next]
requires: []
related: [named-item-not-by-name, handler-member-gaps, item-parentheses, layer-parameters]
pr: 74
decided: 2026-12-29
implementation: emela-lang/emela#1557
---

# Provide an effect or a label in a with: `X by S`

This proposal replaces its earlier forms: "Remove effect labels" (emela-lang/spec#74 at `ce117dc`) and the item `X = S` (at `f8bb661`). Labels stay, and so does `by`. The item `L by P` is widened on both sides, and the other label items and `default` are removed.

## Summary

- The item `L by P` of a with becomes `X by S`. X is an effect or a label. S, the source, is a handler or a handler member to open, an effect or a label, or a capability. The item provides X by name with the handler that S denotes.
- An effect can now stand on the left of `by` (`Console by AuditLog`), and a capability on the right (`Console by log`). The second is item 1 of emela-lang/spec#19.
- The label item without `by` (`L`), the named label item (`x = L by P`) and `default` are removed. `with L` is written `with E by L`.
- The declaration of a label, `effect L of E`, stays. `default` is removed from it.
- `use L` is no longer a type: nothing makes a capability of a label.

```emel
effect AuditLog of Console
effect DebugLog of Console

fn report() -> () uses { AuditLog, DebugLog } {
  with Console by AuditLog { audit() } # was: with AuditLog { audit() }
  with Console by DebugLog { debug() }
}

fn main() {
  with SystemConsole, AuditLog by FileLog(path: "audit.log"), DebugLog by Console {
    report()
  }
}
```

## Motivation

**Labels have rules of their own.** A label is a second way to provide an effect, with:

- three items (`L`, `L by P`, `x = L by P`), each with its own provision and requirements, and none of which can be listed in a layer
- a precedence of its own: `L by P` wins over `default` regardless of order
- a provision that is not written: an item that provides E also provides the `default` labels of E, to the body only
- an item, `L`, that provides an effect its text does not show: `with AuditLog { ... }` provides Console
- five diagnostics (E4201 to E4204, W4201)

**Removing labels loses programs.** The first form of this proposal replaced a label by an effect with the same operations and a handler that forwards. The review of emela-lang/spec#74 found where that fails:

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

`with AuditLog by log` and `with Console by log` are syntax errors today (E1101), and `with Console by Prefixed(prefix: "[a] ")` is E4202 (checked with `0.30.0-dev+b002db8`).

One item covers the label items and the missing cases: `by` always reads "the right side serves the left side", and `=` always binds a variable.

## Proposal

The change is made in 0.30.

### Syntax

```ebnf
effect_decl = "effect" type_name [ type_params ] "{" { effect_member NL } "}"
            | "effect" type_name "of" type_ref [ "[" type { "," type } "]" ]   (* label; 8.9 *)

with_item   = [ lower_name "=" ] supply
            | type_ref [ "[" type_arg { "," type_arg } "]" ] "by" source     (* 8.9 *)
source      = supply | cap_path
cap_path    = ( lower_name | "self" ) { "." lower_name }
```

- `default` is no longer a contextual keyword. `of` and `by` stay.
- The left of `by` takes type arguments as a type does (`type_arg`), so that a set can be written (`Spawn[{}, { Async }] by c`).
- `by` is no longer written after a named item (`x = L by P`), and a supply on its own no longer names an effect or a label.
- A layer does not list items `X by S`, as it does not list label items today.

### Meaning

- `effect L of E` declares a label L of the effect E, as today. `default` cannot be written after it. The rules of `[effect.label]` on what a label is stay: L has the operations and the handler members of E, L and E are different elements of R, labels are told apart by name, a label has no body, and the underlying effect MUST be a user effect that is not a label (E4201).
- In an item `X by S`, X is an effect, with its type arguments, or a label. Let E be X when X is an effect, and the underlying effect of X when X is a label. S is the source, one of:
  - **A handler** `H(arguments)` or `H` that implements E. The item opens H as an item of a handler does: it runs the init at the start of the with and the release at the end. H serves X through E. The item requires requires(H).
  - **A handler member** `F.M(arguments)` or `c.M(arguments)` whose effects(M) contain E. The item opens it, and requires { F } or { c }.
  - **An effect or a label** Y, other than X, that is E or a label of E. X is provided by the handler that provides Y by name at the item: that of an outer with, or of an item initialized earlier in the same with. No handler is made. The item requires { Y }.
  - **A capability**: a variable, `self`, or a field reached from one of them, whose type is `use E` or `use E + ...`. X is provided by the handler of that capability. No handler is made, and nothing is released at the end of the with. The capabilities in the type of the source are in the R of the with.
- The item provides X by name, and only X: a handler that implements several effects provides only X through this item, the item does not provide effects(M), and it binds no variable.
- A source that does not provide E is a compile error (E4203). So is a source that is X itself (`Console by Console`): the item would provide X with the handler that already provides it.
- X MUST NOT be a host effect (Async, `Io`), a host kind or External (E2106). No handler implements them (E4003), and a with does not provide them (`[effect.host]`, `[effect.external]`).
- X MAY be a built-in effect (`Queue[Node] by q`). When X is Tasks or Spawn, a capability whose type arguments include those of X serves it, by the rule that lets a group satisfy a requirement (`[task.group]`): in `Tasks[E1, R1] by c`, c MAY have the type `use Tasks[E2, R2]` where E2 includes E1 and R2 includes R1.
- **The effect of an item.** `[effect.with]` says that a requirement on the handler's own effect is satisfied by the outer side. This is stated per item: a requirement of an item on an effect that the same item provides by name is satisfied by the outer side. An item of a handler provides every effect the handler implements; an item `X by S` provides only X. So in `with SystemConsole, AuditLog by PrefixConsole`, where PrefixConsole is a handler of Console that requires Console, SystemConsole satisfies that requirement, and in `with Fixed, Talk by Both`, where `Both: Tick + Talk` requires Tick, Fixed does. In `with Console by PrefixConsole`, the outer side does. This is what the implementation does for label items today.
- An item `X by S` is an item without a name for every other rule of `[effect.with]`: it is listed with commas, a later item that provides X takes precedence over it and it over an earlier one, it can meet the requirements of the other items of the same with, the arguments of its source are evaluated outside the with, and its type arguments are inferred as on the right of `by` today (from the arguments of init and from E). Two items `X by S` for the same X in one with are a compile error (E4204).
- A capability used as a source comes from outside the with, as the arguments of an item do. A named item of the same with cannot be the source (E2101).
- A with that provides X by name with `X by S` counts the name X in types as its own capability (`[effect.escape]`), whatever S is.
- A label item without `by` (`L`), a named label item (`x = L by P`) and `default` are removed. An effect or a label bound to a name (`x = E`, `x = L`) is a compile error (E4105).
- `use L`, where L is a label, is not a type (E2106). A capability is a capability of the effect that its handler implements.

What each form becomes:

| Today | With this proposal |
|---|---|
| `effect L of E` | unchanged |
| `effect L of E default` | `effect L of E`, and `L by E` in the with that provides E |
| `with L by H(a)`, `with L by F.M(a)`, `with L by c.M(a)` | unchanged |
| `with L by E`, `with L by L2` | unchanged |
| `with L` | `with E by L` |
| `with x = L by H(a)` | `with x = H(a)`, and x is a capability of E |
| `c: use L` | `c: use E` |
| `with E by H(a)`, `with E by L` (E4202) | provides E with H, or with the provider of L |
| `with E by c`, `with L by c` (E1101) | provides E or L with the handler of c |

### Typing rules

In `[type.rules]`, the sentences on label items are replaced by:

- An item `X by S` adds { X } to provides(H) of its with. It adds to the R of the with requires(H) and captures(H) when S opens a handler H, { F } or { c } and the captures when S opens a handler member, { Y } when S is an effect or a label Y, and the capabilities in the type of S when S is a capability.
- The E of the with has the E of the init when S opens a handler or a handler member, and nothing for the other sources.
- Whether X is Immediate is decided by E (`[type.effect-bound]`). An item whose source is an effect, a label or a capability does not suspend at the start or at the end of the with.

The elements of R do not change: effects, declared labels, capabilities and host kinds.

## Diagnostics

- E4202 is retired: an effect can be written on the left of `by`.
- E2106:
  - an effect or a label written as an item on its own, with ``= help: list a handler of `Console`, or write `Console by ...` `` for an effect, and ``= help: write `Console by AuditLog` to make `AuditLog` serve `Console` `` for a label
  - a host effect, a host kind or External on the left of `by`, with ``= help: only the host provides `Async` ``
  - a layer on the right of `by`, as today (``expected handler or effect, found layer `Base` ``)
  - `use L`, with ``= help: write `use Console` ``
- E4203: the source of `X by S` cannot serve X. It provides another effect (``effect `Log` cannot be served by `OtherH`: it provides `Other` ``), it is a variable that is not a capability (``... by `n`: its type is `Int` ``), or it is X itself (``effect `Log` cannot be served by itself``). The message for a label is unchanged.
- E4204: two items `X by S` for the same X in one with. For an effect, ``effect `Log` is given a provider more than once in this `with` ``.
- W4201 is reported for an item `X by S` whose X appears neither in the R of the body nor in the requirements of the other items. For an effect, ``effect `Log` is listed here but never used``.
- E4105: an effect or a label bound to a name (`x = E`, `x = L`), with ``= help: write `audit <- AuditLog` in the body``. `x = E` was E4202. Its case for `x = L by P` goes with that item.
- E1101 for `default` after the declaration of a label, with ``= help: remove `default`, and write `DebugLog by Console` in the `with` that provides `Console` ``, and for `by` after a named item, with ``= help: write `x = FileLog` ``.
- E2101 gets a help when the name is bound by a named item of the same with and is written in the arguments of an item or on the right of `by`: ``= help: the items of a `with` are evaluated outside it: bind `log` in an outer `with` ``. Today `with log = PrefixConsole, Via(inner: log)` is E2101 without a help.
- E4201, E4003, E4107 and E4108 are reported as today. E4104 and the note of E4301 name an effect or a label on the right of `by`, and the source of an item, where they named a label item.

## Compatibility

A breaking change, in 0.30, without a deprecation before it. The item `L by P` does not change. What changes:

- `with L` is written `with E by L`.
- `default` has no rewrite of one place: each with that provides E, and whose body uses L, gets an item `L by E`.
- A named label item loses its label: `x = L by H` is written `x = H`, and x has the type `use E`. A parameter of type `use L` is written `use E`.

Each of these is a compile error with a help that names the rewrite (Diagnostics). The declaration of a label without `default` does not change. What uses labels is the tests of the compiler and emela-lang/docs, both rewritten with the release; no use was found in public repositories outside emela-lang (the review of emela-lang/spec#74).

- emela-lang/docs (`guide/labels.md`, and the pages of the reference that describe labels) and `editors/tree-sitter-emela` (`default`) are rewritten with the release.
- The tests of the compiler that use `L`, `x = L by P`, `default` or `use L` are rewritten. No other program in the repositories of emela-lang declares a label.

Programs that are compile errors today and compile with this proposal: an effect on the left of `by`, and a capability on the right.

Other proposals:

- emela-lang/spec#57 (effects with type parameters only through capabilities) names labels as the way to use such an effect by name. Its forms stay as written (`with Hits by State(0)`). Its rule for `default` labels (E4206) is not needed. Its rule against providing an effect with type parameters by name applies to both sides of `by`: to an X that is such an effect (`State[Int] by c`), and to a source that is one.
- emela-lang/spec#17 (a label is not a capability type) is covered by this proposal.
- emela-lang/spec#19: item 1 (`E by c`, `L by c`) is this item with a capability as the source. Of item 3, providing only some of the effects of a handler is decided here (`Clock by FixedClock(t: 0)`, with `FixedClock: Clock + ClockControl`, provides Clock only). The item that opens, binds and provides at once (`Clock by clock = FixedClock(t: 0)`) is not part of this proposal, and the syntax leaves it open.
- emela-lang/spec#21 (keep `with L`, or write `with E by L`) is decided here: `with E by L`.
- emela-lang/spec#37 (`x = E` binds the capability that provides E by name) and emela-lang/spec#100 (an effect alias as an argument) go the other way, from a name to a capability. `x = E` and `x = L` are E4105 here, and #37 gives them a meaning.
- emela-lang/spec#2 (the words for the items of a with): this proposal uses "serve" for `by` and "bind" for `=` only, as that issue proposes, and leaves the other words as they are.

## Implementation

- Parser: an effect on the left of `by` and a capability path on the right; `by` after a named item and `default` become errors with helps.
- Resolver and type checker: the items of a with. The provision and requirements of the item `L` and of `default` are removed, and E4202 with them. A source that is a capability is new: the entry of X in the evidence table is taken from the capability.
- Formatter, language server (hover, completion after `with` and after `by`), `editors/tree-sitter-emela`, emela-lang/docs.
- No prototype yet. What was checked with `0.30.0-dev+b002db8` on js:
  - the label forms of the table run as described under "Today"; `L by c` and `E by c` are E1101; `E by H` is E4202; the forwarding handler of Motivation runs; a label of Queue is E4201; a label item in a layer is E1101
  - `with Plain, AuditLog by PrefixConsole` runs, with the Console that PrefixConsole requires served by Plain; `with Plain, Fixed, Speech by Both` (`effect Speech of Talk`) runs with the Tick of Fixed
  - `with Plain, AuditLog by AuditLog` is E4301; `with x = Console` is E4202; a layer on the right of `by` is E2106; `with AuditLog, AuditLog by Console` is E4101

## Alternatives

- **Remove labels** (the first form of this proposal). It removes more rules, and loses the programs of Motivation: the effect with a capability-bound type, and every use by name of an effect with type parameters after emela-lang/spec#57.
- **Write the item with `=`** (`X = S`, the second form of this proposal). `=` would then have two opposite meanings in the items of one with: `log = PrefixConsole` binds a variable and provides nothing by name, and `Console = PrefixConsole` provides by name and binds nothing, told apart only by the case of the first letter. With emela-lang/spec#37, `log = Console` and `Console = log` would be two items that differ in the order of their sides and do opposite things. An item that opens, binds and provides at once has no form with `=` (`Clock = clock = FixedClock(t: 0)`). Every `L by P` would be rewritten, and no keyword would be saved: `by` stays for `fn name by e`, where it also says that the right side serves the left one.
- **Keep the item `L` and `default`, and only let a capability stand on the right of `by`** (`L by c`, `E by c`). The provision that is not written and the precedence that does not follow the order stay, and `L` stays the one item whose text does not show what it provides.
- **Keep `default`.** It is the provision that is not written, and the reason for the precedence that does not follow the order. One item `L by E` at the with says the same.
- **Keep the named label item** (`x = L by H`). A named item provides nothing by name, so the label only changes the type of x, to one that a capability of E cannot be passed as.
- **Declare a label with a colon** (`effect L: E`). It removes the contextual keyword `of` and no rule, every declaration of a label is rewritten, and the colon elsewhere says that the left side satisfies the right side (`handler H: E`, `[A: Ord]`). The items are what this proposal changes.
- **Labels of built-in effects** (lifting E4201 for Queue, Semaphore, Tasks and the others). `Queue[Node]` and `Queue[Board]` are used by name in cidery, and after emela-lang/spec#57 a label would be the only way to keep that. It is a change of its own: Tasks, Spawn, Generator and Yield have set type parameters or operations with type parameters, which the rule that a label writes concrete types does not cover. In std and the sibling repositories, built-in effects are used by name on 17 lines (Queue 14, Spawn 3); the states used by name can be labels under the rule as it stands.
- **Items `X by S` in a layer, in this proposal.** `layer-parameters` left label items out of layers because of `default`, E4204 and W4201 under expansion and overriding. `default` goes here, but the rules of a layer that remain (the order has no meaning, the arguments are pure, two providers of one effect are E4102) would each need a case for an item that makes no handler. That is a change to layers, and is left to a proposal of its own.
- **Allow `X by X`** as an item that changes nothing. It has no use, and when nothing outside provides X the error is E4301, which names the effect and not the item.
- **Deprecate the removed forms in the patch versions of 0.29 first**, as `use E` written as an expression was (W4401). `E by L` is E4202 in those versions, so the warning for `with L` could not name a form that compiles there, and nothing outside the tests of the compiler and the docs would see it.
- **Keep E4202, so that only a label stands on the left.** The item `L` then has no rewrite (`E by L`), and a capability cannot be provided as an effect without declaring a label for it.

## Prior art

- Rebinding a dynamically scoped name for the extent of a block (`parameterize` in Scheme, SRFI 39). An item `X by S` gives X a provider for the body of the with, and the calls made in the body find it by name.
- Named handlers, where a handler is reached through a value, beside handlers reached through the name of the effect (Xie et al., "First-class names for effect handlers", 2022). A source that is a capability lets the second kind be found as the first.

## Open questions

## Decision

Adopted by Allianaab2m without the approval of the language's author or of two members of the Core team. Approved by somnicattus.

somnicattus:

`9144178` を読み，`spec/` の関連節と突き合わせました．`X by S` と `E by L` への整理，項目ごとの「自分の effect」の規則，ホスト effect と `X by X` の診断，`x = Console` の E4105 を含め，前のレビューの点はすべて反映されています．全体の設計も一貫しており，賛成です．approve します．

採択を止めるものではありませんが，細かい点がいくつかあります（採択後や実装時でも構いません）．

## 細かい点（採択を止めない）

1. **`[effect.label]` の capability の型の書き方**: 「a variable, `self`, or a field reached from one of them, whose type is `use E` or `use E + ...`」は，複数の effect を持つ capability（`c: use Clock + Console` に対する `with Console by c`）で `E` が先頭に限られるように読めます（CodeRabbit の指摘と同じです）．また handler 内の `self` の型は `[effect.handler]` では handler の型自身とされています．「`E` を含む `use E1 + ... + En`（あるいは `E` を実装する handler 内の `self`）」のように書いておくと曖昧さがなくなります．
2. **ホスト effect・host kind・`External` を単独項目や名前付き項目に書いたときの help（`[diag.list]` の E2106・E4105）**:
   - E2106 の ``only the host provides `Async` `` は「written on the left of `by`」に限られているため，単独で `with Async { ... }` や `with ProcessHost { ... }` と書いた場合が「an effect ... written as an item of a with on its own」に当たり，``list a handler of `Async`, or write `Async by ...` ``（どちらも E4003・E2106 になる形）を勧める形になります．単独の項目も `only the host provides` の対象にすると揃います．
   - E4105 の ``= help: write `audit <- AuditLog` in the body`` も，ホスト effect・host kind・`External` を名前付きで書いたとき（`with x = Async`）に当てはめると，`x <- Async` は E4402 になります（`emela` 0.30.0-dev+8331f51 で `a <- Async`・`p <- ProcessHost` が E4402 であることを確認済み）．これらを E2106 に倒すか，help を外す形が安全です．
3. **`[lsp.completion]` の `by` と `use` の直後の候補**:
   - `by` の直後に挙げられているのは `E` を実装する handler・`E` とそのラベル・型が `E` の capability である変数ですが，handler member を開くための effect・ラベル・capability（`Files.Open(...)`・`fs.Open(...)`）と，handler・impl 内の `self` が抜けています．
   - 「Right after `use` and `uses`: effects only」は，`use L` が E2106 になることで `use`（capability 型，ラベルを除く）と `uses`（ラベルを含む）で候補が分かれるようになります．
4. **残った表現と軽微な点**:
   - `[effect.decl]` の「Opening a handler member (..., `L by E.M(arguments)`, ...)」と「This includes the items `L by H(...)`」は，対象が `X by ...` に広がったので `X by ...` にしておくと `E by H(...)` が外れて見えません．`[effect.state]` の「from the underlying effect of a label (`Hits by State(0)`)」も，左が effect の場合（`State[Int] by State(0)`）を含みます．
   - `[effect.label]` の冒頭例の `with SystemConsole, AuditLog by FileLog, DebugLog by Console { report() } # SystemConsole serves DebugLog` は 100 文字を超えており，`emela fmt` では `{ report() }` が 3 行に折り返されます．
   - `[effect.with]` の E4105 の説明に残る例（`with AuditLog by Console { audit <- AuditLog; ... }`）は `x = AuditLog by Console` が E4105 だったときのものです．`x = Console`・`x = AuditLog` への直し方としては `with` なしで effect alias を書く例の方が合います．また E1101 の `x = AuditLog by FileLog` 向け help（``write `x = FileLog` ``）は，右が effect（`x = Console` → E4105）や capability（`x = log` → 構文エラー）のときはそのまま通らない形になります．
   - 同じ `with` に `with Console by H(), SystemConsole` のように `X by S` の後に同じ effect の項目が並んだとき（E4204 にはならない），上書きされた `X by S` の init・引数・`captures` が外れるか，また本体が `SystemConsole` 経由で `Console` を使うときに W4201 が出るかが，`[effect.with]`・`[effect.label]` の文面からはやや読み取りにくいです．

## 確かめて問題がなかったこと

- `origin/main`（`51421ff`）との衝突はなく（`git merge-tree`），CI（`check`・`label`）も通過している．
- `with Console by self`・`with Console by self.inner` は，`[effect.handler]` の `self` の扱いと `[type.rules]` の `requires(H)`（`self` とフィールドの capability 集合を除く）と整合する．
- `with Engine by eng` や `with Tasks[...] by g` の中で返る capability-bound type は，`[effect.escape]` により名前 `Engine`・`Tasks` がこの `with` の capability と数えられるため外へ漏れず（E4405），健全性が保たれる．
- 組み込みの effect と同名の handler（`State(0)` と `State[Int]`）は，括弧の有無で `by` の右でも区別できることを `emela` 0.30.0-dev+8331f51 で確認した．
