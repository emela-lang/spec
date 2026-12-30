---
title: The host effect Io, and pure fn
authors: [somnicattus]
status: implemented
issue:
touches: [glossary.terms, kw.contextual, kw.non-keyword, module.resolution, module.pome, grammar.decl, effect.decl, effect.with, effect.async, effect.state, effect.host, effect.host-access (new), effect.external, type.inference, type.effect-bound, trait.builtin, ext, ext.decl, ext.call, ext.boundary, ext.export, test.constraints, lib, lib.prelude, lib.layers, api.prelude, lib.http-service, api.std.process, api.std.clock, api.std.http, api.std.tcp, api.std.platform, fmt.io, fmt.signature, lsp.hover, lsp.code-action, target.impl-hint, diag.bands, diag.list, open.list, open.next]
requires: []
related: [external-effect, host-kinds, host-effects]
pr: 56
decided: 2026-12-26
implementation: emela-lang/emela#1255
---

# The host effect Io, and pure fn

## Summary

- A new host effect `Io` records in R that a computation may reach the host. A call of an external function adds it unless the function is declared `pure fn`. Only the entry provides it, and a with does not remove it, as for `Async`. A set that has Async has `Io` too, so `uses { Async }` stands for both.
- `pure fn` replaces `uses {}` as the declaration of an external function without host side effects. `uses {}` on an external function that is not a `suspend fn` keeps that meaning, with the warning W5001, until the minor version after the one that adds `Io`, and is then a compile error.
- The callbacks of a pure fn are Pure, a new built-in constraint on effect sets: the set has no effect, only host kinds.
- No rule that asks for a pure function changes. With `Io` in R, those rules (the value of a const, the arguments of a layer item, a function type written with `uses {}`, the function types inside declarations, trait functions) reject a function that reaches the host, which they accept today.
- `dbg` gets `Io` in its type: it writes to standard error in every build, so pure code can no longer call it.

```emel
@external(js, "Math.sin")
pure fn sin(x: Float) -> Float # adds nothing

fn roll() -> Int uses { Io } { # Random is removed by the with, and Io is not
  with SystemRandom {
    random <- Random
    random.int()
  }
}
```

## Motivation

### A function that reaches the host is typed as pure

`[type.judgment]` calls a function whose E and R are empty a pure function, and several rules rely on it: the value of a const is pure, so "the value does not change" (`[data.const]`); the arguments of a layer item are pure, so their order of evaluation does not matter (`[effect.layer]`); the function passed to `State.update` is pure (`[effect.state]`); trait functions are pure by default (`[trait.effects]`). But a function that opens a System handler has an empty R:

```emel
import Std.Random.{Random, SystemRandom}

fn roll() -> Int fails {} uses {} {
  with SystemRandom {
    random <- Random
    random.int()
  }
}

const LUCKY: Int = roll() # compiles, and has another value on each run
```

The External of `Std.Random` is removed in the body of `SystemRandom` (`[effect.external]`), and `Random` by the with, so nothing in R says that the host was reached. The same function is accepted wherever a pure function is asked for (checked with `0.29.2+cc70949`):

- a parameter of type `fn() -> Int fails {} uses {}`: `twice(roll)` returns two different numbers;
- an impl of a trait function declared without a uses clause: `fn seed(self) { roll() % self.sides }`;
- the function passed to `State.update`: `st.update(|n| n + roll())`.

External is meant to hide which module's host functions run: the callers of a handler see its effect, not the functions behind it, and a test handler replaces it (`external-effect`). It cannot also say whether the host is reached at all, since it is removed where it is hidden. Async already has the other property: only the host provides it, and a with does not remove it (`[effect.host]`). Whether a computation reaches the host needs the same.

The rules that ask for purity become what they say once this fact is in R. `[task.parallel]` plans parallel primitives limited to pure functions, and they need it too.

### `uses {}` on an external function is an unmarked promise

`[ext.call]` lets an external function declared with `uses {}` add nothing to R. The compiler cannot check this, and the declaration is written like a pure function type, so nothing marks it as a promise. `external-effect` left a mark for later ("A mark would make that promise visible and easy to find. It can be added later without changing anything else here").

Std breaks the promise twice. `host_respond` of `Std.Http`, which hands the response to the host, and `set_exit_code` of `Std.Process`, which sets the exit code of the process, are declared with `uses {}` so that the entry adapter `serve` and the function `exit_with` can call them outside a handler. The other 19 external functions of std declared with `uses {}` read host values (the parts of a received request, the outcome of a file operation) or build a response, and keep their meaning.

### What the specification allows today

A program can declare an effect of its own that only `main` provides, and make its handlers require it. The checks then reject the four programs above (the same programs with such an effect in place of `Io`, `0.29.2+cc70949`: E4301 at each). But the handlers of std and of other Pomes do not require it, so a program cannot rely on it.

## Proposal

### Syntax

`pure` is a contextual keyword before `fn` or `suspend fn` in a top-level fn declaration (`[kw.contextual]`):

```ebnf
fn_decl      = [ "pure" ] [ "suspend" ] "fn" lower_name [ type_params ]
               "(" [ params ] ")" [ signature ] [ block ]
```

`pure` is allowed only on an external function that is not a `suspend fn` (E5005). A pure fn has no uses clause (E5002). Elsewhere `pure` stays an ordinary identifier, so no program that compiles now changes.

`Io` is a name visible without an import, as `Async` is (`[module.resolution]`). It is written in uses clauses and in the R of function types.

### Meaning

What a call of an external function adds to R (`[ext.call]`); External and host kinds are as today:

| Declaration | What a call adds to R |
|---|---|
| `pure fn` | Nothing |
| `fn` | `Io`, the External of its module, and the host kinds in its uses |
| `suspend fn` | Async, `Io`, the External of its module, and the host kinds in its uses |

- `Io` is a host effect (`[effect.host]`): only the host provides it. A handler for it is E4003, `use Io` is E4402, and a with does not remove it. Every entry provides it: `main`, test functions, `@export` fns and entry adapters.
- A set that has Async has `Io` too (`[effect.host-access]`). Async written in a uses clause, a function type or a set type argument stands for both, whatever adds Async to R adds `Io` with it, and writing `Io` beside Async is allowed and changes nothing. What `Io` has to do is to stay in R up to the entry, and to be refused where a pure function is asked for. Async does both already: no with removes it, and the value of a const, the arguments of a layer item, a function type written with `uses {}`, a trait function declared without a uses clause, and Pure all refuse it. So when a computation with Async has `Io` in its R too, no check of the code that uses it changes. A host kind is not removed by a with either, but Pure accepts it, so a host kind does not bring `Io`.
- What a set says about the host is read from its absence: a computation whose R has no `Io` (and so no Async) reaches the host only through the handlers of the effects and capabilities in its R, and the with of such a handler has `Io`. `Io` in R does not say that the host is reached. `with SystemRandom { 1 }` has `Io`, since the handler requires it, although no operation is called; and a function that only starts tasks and joins them has Async (`[task.group]`), and `Io` with it.
- Where a set is shown (`[type.inference]`: a diagnostic, a hover, an inlay hint, signature help, `emela doc`), `Io` is left out when Async is in it, so `uses { Async }` reads as before.
- `Io` has no operations, no handler value and no meaning at run time. It is Immediate (`[type.effect-bound]`).
- A function value that refers to an external function has in the uses of its type what a call adds, and the functions an external function that is not a pure fn returns have `Io` in their uses, as they have its External (`[effect.external]`).
- A handler whose init, release or operation bodies call an external function that is not a pure fn requires `Io` (requires(H) in `[effect.handler]`), so `Io` stays in the R of a with that lists it, or a layer that contains it. Every System handler of std requires `Io`. The test handlers do not, except TestClock, which waits through the external function `when_stalled` (`[api.std.clock]`).
- The R of a callback passed to an external function MAY contain `Io`, as it may contain Async (`[ext.boundary]`).
- The R of a callback passed to a pure fn is Pure, a new built-in constraint on effect sets (`[type.effect-bound]`): every element of the set is a host kind. A callback of any external function already has no effect that is not Immediate (Async among them, `[type.effect-bound]`) and no effect of the program (E5003); a callback passed to a pure fn also has no `Io`, no External, and no capability, even for a parameter marked `@borrowed`. A pure fn reads and changes nothing outside the program, and a callback that the host calls during a call of it is part of that call, so the callback has no effect either. A computation whose R is Pure needs nothing from a with or from the host, other than the kind of the host; `Io` and Async, which only an entry provides, are left out with the rest. A set that is Pure is Immediate. Pure is written, checked and inferred as Immediate is (`fn twice[R: Pure](g: fn() -> Int uses { R }) -> Int uses { R } { g() + g() }`), and users do not implement it (`[trait.builtin]`). The host kinds in the R of a callback are still added to the side that calls the pure fn (`[type.fn]`).
- `@borrowed` on a parameter of function type of a pure fn has no effect, since Pure leaves capabilities out. It is the warning W5002, not an error: the declaration keeps compiling, and the mark counts again when `pure` is removed. The formatter keeps it when it rewrites `uses {}` as `pure fn`.
- `[effect.external]` said that the host calls a value with External, passed to a `uses {}` external function, wherever that function is called. A pure fn does not take such a value, since its callbacks are Pure, so the host calls it only as a callback that a handler of the module passed; the sentence now says so.
- `dbg` has `Io` in its type: `dbg[A](value: A) -> A uses { Io }` (`[lib.prelude]`). It writes to standard error in every build, so its output is a side effect as any other is, and a call adds `Io`.
- A pure fn says that the function reads and changes nothing outside the program, and that its result depends only on its arguments. The compiler cannot check it; the person who declares it is responsible, as for `uses {}` today.
- The hover of the language server shows `pure` before the type of a pure fn, as it shows `suspend` (`[lsp.hover]`).

With `Io`, a function whose E and R are empty reaches the host only through a pure fn declared wrongly, or through a function the host passes to an `@export` fn when the parameter's type leaves `Io` out; that type is a promise too, and `[ext.export]` says to write `uses { Io }` for a function with host side effects. The example in the Motivation is E4301 at the with (`Io` is not declared in `uses`), and `roll` with an inferred R has `uses { Io }`, which the const, `twice`, the trait function and `State.update` reject with E4301.

### Typing rules

- `Io` is an effect in R. The rules that check R (uses clauses, consts, the arguments of layer items, function types, entries) apply to it as they apply to Async.
- A set that has Async has `Io` (above), so `{ Async }` and `{ Async, Io }` are the same set wherever two sets are compared.
- Pure is checked as Immediate is: where a definition with a parameter `R: Pure`, or a pure fn, is referenced, the instantiated set is Pure, or it is E4302. A definition whose type is inferred gets `R: Pure` when it passes a set variable to such a position, and only `R: Pure` when the variable would get both Immediate and Pure, since a set that is Pure is Immediate.

### Moving from `uses {}`

- `uses {}` on an external function that is not a `suspend fn` declares a pure fn until the minor version after the one that adds `Io`, with the warning W5001. From that version it is E5002. `[open.next]` records the step.
- The formatter rewrites it as `pure fn` (`[fmt.signature]`), and the language server offers the rewrite as a quick fix (`[lsp.code-action]`). It goes by the written form: the declaration has `@external`, no body, no `suspend` and no `pure`. A clause written `use {}` (E1404) is rewritten in the same run. A uses clause with a comment inside is rewritten by neither, since the formatter keeps every comment (`[fmt.io]`).
- `uses {}` on an external `suspend fn` keeps adding External and Async, now with `Io`, and gets no warning.

### Std

- `Http.serve` keeps its type. Its fn has Async, and the tasks started through `Spawn[F, { Async }]` have Async in their R, so both have `Io` with it. A task of an HTTP service gets its handlers from outside the background, which `serve` opens outside the fn, or from a with inside the task; a with of the fn does not reach it (`[task.background]`). Such a with leaves `Io` in the R of the task, and `Spawn[F, { Async }]` has it, so a task opens the System handlers it uses as it does today.
- The rows of `[api.std.process]`, `[api.std.clock]`, `[api.std.http]`, `[api.std.tcp]` and `[api.std.platform]` that list what a handler or a layer requires add `Io`. `[lib.layers]` says that every System handler requires `Io`.

## Diagnostics

- [ ] E5005 (new): `pure` on an fn that is not an external function, or on a `suspend fn`. At `pure`, with ``= help: remove `pure` ``. Messages: `` `pure` can only be written on an external function`` / ``an external `suspend fn` cannot be `pure` ``.
- [ ] W5001 (new): `uses {}` on an external function that is not a `suspend fn`, until the minor version after the one that adds `Io`. At the uses clause. Message: `` `uses {}` on an external function is deprecated``, with ``= help: write `pure fn` and remove `uses {}`, or remove `uses {}` if the function reaches the host``.
- [ ] W5002 (new): `@borrowed` on a parameter of function type of a pure fn, an external function declared with `uses {}` included (on a parameter of another type it stays E5004). At `@borrowed`. Message: `` `@borrowed` has no effect on a parameter of a pure fn``, with ``= help: remove `@borrowed`, or declare `sort_by` without `pure` if the callback uses a capability`` (``remove `uses {}` from `sort_by` `` for an external function declared with `uses {}`).
- [ ] E5002: `Io` in the uses clause of an external function, with ``= help: `Io` is added to every external function that is not a `pure fn` `` (the help for External says `pure fn` in place of `uses {}`). A uses clause on a pure fn (``a `pure fn` cannot have a uses clause``, ``= help: remove it``). From the minor version after the one that adds `Io`, `uses {}` on an external function that is not a `suspend fn`, with the help of W5001.
- [ ] E5003: `Io` is allowed in the R of a callback, as Async is.
- [ ] E4302: a set required to be Pure is not Pure. The elements that are not host kinds are combined into one diagnostic, in one form for effects, capabilities and set type parameters, with ``= help: constrain the effect set with `: Pure` `` when a set type parameter is among them.
  - Where `R: Pure` is written: ``effect `Io` and effect set `R(f)` cannot be in `R` of `twice`, which must be `Pure` `` (``capability `g` `` for a capability). Only Pure is required there, so an effect that is not Immediate (`Clock`, Async) is reported for Pure too.
  - For a callback passed to a pure fn: ``effect `Io` cannot be used by a callback of pure fn `sort_with`, which must be `Pure` ``, and at a uses clause written in a parameter type of the pure fn, ``effect `Io` cannot be in the `uses` of a callback of pure fn `sort_with`, which must be `Pure` ``. Both Immediate and Pure are required there: an effect that is not Immediate (Async among them) is reported for Immediate as now and not for Pure, a set type parameter only for Pure (a set that is Pure is Immediate, and `: Immediate` would not be enough), and an effect or a capability that E5003 reports is not reported again. When no set type parameter is among them, the help is ``= help: declare `sort_with` without `pure` `` (``remove `uses {}` from `sort_with` `` for an external function declared with `uses {}`): what Pure adds to the rules for a callback of an external function is `Io`, the External of its module and a capability for a parameter marked `@borrowed`, and a callback of an external function that is not a pure fn may have them.
- [ ] E4304 and E3312 name Pure beside Immediate.
- [ ] E4301 and E4302: `Io` is not reported when Async is reported in the same diagnostic (E4301) or for the same set (E4302), since Async brings it.
- [ ] E4301: `Io` is a host effect, so when every missing element is a host effect or a host kind there is no help, as for Async and the host kinds now (the implementation counts them together, `hosts` in `diagnostic/types.rs` of `emela-driver`, and `Io` joins them). That E4301 in a uses clause then gives no help, though adding the effect to the clause would fix it, holds for Async and the host kinds today, and is left to a separate change for all of them. When `Io` is missing, the note names where it comes from: ``= note: `Io` comes from `SystemRandom`, and a `with` does not remove it`` (the innermost item of a with whose handler requires it, as written: a layer by its name, `Platform`, a label item by the handler after `by`, a named item by its handler, and the first of them when several items of one with require it; or the function whose call adds it: an external function that is not a pure fn, `dbg`, or a function whose type has `Io` in its R, and ``this call`` for an unnamed callee). When every missing element that comes from the R of a task is a host effect or a host kind and `Io` is among them, the note for `Io` is given in place of the note for tasks (`[task.group]`), since a with outside the group does not provide them either. For an `@export` fn, the note says ``provides only `Async` and `Io` ``.
- [ ] E4003 and E4402 name `Io` among the host effects (``handler `H` cannot implement `Io`: only the host provides it``, `` `Io` is a host effect and cannot be used with `use` ``).

## Compatibility

Programs that compile now and stop compiling in the minor version that adds `Io`:

- A function with a written uses clause, or a value of a function type with a written R, that reaches the host without `Io` or Async in that clause: it opens a System handler, a layer such as `Platform` or `Process`, or TestClock, or calls an external function that is not pure. E4301; the fix is to add `Io` to the clause. An entry is not affected: what it is given is checked, not its uses clause (`[effect.with]`), so `fn main() uses { Async } { with Process { ... } }` keeps compiling. The same holds for an `@export` fn (checked with `0.29.2+cc70949` for Async: `main` and an `@export` fn that write `uses {}` can open SystemClock, and another fn that writes it cannot).
- A function that reaches the host, used where a pure function is asked for: the value of a const, the arguments of a layer item, a function type written with `uses {}`, a function type inside a declaration (a field, an operation such as `State.update`), an impl of a trait function declared without a uses clause. E4301. These are the programs the hole lets through.
- A call of `dbg` in a function whose written uses clause has neither `Io` nor Async, or where a pure function is asked for (the value of a const, a trait function declared without a uses clause, a function type written with `uses {}`). E4301; the fix is to add `Io` to the clause, or to remove the call when it was left from debugging.
- A callback whose R is not Pure, passed to an external function declared with `uses {}` that is not a `suspend fn`, which is now read as a pure fn: one with `Io` (it calls an external function that is not pure, or opens a System handler), with the External of the module, or with a capability for a parameter marked `@borrowed`. A callback with Async is E4302 already, since the callbacks of every external function are Immediate. E4302; the fix is to declare the function without `uses {}`, so that it is not pure. The same holds for such a set written in the type of a parameter of the declaration.
- A custom entry adapter whose first parameter's function type writes neither `Io` nor Async in its uses (`[ext.entry]`): an `@entry` fn that reaches the host no longer fits it (E5105). The fix is to add `Io` to the uses of that parameter's type. `Http.serve` has Async, so HTTP services are not affected.
- A module that declares or imports something named `Io` gets W2102 and keeps compiling (`[module.resolution]`). It cannot write the built-in `Io` by name. A module that writes a qualified call such as `Io.print(...)` without importing a module named `Io` already fails to compile, but now resolves `Io` to the built-in host effect and gets E2106 with no import quick fix instead of E2101 (as for Async today).

A set that has Async gains `Io`, and every place that accepts Async accepts it with `Io`: an entry provides both, a with removes neither, the R of a callback of an external function that is not pure may have both, `Spawn[F, { Async }]` is `Spawn[F, { Async, Io }]` on the side that provides it and on the side that requires it, and Async cannot be written in the uses clause of an external function (E5002). So nothing that compiles now stops compiling because Async brings `Io`.

Surveyed in the 443 `.emel` files of emela-lang/emela at `cc709495`:

- Outside std, no fn with a written uses clause opens a System handler, a layer of them or TestClock, except four `main`s in the tests of `emela-cli` and `emela-codegen-c` that write `uses { Async }`; they keep compiling. A function that calls an external function outside the handlers of its module writes External in its uses clause, and only one test writes External: `external_effect.emel` of `emela-codegen-c`, in four function types, which add `Io`.
- In std, the private fn `args_onto` of `Std.Process` writes `uses { External, ProcessHost }`, and adds `Io`. `next_line` and `rest_text` of `Std.Process` (`uses { Async, External, ProcessHost }`), and `serve` and `launch` of `Std.Http` (`uses { Async, ProcessHost }`), have Async, and do not change. No external function of std takes a callback or returns a function.
- `dbg` is called 1075 times in 126 files, none in std. 1061 calls are in `main` and in functions without a uses clause, whose inferred R takes `Io` up to an entry. 14 are in four functions with a written uses clause, all in tests: `permits` and `interrupted` (`uses { Async }`) of `builtin_handlers.emel` in `emela-codegen-c`, whose 12 calls keep compiling since Async brings `Io`, and `errors` (`uses { Console, Stderr }`) of `closed_stderr.emel` and `lines` (`uses { Console, Stdout, Stderr }`) of `interleave.emel` in `emela-cli`, one call each, which add `Io`. Among the programs embedded in Rust tests (also checked on the prototype emela-lang/emela#1198 / #1208), two consts call `dbg` (directly in `emela-codegen-wasm` and through a fn in `emela-cli`), three impls of trait fns in `emela-core` call it, and seven non-entry fns with written uses clauses (`emela-codegen-wasm`, `emela-driver` and `emela-lir`) call it directly and add `Io`. The `.emel` count goes by the header of the enclosing fn, so a call in an impl of a trait function would be counted as in a function without a uses clause.
- Among the programs embedded in Rust tests, six write `Spawn[_, { Async }]`, and keep compiling. Two of them, HTTP services in the tests of `emela-driver` (`http_service.rs`), start tasks that open `SystemClock` and `SystemConsole`, and the helper `later` of one of them writes `uses { Async }`; the Async in each has `Io` with it.
- The other programs embedded in Rust tests that have a fn with a written uses clause opening a System handler are an `@export` fn in the tests of `emela-types` (an entry, not affected) and `pure_only` in the tests of `emela-types`, which expects E4301 already and reports Async as before, since `Io` is not shown beside Async.
- Rust tests write External in a uses clause or a function type in 14 places of 5 files (`emela-driver`, `emela-types`, `emela-resolve`, and the hovers of `emela-lsp`). Where the function calls an external function, the clause or the type adds `Io`, and a hover that shows such a type shows `Io`.
- In the `.emel` files, 65 external functions outside std are declared with `uses {}`: 60 in 55 test programs of `emela-codegen-c`, 54 of them `print` (`console.log`) declared pure so that a test can print anywhere, and 5 in the test data of `emela-syntax` and `emela-fmt`. They get W5001 and keep their meaning until step 3 below; the formatter rewrites them as `pure fn`.
- Eleven external functions outside std declared with `uses {}` take a callback: one in the test data of the parser (`uses_clause.emel`, only parsed), and ten in programs embedded in Rust tests (`emela-codegen-c`, `emela-driver` and `emela-types`). The functions passed to them have an empty R, or are E5003 already (the tests of E5003 pass functions that use an effect of the program or a capability), and their callback types are written without a uses clause or with `uses {}`, except one that writes `uses { Greeter }` and is E5003 already. None passes a function with `Io` or External, and none has a parameter marked `@borrowed` (the tests of `@borrowed` declare their external functions without `uses {}`, and get no W5002), so they keep compiling, and E4302 does not repeat the E5003 of those tests.

No program changes what it does. `Io` has no value at run time, and the generated code does not change.

The types of pub fns that reach the host gain `Io` (`emela doc`, the hover of the language server). A depending Pome that writes such a type in a uses clause or a function type changes as above.

Release (`docs/release.md` of emela-lang/emela):

1. A patch release adds `pure fn`, E5005, E5002 for a uses clause on a pure fn, W5001, `pure` in the hover and in `emela doc`, and the rewrites of the formatter and the language server. Nothing breaks: `pure fn` is the same as `uses {}` until `Io` exists.
2. A minor release adds `Io` (with Async bringing it, the type of `dbg`, and the changes of std above), the constraint Pure for the callbacks of a pure fn and on set type parameters (E4302, E4304, E3312), and W5002. It is a breaking change (`feat!:`).
3. The minor release after it makes `uses {}` on an external function that is not a `suspend fn` E5002.

`Io` enters in a minor release directly, not first as an experimental feature, and not after warnings in patches. `docs/release.md` brings a large feature that touches the meaning of stable programs in as an experimental feature first; `Io` is an exception to that. A program does not write `Io` for its own sake: it is asked for where a written uses clause, or a place that asks for a pure function, meets a computation that reaches the host. The fix is the same in every stage: add `Io` to the clause, or stop calling that computation where a pure function is asked for. A stage in which `Io` is tried first would not change that fix.

Open proposals that touch the same ground: spec#37 (`bind-by-name-provider`) makes binding a host effect E4402, which covers `Io`; spec#39 (`std-command`) adds `SystemCommand`, which requires `Io` as every System handler does (`[lib.layers]`); spec#36 (`init-provide`) removes External in `finally` blocks, and `Io` stays there as it stays everywhere. spec#57 (`generic-effects-by-capability`) gives the app of `Http.serve` a parameter of type `use Spawn[F, { Async, ProcessHost }]`, which must be written exactly; it has `Io` with Async, and does not change. Declaring host kinds in a Pome (the issue spec#12) is not affected.

## Implementation

- `emela-syntax`: the contextual keyword `pure` in `fn_decl`, read in `decl` (top-level declarations) and not in `fn_head_and_body`, which local fns and the fns of impls and handlers share, and E5005.
- `emela-resolve`: `Io` among the host effects (`HOST_EFFECTS` in `hir.rs`), visible as a name of the Prelude, and Pure among the built-in names beside Immediate (`builtins.rs`). The places that tell host kinds from host effects by the name `Async` (E5002 in `decl/signature.rs`, the host kinds of an entry adapter in `check/export.rs` of `emela-types`) leave `Io` out too.
- `emela-types`: an external function that is not pure adds `Io` besides its External, to a call and to the functions it returns (`add_external` in `decl/signature.rs`); `uses {}` on a non-`suspend` external function is read as `pure`, with W5001. Entries provide `Io`. A set that has Async has `Io` when it is built from a written form and when Async is added to it, and a shown set leaves `Io` out beside Async. E4301 and E4302 (for `R: Pure`, for a callback of a pure fn and for a uses clause written in its parameter type) do not name `Io` beside Async. The hidden sets of the parameters of a pure fn get Pure where those of an external function get Immediate (`decl/lower.rs`), a written `R: Pure` is kept in the bounds as `R: Immediate` is, on a fn (`FnParams::with_self` in `decl/signature.rs`) and on a type or an enum (`decl_params` in `decl/lower.rs`), is not "not supported yet" (`check_bounds`), and is not taken for a trait on an ordinary type parameter (`with_traits`, E4304), a uses clause written in a parameter type of a pure fn is checked against Pure where that of an external function is checked against Immediate (`walk` in `check_bounds`), Pure is one of the traits determined automatically (`AUTO_TRAITS` in `decl/traits.rs`, E3312), and a set is Pure when every element is a host kind. A set parameter with Pure counts as Immediate where Immediate is checked (`body/suspend.rs`), and generalization gives Pure to a set variable passed to a position that requires it, and only Pure to one that would get both (`infer.rs`). E5002, E5003, E4302, E4304, E3312, E4003, E4402, the help and note of E4301, and W5002 where E5004 is checked (`BorrowedPosition` in `decl/signature.rs`).
- `emela-core`: `dbg` in `lib/core/prelude.emel` declares `uses { Io }`, and its row in `intrinsics.rs` is no longer `pure`; the test that every builtin of the Prelude is pure (`builtin_names_are_unique_and_found_by_lookup` in `src/tests.rs`) leaves `dbg` out. The suspending copies leave out a set parameter with Pure as they leave out one with Immediate (`effect_params` in `lower/suspend.rs`).
- `emela-core` and the code generators: `Io` has no handler value, and is left out of the evidence table, as Async is.
- `emela-fmt`: the rewrite of `uses {}` to `pure fn`. `emela-driver`: the same rewrite as a quick fix (`ide/actions/`), `pure` in the hover where it puts `suspend` (`suspend_prefix` in `ide/hover.rs`), and in `emela doc` (`command/doc.rs`).
- Std:
  - The 19 external functions declared with `uses {}` that read host values or build a response become `pure fn`.
  - On WASM, ten of them, the functions of `Std.Http` that read the received request (`host_received_*`) and build the response (`host_draft`, `host_draft_header`, `host_finish`), read and write cells of the runtime that hold the one request being served and the one response being built; `Received` and `Draft` only stand for them. The program still sees them as pure: only `Std.Http` calls them, the request is read after `host_read` of the same launch, each call that builds the response takes the result of the one before, and the runtime serves one launch at a time. Their declarations say so in a comment. Keeping the request and the response as values on WASM, as the runtime keeps the outcome of a file operation, is a separate change (emela-lang/emela#1185): these functions are declared with `uses {}` today, which already declares them pure.
  - `host_respond` and `set_exit_code` become `fn`. `host_respond` is called through an operation of the private effect `HostHttp`, as `host_read` is. `set_exit_code` stays called by `exit_with`, which only the wrapper of `main` made by lowering calls; its R gains `Io` and its External, and nothing type checks that call.
  - `args_onto` of `Std.Process` adds `Io` to its uses clause.
- Tests: the programs of the Motivation (E4301 at each), W5001 and E5005, the rewrite of the formatter, a callback with `Io`, External, or a capability for a parameter marked `@borrowed`, passed to a pure fn, and such a set written in the type of its parameter (E4302, and no second report beside an E5003 or an E4302 for Immediate), `@borrowed` on a pure fn and on an external function declared with `uses {}` (W5002, and the rewrite of the formatter keeps it), a set with an effect passed to `R: Pure` (E4302), a task of an HTTP service that opens a System handler through `Spawn[F, { Async }]`, a call of `dbg` in a function with `uses { Async }`, `{ Async }` and `{ Async, Io }` as the same type argument, a set with Async (and with `Io` written beside it) given to `R: Pure`, passed to a pure fn and written in the parameter type of a pure fn (one E4302, naming Async only), an entry whose uses clause leaves `Io` out, and `dbg` in a const, in a function with a written uses clause and in an impl of a trait function (E4301 at each).

The programs of the Motivation were checked at `cc709495` (`0.29.2+cc70949`, debug build): as they are (they compile), and with an effect of the program that only `main` provides in place of `Io`, required by a handler that calls an external function (E4301 at the with with `uses {}`, at the const, at the impl of the trait function, at `State.update` and at `twice(roll)`). A fn of an HTTP service that writes in its Spawn an effect that `serve` does not provide is E5105, and one that writes a smaller set than `serve` provides fits. The consequences of the constraint Pure in the repository are those of the survey above, which reads the written forms.

That every place that refuses `Io` refuses Async was checked with a function whose R is `{ Async }` and one whose R is `{ Io }`, at each of the value of a const, the arguments of a layer item, a parameter of a function type written with `uses {}`, the function passed to `State.update`, a trait function declared without a uses clause (E4301), a callback of a pure fn and a set given to `R: Pure` (E4302). The first five were checked for Async at `cc709495`, and the rest on the prototype below.

That Async is never removed was checked at `cc709495` with 18 functions declared with `uses {}` that wait inside each form that could remove it: a with of a handler, a named item, a label, a layer, a handler member, a group, a background, handlers that wait in init and in an operation, `State.run`, `Exit.attempt`, escape, a generic function, a trait function, `Task.race`, a closure, a local fn and a field of function type. Each is E4301 for Async.

emela-lang/emela#1208, a prototype for emela-lang/spec#46, includes `Io`, `pure fn`, Pure and the rule that Async brings `Io`. On it (`0.29.2+3b4b1b5`, js), functions with `uses { Async }` call `dbg` and open `SystemRandom`, a task started through `Spawn[{}, { Async }]` does too, `use Queue[fn() -> Int uses { Async }]` and `use Queue[fn() -> Int uses { Async, Io }]` are accepted for each other, a custom entry adapter without `Io` or Async in its `app` type rejects a fn that calls `dbg` with E5105 and accepts it once `Io` is added, `Io.print(...)` without an import is E2106, and a function returned by a `pure fn` has no `Io` in its R. The 18 forms above are E4301 there as well. At `4614ec7c` (commit `2b49b51b`, checked in its diff and snapshots), the E4302 cases with Async (a callback passed to a pure fn, a set given to `R: Pure`, and `uses { Async, Io }` in a parameter type of a pure fn) report Async only, as in Diagnostics.

## Alternatives

- **Do not remove External in the bodies of handlers.** External would then be in R wherever the host is reached. Not chosen: External is per module, so it would bring the module of each System handler into the signatures of user code, and a test handler replacing it would still leave the External of the other module in the type of the code it serves. External is for hiding which host functions run; `Io` is for saying that the host may be reached.
- **One host effect per kind of access** (clock, randomness, input and output, network). The effects of std already tell these apart (Clock, Random, Console, Http), and their handlers are replaced in tests. `Io` answers only whether the host may be reached, which those effects stop saying once a with removes them.
- **No pure external function.** Every external function would add `Io`. Not chosen: some host functions are pure (`Math.sin`), and reading the parts of a host value that has been received (`host_received_url`) is pure as well; a const or a trait function could not call them.
- **Mark purity on `@external`** (`@external(js, "Math.sin", pure)`), the form `external-effect` mentions. `@external` is written once for each language, and purity belongs to the function, so the mark would be repeated and could disagree. `pure fn` is written once, where `suspend fn` says the other thing about how a call of an external function is typed.
- **Keep `uses {}` as the declaration of a pure external function.** It reads as the R of an Emela fn with `uses {}`, which the compiler checks; on an external function it is an unchecked promise. `pure` marks the promise where it is made, and can be searched for.
- **`Io` only for a `suspend fn`** (a wait reaches the host, a synchronous call does not). Not chosen: the synchronous external functions of the Motivation (`random_int`) reach the host as much as a wait does.
- **Host kinds on a pure fn** (`pure fn normalize(path: String) -> String uses { ProcessHost }`: a pure function that only some hosts have). No external function of std needs it. The R of such a function would be Pure, and the form can be added later without changing anything here.
- **Callbacks of a pure fn that leave out only `Io`**, so that they may have the External of the module. Not chosen: a callback that the host calls during a call of a pure fn is part of that call, and External says that the external functions of a module are called. Pure says that the callback has no effect at all, which also covers the effects that only an entry provides.
- **Async and `Io` independent of each other**, so that `uses { Async }` does not give `Io`. It would tell apart a computation that waits without reaching the host (one that joins tasks that do not reach it) from one that waits for the host. Not chosen: `Io` does not say that the host is reached in any case (`with SystemRandom { 1 }` has it), and no rule uses the difference, since every place that refuses `Io` refuses Async, and Async is never removed. Every function with a written Async that reaches the host would write both, the type of `Http.serve` would change, and so would the services whose tasks reach the host. emela-lang/spec#46 discusses taking Async off the waits between tasks; those functions then have neither, whichever way this is decided.
- **Keep `dbg` an exception** (it adds nothing, and can be called in a const, a trait function and other pure code while debugging). Not chosen: dbg writes to standard error in every build, so a pure function calling it would have output that its type hides, and a const calling it would write when it is first referenced (`[data.const]`), at a point that the program does not say. On WASM, which does not allow user `@external` functions (`[target.wasm.external]`), this leaves no way to print from a const until a separate debugging function exists (whereas JS and native tests can still declare an external `pure fn` that writes, breaking the promise of `pure fn`). Output from pure code while debugging is left to a separate proposal: a function typed pure whose calls production builds remove, which needs a production build that Emela does not have now (`emela build` has one mode).
- **An experimental feature first, or a warning in patches before the minor release.** Not chosen; see Compatibility.
- **Another name.** `Io` says what the effect records: the function may read or change something outside the program through the host. `IO` cannot be written, since a name of only uppercase letters is not a type name (`[lex.name]`; `effect IO` is E1101), and `Io` follows `Http` and `Db` there. A diagnostic reads ``effect `Io` is not declared in `uses` `` (`0.29.2+cc70949`, with an effect of the program named `Io`). Names considered:
  - `Host`, the working name of the draft. It reads as "the host", while `ProcessHost` and `PageHost` are host kinds (`[effect.host-kind]`) and not kinds of it, and it is common in programs that deal with networks, where a definition named `Host` would shadow it (W2102).
  - `Effect`. It is also the general term for the elements of R, so the specification would have to set the built-in one in code font wherever both meet, and a diagnostic would read ``effect `Effect` is not declared in `uses` ``.
  - `World`: the state outside the program, which a computation with it reads and changes, and which cannot be copied or set aside. It says the same thing as `Io` from the side of what is reached. Either name says what the effect records; `Io` is chosen between the two as a matter of preference, not for a fault of `World`.

  No program in the repository defines `Io`. Test data of the formatter and the parser write `uses { Io, Clock }` without declaring `Io`; those files are only parsed and formatted, and keep their meaning. A definition named `Io` in a program shadows the built-in one (W2102). Whichever name is used, the section keeps the name `[effect.host-access]`.

## Prior art

- An effect for interaction with the world outside the program, which only the runtime discharges at the entry: `IO` in Haskell and Flix, `io` in Effekt, and the `io` effects of Koka (`ndet`, `console` among them, which handlers written in the program do not remove). Here it is a host effect, provided by the entry as Async is.
- Unchecked declarations of the purity of foreign functions: a foreign import in Haskell is pure unless its type is in `IO`, and the programmer is responsible for that. `pure fn` makes the promise a keyword, and the default the other way: an external function reaches the host unless declared pure.
- Encapsulated effects (External, `external-effect`) are removed where they are hidden. `Io` is the part of the same fact that stays visible.

## Open questions

## Decision

Adopted by Allianaab2m without the approvals of two members of the Core team.
