---
title: "A named item binds the capability that provides an effect by name"
authors: [somnicattus]
status: implemented
issue: emela-lang/spec#19
touches: [grammar.decl, effect.with, effect.use, effect.handler, effect.escape, effect.label, effect.host, effect.external, type.rules, dyn.with, module.resolution, task.group, task.background, glossary.terms, lsp.code-action, diag.list]
requires: []
related: [named-item-not-by-name, capability-identity, effect-alias, item-parentheses, remove-labels]
pr: 37
decided: 2026-12-29
implementation: emela-lang/emela#1510
---

# A named item binds the capability that provides an effect by name

## Summary

- A named item of a with can be written as `x = E`, where E is an effect or a label. It binds x to the capability that provides E by name at the item, under a new identity that this with makes. For a label L of E, x has the type `use E` of its underlying effect (`[effect.label]`).
- The item does not open a handler: it runs no init and no release. The identity x ends with this with, as the capability of any other named item does: x cannot leave the with (E4405), although the capability lives longer. One capability can then have several identities.
- As every named item, it provides nothing by name (`[effect.with]`). It requires E, which an item without a name of the same with can provide, as for the requirements of the other items.
- It is the counterpart of `X by S` (`remove-labels`, emela-lang/spec#74): `with Console by log` provides a capability by name, and `with log = Console` binds a by-name provider as a capability.
- It replaces `x = use E` (W4401, a compile error from 0.30) where x is passed as an argument or stored, and the helps of W4401, E4404 and E5003 name it.
- Built-in handlers that have the name of their effect (`State`, `Tasks`, `Semaphore`, `Queue`, `Generator`) already require parentheses to open (`item-parentheses`, `[module.resolution]`), so in a named item without parentheses (`with sem = Semaphore`, `with tasks = Tasks`, `with q = Queue[Int]`, `with s = State[Int]`) the name refers to the effect and binds.
- The change lands in 0.30.

## Motivation

### From 0.30, the handler that provides E by name cannot become a capability

A function that receives E by name (`uses { Logger }`) cannot pass the handler of E to a capability parameter (`log: use Logger`) without `use E` written as an expression.

```emel
effect Logger {
  fn info(msg: String) -> ()
}

fn audit(log: use Logger, msg: String) {
  log.info("audit: #{msg}")
}

fn handle(msg: String) uses { Logger } {
  log <- Logger
  log.info(msg)
  audit(use Logger, msg) # W4401; a compile error from 0.30
}
```

- `audit(log, msg)` with the effect alias is E4404: an effect alias is not a value (`[effect.use]`).
- `use E` written as an expression is W4401 in 0.29 and a compile error from 0.30 (`[effect.use]`, `[open.next]`).
- `capability-identity` names a named item (`with x = H`) as the replacement where x "keeps referring to an outer handler, or is passed or stored", and adds "This cannot be done mechanically." A named item of a handler opens a new handler; it does not refer to the handler that already provides Logger.
- Taking `log: use Logger` as a parameter of `handle` moves the question to its caller. At the with that opens the handler, the item has to be named to give a capability, and then it provides nothing by name (`named-item-not-by-name`), so the functions that use Logger by name in the same body reach another handler. `named-item-not-by-name` left exactly this case open: a program is "rewritten by removing the name and declaring an effect alias ..., except when x is passed as an argument", and "Adding a form later does not change the meaning of programs written under this proposal."
- `remove-labels` (emela-lang/spec#74) adds `with Console by log` to go from a capability to provision by name, while `with log = Console` and `with audit = AuditLog` stay E4105, leaving no built-in way to go in the opposite direction.

### The help of W4401, E4404 and E5003 has nothing correct to name

- For `handle` above, W4401 gives ``= help: write `x <- Logger`, or a named item `with x = H` ``, and E4404 for `audit(log, msg)` gives ``= help: for a fixed value, use a named item `with x = H` ``. E5003 for an effect in a callback similarly names `with g = H { ... }`. All three send the program to a new handler instead of the one the caller provides.
- `[diag.list]` leaves the help out when the body of the with that provides E also uses E by name, but that is decided only when the with is in the same function. In `handle`, the with is in the caller, and the help is given.

## Proposal

The change is made in 0.30.

### Syntax

- `with_item = [ lower_name "=" ] supply | type_ref [ "[" type_arg { "," type_arg } "]" ] "by" source` (`[grammar.expr]`) does not change. The supply of a named item can now resolve to an effect or a label. In `supply` (`[grammar.decl]`), the type arguments become `type_arg` instead of `type`, so that the sets of `Tasks`, `Spawn`, `Background` and `Generator` can be written (Typing rules).
- `x = E` where E is an effect, written as in `use E` (with its type arguments, `[effect.decl]`, which `Tasks` and `Spawn` MAY omit, `[task.group]`, `[task.background]`), and `x = L` where L is a label.

```emel
fn handle(msg: String) uses { Logger } {
  with log = Logger {
    log.info(msg)
    audit(log, msg)
  }
}
```

### Meaning

- `with x = E { body }` binds x to the capability that provides E by name at the item: an item without a name of the same with that provides E (a handler, a handler member, a layer item, or an item `X by S`), as for the requirements of the other items (`[effect.with]`), or else the innermost with outside this with that provides E by name, or, if the same function has no such with, the one passed from the caller.
- The item makes no handler and no capability. It runs no init and no release. It gives that capability a new identity, x, which this with makes at the item (`[dyn.with]` step 1) and which ends when the with ends. The capability ends with the with that made it.
- It is a named item: it provides nothing by name, it is never overridden, and it does not satisfy the requirements of the other items of the same with (`[effect.with]`).
- x keeps referring to that capability even if a with inside the body provides E again by name.
- For a label L of E, x refers to the capability that provides L by name, and has the type `use E` of the underlying effect E (`[effect.label]`): a label has no capability type (`use L` is E2106). In `with AuditLog by FileLog, a = AuditLog { ... }`, `AuditLog by FileLog` satisfies the requirement of `a = AuditLog` and does not trigger W4201 (`[effect.label]`), and `a` has type `use Console`.
- An item `X by S` stays forbidden on the right of `=` (`x = L by H`, E1101, `[effect.with]`).

### Built-in handlers with the name of their effect

- A built-in handler MAY have the name of the effect it implements (`State`, `Tasks`, `Semaphore`, `Queue`, `Generator`, `[module.resolution]`). Under `item-parentheses`, the name refers to the handler where it is followed by parentheses in an item of a with or a layer or on the right of `by`, and to the effect everywhere else.
- In a named item of a with, writing parentheses opens a new handler (`with tasks = Tasks()`, `with q = Queue(capacity: 100)`, `with s = State(0)`, `with sem = Semaphore(permits: 1)`, `with g = Generator(...)`), and writing no parentheses refers to the effect and binds the provider by name:
  - `with sem = Semaphore` binds the `Semaphore` provided by name (`Semaphore` has no type parameters).
  - `with tasks = Tasks` and `with tasks = Tasks[E, R]` bind the `Tasks` provided by name (`Tasks` MAY omit its type arguments, `[task.group]`). From 0.30, `with tasks = Tasks` binds instead of being E4108.
  - `with q = Queue[Int]`, `with s = State[Int]` and `with g = Generator[Y, I, A, E]` bind the provider by name. Without type arguments (`with q = Queue`, `with s = State`, `with g = Generator`), they are E4008, whose help also names opening a new one with parentheses (`Queue(capacity: ...)`, `State(initial: ...)`, `Generator(body: ...)`).

### Handlers

- In an operation body, `with x = E` binds the capability that `x <- E` reaches there (`[effect.decl]`). An operation that passes that handler to a capability parameter writes it in its body; no field is needed.
- In an init, x is an identity made by a with inside the init, which a field cannot record (E4405, `[effect.handler]`, which says "a capability made by a with inside the init" and is changed to include an identity): `with log = Logger { Self(log:) }` is an error. A field gets the handler through a parameter of init, bound where the handler is opened (`with log = Logger { with Polite(log:) { ... } }`); the arguments of init are evaluated outside the with of `Polite`, inside that of log.
- `init-provide` (emela-lang/spec#36) lets a value provided by `provide` record a capability made by a with of the init that encloses the `provide`. If both are adopted, the same holds for an identity, and `with log = Logger { provide Self(log:) }` is valid.
- A handler member opened inside an init through such an identity (`with fs = Files { f = fs.Open("a"); ... }`) is released at the end of that with, as one opened through a handler that the with provides (`[effect.handler]`, `[dyn.with]`), so that `Self(f:)` there is E4405.

### Typing rules

- The type of x is `use E` (for a label L of E, `use E` of its underlying effect), and its set is the identity x. `capability-identity` tells capabilities apart in types and in R; under this proposal, what it tells apart are identities. `[type.rules]` states that a capability in its rules stands for one of its identities, and that two identities of one capability are different elements of R.
- Calling an operation through x adds x to R. The with removes x from the R of the body.
- If the type of the value of the body, the error type that leaves the body, or the R of the with contains x, it is a compile error (E4405), as for a capability made by a with (`[effect.escape]`).
- The item requires E and has no arguments: in a with of several items, it adds { E } to requires(H) and x to the capabilities of the items, and nothing to provides(H), captures(H), or the E of the with (`[type.rules]`).
- A host effect (`Async`, `Io`), a host kind or External cannot be bound (E4402), as it cannot be written in `use E` (`[effect.host]`, `[effect.external]`).
- `[grammar.decl]` allows type arguments on a supply that names an effect (`x = State[Int]`, and `Hits by State[Int]`, which `[effect.label]` already allows), and a set among them for a set type parameter of a built-in effect or built-in handler (`Tasks`, `Spawn`, `Background`, `Generator`; e.g., `x = Tasks[Boom, { Http }]`): a supply takes `type_arg`, as a type does.

| Expression | Type | E | R |
|---|---|---|---|
| `with x = E { e }` | The type of e | Ee | (Re ∖ { x }) ∪ { E } |

### Dynamics

- `[dyn.with]` step 1: the item is ordered with the other items by its requirement E, as an item that opens a handler member is, and takes the capability that provides E by name at that point. It runs no init, and has no release in step 3. A `Tasks` or a `Task.Background` whose type arguments contain x is ordered after the item `x = E`, so that it is released before the handler that x refers to; a cycle through these orderings is E4101.

### Terms

- In the terms of emela-lang/spec#2 (open, bind, serve; `remove-labels` already uses `serve` for `by` and `bind` for `=`), `x = E` binds and neither opens nor serves. That issue lists `x = E` and `x = L` as the items that only bind, to be added as items of a with because the body cannot write them as statements, and keeps them out of layers. A layer cannot have a named item (`[effect.layer]`), so this proposal changes nothing there.
- The item follows `item-parentheses`: parentheses open a built-in handler, and a built-in handler's name without parentheses refers to the effect.
- One capability can have several identities. The glossary says of a capability "a handler after its init has run and before its release; each item of a with makes one". `x = E` makes no capability: it gives the capability that provides E by name another identity, which ends with this with. Types and R tell identities apart. `[glossary.terms]` adds identity: an item that opens a handler makes a capability and its first identity, and `x = E` makes another identity of an existing capability. `[effect.escape]` and `[effect.handler]`, which speak of "a capability made by that with", include the identities that the with makes.
- This proposal keeps the current names, named item and item without a name. emela-lang/spec#6 proposes bound item, and emela-lang/spec#2 bound and unbound capability; whichever is adopted renames this item too.

## Diagnostics

- E4105: no longer given for an effect or a label bound to a name (`x = E`, `x = L`). Only a layer bound to a name (`x = App()`) remains E4105.
- E4202: the note on the retired code is updated to say that an effect bound to a name (`x = E`) binds its provider (`[effect.with]`), instead of E4105.
- E4104: no longer given for a named item of a built-in handler that has the name of its effect written without parentheses (`x = Queue[Int]`, `x = State[Int]`, `x = Semaphore`, `x = Generator[...]`), which refers to the effect and binds. Given for parentheses, also empty, written after an effect or a label in a named item (`x = Logger()`, `x = AuditLog()`), with ``= help: write `Logger` without parentheses``, as on the right of `by`.
- E4108: not reported for a named item of a built-in handler that has the name of its effect written without parentheses (`with tasks = Tasks`), which refers to the effect and binds (`[module.resolution]`, `[effect.with]`).
- E4008: for a named item of a built-in handler that has the name of its effect, written without parentheses and type arguments (`with q = Queue`, `with s = State`, `with g = Generator`), the help is ``= help: write the types, like `Queue[...]`, or open a new one: `Queue(capacity: ...)` ``, with the name of the handler and its arguments.
- E4402: also for a named item `x = E` where E is a host effect (`Async`, `Io`), a host kind or External. The messages are `` `Async` is a host effect and cannot be bound``, `` `ProcessHost` is a host kind and cannot be bound`` and `` `External` cannot be bound``.
- E4404: the help becomes ``= help: to pass the capability that provides `Logger`, bind it: `with log = Logger { ... }` ``, with the name of the alias and the effect it names, with its type arguments as written. It is given also when the body of a with of the same function uses E by name.
- E4405: includes an identity made by a with (`x = E`) in both `[effect.escape]` and `[effect.handler]`.
- W4401: the third help (for `use E` written as an expression other than `(use E).op(...)` and an `x = use E` whose x is used only as the receiver of operations) becomes ``= help: write `x <- Logger`, or bind it: `with x = Logger { ... }` ``, with the name that `x = use E` binds, also with a type annotation, or `x` where `use E` is not bound to a name, and with the type arguments of E as written. It is no longer left out.
- W4401: where its third help names `with x = E` for `x = use E` whose x is a single name without a type annotation, the language server offers a manual quick fix that encloses the statements after it up to the end of its block in `with x = E { ... }`, with the type arguments as written. It is manual (not applied by `emela lint --fix` or `source.fixAll.emela`, `[lsp.code-action]`), since wrapping the rest of the block does not guarantee the rewritten code compiles if `x` leaves the block. It is not offered when no statement follows, nor when E omits type arguments that a named item needs (E4008).
- E5003: for an effect in the R of a callback, the help becomes ``= help: bind the capability that provides `Greeter` (`with greeter = Greeter { ... }`) and call its operations``, naming the first effect that does not fit with its type arguments in the display form of `[type.inference]`, and the name of the effect in lower snake case for the variable (`audit_log` for `AuditLog`), as the first help of W4401 does. It is no longer left out. A callback passed to a parameter that is not `@borrowed` cannot capture a capability either (E5003), and this proposal does not change that.
- E4301: the note and the help on a named item of the missing effect (``= note: `tasks` is a bound item, ...``, ``= help: remove `tasks =` to provide it by name, ...``) are given only for a named item that opens a handler. An item `x = E` or `x = L` requires the effect, and removing its name would give E2106.

## Compatibility

- No program that compiles in 0.30 stops compiling or changes meaning. Every form that becomes valid is a compile error under `remove-labels` and `item-parentheses`: `x = E` and `x = L` (E4105), `x = Queue[Int]`, `x = State[Int]`, `x = Semaphore` and `x = Generator[...]` (E4104), and `x = Tasks` (E4108 in 0.30). `with q = Queue`, `with s = State` and `with g = Generator` without type arguments change diagnostic from E4104 to E4008.
- `Tasks` did not exist in 0.29 (`Task.Group` was used there), and in 0.30 opening `Tasks` requires `Tasks()` (`item-parentheses`), so `with tasks = Tasks` binding the outer `Tasks` changes no 0.29 program.
- Programs that used `x = use E` to pass or store a handler are rewritten as `with x = E { ... }` enclosing the rest of the block. Where x does not leave the block, the meaning is kept. Where it leaves, the rewrite is E4405, and the program passes the capability down instead of out: an x that leaves is how the leak in Alternatives happens. In an init, `Self(log: use Logger)` is rewritten to a parameter of init, or to `provide` under `init-provide`.

Other proposals:

- emela-lang/spec#100 (`effect-alias-argument`) builds on this proposal as a shorthand for passing an effect alias directly as an argument (`f(log)` as `with h = Logger { f(h) }`). `with x = E` remains necessary when storing the capability in a value, passing it to an item of a with, or binding it across several statements.
- emela-lang/spec#57 (`generic-effects-by-capability`), if adopted, forbids using effects with type parameters by name, which makes `x = State[Int]`, `x = Tasks`, `x = Spawn` and `x = Queue[Int]` E4306 while leaving `x = E` for effects without type parameters and `x = L` for labels unchanged.

## Implementation

- `emela-resolve`: resolve the supply of a named item without parentheses to an effect or a label, including a built-in handler that has the name of its effect (`[module.resolution]`).
- The order of the items of a with: an item `x = E` depends on the item of the same with that provides E, and a `Tasks` or `Task.Background` whose type arguments contain x depends on the item `x = E`, so that the group is initialized after, and released before, the handler that x refers to. Cycles through these edges are E4101, as other cycles among the requirements of the items. (The dependency checks of `depends` for inferred type arguments, set inclusion on `Tasks`/`Spawn`, and `CapId::Item` were already fixed in emela-lang/emela#1160.)
- `emela-resolve`, `emela-types` and `emela-driver`: the helps of W4401, E4404 and E5003, and the removal of the rule that leaves them out. E4404 needs the effect that the alias names, and W4401 the name that `x = use E` binds. E5003 needs the effects of the callback with their type arguments. The note and the help of E4301 on a named item skip the items `x = E` and `x = L`.
- `emela-types`: make an identity for the item and remove it from the R of the body; type `x = L` as `use E` of the underlying effect; add E to the requirements of the item; leave the item out of precedence. The item provides nothing: the checks that skip the dependency of an item on its own effect (`depends`, `with_effects`, `unused_label_providers`) must not treat E as its own effect, or `with ConsoleLogger, log = Logger` would not take ConsoleLogger, and `with AuditLog by FileLog, a = AuditLog` would get W4201.
- Lowering: the item takes the evidence of the handler that provides E by name at the item, the same lookup and ordering as `x = E.M(...)` makes for the handler whose member it opens, and makes no handler and no release.
- The checks of E for `use E` are reused for E4402. For the type arguments they are not: the item lets only `Tasks` and `Spawn` omit them, as `[task.group]` and `[task.background]` say, so that `with q = Queue`, `with s = State` and `with g = Generator` are E4008.
- Diagnostics and quick fixes as above.

## Alternatives

- **x as the identity of the name E, as `use E` written as an expression is in 0.29.** x could then leave `with x = E`, up to the with that provides E by name. It leaks without a diagnostic: in R, the capability of the name E cannot be told apart from E used by name, which another with provides again. In 0.29.2 the following compiles with W4401 only, and `k()` calls the handler of `Tagged(tag: "a")` after its release, while the types say that `Tagged(tag: "b")` provides it. This leak is why `use E` written as an expression is removed (`capability-identity`: x "does not say which capability it is"). An identity of its own, which the with removes from R, keeps the principle of `[effect.escape]`.

  ```emel
  fn make() -> fn() -> () uses { Logger } uses { Logger } {
    x = use Logger
    || x.info("late")
  }

  fn main() {
    k = with Tagged(tag: "a") { make() }
    with Tagged(tag: "b") { k() }
  }
  ```

- **Keep `x = use E` written as an expression.** It leaks as above. A with item keeps the rule that a name fixed to a handler is introduced only by a with, and ends with it.
- **Mark the item: `with x = use E`.** The item is told apart from a handler without parentheses by the mark alone. With `item-parentheses`, built-in handlers already take parentheses to open and refer to the effect without them, so no mark is needed, and `with x = use E` would bring back `use E` in a new place while `use E` written as an expression is being removed.
- **Let an effect alias be an argument, without `with x = E`.** Passing an effect alias directly covers calls (`f(log)`, proposed as a shorthand on top of this proposal in emela-lang/spec#100), but does not cover storing the capability in a value, passing it to an item of a with, or binding it across several statements.
- **`E by x = H` (open a handler, bind it and provide it by name).** It covers a with that opens the handler itself. It does not cover a function that receives E by name from its caller, which is the case here.

## Prior art

## Open questions

## Decision

Adopted by Allianaab2m without the approvals of two members of the Core team. Approved by Allianaab2m.
