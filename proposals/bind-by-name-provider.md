---
title: "A named item binds the capability that provides an effect by name"
authors: [somnicattus]
status: draft
issue: emela-lang/spec#19
touches: [grammar.decl, effect.with, effect.use, effect.handler, effect.escape, effect.label, effect.host, effect.external, type.rules, dyn.with, module.resolution, task.group, task.background, task.combinators, task.deferred, glossary.terms, lsp.code-action, open.next, diag.list]
requires: []
related: [named-item-not-by-name, capability-identity, effect-alias]
---

# A named item binds the capability that provides an effect by name

## Summary

- A named item of a with can be written as `x = E`, where E is an effect or a label. It binds x to the capability that provides E by name at the item, under a new identity that this with makes.
- The item does not open a handler: it runs no init and no release. The identity x ends with this with, as the capability of any other named item does: x cannot leave the with (E4405), although the capability lives longer. One capability can then have several identities.
- As every named item, it provides nothing by name (`[effect.with]`). It requires E, which an item without a name of the same with can provide, as for the requirements of the other items.
- It replaces `x = use E` (W4401, a compile error from 0.30) where x is passed as an argument or stored, and the helps of W4401, E4404 and E5003 name it.
- An effect that is not a label, written as an item without a name, stays a compile error (E4202).
- The built-in handler `Deferred` has the name of its effect and is opened without parentheses (`with d = Deferred`). In 0.29 that form keeps opening a new Deferred, with a warning, and `Deferred()` is accepted. From 0.30 `with d = Deferred[Int]` binds.
- It lands in a 0.29 patch release, so that W4401 can name it before `use E` written as an expression becomes a compile error in 0.30.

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

### The help of W4401 and E4404 has nothing correct to name

- For `handle` above, W4401 gives ``= help: write `x <- Logger`, or a named item `with x = H` ``, and E4404 for `audit(log, msg)` gives ``= help: for a fixed value, use a named item `with x = H` ``. Both send the program to a new handler instead of the one the caller provides (checked with 0.29.2).
- `[diag.list]` leaves the help out when the body of the with that provides E also uses E by name, but that is decided only when the with is in the same function. In `handle`, the with is in the caller, and the help is given.

## Proposal

### Syntax

- `with_item = [ lower_name "=" ] supply [ "by" by_right ]` (`[grammar.expr]`) does not change. The supply of a named item can now resolve to an effect or a label. In `supply` (`[grammar.decl]`), the type arguments become `type_arg` instead of `type`, so that the sets of TaskGroup and Spawn can be written (Typing rules).
- `x = E` where E is an effect, written as in `use E` (with its type arguments, `[effect.decl]`, which TaskGroup and Spawn MAY omit, `[task.group]`, `[task.background]`), and `x = L` where L is a label.

```emel
fn handle(msg: String) uses { Logger } {
  with log = Logger {
    log.info(msg)
    audit(log, msg)
  }
}
```

### Meaning

- `with x = E { body }` binds x to the capability that provides E by name at the item: an item without a name of the same with that provides E, as for the requirements of the items of a with (`[effect.with]`), or else the innermost with outside this with that provides E by name, or, if the same function has no such with, the one passed from the caller.
- The item makes no handler and no capability. It runs no init and no release. It gives that capability a new identity, x, which this with makes at the item (`[dyn.with]` step 1) and which ends when the with ends. The capability ends with the with that made it.
- It is a named item: it provides nothing by name, it is never overridden, and it does not satisfy the requirements of the other items of the same with (`[effect.with]`).
- x keeps referring to that capability even if a with inside the body provides E again by name.
- For a label L, x refers to the capability that provides L by name, and has the type that a capability of L has: `use L` under `[effect.label]` today, and `use E` of the underlying effect E if `label-no-capability` (#17) makes a label have no capabilities. This proposal does not change the label items `L by P`: whether they can be bound stays as `[effect.label]` (or `label-no-capability`) says.
- A label declared `default` that an item without a name of the same with provides together with its effect is provided to the body only, and does not satisfy the requirements of the other items (`[effect.label]`). It does not satisfy that of `x = L` either: in `with SystemConsole, d = DebugLog`, d binds the capability that provides DebugLog outside the with, while in `with SystemConsole { with d = DebugLog { ... } }` it binds SystemConsole. `[effect.label]` says so.

### Built-in handlers with the name of their effect

- A built-in handler MAY have the name of the effect it implements (`[module.resolution]`). In a named item of a with, the name without parentheses refers to the effect, and the item binds as above; for `Deferred`, from 0.30 (below). With parentheses (`Deferred()`, `Queue(capacity: 100)`), it refers to the handler and opens a new one. The other places where the name refers to the handler (an item without a name, a layer, the right of `by`) are not changed.
- `Queue` and `Semaphore` take arguments, so a named item of them without parentheses (`q = Queue[Int]`) is E4104 today and gets the new meaning at once. `with q = Queue` without type arguments becomes E4008, whose help also names `Queue(capacity: ...)`.
- `Deferred` takes none and is opened without parentheses today (`with d = Deferred`, `with d = Deferred[Int]`, `[task.deferred]`). Until 0.30 that form keeps opening a new Deferred and is warned about (W4102, below), and `Deferred()` is accepted wherever `Deferred` is opened (E4104 today: "handler `Deferred` takes no arguments"; `[effect.handler]` gets the exception). From 0.30 `with d = Deferred[Int]` binds the Deferred that provides `Deferred[Int]` by name. `with d = Deferred` is then an effect written without its type arguments (E4008, `[effect.decl]`).

### Handlers

- In an operation body, `with x = E` binds the capability that `x <- E` reaches there (`[effect.decl]`). An operation that passes that handler to a capability parameter writes it in its body; no field is needed.
- In an init, x is an identity made by a with inside the init, which a field cannot record (E4405, `[effect.handler]`, which says "a capability made by a with inside the init" and is changed to include an identity): `with log = Logger { Self(log:) }` is an error. A field gets the handler through a parameter of init, bound where the handler is opened (`with log = Logger { with Polite(log:) { ... } }`); the arguments of init are evaluated outside the with of `Polite`, inside that of log.
- `init-provide` (#36) lets a value provided by `provide` record a capability made by a with of the init that encloses the `provide`. If both are adopted, the same holds for an identity, and `with log = Logger { provide Self(log:) }` is valid.
- A handler member opened inside an init through such an identity (`with fs = Files { f = fs.Open("a"); ... }`) is released at the end of that with, as one opened through a handler that the with provides (`[effect.handler]`, `[dyn.with]`), so that `Self(f:)` there is E4405.

### Typing rules

- The type of x is `use E`, and its set is the identity x. `capability-identity` tells capabilities apart in types and in R; under this proposal, what it tells apart are identities. `[effect.use]` and `[type.rules]` say once that a capability in their rules stands for one of its identities, and that two identities of one capability are different elements of R.
- Calling an operation through x adds x to R. The with removes x from the R of the body.
- If the type of the value of the body, the error type that leaves the body, or the R of the with contains x, it is a compile error (E4405), as for a capability made by a with (`[effect.escape]`).
- The item requires E: in a with of several items, it adds { E } to requires(H), and x to the capabilities of the items (`[type.rules]`).
- A host effect, a host kind or External cannot be bound (E4402), as it cannot be written in `use E` (`[effect.host]`, `[effect.external]`).
- `[grammar.decl]` allows type arguments on a supply that names an effect (`x = State[Int]`, and `L by State[Int]`, which `[effect.label]` already allows), and a set among them for a set type parameter of TaskGroup and Spawn (`x = TaskGroup[Boom, { Http }]`): a supply takes `type_arg`, as a type does.

| Expression | Type | E | R |
|---|---|---|---|
| `with x = E { e }` | The type of e | Ee | (Re ∖ { x }) ∪ { E } |

### Dynamics

- `[dyn.with]` step 1: the item is ordered with the other items by its requirement E, as an item that opens a handler member is, and takes the capability that provides E by name at that point. It runs no init, and has no release in step 3. A `Task.Group` or a `Task.Background` whose type arguments contain x is ordered after the item `x = E`, so that it is released before the handler that x refers to; a cycle through these orderings is E4101.

### Terms

- In the terms of #2 (open, bind, serve), `x = E` binds and neither opens nor serves. #2 lists `x = E` and `x = L` as the items that only bind, to be added as items of a with because the body cannot write them as statements (an effect alias is not a value, E4404; `use E` written as an expression is W4401), and keeps them out of layers. A layer cannot have a named item today (`[effect.layer]`), so this proposal changes nothing there.
- The item follows the principle of #2 that a name written without parentheses refers to a provider that already exists and opens nothing. Until 0.30, `with d = Deferred` is the exception (Built-in handlers).
- One capability can have several identities. The glossary says of a capability "a handler after its init has run and before its release; each item of a with makes one". `x = E` makes no capability: it gives the capability that provides E by name another identity, which ends with this with. Types and R tell identities apart. `[glossary.terms]` adds identity: an item that opens a handler makes a capability and its first identity, and `x = E` makes another identity of an existing capability. `[effect.escape]` and `[effect.handler]`, which speak of "a capability made by that with", include the identities that the with makes.
- This proposal keeps the current names, named item and item without a name. #6 proposes bound item, and #2 bound and unbound capability; whichever is adopted renames this item too.

## Diagnostics

- [ ] E4202: no longer given for a named item `x = E` without `by`. An effect that is not a label, written as an item without a name, stays E4202.
- [ ] E4105: no longer given for `x = L`. `x = L by P` is not changed.
- [ ] E4104: no longer given for `Deferred()`, nor for a named item of `Queue` or `Semaphore` without parentheses, which binds. Given for an effect written with arguments in a named item (`x = Logger()`), with ``= help: write `Logger` without parentheses``. For `Deferred(1)`, the help is ``= help: write `Deferred()` `` (for `Deferred`, which takes no parameters): without parentheses, a named item would bind.
- [ ] E4008: for a named item of a built-in handler that has the name of its effect, written without parentheses and type arguments (`with q = Queue` from the patch release, `with d = Deferred` from 0.30), the help is ``= help: write the types, like `Queue[...]`, or open a new one: `Queue(capacity: ...)` ``, with the name of the handler and its arguments (`Deferred()` for Deferred).
- [ ] E4402: also for a named item `x = E` where E is a host effect, a host kind or External. The messages are `` `Async` is a host effect and cannot be bound``, `` `ProcessHost` is a host kind and cannot be bound`` and `` `External` cannot be bound``.
- [ ] W4102 (new, until 0.30): a named item of `Deferred`, the built-in handler that has the name of its effect and takes no parameters, without parentheses (`with d = Deferred`, `with d = Deferred[Int]`). It tells that the meaning of the item changes in 0.30, and is reported at the item. The message is `` `d = Deferred` stops opening a new Deferred in 0.30``, quoting the item as written; the note is ``= note: from 0.30, a named item without parentheses binds the Deferred provided by name, as `d = Deferred[Int]` will``; and the help is ``= help: write `Deferred()` to keep opening a new one``, keeping the type arguments (`Deferred[Int]()`). The message does not say that the item binds from 0.30, since `d = Deferred` without type arguments is E4008 then. The language server offers the help as a quick fix, titled ``Write `Deferred[Int]()` `` with the type arguments as written (`[lsp.code-action]`). It is a warning of its own, separate from W4101 of `item-parentheses` (#35), whose message announces an error, not a change of meaning.
- [ ] E4404: the help becomes ``= help: to pass the capability that provides `Logger`, bind it: `with log = Logger { ... }` ``, with the name of the alias and the effect it names, with its type arguments as written. It is given also when the body of a with of the same function uses E by name. Until 0.30 it is left out for Deferred, whose named item without parentheses opens a new Deferred until then (W4102).
- [ ] W4401: the third help (for `use E` written as an expression other than `(use E).op(...)` and an `x = use E` whose x is used only as the receiver of operations) becomes ``= help: write `x <- Logger`, or bind it: `with x = Logger { ... }` ``, with the name that `x = use E` binds, also with a type annotation, or `x` where `use E` is not bound to a name, and with the type arguments of E as written. It is no longer left out. Until 0.30 the whole help is left out for Deferred (W4102): the form it names cannot be written yet, and `x <- Deferred[...]` alone does not fit where the help is given.
- [ ] W4401: where its third help names `with x = E` for `x = use E` whose x is a single name without a type annotation, the language server offers a quick fix that encloses the statements after it up to the end of its block in `with x = E { ... }`, with the type arguments as written. It is not offered when no statement follows, nor when E omits type arguments that a named item needs (E4008), nor, through the help, for Deferred until 0.30 (`[lsp.code-action]`).
- [ ] E5003: for an effect in the R of a callback, the help becomes ``= help: bind the capability that provides `Greeter` (`with greeter = Greeter { ... }`) and call its operations``, naming the first effect that does not fit with its type arguments in the display form of `[type.inference]`, and the name of the effect in lower snake case for the variable (`audit_log` for `AuditLog`), as the first help of W4401 does. It is no longer left out, except, until 0.30, when that first effect is Deferred (W4102). The help named a named item of a handler, which opens a new handler, as the helps of W4401 and E4404 did. It is given under the same conditions as before; a callback passed to a parameter that is not `@borrowed` cannot capture a capability either (E5003), and this proposal does not change that.
- [ ] E4301: the note and the help on a named item of the missing effect (``= note: `tasks` is a bound item, ...``, ``= help: remove `tasks =` to provide it by name, ...``) are given only for a named item that opens a handler. An item `x = E` or `x = L` requires the effect, and removing its name would give E4202 or an item that provides the underlying effect.

## Compatibility

- Until 0.30, no program changes meaning. The programs that become valid are E4202 (`x = E`), E4105 (`x = L`) and E4104 (`Deferred()`, and `x = Queue[Int]`, `x = Semaphore` without arguments) today. `with q = Queue`, E4104 today, becomes E4008.
- From 0.30, `with d = Deferred[Int]` binds instead of opening, and `with d = Deferred` is E4008, after a minor version of W4102. Its quick fix inserts `()`. In emela-lang/emela (`5a7a850c`), the form is written twice in `std/task.emel`, twice in a comment of `std/deferred.emel`, and about 40 times in the tests and sources of `emela-types`, `emela-core`, `emela-lir`, `emela-codegen-c`, `emela-codegen-js`, `emela-codegen-wasm` and `emela-driver`; the specification writes it in `[task.combinators]` and `[task.deferred]`. They are rewritten before 0.30. `[open.next]` lists the change for 0.30.
- If `item-parentheses` (#35) is adopted, its W4101 would also apply to `with d = Deferred`. Such an item is reported with W4102 only, not with W4101, so that the warning tells that the meaning changes. From 0.30, a named item of these names without parentheses binds, and is not E4108 of `item-parentheses`.
- Programs that use `x = use E` to pass or store a handler are rewritten before `use E` becomes a compile error in 0.30: the rest of the block is enclosed in `with x = E { ... }`. Where x does not leave the block, the meaning is kept. Where it leaves, the rewrite is E4405, and the program passes the capability down instead of out: an x that leaves is how the leak in Alternatives happens. In an init, `Self(log: use Logger)` is rewritten to a parameter of init, or to `provide` under `init-provide`.
- For Deferred, the rewrite is available from 0.30 only: until then `with d = Deferred[Int]` opens a new Deferred (W4102), so W4401, E4404 and E5003 do not name `with x = E` for Deferred, and the quick fix of W4401 is not offered for it. In 0.30, `d = use Deferred[Int]` is rewritten to `with d = Deferred[Int] { ... }` by hand.
- It lands in a 0.29 patch release. Until 0.30 it adds forms and a warning and changes no program, and W4401 needs it to name a replacement before 0.30.

## Implementation

- `emela-resolve`: resolve the supply of a named item to an effect or a label, including a built-in handler that has the name of its effect (the twin handler).
- The order of the items of a with: an item `x = E` depends on the item of the same with that provides E, and a `Task.Group` or `Task.Background` whose type arguments contain x depends on the item `x = E`, so that the group is initialized after, and released before, the handler that x refers to. Cycles through these edges are E4101, as other cycles among the requirements of the items.
- `emela-resolve`, `emela-types` and `emela-driver`: the helps of W4401, E4404 and E5003, and the removal of the rule that leaves them out. E4404 needs the effect that the alias names, and W4401 the name that `x = use E` binds, which their diagnostics in `emela-resolve` do not carry today. E5003 needs the effects of the callback with their type arguments. The note and the help of E4301 on a named item skip the items `x = E` and `x = L`.
- `emela-types`: make an identity for the item and remove it from the R of the body; add E to the requirements of the item; leave the item out of precedence; warn with W4102 until 0.30. The item provides nothing: the checks that skip the dependency of an item on its own effect (`depends`, `with_effects`, `unused_label_providers`) must not treat E as its own effect, or `with ConsoleLogger, log = Logger` would not take ConsoleLogger, and `with AuditLog by FileLog, a = AuditLog` would get W4201.
- Lowering: the item takes the evidence of the handler that provides E by name at the item, the same lookup and ordering as `x = E.M(...)` makes for the handler whose member it opens, and makes no handler and no release.
- The checks of E for `use E` are reused for E4402. For the type arguments they are not: the check of `use E` lets every built-in effect omit them (`is_intrinsic_effect` in `emela-types`), while the item lets only TaskGroup and Spawn omit them, as `[task.group]` and `[task.background]` say, so that `with q = Queue` is E4008.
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
- **Mark the item: `with x = use E`.** The item is told apart from a handler without parentheses by the mark alone, and `Deferred` would need no warning. It brings back `use E` in a new place while `use E` written as an expression is being removed.
- **Keep the built-in handlers that have the name of their effect opening in a named item without parentheses, and bind them with another form.** `Deferred`, `Queue` and `Semaphore` would be the only names whose named item without parentheses does not bind. Of the three, only `Deferred` is written that way today.
- **Let an effect alias be an argument.** `audit(log, msg)` with `log <- Logger` would pass the handler that provides Logger at the call. An effect alias is not a value and puts E in R (`effect-alias`); passing it would give it the meaning of a fixed capability where it is passed and of an alias elsewhere.
- **`E by x = H` (open a handler, bind it and provide it by name).** It covers a with that opens the handler itself. It does not cover a function that receives E by name from its caller, which is the case here.

## Prior art

## Open questions

## Decision
