---
title: A function does not cross the boundary of the host: remove callbacks
authors: [Allianaab2m]
status: accepted
issue:
touches: [glossary.terms, grammar.decl, effect.host-access, effect.external, type.effect-bound, ext.decl, ext.boundary, ext.exception, ext.export, lib.layers, api.std.tcp, api.std.command, target.js.value, target.native.unsupported, target.native.export, target.wasm.external, fmt.signature, diag.list, open.list]
requires: []
related: [capability-identity, external-effect, host-side-effects, host-kinds, closure-r-by-caller]
pr: 124
decided: 2026-12-30
implementation: emela-lang/emela#1726
---

# A function does not cross the boundary of the host: remove callbacks

## Summary

A function type is no longer a boundary type. A function of the program is not given to the host (a callback), and a function of the host is not given to the program. The attribute `@borrowed` is removed with callbacks. That only boundary types cross the boundary is now checked for external functions, in their declarations and in the types given to their type parameters. `pure fn`, host kinds, and the constraints `Immediate` and `Pure` stay as they are.

## Motivation

### A callback that the host keeps reaches nothing of the program

Since `capability-identity`, the R of a callback that the host may keep has no effect of the program and no capability (E5003). With compiler 0.30.0-dev:

```emel
handler UseAll: Use {
  fn kept() {
    with c = Plain {
      on_tick(|n| c.bump(n))
    }
  }
}
```

```text
error[E5003]: capability `c` cannot be used by a callback of external function `on_tick`: the host may call it after `c` has ended
   = help: finish the work on the host side, or hand it to a fiber through a `Queue`
```

What such a callback can do is call external functions of its module and read the values it captured. It cannot reach a handler, a State or a Queue: each is an effect or a capability. Work of that shape is written on the host side, in the file that `@external` points to. To bring an event of the host into the program, the program waits for it with an `@external suspend fn`, as the help of E5003 says.

A callback cannot wait either (`[type.effect-bound]`, E4302), so it cannot do what a task does.

### Events are taken by waiting for them

A program that shows a screen takes the events of the host without callbacks. `antiwebui-emelx`, a library for a UI toolkit on the native target, declares 49 external functions, and none takes a function. The window is waited for:

```emel
@external(c, "./native/antiwebui.c", "antiwebui_happens")
suspend fn c_happens() -> Int
```

`c_happens` returns the node to which something happened. The library keeps the functions that the program wrote for its nodes (`<button on_click={|t| count.update(t, |n| n + 1)}>`), and calls the one of that node itself. Such a function is called by Emela code, so it uses capabilities, which a callback of the host cannot (E5003), and a defect or an interruption in it follows the rules of the task that runs it.

What this form cannot do is answer the host while the host delivers the event: on a page, whether the default action of an event is prevented is decided before the listener returns. That decision is written on the host side, in the file that `@external` points to, and is given what it needs as values when the listener is registered.

### A function of the host is a value of a host type

The other direction, a function that the host gives to the program, has the rules of a function value without being one that the program can make: its type carries the External of the module, `Io` and host kinds (`[effect.external]`, `[effect.host-access]`), its R is limited (E5003), and the native target does not support it (E5201, open question 38). A host type does the same with what the boundary already has, on every target:

```emel
@external
type Formatter

@external(js, "./intl.mjs", "makeFormatter")
fn make_formatter(locale: String) -> Formatter

@external(js, "./intl.mjs", "format")
fn format(f: Formatter, n: Int) -> String
```

### The checks of callbacks have holes

emela-lang/emela#1286 lists four programs that `emela check` accepts although `[ext.boundary]` forbids them. Each writes the uses clause of the function type instead of leaving it out:

- a callback with an effect of the program or a capability in its R, through a set type parameter of the external function (`cb: fn() -> () uses { R }` with `R: Immediate`). The host calls it without a handler, and in one of the programs it uses a handler after its release
- the same, through a function of the program that takes the callback and passes it on
- an effect of the program in the type of a function that an external function returns
- a host kind in the type of a callback, which is not added to the R of the call: a const, which cannot use `ProcessHost`, gets a value from a function that requires it

emela-lang/emela#815 adds that a function crosses the boundary as a type argument of an external function, with no function type in the declaration.

Each has a fix of its own, and the fixes need decisions that the issue leaves open (what a set type parameter in the type of a callback means, and a constraint for "can be passed to the host"). Without function types at the boundary, none of the four programs can be written as it is. That alone is not enough: a function inside another value crosses as well. With compiler 0.30.0-dev, `emela check` accepts each of these, and a host that calls the function it finds runs a callback that no rule has checked:

```emel
type Box(f: fn() -> () uses { Logger })

@external(js, "./h.mjs", "stash")
fn stash[A](x: A) -> ()

@external(js, "./h.mjs", "hostBox")
fn host_box(b: Box) -> ()

const STASH = stash   # ∀ A. fn(A) -> ()
```

`stash((f, 1))` gives a function in a tuple, `STASH(f)` through a type parameter made by generalization, and `stash(Box(f))` and `host_box(Box(f))` in a user-defined type. A capability crosses in the same ways, and the host keeps it after its handler has ended. `[ext.boundary]` already forbids tuples, user-defined types and capabilities at the boundary, but nothing reports them (emela-lang/emela#815). So this proposal checks the one rule, that only a boundary type crosses, instead of listing the forms in which a function can hide.

### The bundled sources do not use function types at the boundary

In emela-lang/emela at 85a1898f2:

- Of about 220 external functions declared in `.emel` files, none in core, std and the runtime takes or returns a function, has a type parameter, or has a type in its signature that is not a boundary type. The only ones that do are test data of the parser and the formatter, which are not type checked.
- No `@export` fn takes or returns a function, other than the first parameter of an entry adapter, which is not a boundary type.
- No `.emel` file writes `@borrowed`. Sorting, the example that `capability-identity` gave for it, is written in Emela (`List.sort_by`, `Array.sort_by`).
- The scheduler is Emela code (`Rootstock.Scheduler`). The host completes the waits of external suspend fns, and does not call code of the program. This is the direction of emela-lang/spec#46: the runtime runs the tasks, and the host does I/O.

### What the specification pays for them

- E5003, with its rules for effects, capabilities and the External of the module, and E5004 and W5002 for `@borrowed`.
- A promise that the compiler cannot check: the writer of a declaration is responsible for `@borrowed`.
- An exception in `[effect.external]`: Emela code calls an external function only inside the handlers of its module, except that the host calls it as a callback.
- The rules of `[effect.external]` and `[effect.host-access]` for the functions that an external function returns.
- A rule of `Pure` that is only for callbacks: the hidden effect set of a parameter of a pure fn.
- A rule for a defect inside a callback (`[ext.exception]`).
- A target that does not support them (E5201, `[target.native.unsupported]`, `[target.native.export]`), and open question 38.
- Two sections that disagree. `[ext.boundary]` says that the R of a callback MAY contain Async. `[type.effect-bound]` says that the function type of a parameter of an external function is Immediate, and the compiler follows it (E4302).

## Proposal

### Syntax

- `@borrowed` is removed from `param` (`[grammar.decl]`).

### Meaning

- A function type is not a boundary type (`[ext.boundary]`).
- The type of each parameter and the return type of an external function are boundary types, and this is checked (E5006). It is the rule that exported fns have already (`[ext.export]`, E5101).
- Where an external function is referred to, the type given to each type parameter that appears in its type is a boundary type (`[ext.decl]`). A type parameter of the definition that contains the reference is not one, written or made by generalization, and neither is `Self`: it can stand for any type where that definition is referred to, and that reference is not checked again. So `fn keep[A](x: A) { stash(x) }`, `const STASH = stash` and `stash(self)` in a trait are rejected at `stash`.
- A type declared with `@external type` is a boundary type whatever its type arguments are: `Handle[A]` is a host object. An external function that takes an `A` out of it is checked at its own reference.
- What happens on the host while the program is not waiting for it is kept by the host side, or it is lost (`[ext.boundary]`).
- An entry adapter is unchanged. Its first parameter has a function type, and is not a boundary type (`[ext.entry]`).
- Emela code calls an external function that is not a pure fn only inside the handlers of its module. The sentence that excepts callbacks is removed (`[effect.external]`).
- The rules for the functions that an external function returns are removed (`[effect.external]`, `[effect.host-access]`).
- The rule for a defect raised inside a callback is removed (`[ext.exception]`). An exception thrown by host code outside a call of an external function stays a defect of the launch, and the rules of `[cmd.build]` and `[cmd.test.outcome]` for the callbacks of the host itself (a timer of the host, for example) are not changed here. (`[ext.exception]` and `[cmd.build]` already disagree on the exit code of an exception that is not a defect; that is left as it is.)
- An answer that the host needs while it delivers an event is written on the host side.

### Typing rules

- The rules for the hidden effect set of a parameter of an external function are removed (`[type.effect-bound]`): that it is Immediate, and that in a pure fn it is Pure. An external function has no parameter of function type.
- `Immediate` and `Pure` are unchanged as constraints: what satisfies them, where they are written, and how they are checked and inferred. After this proposal no rule of the language puts `Pure` on a set; it is written as a bound (`[R: Pure]`).
- The example of `[type.effect-bound]`, an external function that takes a callback, is replaced by a function of the program (`twice`).

### Changes by section

- `[glossary.terms]`: remove "borrowed callback".
- `[grammar.decl]`: `param` has no annotation.
- `[effect.host-access]`: remove "The functions such an external function returns have `Io` in their uses, as they have its External", and the function that the host passes to an exported fn from the ways a pure function reaches the host.
- `[effect.external]`: remove the two sentences on the functions that an external function returns, the exception for callbacks, and the last item (a function value passed as a callback).
- `[type.effect-bound]`: remove the item on parameters of external functions, the item on parameters of a pure fn, and "except in a pure fn" from the item before it. Replace the example.
- `[ext.decl]`: remove "The R of a callback passed to a pure fn is Pure". Add that the type given to a type parameter of an external function is a boundary type (E5006).
- `[ext.boundary]`: say that the types of an external function are checked (E5006), and that a host type is a boundary type whatever its type arguments are. Remove function types from the list, and "other than a function type" from `Array[A]`. Replace the item on the R of a callback by one on what is written in place of a callback, with who keeps the events that come between two waits. Remove the items on the callback of a pure fn, and on the parameters and the result of a callback. Remove the row of function types from the C table, and the item on E5201. The C form of an Array refers to question 58.
- `[ext.exception]`: remove the item on a defect raised inside a callback.
- `[ext.export]`: replace the item on a callback parameter of an exported fn by one that says an exported fn has no function type in its parameters or in its return value.
- `[lib.layers]`, `[api.std.tcp]`, `[api.std.command]`: remove what says that an effect cannot be used inside a callback.
- `[target.js.value]`: remove the row of function types, and "an argument of a callback" from the places where a value comes from the host.
- `[target.native.unsupported]`, `[target.native.export]`: remove the items on callbacks.
- `[target.wasm.external]`: remove "or for taking a callback", and E5201 from the codes that the target does not use.
- `[fmt.signature]`: remove "It keeps `@borrowed` on the parameters".
- `[open.list]`: question 38 is decided: no target gives a function of the program to the host. The C functions that the runtime calls for host code stay. The C form of an Array, which was to be decided with them, becomes question 58.

## Diagnostics

- E5003 (the R of a callback): retired.
- E5004 (`@borrowed` in a wrong position): retired.
- W5002 (`@borrowed` on a parameter of a pure fn): retired.
- E5201 (a callback on the native target): retired.
- E4302: no longer reported for a callback (a callback that may suspend, and the uses clause of a parameter of a pure fn). It stays for a bound written on a type parameter.
- E5101: also reported for a function type in a parameter, other than the first parameter of an entry adapter, or in the result of an exported fn.
- `@borrowed`, or any other attribute, on a parameter is a syntax error (E1101): `param` has no attribute. The compiler accepts an unknown attribute there today without a diagnostic.
- E5006 (new): the type of a parameter or the return type of an external function is not a boundary type, at that type; or a type given to a type parameter of an external function is not one, at the reference. The help depends on the type: a function type, a type parameter, or another type. This settles the diagnostic that emela-lang/emela#815 leaves open.

## Compatibility

- A program that declares an external function or an exported fn with a function type in a parameter or in its result stops compiling. So does one that gives a function type to a type parameter of an external function, one that gives it a type parameter of its own (a function with a type parameter that passes a value of that type to an external function), and one that writes `@borrowed`. An entry adapter keeps compiling.
- A library whose host code calls functions of the program to draw (to read the text of a place of a page when a state changes) moves that loop into the program: the program reads its state, and calls external functions that change the page.
- No bundled source changes. The compiler loses the checks of callbacks and `@borrowed`, and the rules for the functions that the host gives.
- An external function that takes or returns a List, a tuple, a user-defined type or a capability stops compiling too, and so does giving one of them to a type parameter of an external function (`stash([1])`). `[ext.boundary]` already forbids them in a declaration; for type parameters the rule is new. The values are converted to boundary types inside a handler, or wrapped in a host type.
- A callback that is called for each event becomes a wait for the next one. A callback runs for every event; a wait takes one, so the host side keeps the events that come between two waits.
- Outside the bundled sources, `emelino`, an independent implementation for microcontrollers, declares an external function that takes a function for a GPIO interrupt (`gpio_enable_interrupt`). Its declaration also has user-defined types and a tuple at the boundary, so it is already outside `[ext.boundary]`, an extension of that implementation. In the language, code that must run inside the interrupt is written on the host side, and the program waits for the next event with an `@external suspend fn`.
- The change breaks programs, so it lands in a minor release. No release warns before it: 0.x minor releases may break programs, and a program that uses callbacks has to change its structure in any case, which a warning does not make easier.

## Implementation

- `emela-types`: remove `check_borrowed`, and the callback checks of `body/suspend.rs` and `body/pure.rs`. The constraint Pure stays for bounds. Check that the parameters and the return type of an external function are boundary types, with the check that `export.rs` has for exported fns, and remove function types from that check. Where an external function is referred to, check the types given to its type parameters after inference and generalization of the definition.
- `emela-resolve`, `emela-syntax`: remove `@borrowed` from parameters.
- `emela-codegen-js`: remove the conversion of function values at the boundary.
- `Rootstock.Scheduler`: the state of code that no launch runs is kept for a program that does not suspend. Its comment no longer names a callback of the host.
- A Lean 4 model of handlers, external functions and callbacks that the host keeps (not in a repository yet) proves that such callbacks are sound under E5003: the host calls them after the program, and nothing gets stuck or uses a released resource. This proposal removes them for their cost, not for a fault.

## Alternatives

- Keep both kinds of callback. No bundled source uses them, and the list under "What the specification pays for them" stays.
- Remove `@borrowed` only. The callbacks that are left are those that reach nothing of the program, and E5003 with its exception in `[effect.external]` stays for them.
- Keep callbacks as functions that answer the host while it delivers an event (whether to prevent a default action). Under E5003 a callback is already such a function: it reaches nothing of the program. The answer is written on the host side instead, so that no code of the program runs inside a call of the host.
- Keep only callbacks that the host calls during the call, without a mark: every callback is then one that the host does not keep. Such a callback is part of the call, so its R joins the R of the call as for a function of the program, capabilities included, and E5003 has nothing to forbid. This is the form to add again when a program needs it. It is not proposed now: no program in the bundled sources needs it, and adding it later breaks nothing, while removing it later does.
- Keep the functions that the host gives to the program. They do not run code of the program later, so they are not unsafe. They are removed because a host type with an external function that calls it says the same, works on the native target, and needs no rule of its own; with them kept, E5003, E5201 and open question 38 stay in a narrower form.
- Remove the constraint `Pure` as well: no rule of the language puts it on a set after this proposal, and no bundled source writes it as a bound. It is kept: a later proposal may use it, and removing it is a decision of its own.
- Check a type parameter given to an external function where its definition is referred to, by a constraint that the type parameter carries ("is a boundary type"). Ordinary type parameters have no such constraints today, and it would be a concept of its own. Not proposed: no bundled source declares an external function with a type parameter. The type parameter is rejected at the reference instead.
- List the types that cannot be given to a type parameter (a function type, a type that contains one, a type parameter in scope) instead of requiring a boundary type. `stash([1])` would keep compiling. Not proposed: each form that the list misses (a tuple, a type parameter made by generalization, `Self`, a user-defined type) is a hole, and it leaves two rules for one boundary.
- Warn in one release before rejecting. Not proposed (Compatibility).

## Prior art

## Open questions

## Decision

Adopted by Allianaab2m without the approval of the language's author or of two members of the Core team.
