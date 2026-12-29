---
title: A function that a with opens
authors: [bea4dev]
status: draft
issue:
touches: [intro.experimental, kw.annotation, module.resolution, effect.with, grammar.decl, diag.list]
requires: []
related: [handler-member, generator, state-handler]
---

# A function that a with opens

## Summary

The attribute `@opens(Name)` gives a top-level fn a name that can be an item of a with. `with x = Name(arguments) { body }` calls the fn, with `|x| { body }` as its last argument. It lands as the experimental feature `opens`.

```emel
@opens(Retry)
fn retry[A, E, R](times: Int, body: fn(Int) -> A fails E uses { R }) -> A fails E uses { R } {
  attempt(1, times, body)
}

fn main() {
  n = with n = Retry(3) {
    _ = dbg("try #{n}")
    if n < 3 { fail Busy }
    n * 10
  } escape {
    Busy -> -1
  }
  _ = dbg(n)
}
```

`with n = Retry(3) { ... }` means `retry(3, body: |n| { ... })`.

## Motivation

- A handler covers what is done before and after a body that runs once, on the spot, and whose value is the value of the with. A function that takes the body covers the rest: it can run it more than once (`retry`), later (a part of a screen that is shown when its parent is), or not at all, and can give another type of result.
- Two things that a library wants to give as an item of a with cannot be a handler, whatever is written in it. Its init cannot keep a capability of a with inside the init (E4405, `[effect.handler]`), so an item cannot open a state for its user and add something to it. And a handler that is not built in cannot have a set type parameter (E4009), so it cannot be given a computation with effects of its own.
- For the one who writes the program, the difference does not matter: `count = State(0)` and `total = Memo(|| count.get() * 500)` both give a name to something for a body. Today one is an item, and the other is a call that takes a closure, with a level of brackets and indentation for each.

### What the current specification allows

- The fn is called with a closure, `retry(3, |n| { ... })`. For one such call, that is as short. It is when several follow each other, mixed with items of handlers, that the form of the program stops showing what belongs together.

## Proposal

### Syntax

```ebnf
annotation = "@" lower_name [ "(" annot_arg { "," annot_arg } ")" ]
annot_arg  = lower_name | literal | lower_name ":" literal | qualified | type_name
```

- `@opens(Name)` is written on a top-level fn with a body and at least one parameter. Anything else is E1304. The `type_name` as an annot_arg is only for it.
- An item of a with can name what `@opens` declares: `Name(arguments)` or `x = Name(arguments)`. It has parentheses, also without arguments, since something is run for it (`[effect.with]`).

### Meaning

- Name is in the namespace of types, in the module of the fn. It is `pub` when the fn is, and is imported by its name (`import Retry.{Retry}`).
- `with x = Name(arguments) { body }` is the call `f(arguments, p: |x| { body })`, where f is the fn and p its last parameter. Without `x =`, the closure is `|_| { body }`. Everything else follows: the types, E and R are those of the call, x has the type that p gives it, and what a closure cannot do, body cannot (a `break` of a `for` outside of it is E3113).
- A with that has such an item among others is a with for each item, one inside the other in the order in which they are written: `with a = Name(1), H { body }` is `with a = Name(1) { with H { body } }`. So the items after it can satisfy no requirement of those before it. The arguments of all items are resolved outside of the with, as for any with: a name that an item of the same with binds is not visible in them.
- Name can be written nowhere else. As an item of a layer, on the right of `by`, or where a handler is named, it is E2106.

### Typing rules

None of its own.

## Diagnostics

- [ ] E1304 (new): `@opens` on something other than a top-level fn with a body and a parameter, or without one type name as its argument. The messages are ``@opens` is written on a top-level fn whose last parameter takes the body of the with`` and ``expected `@opens(Name)` ``.
- [ ] E2106: the message says ``expected handler, found function opened by with `Retry` ``.
- [ ] The errors of the call are reported at the item, and those of the closure in the body.

## Compatibility

Adds an attribute. No program that compiles now changes.

## Implementation

- `emela-syntax` (the attribute), `emela-resolve` (the name, and the rewriting of a with).
- It is implemented in `calyx-reloaded` of bea4dev/emela, without the experimental feature, and with the code E1513. `antiwebui-emelx` uses it for `ReactiveState`, `ReactiveMemo` and others.

## Alternatives

- **`do` (`block-decorator`, spec#40).** `do retry(3) |n| { ... }` also puts the body of a call at the end, for any function, without a declaration. It is the more general form for a stack of wrappers. It does not mix with the items of a with, and a chain of `do` is closed by one block that begins on its last line. With `@opens`, the one who writes the fn decides that it is to be read as opening something, and a program lists it next to handlers. The two do not exclude each other. If only one is adopted, `do` covers what `Retry` does here, and does not cover a `scoped with`, whose body is the rest of its block.
- **Allow the init of a handler to keep what a with inside it makes** (`init-provide`, spec#36), and **set type parameters for handlers**. They remove the two obstacles for some of the uses, those whose body runs once and on the spot. They do not cover a body that runs later or again.
- **Any fn as an item** (`with n = retry(3) { ... }`), told apart by its lower-case name. No attribute is needed, and any call that takes a function last could be written so, also `List.map(xs)`, whose reader would look for what the with opens.

## Prior art

`use` in Gleam and `let*` in OCaml pass the rest of a block to a function. Context managers of Python and `using` of C# are given by a type that says so, and run the body once.

## Open questions

- Whether this waits for the decision on `block-decorator`.
- Whether `emela doc` lists the name with the fn or among the handlers.

## Decision
