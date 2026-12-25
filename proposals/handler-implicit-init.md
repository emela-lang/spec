---
title: Implicit init for a handler with fields
authors: [Alliana]
status: draft
issue:
touches: [effect.handler, diag.list, lsp.code-action]
requires: []
related: [handler-init-arguments, handler-value-by-self, lsp-quickfixes]
---

# Implicit init for a handler with fields

## Summary

A handler with fields that declares no init has an implicit init, which takes the fields as its parameters: `handler Retry(times: Int): RetryPolicy` is opened as `Retry(times: 3)`. E4006 is retired. A handler without fields that declares no init still has no init.

## Motivation

A handler with fields must declare an init (E4006), also when the init only passes each parameter to the field of the same name:

```emel
handler Retry(times: Int): RetryPolicy {
  init(times: Int) { Self(times:) }

  fn attempts() { self.times }
}
```

- The init repeats the name of every field three times and its type twice, and says nothing that the fields do not say.
- Handlers that only hold settings, and handlers that wrap another one through a capability (`LoggingRepo(inner: use Repo)` in `[effect.handler]`), all have this init.

## Proposal

### Syntax

The grammar is not changed.

```emel
handler Retry(times: Int): RetryPolicy {
  fn attempts() { self.times }
}

with Retry(times: 3) { ... }
```

### Meaning

- A handler with fields that declares no init has an implicit init. Its parameters are the fields, with their names and types, in the order of their declaration. It returns `Self(...)` with them and does nothing else.
- A handler that declares an init has no implicit one. An init is declared when the parameters are not the fields (`WorkerKv(ns: Namespace)` with `init(binding: String)`), or when there is something to do before the value is made, such as acquiring a resource or checking an argument.
- A handler without fields that declares no init has no init, and nothing runs when it is opened.
- The parentheses in the head of a handler keep declaring its fields. They are not the parameters of init; the implicit init derives its parameters from them.
- An inner handler with fields that declares no init has the implicit init too. As a declared one, it has to take the parameters of the handler member, with the same names and types (E4011).
- A built-in handler (`@intrinsic`) is not affected.

### Typing rules

- The type of a parameter of an implicit init is the type of the field as the field declares it. In particular, a function type without `fails` and `uses` is that of a function that does not fail and has no effects, as in the field.
- E and R of an implicit init are empty.
- The arguments are checked as those of a declared init, and determine the type arguments of the handler in the same way (`[effect.with]`).

## Diagnostics

- [ ] E4006 (a handler with fields has no init): retired, with its quick fix
- [ ] E4104: also reported when a handler with an implicit init is opened without arguments. The help says that the fields are the arguments because the handler declares no init, so that an init left out by mistake is found from it
- [ ] E4011: also reported for the implicit init of an inner handler

## Compatibility

The change only adds. Every program it affects is E4006 now; a program that compiles keeps its meaning.

For a `pub handler` with an implicit init, the names, types and order of the fields are what its users write. To change the fields without changing the users, declare an init with the old parameters.

## Implementation

- emela-types: make the implicit init from the fields before type checking, in place of E4006, and mark it so that E4104 can give its help
- emela-driver: remove the quick fix of E4006

## Alternatives

- **Keeping E4006.** It points at the declaration when an init is forgotten. With the implicit init, a forgotten init that should acquire a resource (`Pg(conn: Connection)`) shows at the place that opens the handler, as a missing argument `conn`. The help of E4104 names the cause, and the program still does not compile unless the caller passes the resource.
- **Declaring the parameters of init in the head of the handler (`handler H(url: String)`).** `handler-init-arguments` rejected it because the parentheses in the head already declare the fields. This proposal keeps that: the head declares the fields, and a handler whose parameters differ from its fields declares an init.
- **A mark that asks for the implicit init, or one that forbids it.** A handler with fields and no init has no other meaning, so nothing has to be told apart. Declaring an init already forbids the implicit one.
- **An implicit init also for a handler without fields.** It would take nothing and do nothing. Leaving it out keeps "has an init" the same as "something is made from arguments or runs when it is opened".

## Prior art

Constructors derived from the declaration of the fields (primary constructors, memberwise initializers): Kotlin, Scala and Swift have them. In Swift, declaring an initializer in a structure removes the derived one.

## Open questions

## Decision
