---
title: An error does not hold a capability
authors: [Allianaab2m]
status: draft
issue: https://github.com/emela-lang/emela/issues/1066
touches: [error.decl, effect.use, effect.escape, type.rules, diag.list]
requires: []
related: [capability-identity]
---

# An error does not hold a capability

## Summary

The type of a field of an error cannot hold a capability type or a capability-bound type. A capability then has no way out of its with in an error, and the check is at the declaration of the error.

## Motivation

`[type.rules]` requires that an error whose field records a capability does not leave the with that made the capability. This holds when the errors of a function are inferred. When the error is written in a `fails` clause, no rule decides which capabilities it records, and E4405 is not reported.

```emel
effect Counter {
  fn next() -> Int
}

effect Counters {
  handler Open(start: Int): Counter
}

handler Plain: Counters {
  handler Open(start: Int): Counter {
    init(start: Int) { Self(start:) }

    release { _ = dbg("released") }

    fn next() { self.start + 1 }
  }
}

error Bad(c: use Counter)
```

```emel
fn give(c: use Counter) -> Int fails Bad { fail Bad(c:) }

fn leak() -> Int fails Bad {
  with p = Plain {
    with c = p.Open(1) { give(c) }
  }
}

fn main() {
  _ = dbg(leak() escape { Bad(c:) -> c.next() })
}
```

`emela check` reports nothing, and `emela run` writes `"released"` and then `2`: the program calls an operation of a handler that has been released.

With `emela 0.30.0-dev+2cbae3e` on JS:

| Where `fails` is written | Now | Issue |
|---|---|---|
| An fn (the example above) | leaks | emela-lang/emela#1066 |
| The function type of a parameter (`f: fn() -> Int fails Bad`) | leaks | |
| The annotation of a binding (`f: fn() -> Int fails Bad = ...`) | leaks | |
| An operation | leaks | emela-lang/emela#1633 |
| A handler member | leaks | |
| Not written (inferred) | E4405 | |

There are two ways to close this: decide the set of capabilities for each place where `fails` can be written, or do not let an error hold a capability.

An error that holds a capability has little use. The capability can be used only inside the with that made it, and there the variable that names it is often in scope already. In the Emela code at hand (about 8,300 files, copies included, with 316 different declarations of errors that have fields), only tests of the compiler write a capability type or a capability-bound type in a field of an error.

## Proposal

### Syntax

No change.

### Meaning

No change.

### Typing rules

The type of a field of an error MUST NOT hold a capability (E4411). A type holds a capability when it contains one of these:

- a capability type (`use E`, `use E1 + ... + En`)
- a capability-bound type (`Task[Int]`)
- a type or an enum with a field whose type holds a capability, at any depth

A type written inside another type counts, as a type argument (`List[use Counter]`) and as the result of a function type.

```emel
error Bad(c: use Counter) # E4411

error Leak(f: Task[Int]) # E4411

type Box(c: use Counter)

error Wrap(b: Box) # E4411: Box holds a capability
```

The parameters of a function type do not count: `error Retry(f: fn(use Counter) -> Int)` is allowed. The code that calls the function passes the capability, and the error does not hold it. `[type.rules]` quantifies the set of such a parameter at the function type.

The other ways to put a capability into an error are closed already:

- A function that captures a capability has it in its R, and the `uses` of a function type in a field cannot name it (E4301).
- An error declaration has no type parameters (`[grammar.decl]`).

No error in E records a capability after this, so two rules have nothing left to apply to and are removed: the sentence of `[type.rules]` on what an error records in its tag, and the conditions of `[effect.escape]` on the error type that leaves the body of a with, and on the error type of a function passed as an argument. The sentence of `[effect.use]` on a call with an effect alias as an argument no longer names the error of the call.

## Diagnostics

- E4411 (new): the type of a field of an error holds a capability. At the type of the field. The message is ``an error cannot hold a capability: `use Counter` ``. When the field holds it through a type or an enum, the note is ``= note: `Box` holds `use Counter` ``. The help is ``= help: return the capability as a value, for example in an enum``.
- E4405: the two conditions on error types are removed.

## Compatibility

A declaration of an error that holds a capability becomes a compile error, also in a program that leaks nothing. What is lost is telling the caller through an error which capability failed.

```emel
fn check(c: use Counter) { if c.next() > 3 { fail Bad(c:) } else { c.next() } }
```

An enum in the result does the same. It can be used inside the with, and is E4405 when it leaves it (both checked with the compiler above).

```emel
enum Tried {
  Fine(n: Int)
  Broken(c: use Counter)
}

fn check(c: use Counter) -> Tried { if c.next() > 3 { Broken(c:) } else { Fine(n: c.next()) } }
```

An error passes through the functions between by itself, and with an enum each of them returns it. An error can also carry a number or a name that tells the capabilities apart.

- No error of the standard library was found that holds a capability. For the code at hand, a type that holds a capability inside another type was looked for by the names of the types only.
- There is no warning first. `capability-identity` also made the forms that it stopped compile errors from the start.
- Allowing these errors later breaks no program.

## Implementation

- The check of an error declaration follows the types of the fields into the declarations of types and enums. These can be recursive.
- Tests of the compiler that declare such errors change (`crates/emela-types/tests/capabilities.rs`, `crates/emela-types/tests/effects/suspend.rs`, `crates/emela-driver/tests/check/diagnostics/effects.rs`).

## Alternatives

### Decide what an error in `fails` records

An error written in `fails` is treated as a capability type written in the same place. For an fn it records the union of the capabilities of the parameters, and an operation cannot have one (E4406). A Lean model of the rule for `dyn handler` and its members (emela-lang/spec#148) proves that no handler is used after its release.

It is sound, but it needs a rule for each place where `fails` can be written, and gives little for them. With two capabilities in the parameters, an error that holds one records both, so a program that leaks nothing can be rejected.

### Do not count capabilities at any place except a field of its own

Only `use E` and capability-bound types written directly in the field would be rejected. `error Wrap(b: Box)` leaks today in the same way, so it has to be followed.

### Reject the parameters of function types too

The rule would be shorter, "no `use` in an error". It would reject errors that hold no capability.

## Prior art

Rust: a type-erased error (`Box<dyn Error>`) is `'static` by default, so it cannot hold a reference to a value that is dropped during the unwinding. A concrete error type can hold one, and the lifetime is part of its type.

## Open questions
