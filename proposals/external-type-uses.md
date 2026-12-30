---
title: A host type is not bound to a capability
authors: [Allianaab2m]
status: draft
issue: emela-lang/spec#174
touches: [kw.annotation, type.rules, ext.host-type, trait.builtin, grammar.decl, task.group, api.std.task, diag.list]
requires: []
related: [capability-identity, remove-callbacks, concurrency-primitives, bytes]
---

# A host type is not bound to a capability

## Summary

An `@external type` can no longer have `uses E` (E5007). A capability-bound type is then never a boundary type, and its values cannot leave the with of the capability through an external function. `Task` of `Std.Task`, whose values the runtime represents, is declared with `@intrinsic` instead of `@external`.

## Motivation

A value of a capability-bound type lives only while a capability of E does (`[type.rules]`). An `@external type` is a boundary type even when it has `uses E` (`[ext.boundary]`), and a value received from an external function does not record the capability it came from. So a value that is given to the host and taken back leaves the with:

```emel
@external
type Handle uses Files

handler HostFiles: Files {
  release {
    close_all()
  }

  fn count() {
    0
  }
}

handler Keeper: Keep {
  fn keep() {
    with HostFiles() {
      hold(open_handle("a"))
    }
    with HostFiles() {
      _ = dbg(read_handle(give()))
    }
  }
}
```

`open_handle`, `hold`, `give`, `read_handle` and `close_all` are external functions, and `give` returns the value that `hold` kept. With compiler 0.30.0-dev+2cbae3e on JS, this passes the check and reads a resource that the release has closed (`"closed: a"`). On the native target a value of an `@external type` is a `void *` (`[ext.host-type]`), so a pointer that has been freed is given to C.

A `Task[Int]` leaves its group in the same way. Joining it in another group passes the check, and the program ends with `interrupted`.

E5006 of `remove-callbacks` does not stop this: `Handle` and `Task` are both declared with `@external type`, so they count as boundary types.

The cause is that the two parts of the declaration disagree on who makes the values:

- The host makes the values of an `@external type`. Emela cannot construct one (`[type.rules]`).
- A value of a type with `uses E` is made only inside a handler that implements E, and records its capability (E4407).

## Proposal

### Meaning

- An `@external type` cannot have `uses E`. Writing it is a compile error (E5007).
- The only types declared by a user that are boundary types are `@external type`s, so a capability-bound type is never a boundary type. The rules of `[ext.boundary]` do not change.
- An `@intrinsic` type can have `uses E`. The runtime makes its values, and they record the capability as results of its operations.
- `Task` is declared as `@intrinsic pub type Task[A] uses Tasks`. It is not in the list of boundary types, so writing it in the declaration of an external function or giving it to a type parameter of one is E5006, and writing it as the type of a parameter or the return value that an `@export` fn exposes to the host is E5101. The first parameter of an entry adapter is not exposed (`[ext.entry]`), so its function type can still contain `Task`. Nothing else about the use of `Task` changes.
- `dbg` shows a value of `Task` as `<task>` (`[trait.builtin]`), in line with `<state>` and `<queue>` for the State and the Queue that the runtime holds. Today the rule for an `@external type` makes it `<external Task>`.

### Binding a resource of the host to a capability

An `@external type` that is not bound is wrapped in a capability-bound type:

```emel
effect Files {
  fn open(path: String) -> Handle
  fn read(h: Handle) -> String
}

@external
type RawHandle

pub opaque type Handle(raw: RawHandle) uses Files

handler HostFiles: Files {
  fn open(path) {
    Handle(open_handle(path))
  }

  fn read(h) {
    read_handle(h.raw)
  }
}
```

This works with the current compiler. `Handle` follows the rules of E4407 and E4405.

`h.raw` is not bound, so once taken out it can leave the with. With `pub opaque type`, only the module that declares the type can take it out (E2105). Not letting `raw` out inside that module is up to its author, and the types do not check it.

## Diagnostics

- E5007 (new): an `@external type` has a uses clause. At the uses clause.
  - message: ``host type `Handle` cannot have a `uses` clause``
  - note: ``= note: the host makes its values, so they do not record a capability of `Files` ``
  - help: ``= help: declare the host type without `uses`, and wrap it: `pub opaque type Handle(raw: RawHandle) uses Files` ``
- E1204 (a message and a help are added): for a type with a uses clause that has no fields, no `@external` and no `@intrinsic` (`type Handle uses Files`), the diagnostic does not ask for `@external`, since following it would lead to E5007.
  - message: ``a type with a `uses` clause needs fields``
  - help: ``= help: write its fields: `type Handle(raw: RawHandle) uses Files` ``

## Compatibility

- A program with `@external type ... uses E` stops compiling. It is rewritten by wrapping the host type as above.
- A program that gives a `Task` to an external function, or takes one from it, stops compiling. It joins the task and gives the value.
- `dbg` shows a `Task` as `<task>`. The current compiler shows `undefined` on JS, which is not what the specification says today either.
- In the bundled sources, `Task` is the only `@external type` with a uses clause.
- The change is breaking, so it lands in a minor release. It rejects wrong programs and the rewrite is small, so it is not an experimental feature first.

## Implementation

- `emela-core`: declare `Task` with `@intrinsic` in `lib/std/task.emel`, and add it to the table of built-in types. `scheduler_types` in `lower/fiber.rs` replaces `Task` with the type `Child` of the scheduler; check that it still does with the new declaration.
- `emela-syntax`: add E5007 to the checks of an `@external type` in `validation.rs`, and give E1204 its own message and help for a type with a uses clause.
- `emela-types`: do not count the `@intrinsic` type `Task` as a boundary type in the check of E5006.
- `dbg` on each target: show a `Task` as `<task>`.
- There is no prototype yet.

## Alternatives

- Allow the declaration, and leave an `@external type` with `uses` out of the boundary types. One rule, that a value bound to a capability does not cross the boundary, would do, and the declaration of `Task` could stay. Not proposed: a user would have no way to get a value of such a type. The declaration would compile and be of no use, and the error would be reported at the external functions instead.
- Keep it a boundary type, and treat receiving a value from an external function as constructing it: allowed only inside a handler that implements E, with the value recording `self`. No wrapping type would be needed. Not proposed: it needs rules for a type argument that is a capability-bound type, for an external function referred to as a value, for the parameters of an `@export` fn, and for giving a value received as an argument of an operation to an external function. It can be added after this proposal without breaking programs.
- Change only the declaration of `Task`. The path through an `@external type ... uses E` of a user would remain.
- Record the capability in the value taken out by `h.raw` too. The type of the field is not bound, so this needs rules for a set that is decided by how a value was taken out. `opaque` already limits this to one module.

## Prior art

- Hiding a representation behind an abstract data type: the raw handle stays inside a module, which exports only the type that carries the rule of its lifetime.

## Open questions

## Decision
