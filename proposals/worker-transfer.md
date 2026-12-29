---
title: A Transferable bound for data copied between separate heaps
authors: [Nyanziba]
status: draft
issue: emela-lang/spec#3
touches: [glossary.terms, intro.experimental, trait.builtin, trait.transferable (new), task.parallel, lib.prelude, diag.list, open.list]
requires: []
related: [task, capability-trait, capability-identity, bytes, array, host-side-effects]
---

# A Transferable bound for data copied between separate heaps

## Summary

The experimental feature `transferable` adds a compiler-checked bound `[A: Transferable]` for data that can be copied between separate heaps. It checks the whole type, including the fields of every variant. This proposal leaves task scheduling and the design of a worker API open.

## Motivation

A point-cloud processing job takes a frame containing a sequence number and a `Bytes`. The producer may get those bytes from a device. A consumer on a separate heap needs the data and must not inherit the producer's access to the device.

```emel
import Std.Bytes.{Bytes}

type Frame(sequence: Int, data: Bytes)

fn keep[A: Transferable](x: A) -> A {
  x
}

fn forward(frame: Frame) -> Frame {
  keep(frame)
}
```

The bound on `keep` lets a library check its input at the call site. The body simply returns its argument. A future launch or messaging operation would also have to perform the copy.

A function in a field raises a different problem. A function can rely on a heap-local environment even when applying it has no effects. The following use of `keep` must fail at the reference in `example`.

```emel
type Envelope(job: fn(Int) -> Int)

fn keep[A: Transferable](x: A) -> A {
  x
}

fn example(data: Envelope) -> Envelope {
  keep(data)
}
```

The effect of computing a value and what that value contains are independent. A program can already extract the data it needs, or convert it to `Bytes` explicitly. Requiring that representation everywhere would force each caller to choose an encoding and obscure which field made a request unsuitable.

## Proposal

### Syntax

Set `transferable = true` in the `[experimental]` table of `Pome.toml` or pass `--experimental-transferable` for one command. `Transferable` is a built-in trait of the Prelude with no functions. The existing syntax for bounds and supertraits (`[grammar.decl]`, `[trait.call]`) suffices.

### Meaning

A value of a qualifying type can be represented on the receiving heap without holding a reference to the sending heap. The bound concerns the logical value. It prescribes no byte layout, allocation strategy or transport.

The proposed scope is the data rule in question 1 of emela-lang/spec#3. If a later operation accepts a start argument, a message, a result or an error payload, it can impose this bound independently on each. If it separates code from its captured data, that data needs the same check. Sending a function value itself is excluded.

No existing operation begins transferring data. This proposal adds no launch syntax, channel, thread, or implicit coercion. `[open.list]` item 13 remains open for the execution model and the operations to which a bound would apply.

### Typing rules

The rules in `[trait.transferable]` let the compiler decide from the type alone. The caller needs no access to a value's current contents.

- Check every constructor. If an enum has an empty variant and a variant carrying a function, the type fails even when the supplied value is the empty variant.
- Check every type argument, including arguments supplied on a recursive edge. This conservative rule lets a checker inspect the declaration once under the assumption that its parameters qualify. It need not expand a growing sequence of types.
- Treat a capability, a type declared with `uses`, a host object, and every function as local. The explicit exceptions for `Std.Bytes` and `Std.Array` identify the bundled declarations. A user declaration named `Bytes` gets the ordinary rules.
- Reject other opaque types, even in their defining module. This prevents their private representation from becoming an implicit public promise.
- Use an ordinary type parameter's bounds, including supertraits. A single error value qualifies if its fields do. An error set cannot carry the bound.

The check takes place after inferring the types of the group and before generalization (`[type.inference]`). Consider `fn alias() { keep }`. Generalizing the unknown argument of `keep` without its bound would let `alias()(f)` pass a function `f` to `keep`. The experiment requires enough information to check the bound at the reference. The author can write `fn alias[A: Transferable]() -> fn(A) -> A { keep }` to preserve polymorphism. A local binding of `keep` followed by an application to an `Int` in the same body needs no annotation.

## Diagnostics

- E3302 at the reference when the instantiated type fails the bound. In the second example, report ``type `Envelope` does not implement `Transferable` `` and identify `Envelope.job` and the function value in a note. A `derive Transferable` is also E3302.
- For an undetermined type in this check, E3302 suggests a type annotation or a bounded parameter.
- E3312 for an explicit `impl` of the built-in trait. No user declaration can override the structural rule.
- E4408 for the bound on an error set or effect set parameter.
- The experimental feature note follows `[intro.experimental]`. With the feature disabled the built-in name is absent, and the usual name resolution rules apply.

## Compatibility

This is opt-in. The experiment introduces no keyword and changes no calling convention. Code that already defines its own trait named `Transferable` continues to use that definition without enabling the experiment. Making the name generally available would need a separate compatibility review.

## Implementation

The prototype registers the experimental name in `emela-resolve` and `emela-driver`. `emela-types` checks the resolved declaration identities and traverses constructor fields, following a declaration only once per obligation. It checks arguments at each occurrence. A failed check carries the reason to the diagnostic at the reference. The existing compiler pipeline erases the bound. No target-specific code is needed.

A frame containing an empty `Bytes` passed through `keep` preserved its sequence number and byte length on JS, native and WASM. The second example produced E3302 with the field name. The accompanying implementation pull request gives the reproduction commands.

A separate Lean 4 model motivated checking nested fields. With a check of the outer constructor alone, a pair containing a reference lets the receiver update a cell owned by the sender. For a small calculus of integers, bytes, pairs and local references, a recursive check excludes that execution for every finite interleaving. The calculus covers neither the full set of data declarations here nor the compiler and backends. In particular the treatment of opaque and recursive data above is a design choice.

## Alternatives

- Reuse the external function boundary (`[ext.boundary]`). It accepts host objects and certain callbacks, and excludes useful data such as lists.
- Require `Encode` and `Decode`. A user-defined conversion can discard a field or reconstruct a different value. Implementing those traits alone cannot establish separation or preservation of the original value.
- Require a pure function. `Pure` constrains an effect set. It cannot distinguish the two payloads above, and requiring purity of the producer would exclude reading data from a device.
- Require explicit opt-in for every data declaration. This gives an author control over a public promise. The proposed experiment instead checks transparent data automatically and leaves opaque types for a later decision.
- Infer a `Transferable` bound when generalizing a type variable. This would accept more programs but would also require a decision about inferred bounds on constants (`[open.list]` item 57).

## Prior art

The built-in constraints `Capability` (`[trait.builtin]`) and `Pure` (`[type.effect-bound]`) already use the ordinary bound syntax and reserve the decision for the compiler. `[trait.derive]` checks the fields of all constructors for the traits it derives.

## Open questions

- Should a module be able to opt an opaque data declaration into a checked promise without revealing its fields?
- Should a later revision relax the requirement on a type argument that contributes no field to any possible value?
