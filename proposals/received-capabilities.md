---
title: The capabilities that a function type gives, in its result
authors: [bea4dev]
status: draft
issue:
touches: [intro.experimental, grammar.type, type.inference, type.rules, diag.list]
requires: []
related: [capability-type, capability-identity, handler-field-capability]
---

# The capabilities that a function type gives, in its result

## Summary

In the result of a function type, an effect set can have `use` alone as an element. It stands for the capabilities of the parameters that have a capability type: `fn(use State[S]) -> Node[{ use, M }]`. A function that is passed there can return a value that uses what it received. It lands as the experimental feature `received-capabilities`.

```emel
type Node[M](go: fn() -> () fails {} uses { M })

fn cell[S, M](initial: S, body: fn(use State[S]) -> Node[{ use, M }] fails {} uses {}) -> Node[M] {
  Node(go: || {
    with st = State(initial) {
      node = body(st)
      (node.go)() # inside the with of st
    }
  })
}

fn counter() {
  cell(1, |count| {
    Node(go: || {
      count.update(|n| n + 1)
      _ = dbg(count.get())
      ()
    })
  })
}
```

## Motivation

- A function that opens a handler and passes its capability to a function of the caller is common (`Generator`, a handler with a body, a part of a screen with a state). `[type.rules]` quantifies the capability at the function type: "A closure checked against such a type receives an unknown set, which cannot be in its result. The set may be in its R".
- So the function can use the capability while it runs, and cannot return a value that uses it later, although the caller of the function may well use that value before the with ends. In `cell` above, the value that `body` returns is a description of what to do, and `cell` does it inside the with. Written with `Node[M]`, `counter` is E4405.
- What the types lack is a way to say so. In the type of `body`, nothing can name the capability, since it has no name there.

### What the current specification allows

- `body` returns nothing, and does the work itself: `fn(use State[S]) -> ()`. What it does then cannot be put together with other parts before it runs, and cannot be run again.
- The capability is replaced by an effect by name, `fn() -> Node[{ State[S], M }] uses { State[S] }`. Two states of the same type then reach each other's readers, which is what named items avoid (`state-handler`).

## Proposal

### Syntax

```ebnf
effect_item = type_ref [ "[" type { "," type } "]" ] | upper_name | "use"
```

- `use` alone as an effect_item is followed by `,` or `}`. It can be written only in an effect set in the result type of a function type that has a capability type among its parameters (E1118), also inside type arguments and nested types of that result, and not in the `uses` or `fails` of that function type, nor in the parameters.
- It belongs to the innermost function type whose result it is in.

### Typing rules

In `[type.rules]`, for a function type F whose parameters have capability types with the quantified sets `Q1, ..., Qn`:

- An effect set `{ use, X }` in the result of F is `{ Q1, ..., Qn, X }`.
- The set of a capability-bound type in the parameters is not among them. In `fn(use Desk, Ticket) -> Node[{ use, M }]`, `use` stands for the set of `use Desk` only, and `fn(Ticket) -> Node[{ use, M }]` is E1118.
- A closure checked against F receives unknown sets, as today. They may be in its result where F has them. Anywhere else in the result, it is E4405, as today, and so is the set of a capability-bound type anywhere in the result.
- A call of a function of type F gives the sets of the arguments to `Q1, ..., Qn`, also in the result. So in `node = body(st)`, node is a `Node[{ st, M }]`. It cannot leave the with of st (`[effect.escape]`), with no rule added.

The R of F always has the quantified sets, so nothing is written there.

### Meaning

None.

## Diagnostics

- [ ] E1118 (new): `use` alone in an effect set where no function type gives it a meaning. The message is `` `use` alone can be written only in the result of a function type that receives a capability``, and the help ``= help: write it as in `fn(use State[Int]) -> Node[{ use, M }]` ``.
- [ ] E1102: in a module that does not enable the feature, `use` alone in an effect set is E1102 at `use`, as today, with the note of the feature and ``= help: enable it with `received-capabilities = true` in the `[experimental]` of `Pome.toml`, or with `--experimental-received-capabilities` `` (`[intro.experimental]`).

A type is shown with `use` where an effect set in the result of a function type has those sets (`[type.inference]`).

## Compatibility

Adds a form. `use` followed by `,` or `}` in an effect set is a syntax error today.

## Implementation

- `emela-syntax` (the element and E1118), `emela-types` (`decl/lower.rs`: filling in the sets that the function type quantifies; `body/capabilities.rs`: keeping them in the result where they are written). About 60 lines.
- It is implemented in `calyx-reloaded` of bea4dev/emela, without the experimental feature, with the code E1512, and with the sets of capability-bound types in `use` where the function type has a capability type too.

## Alternatives

- **Allow the capability in the result of every function type.** The caller of a function `fn(use State[S]) -> A` would then get an A that may hold the capability, without a sign of it in the type. Each such call would have to be checked for what its type variables hold, and a signature that is safe today would not be.
- **A name for each capability in a function type** (`fn(st: use State[S]) -> Node[{ st, M }]`). It says which one, where a function type gives several. Names of parameters in function types do not exist, and a set that names a value needs rules for shadowing and for equality of types. It can be added later: `use` stays the short form for all of them.
- **A word of its own** (`Node[{ received, M }]`). It is clearer to one who meets it the first time. `use` is the word that the parameter has (`use State[S]`), so the two are seen to belong together, and no word is added.
- **`use` for the sets of capability-bound types too.** The word would then stand for a parameter that is not written with it.
- **A type parameter for a capability set** (`[C]`, `fn(use[C] State[S]) -> Node[{ C, M }]`). The set would have to be quantified at the function type and not at the fn, which needs its own notation.

## Prior art

Capture types of Scala 3 name the parameter in the capture set of the result (`(x: C^) -> T^{x}`).

## Open questions

## Decision
