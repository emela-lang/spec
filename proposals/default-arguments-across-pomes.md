---
title: "Default values belong to the Pome of the call"
authors: [Alliana]
status: draft
issue:
touches: [fn.args, lsp.completion, diag.list]
requires: [default-arguments]
related: [experimental-features]
---

# Default values belong to the Pome of the call

## Summary

A call can leave out a parameter that has a default value only in a module that enables the experimental feature `default-arguments`. In a module that does not, the call passes every parameter (E3101), also when the fn is in a Pome that enables the feature. The messages of E3201 and E4301 in a default value are decided too.

## Motivation

`[module.pome]` checks each Pome with its own `[experimental]`, and says that a feature that changes meaning across Pome boundaries states in its own rules what happens when the settings of two Pomes differ. `default-arguments` is such a feature: the default value is written in one Pome, and the call that leaves the parameter out is in another. `[fn.args]` does not say what happens.

```emel
# github.com/acme/db enables default-arguments
pub fn connect(host: String, port: Int = 5432) -> String { "#{host}:#{port}" }
```

```emel
# A Pome that depends on it and does not enable the feature
import Db

fn local() -> String { Db.connect("localhost") }
```

If the call compiles, the second Pome depends on an experimental feature that it has not enabled. Any version MAY change or remove the feature (`[intro.experimental]`), and the author of the second Pome is not told.

`[diag.list]` does not say either how E3201 and E4301 are written for a default value. The forms that it has name the fails clause and the uses clause, but the E and R of a default value are empty whatever the clauses of its fn say. Following the help to extend them does not remove the error.

## Proposal

### Meaning

- Whether a call can leave a parameter out is decided by the module of the call. In a module that does not enable `default-arguments`, no parameter has a default value: every call passes every parameter.
- The declaration does not change. A Pome that enables the feature can publish fns with default values, and a Pome that does not enable it can call them with every argument, or use them as function values.
- Signature help (`[lsp.completion]`) shows no default value in a module that does not enable the feature.

## Diagnostics

- [ ] E3101: in a module that does not enable the feature, a call that leaves out a parameter is reported as for a fn without default values: ``wrong number of arguments: `connect` takes 2, found 1``. When the call would be accepted with the feature, it has the note of the feature and the help that enables it, as E1101 has.
- [ ] E3201: an error in a default value is reported in the form without a fails clause (``unhandled error `Boom` ``), with ``= help: handle it with `escape` ``.
- [ ] E4301: an effect in a default value is ``default values cannot use effect `Config` ``, with ``= help: provide it with `with` ``.

## Compatibility

No program that uses only stable features changes. The rule applies only to a call of a fn of another Pome that enables the feature.

## Implementation

- `emela-types`: a call looks at the default values of the fn only when its module enables the feature.
- The messages of E3201 and E4301 are implemented in emela-lang/emela#1770.

## Alternatives

- **The Pome of the declaration decides.** The call compiles in every Pome. A Pome then uses an experimental feature without enabling it, and stops compiling when the feature changes.
- **A warning at the call.** The program still depends on the feature, and the fix is to write the argument, which E3101 already asks for.
- **An error at a `pub` fn with a default value.** A Pome could not try the feature in the place where it is most useful, its public API.

## Prior art

A language edition or feature gate that is chosen per compilation unit decides what can be written in that unit, not what the units that it uses have written.

## Open questions

## Decision
