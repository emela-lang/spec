# A model of the rules of effects and handlers

A Lean 4 model of the part of the specification that says which effects, capabilities and errors a
computation may use, and when a handler is set up and released. It is evidence for the review of
proposals: a rule is written as a checker, the behavior as an interpreter, and the two are
compared, by tests and by proof.

It is not the specification, and not the compiler. `spec/` decides; where the model and `spec/`
differ, the model is wrong or out of date (see "Where the model differs").

## Running it

```sh
cd model
lake build
```

The toolchain is the one in `lean-toolchain`; the model has no dependencies. The build runs every
test (`#guard`) and checks every proof. It fails when a test fails, when a proof does not check,
or when a theorem or a definition depends on anything but the three axioms of Lean's library
(`Emela/Axioms.lean`), an open proof (`sorry`) included. CI builds it when `model/` changes
(`.github/workflows/model.yml`).

## What is in it

| File | Contents |
|---|---|
| `Emela/Syntax.lean` | Types, R (effects, capabilities and errors in one set), expressions, the body of a dyn handler, declarations |
| `Emela/Check.lean` | The checker: `infer` gives the type and the R of an expression, `Decls.wf` checks the declarations |
| `Emela/Eval.lean` | The interpreter: `run` gives what leaves the program, the store, and how the run ended |
| `Emela/Sample.lean` | The declarations the tests use |
| `Emela/Items.lean` | A with of several items and layers, rewritten to withs of one item |
| `Emela/Rule1.lean` … `Rule19.lean` | One rule each: examples that are accepted and rejected, and generated programs whose run is compared with their R |
| `Emela/SoundDefs.lean` … `WfLemmas.lean` | The proof of soundness |
| `Emela/Host.lean` | The theorems about the host, errors and interruption |
| `Emela/Axioms.lean` | The axioms each theorem depends on |

The rules, and the proposals they come from:

| File | Rule |
|---|---|
| `Rule1` | Calling an operation puts what was called into R |
| `Rule2` | A with of an effect takes the name out, and puts in what the handler requires |
| `Rule3`, `Rule4` | A with of a resource does not let the resource out, with or without a name |
| `Rule5`, `Rule6`, `Rule7` | The body of a dyn handler, dyn handlers inside a `provide`, `self` and static handler members (#111) |
| `Rule8` | `with x = E` (#37), and an effect alias as an argument (#100) |
| `Rule9` | Failure and release (#111) |
| `Rule10` | `with E by x` (#74), and a `provide` in each branch (#111) |
| `Rule11` | An operation or a member uses no effect by name, and a with around a `provide` (#111, section 6 of "Meaning") |
| `Rule12` | `Io`, `Async`, host kinds and the entry (`[effect.host]`) |
| `Rule13` | External (`[effect.external]`) |
| `Rule14` | Errors and defects: `fails`, the E of opening a dyn handler, E4007 |
| `Rule15` | Interruption: where it arrives, and that a release is not interrupted |
| `Rule16` | Callbacks that the host keeps (`[ext.boundary]`) |
| `Rule17` | What an operation does does not depend on where it is called (#111, section 6 of "Meaning") |
| `Rule18` | Labels (`[effect.label]`, #74) |
| `Rule19` | A with of several items: order, overriding, `X by S`; layers (`[effect.with]`, `[effect.label]`, `[effect.layer]`) |

## What is proved

For declarations that check (`Decls.wf`) and a closed program `e` with `infer d [] e = (t, r)`,
for every amount of fuel and every moment at which an interruption arrives:

| Theorem | Statement |
|---|---|
| `sound_program` | Unless the fuel runs out, the run ends. No operation is without a provider, and no resource is used after its release. Everything that leaves the program is an effect in `r`. Every resource that was opened is released |
| `not_reached`, `no_io`, `no_wait`, `no_external` | What is not in `r`, the program does not do: without `Io` it does not reach the host, without `Async` it does not wait, without the External of a module it calls no external function of the module outside the handlers of the module |
| `pure_silent` | A computation whose R is empty lets nothing out |
| `sound_main`, `main_inside` | For a `main`, whose R has only what the host gives: the same, and no external function is called outside the handlers of its module |
| `fails_sound`, `no_fail` | When the run ends with an error, the error is in the E of the program. No error leaves a release |
| `interrupted_waits` | A computation without `Async` in its R does not end interrupted |
| `call_place`, `open_place` | For a resource held as a value: what an operation or a member of it does is the same at every place that calls or opens it. It depends on the place only in whether a release is running there. This holds for every declaration, checked or not |

The proof is by induction on the fuel of the interpreter. Its invariant says, for every provider on
the stack of a running body, that the provider is live and has what it needs.

## Where the model differs

- A static handler is a dyn handler without a parameter, a setup and a release. A `handler` with
  fields, an `init` or a `release`, and `Self(...)`, are not modelled: `dyn-handler` deprecates them
  when it is stable.
- Two function types are the same only when their effect sets are written in the same order and with
  the same repetitions, in the parameter of a function and in the arms of an `escape`. In `spec/` a
  set has no order. The model rejects more programs for this.
- A with of several items and a layer are rewritten to withs of one item (`Items`). A dyn handler
  still has withs of one item around its `provide`.
- Two items of a with that bind the same name are rejected, as the compiler does (E2109). `spec/`
  does not say it.
- Callbacks (`Rule16`) are modelled as `spec/` has them, but a pure fn takes none
  (`[ext.boundary]` allows one that has only host kinds). #124 proposes to remove callbacks.

## What is not modelled

Tasks and groups (so an interruption arrives from outside, at a moment the test chooses), type
parameters and set variables, function types in the parameters of operations, handlers of several
effects, generators, traits, and every diagnostic that is a warning.

## Changing it

- A rule that changes in `spec/` or in a proposal changes in `Check.lean` or `Eval.lean`, with
  tests in the file of the rule. Add a test that fails without the change.
- The proof is repaired after the tests pass. Do not leave `sorry`: `Axioms.lean` fails the build.
- A counterexample the model finds is reported on the proposal's pull request, with the program.
