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
| `Emela/Rule1.lean` … `Rule20.lean` | One rule each: examples that are accepted and rejected, and generated programs whose run is compared with their R |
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
| `Rule18` | A program that does not end, and one that does what the host answers |
| `Rule19` | State (`[effect.state]`): no capability leaves its with through a state |
| `Rule20` | Errors with a field (`[type.rules]`): no capability leaves its with in an error, also one that a declaration states with `fails` |

## What is proved

For declarations that check (`Decls.wf`) and a closed program `e` with `infer d [] e = (t, r)`,
for every amount of fuel, every moment at which an interruption arrives, and whatever the host
answers with:

| Theorem | Statement |
|---|---|
| `sound_program` | No operation is without a provider, and no resource is used after its release. Everything that leaves the program is an effect in `r`, also when the fuel runs out first. When the run ends, every resource that was opened is released |
| `seen_sound` | The part of it about what leaves the program, for a run that ends and for one whose fuel runs out |
| `not_reached`, `no_io`, `no_wait`, `no_external` | What is not in `r`, the program does not do: without `Io` it does not reach the host, without `Async` it does not wait, without the External of a module it calls no external function of the module outside the handlers of the module |
| `pure_silent` | A computation whose R is empty lets nothing out |
| `sound_main`, `main_inside` | For a `main`, whose R has only what the host gives: the same, and no external function is called outside the handlers of its module |
| `fails_sound`, `no_fail` | When the run ends with an error, the error is in the E of the program. No error leaves a release |
| `interrupted_waits` | A computation without `Async` in its R does not end interrupted |
| `call_place`, `open_place` | For a resource held as a value: what an operation or a member of it does is the same at every place that calls or opens it. It depends on the place only in whether a release is running there. This holds for every declaration, checked or not |

A program that does not end runs out of every amount of fuel. As `Err.fuel` has what left the
program by then, the theorems say what such a program does, too. They do not say that a program
ends.

The answers of the host are a list, given before the run (`St.host`), and `0` after its end. That
is every host, also one that answers by what the program did before: a run with a given amount of
fuel gets finitely many answers, and they are such a list.

What a state holds is typed by the place of the state, and the type does not change while the
state lives. So a value that is read has the type that the checker gave, and the capabilities in
it are in R where it is used.

An error is typed as a value is: the type of its field, with the resources that E says it may
carry (`Decls.errTy`). So what the arm of an `escape` holds has the type that the checker gave.

The proof is by induction on the fuel of the interpreter. Its invariant says, for every provider on
the stack of a running body, that the provider is live and has what it needs.

## Where the model differs

- A static handler is a dyn handler without a parameter, a setup and a release. A `handler` with
  fields, an `init` or a `release`, and `Self(...)`, are not modelled: `dyn-handler` deprecates them
  when it is stable.
- Two function types are the same only when their effect sets are written in the same order and with
  the same repetitions, in the parameter of a function and in the arms of an `escape`. In `spec/` a
  set has no order. The model rejects more programs for this.
- A state (`Rule19`) has a name, and the type of what it holds is written with the resources that
  the compiler would infer. `with State(0) { ... }`, which provides `State[S]` by name, is written
  `with x = State(0)`: a handler that uses a state is a dyn handler that is given it, or opens it
  around its `provide`. A parameter of type `use State[S]` takes only a state whose content names
  no capability. `update(f)` is a `get` and a `set`; that nothing runs between them is a matter of
  tasks.
- An error (`Rule20`) has one field or none, and an arm takes every value of its error. What an
  error in a `fails` clause carries is not in the specification (emela-lang/emela#1066). The model
  takes the rule for a capability type in a result type: the capabilities of the parameters that
  have the type of the field. An operation has no such parameter here, so the errors it states
  carry nothing, and its body does not raise one with `self` or with something captured.
- Callbacks (`Rule16`) are modelled as `spec/` has them, but a pure fn takes none
  (`[ext.boundary]` allows one that has only host kinds). #124 proposes to remove callbacks.

## What is not modelled

Tasks and groups (so an interruption arrives from outside, at a moment the test chooses), type
parameters and set variables, function types in the parameters of operations, labels, layers,
generators, traits, an external function that does not return or answers with a value that is not of
its type, and every diagnostic that is a warning.

## Changing it

- A rule that changes in `spec/` or in a proposal changes in `Check.lean` or `Eval.lean`, with
  tests in the file of the rule. Add a test that fails without the change.
- The proof is repaired after the tests pass. Do not leave `sorry`: `Axioms.lean` fails the build.
- A counterexample the model finds is reported on the proposal's pull request, with the program.
