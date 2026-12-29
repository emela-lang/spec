# Tail calls

A model of the guarantee of `[fn.loop]`, of the lint W3102 (emela-lang/spec#121) and of the
choices of emela-lang/spec#133. It does not use the rest of the model: `Eval.lean` has no stack to
look at, so there is a small language here, and a machine whose stack is a list of frames.

| File | Contents |
|---|---|
| `Syntax.lean` | The language, and what `spec/` explains by a rewrite: if, `&&`, `\|\|`, ensure, postfix `!`, `?` and `?T?`, the pipe |
| `Machine.lean` | The machine |
| `Position.lean` | The tail positions, "looks like a tail call", the table of #121, self calls, which calls jump |
| `Sample.lean`, `Tests.lean`, `Generated.lean` | The tests |
| `Paths.lean`, `PathsMark.lean` | The definition and the table agree |
| `Stack.lean`, `Depth.lean` | The depth of the stack |
| `Same.lean`, `Bind.lean` | What does not change the meaning, and the first rewrite of the help |
| `Grow.lean` | What stays on the stack |
| `Impl.lean` | Functions of an impl and operations of a handler (#133) |
| `Axioms.lean` | The axioms each theorem depends on |

## What is proved

| Theorem | Statement |
|---|---|
| `jump_iff_tail` | A self call jumps exactly when it is in tail position |
| `reenter` | When it jumps, the body runs again on the stack with which the function was entered |
| `depth_bound` | An activation has at most as many frames as the program has nodes, however many calls it has made |
| `only_tail_bound` | A function that makes no other call never has more than that many frames |
| `w3102_iff` | The table reports W3102 exactly where the definition does |
| `one_of_three` | A position is exactly one of: a tail call, W3102, neither |
| `label_innermost`, `innermost_unique` | The label is at the innermost escape or with, and there is one |
| `frame_stays` | The frame of an escape or a with is on the stack for as long as its target or body runs |
| `count_grows`, `walk_grows`, `walkR_grows`, `turns_all` | The functions of #121 leave two frames in each call, for every number of calls |
| `walk_elided` | Without a frame for a with without a release, the stack stays, and the list of handlers grows by one in each call |
| `mark_same` | Which calls jump, and whether a with without a release leaves a frame, does not change how a program ends or what it writes, or whether it ends |
| `bind_works`, `bind_same` | Binding the result takes W3102 away, and changes nothing else |
| `node_bound`, `self_op_same`, `choice_same` | For #133: a covered function of an impl is flat, `self.op` is the operation that runs, and the choice does not change the meaning |

That writing an escape or a with outside the recursion can change the meaning is shown by
examples (`Tests.lean`), and so is what each choice of #133 leaves growing (`Impl.lean`).

## Where the model differs

- A call that is not a self call in tail position leaves a frame. An implementation may do better.
- The language has no types. A function takes one argument, and a handler has one operation, no
  init, and is written in the with. A handler whose init opens another with a release counts as a
  handler with a release.
- A handler written in the with captures the variables around it. `spec/` declares handlers at the
  top level.
- The depth is that of the stack. What the values and the handlers take on the heap is not bounded.
- Suspension, `for`, generators, layers and named items are not modelled.
