---
title: Earlier items in the tasks of a group bound by name
authors: [Alliana]
status: draft
issue: emela-lang/spec#117
touches: [effect.with, task.group]
requires: []
related: [bind-by-name-provider, task, capability-identity, named-item-not-by-name]
---

# Earlier items in the tasks of a group bound by name

## Summary

The type arguments of an item `x = Tasks` or `x = Spawn` are those of the group or the background that it binds. When an item without a name of the same with opens that group, the tasks started through x can use the capabilities of the named items written before the group, as the tasks started through its name can.

```emel
fn one_with() {
  with l = Quiet, Tasks(), tk = Tasks {
    tk.start(|| l.info("1")).join()
  }
}
```

## Motivation

The program above is E4405 today (``capability `l` leaves the `with` that made it``). The same task can be started in the same group in three other ways:

```emel
fn opened_with_a_name() {
  with l = Quiet, tk = Tasks() {
    tk.start(|| l.info("1")).join()
  }
}

fn by_name() {
  with l = Quiet, Tasks() {
    tk <- Tasks
    tk.start(|| l.info("1")).join()
  }
}

fn bound_inside() {
  with l = Quiet, Tasks() {
    with tk = Tasks { tk.start(|| l.info("1")).join() }
  }
}
```

`[effect.with]` says: "The type arguments of `Tasks` and `Task.Background` can contain the capabilities of the named items written before them in the same with, and not of those written after them." Both names are those of handlers. The rule was written before an item could bind a group (`x = Tasks`, `bind-by-name-provider`), and does not say what holds for one.

It cannot be answered by reading "written before them" for the item `x = Tasks` itself. What matters is when the group ends, and the group is not opened there. The next section has the counterexamples.

## Proposal

### Syntax

None.

### Meaning

The releases run in the reverse order of initialization (`[dyn.with]`). A task can run until the release of its group has ended, so it can use what is released after the group: what the items before the group make. It does not matter through which capability, or by which name, the task was started.

| Items of the with | Can a task started through `tk` use `l`? | Why |
|---|---|---|
| `l = Quiet, Tasks(), tk = Tasks` | Yes | `l` is released after the group |
| `Tasks(), l = Quiet, tk = Tasks` | No (E4405) | `l` is released before the group, although it is written before `tk` |
| `l = Quiet, tk = Tasks`, with the group in a with outside, or given by the caller | No (E4405) | The group and its tasks outlive this with |
| `l = Quiet, a = Tasks(), tk = Tasks` | No (E4405) | `a` provides nothing by name, so `tk` binds a group outside |

### Typing rules

- The type arguments of an item `x = Tasks` or `x = Spawn` are those of the group or the background that it binds.
- When an item without a name of the same with opens it (`Tasks()`, `Task.Background(...)`), they can contain the capabilities of the named items written before that item, and not of those written after it, wherever `x = Tasks` is written.
- Otherwise the type arguments are fixed outside the with, and contain no capability that the with makes and no identity that it gives.

This is the relation that a requirement `Tasks[E1, R1]` and the group `Tasks[E2, R2]` that satisfies it already have (R1 ⊆ R2, `[task.group]`).

The group still cannot have a task that uses the group itself. x is an identity of the group. Written after it, x is not among the items that the type arguments can contain (E4405). Written before it (`tk = Tasks, Tasks()`), x is ordered after the group by its requirement, and a group whose type arguments contain x is ordered after x, which is a cycle (`[dyn.with]`, E4101).

Other effects need no such rule. The type arguments of `Queue(...)`, for example, cannot contain the capabilities of the items of the same with in the first place.

## Diagnostics

None are added. E4405 is not reported any more for the first row of the table.

## Compatibility

Only programs that are E4405 today change: they compile. No program changes its meaning.

## Implementation

- `emela-types`: the set type arguments of an item that opens a group are recorded with its position (`item_set_vars`), and may contain the capabilities of the items before that position (`check_leaks` and `check_task_items` in `body/errors.rs`). Those of `x = Tasks` are not recorded. They get the position of the item that opens the group, when it is in the same with.
- The generated code does not change: the requirement of `x = Tasks` already orders the item after the group.

There is no prototype. Every row of the table, the three other forms, and `tk = Tasks, Tasks()` (E4101) were run with emela 0.30.0-dev (`85a1898`). Only the first row differs from this proposal.

## Alternatives

- **Leave it E4405, and say so.** Safe, but the message is wrong for this program, where nothing leaves the with. The way out is to replace two items by one (`tk = Tasks()`), and that does not work when functions in the body also use Tasks by name.
- **Allow the items written before `x = Tasks`.** The second and the third row of the table would then be accepted, and a task could use a handler that has been released.
- **A warning for `Tasks(), tk = Tasks`**, since one item often does. Not when functions in the body use the group by name.

## Prior art

Region systems let a computation use a resource of a region that encloses its own. The order of the items makes each item enclose those after it.

## Open questions

- If #57 is adopted, effects with type parameters are not used by name, and `x = Tasks` becomes a compile error (E4306). This proposal then has no subject. Is it worth adopting before that is decided (recommended: decide #57 first)?

## Decision
