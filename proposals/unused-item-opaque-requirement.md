---
title: No warning about an unused item when another item may require it
authors: [Allianaab2m]
status: draft
issue:
touches: [effect.label]
requires: []
related: [remove-labels, closure-r-by-caller]
---

# No warning about an unused item when another item may require it

## Summary

W4201 reports an item `X by S` of a with that nothing uses. It is no longer reported when a requirement of another item in the same with includes an opaque effect set, which may contain X. Until now only an opaque set in the R of the body stopped it.

## Motivation

`go` runs `job` as a task, and silences its audit log:

```emel
effect Logger {
  fn info(msg: String) -> ()
}

effect AuditLog of Logger

fn go(job: fn() -> ()) {
  with AuditLog by Silent, tasks = Tasks() {
    tasks.start(job).join()
  }
}
```

The compiler warns about the item that does it (`0.30.0-dev+68d9b05`):

```
warning[W4201]: label `AuditLog` is listed here but never used
```

The item is used. When `job` writes to AuditLog, `Silent` serves it, and nothing is printed (checked on js). An author who follows the warning and removes the item lets the audit log of `job` out.

`[effect.label]` leaves out the warning when the R of the body includes a hidden set, because the set may contain X. In `go` the hidden set of `job` is not in the R of the body: `tasks.start(job)` adds only the capability `tasks` to it. The set is in the R of the group, which the group requires and the other items of the same with provide (`[task.group]`). The rule looks at these requirements for X itself, but not for a set that may contain X.

## Proposal

### Syntax

No change.

### Meaning

No change. Only a warning changes.

### When W4201 is reported

An item `X by S` is reported when both of these hold:

- X is neither in the R of the body nor in a requirement of another item in the same with. This is the current rule.
- Neither the R of the body nor a requirement of another item in the same with includes an opaque effect set: a set type parameter, or the hidden set of a parameter's function type. The current rule has this condition for the R of the body only, and names only the hidden set. The compiler already treats a set type parameter there in the same way.

| The with | Now | With this proposal |
|---|---|---|
| `with AuditLog by Silent, tasks = Tasks() { tasks.start(job).join() }`, `job: fn() -> ()` | W4201 | None |
| The same with `job: fn() -> () uses { R }` | W4201 | None |
| `with AuditLog by Silent, bg = Task.Background(on_failure: \|_\| ()) { bg.start(job) }` | W4201 | None |
| `with Logger by Silent, tasks = Tasks() { tasks.start(job).join() }` | W4201 | None |
| `with AuditLog by Silent { job() }` | None | None |
| `with AuditLog by Silent { step() }`, where `step` uses only Logger | W4201 | W4201 |
| `with AuditLog by Silent, tasks = Tasks() { tasks.start(step).join() }` | W4201 | W4201 |
| The same with `tasks.start(job)`, `job: fn() -> () uses { Logger }` | W4201 | W4201 |
| `with tasks = Tasks() { with AuditLog by Silent { tasks.start(job).join() } }`, `job: fn() -> ()` | W4201 | W4201 |

The column "Now" was checked with `0.30.0-dev+68d9b05`. In the last row the group is outside the with of the item, so the item does not serve `job`, and the warning is right.

## Diagnostics

- W4201: reported in fewer places. Its code, message and position do not change.

## Compatibility

No program stops compiling or changes meaning. A warning disappears, so the change can be released in a patch.

An item that is really unused is no longer reported when a task of the same with runs a function whose effects are unknown. The rule for the R of the body already accepts this.

## Implementation

- emela-types: `unused_providers` in `body/effects.rs` returns early when the R of the body has an opaque set. For each item, it also has to look for one in the requirements of the other items, which it already receives.
- No prototype.

## Alternatives

- **Report it with a weaker message ("may be unused").** The author cannot act on it: whether X is used is decided by each caller.
- **Leave out the warning whenever the with has a group or a background.** It would lose the warning in the rows above where the requirements of the group are fully known.

## Prior art

Not surveyed.

## Open questions

## Decision
