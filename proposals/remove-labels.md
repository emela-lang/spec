---
title: Remove effect labels
authors: [Allianaab2m]
status: draft
issue:
touches: [module.resolution, effect.decl, effect.use, effect.with, effect.handler, effect.layer, effect.label, effect.host-kind, type.rules, trait.builtin, dyn.with, kw.contextual, grammar.decl, grammar.expr, lsp.hover, lsp.inlay-hint, diag.bands, diag.list, open.next]
requires: []
related: [named-item-not-by-name, handler-member-gaps, item-parentheses]
---

# Remove effect labels

## Summary

Labels (`effect L of E`, `default`, and the items `L` and `L by P` of a with) are removed. An effect and a handler, declared as any other, do what a label does.

## Motivation

A label lets a function send the same effect to different providers in different places. It is a second kind of effect, with rules of its own:

- a second form of declaration, and two contextual keywords that only it uses (`of`, `default`)
- two kinds of items of a with, which cannot be listed in a layer, and some of which cannot be named (E4105)
- a precedence of its own: `L by P` wins over `default` regardless of order
- a provision that is not written: an item that provides E also provides the `default` labels of E, but only to the body, not to the other items
- five diagnostics (E4201 to E4204, W4201)

No program in the repositories of emela-lang uses a label, except the tests of the compiler.

What a label does can be written with an effect that has the same operations, and a handler that forwards to it:

```emel
effect AuditLog {
  fn print_line(text: String) -> ()
}

handler ConsoleByAudit: Console {
  fn print_line(text) {
    log <- AuditLog
    log.print_line(text)
  }

  fn print_error_line(text) {
    log <- AuditLog
    log.print_line(text)
  }
}

fn report() -> () uses { AuditLog, Console } {
  with ConsoleByAudit { audit() } # was: with AuditLog { audit() }
  summary()
}
```

The effect goes through the functions between main and `report` in their R, as a label does. It can also have only the operations that an audit log needs. An effect with handler members is forwarded in the same way: the init of the inner handler opens the member of the other effect (`Self(file: Backup.Open(path))`).

## Proposal

Until 0.30, labels are deprecated and keep their meaning (W4202). From 0.30:

### Syntax

- The declaration `effect L of E [default]` is removed, and `of` and `default` are no longer contextual keywords.
- `by` is removed from the items of a with. It stays in `fn name by e`.

### Meaning

- `[effect.label]` is removed. The elements of R are effects, capabilities and host kinds.

In this change to the specification, the rules of labels are collected in `[effect.label]`, and the other sections of the chapters on the language no longer mention them. What 0.30 removes is then that section, the two forms in the grammar, and the rows of the diagnostics marked "Until 0.30". This is recorded in `[open.next]`.

### Typing rules

- Nothing changes for programs without labels.

## Diagnostics

- W4202 (new, until 0.30): a label is declared. At the name, once for each declaration; the uses are not reported. The help says to declare an effect and a handler that forwards.
- E4201, E4202, E4203, E4204 and W4201 are removed in 0.30. An effect written as an item of a with, which is E4202 today, is then E2106.
- E4003 is no longer reported for a label, nor E4105 for a label item, from 0.30.
- `effect L of E`, and `by` in an item of a with, are E1101 from 0.30.

## Compatibility

A breaking change, in 0.30. The warning comes in the patch release that implements it before 0.30. In the repositories of emela-lang, only tests of the compiler change.

What is lost:

- Brevity. Each effect needs one forwarding handler, and one more in the other direction to serve AuditLog by an existing handler of Console.
- `default`. Nothing provides an effect that main does not mention; main provides it explicitly.

emela-lang/spec#57 (effects with type parameters only through capabilities) adds rules for labels of such effects, and names labels as the way to use them by name. With this proposal those rules are not needed: an effect without type parameters is declared instead (`effect Hits` with the operations on an Int, served by a handler that keeps the capability of the state). emela-lang/spec#17 (a label is not a capability type) is not needed either.

## Implementation

- Before 0.30: W4202 where a label is declared.
- In 0.30: the declaration, the two kinds of items, `default` and the diagnostics are removed from the parser, the resolver, the type checker, the lowering, the formatter and the language server.

## Alternatives

- **Keep labels without `default`.** The precedence and the unwritten provision go, but the second kind of effect and its items stay.
- **Remove them in 0.30 without a warning.** No known program would notice, but programs outside emela-lang are not known, and the warning is small.
- **An item that provides an effect by name from a capability** (`E by c`, emela-lang/spec#19). It replaces the forwarding handler when the capability is at hand. It can be added later, and does not need labels.

## Prior art

## Open questions

## Decision
