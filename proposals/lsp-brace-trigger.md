---
title: Completion after an opening brace
authors: [Alliana]
status: implemented
issue:
touches: [lsp.capabilities, lsp.completion]
requires: []
related: []
pr: 191
decided: 2026-12-31
implementation: emela-lang/emela#1787
---

# Completion after an opening brace

## Summary

`{` becomes a completion trigger character of the language server, next to `.` and `@`. A request triggered by `{` returns candidates only where the brace opens the names of an import, an effect set or an interpolation, and nothing where it opens a block or a body.

## Motivation

`[lsp.completion]` defines the candidates inside `import A.{`: the pub definitions of module A. An editor does not ask for them when the brace is typed, because `{` is not a trigger character (`[lsp.capabilities]`):

```emela
import Std.Command.{}
```

With the cursor between the braces, nothing is shown until the user types the first letter of a name or asks for completion by hand. The names of a module are what the user wants to see at this point, often without knowing how they begin. The `.` before the brace already shows the next segments of the module name, so the list stops one character before it is needed. The braces of `uses {` and `#{` have the same gap.

## Proposal

### Meaning

- The completion trigger characters are `.`, `@` and `{`.
- When the request has `{` as its `triggerCharacter`, the server returns the candidates of the position if the `{` opens one of the following, and an empty list otherwise:
  - the names of an `import` (`import A.{`)
  - an effect set, after `uses` or written as a type argument (`uses {`, `Tasks[E, {`)
  - an interpolation of a string (`"#{`)
- Requests that are not triggered by `{` do not change. Completion asked for by hand after the `{` of a block returns all candidates of the position.

The restriction is needed because `{` most often opens a block or a body (`fn main() {`, `match x {`, `enum E {`). The next key there is usually Enter, which accepts the selected candidate in many editors when a list is open.

## Diagnostics

None.

## Compatibility

No program changes meaning. Clients read the trigger characters from the response to `initialize`, so no editor extension has to change.

## Implementation

`emela-lsp`: add `{` to the trigger characters, and look at the `context` of the request. `emela-driver`: decide from the text before the cursor what the `{` opens. A prototype does this, with tests for each of the places above and for the braces of blocks and bodies.

## Alternatives

- Adding `{` without the restriction. A list would open at the start of every block, and Enter could insert a candidate instead of a line break.
- Returning candidates after `{` only in an `import`. The candidates of an effect set and an interpolation are defined as well, and their braces do not open a block.
- Handling `{` in each editor extension. Every editor would need its own setting for what the server can declare once.
- No change: the user types a letter or asks for completion by hand.

## Prior art

Trigger characters and the trigger kind of a completion request are part of the Language Server Protocol (`CompletionOptions.triggerCharacters`, `CompletionContext`).

## Open questions

## Decision

Adopted by Allianaab2m without the approval of the language's author or of two members of the Core team.
