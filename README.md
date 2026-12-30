# The Emela specification

The specification of Emela (the language, the standard library, the targets and the tools) and the proposals that change it. `spec/` here is the specification itself; every change to it is made in a pull request to this repository. A change that alters meaning comes with a proposal, and two members of the Core team, or the language's author alone, adopt it by approving the pull request. Anyone can write one, from a branch or from a fork, and every step is the same for a person and for an LLM.

[emela-lang/emela](https://github.com/emela-lang/emela) (the compiler and the tools) has a copy of `spec/` that emela-bot updates from here (see "The copy in emela-lang/emela").

## Layout

| Path | Contents |
|---|---|
| `spec/` | The specification. Its layout and rules are in `spec/README.md` |
| `proposals/<slug>.md` | Proposals under review, adopted or implemented |
| `proposals/rejected/<slug>.md` | Rejected proposals, kept as they stood |
| `proposals/vetoed/<slug>.md` | Proposals adopted by the Core team and then vetoed |
| `proposals/drafts/` | Local drafts. Not committed (`.gitignore`) |
| `tools/spec` | The tool that looks up the specification and checks proposals (`spec`, below) |
| `model/` | A Lean 4 model of the rules of effects and handlers, with tests and a proof of soundness (`model/README.md`). Evidence for reviews; it is not the specification |
| `TEMPLATE.md` | The template of a proposal |

The tool is an Emela program: `emela run tools/spec -- <command>`, for example `show effect.handler`, `refs effect.handler`, `proposals effect.handler`, `check` and `ready <slug>`. Without arguments it lists its commands.

## When to write a proposal

Write one for a change that alters meaning (`spec/README.md`, "Changing the specification"):

- adding or changing syntax, typing rules or semantics
- adding or removing diagnostics, or changing their codes
- changing the scope or the commitments of the standard library (`[lib]`, `[api]`)
- changing observable behavior of targets and tools
- deciding a question in `spec/open-questions.md`

A typo, a wording fix, or an inconsistency whose answer is fixed by the rest of the specification needs no proposal. It is a pull request here that changes only `spec/`, reviewed and merged the same way, and it is not recorded in `spec/history.md`.

A change that a proposal has already decided for a later version, such as making an experimental feature stable, needs no new proposal either. Unlike the above, it alters meaning, so its pull request adds an entry to `spec/history.md` that names the sections it changes and the proposal that decided it.

A problem that is not yet shaped as a proposal (a gap, a request, an idea to discuss) can be filed as an issue in this repository first. When it becomes a proposal, its pull request refers to the issue.

## Language

Discussion may be in Japanese: the local draft, the pull request description, reviews and comments. The changes to `spec/` are in English from the start. The proposal file is in English before it is marked ready for review.

## Flow

```text
local draft ──> draft pull request: proposals/<slug>.md + spec/
                   └── ready for review ──> 2 approvals from Core (or 1 from the language's author) ──> merged (accepted)
                                                                                                            ├── spec/ copied to emela-lang/emela
                                                                                                            └── implementation issue in emela-lang/emela
```

### 1. Local draft

- Copy `TEMPLATE.md` to `proposals/drafts/<slug>.md`. The slug is lower case with `-`, and stays the proposal's file name.
- Refine the draft in discussion with an LLM before opening a pull request. The LLM acts as the other side of the discussion: it points out weak motivation, alternatives, conflicts with other sections of the specification, counterexamples, and the results of prototypes (the `emela-proposal` skill).
- One draft holds one decision. When it depends on another decision, write that as a separate draft and refer to it in `requires`.

### 2. Pull request

- Move the draft to `proposals/<slug>.md` with `status: draft`, apply its changes to `spec/`, and open a draft pull request against `main`.
  - Title: `proposal: <title>`
  - Commit type: `docs(proposal): ...`
- A pull request that adds a proposal MUST change `spec/` (CI fails otherwise). The proposal holds the reasons; the diff of `spec/` is the change itself, and the review comments on its lines. Give new sections a name in the heading, and keep the names of existing sections even if numbers shift.
- Do not edit `spec/history.md`, and do not fill in `pr`, `decided`, `implementation` or "Decision". The bot writes them.
- While the pull request is a draft, open questions may remain. They are what the discussion is about.
- When the pull request has conflicts with `main`, rebase onto `main`. Without conflicts it need not be rebased: CI checks the result of merging it into `main`, and a rebase dismisses the approvals given before it ("Review and adoption"). When `main` changes a section that the proposal changes or relies on, check whether the proposal still holds, and push a change only if it needs one.

### 3. Review and adoption

Mark the pull request ready for review when the proposal has no open questions left and is in English. CI then checks it (`spec ready`: `status: draft`, no open questions, no Japanese text, and `spec check`). A draft pull request skips this check.

The pull request is merged when two members of the [Core team](https://github.com/orgs/emela-lang/teams/core) other than its author have approved its head commit, or when the language's author (Allianaab2m) has. The ruleset of `main` enforces this:

- Only approvals from members of the Core team count: write access to this repository is given only to the Core team (and emela-bot). Anyone may review and approve; other approvals are welcome and do not count toward the two.
- The ruleset asks for two approvals. When the language's author approves, the `Owner approval` workflow adds an approval by emela-bot as the second, and dismisses it when that approval no longer stands. The language's author cannot approve a pull request of their own, which takes the approvals of two other members of the Core team.
- A new commit dismisses the approvals given before it. A reviewer who suggests a change, even a typo fix, comments without approving, and approves once the change is pushed.
- A review that requests changes blocks the merge until it is resolved. A Core member who thinks the proposal should be revised, not rejected, requests changes.
- Every review conversation is resolved before the merge.

Merging a pull request that adds a proposal adopts it. Any Core member may merge once the conditions hold.

The language's author may merge a pull request without waiting for these conditions, by bypassing the ruleset; for a proposal, this adopts it alone, and "Decision" records that it was adopted without the approvals. The bypass is meant for pull requests that maintain this repository (workflows, the template, this file, the tool), for changes that need no proposal, and for urgent cases. A proposal normally waits for the approvals.

### 4. Rejection and withdrawal

- A pull request is rejected when two members of the Core team other than its author comment `/reject` followed by the reasons. The `Reject` workflow closes it and keeps the proposal, with `status: rejected` and the reasons in "Decision", in `proposals/rejected/<slug>.md`.
- The language's author (Allianaab2m) rejects a pull request alone with `/reject`.
- A pull request closed without `/reject` (withdrawn by its author) records nothing.

### 5. Veto

The language's author keeps the right to veto an adopted proposal until it is `implemented`. The author comments `/veto` followed by the reasons on the merged pull request. The `Veto` workflow then, in one commit on `main`:

- reverts the changes the pull request made to `spec/`, and adds an entry for the veto to `spec/history.md`
- moves the proposal to `proposals/vetoed/<slug>.md` with `status: vetoed` and the reasons in "Decision"

and closes the implementation issue as not planned. When the changes do not revert cleanly (`spec/` changed the same lines since), the workflow records nothing; the revert and the record are made by hand in a pull request. A proposal that is `implemented` is not vetoed; reversing it takes a new proposal.

### 6. After adoption

When a pull request that adds a proposal is merged, emela-bot (the `Adopted` workflow):

1. writes `status: accepted`, `pr` and `decided` into the proposal, the approving reviews (their authors and bodies) into "Decision", and an entry into `spec/history.md`, on `main`
2. opens an issue `Implement: <title>` in emela-lang/emela with the label `implementation`, and writes it into `implementation` of the proposal

The `Mirror` workflow then copies `spec/` to emela-lang/emela. The new proposal, its adoption, rejection and veto are posted to Discord.

### 7. Implementation

- The person who implements the proposal, who may not be its author, assigns themselves to the implementation issue. An issue with no assignee is open for anyone to take.
- The proposal is implemented following `spec/` (the `emela-implement` skill of emela-lang/emela). Its pull request starts its description with `Implements: emela-lang/spec/proposals/<slug>.md`.
- A proposal implemented as an experimental feature (`[intro.experimental]`) stays `accepted`, and its implementation issue stays open: the pull request refers to the issue with `Refs #<issue>`, not `Closes`. The pull request that makes it stable closes the issue.
- When the implementation issue is closed as completed, the `RFC implemented` workflow of emela-lang/emela sets the proposal's `status` to `implemented`.
- When the implementation finds that `spec/` is wrong or incomplete, the fix is a pull request here (with a proposal if it alters meaning) before or alongside the implementation. A pull request of emela-lang/emela does not change `spec/`.

## The copy in emela-lang/emela

`spec/` and `tools/spec` of emela-lang/emela are copies of those here, read by the compiler's developers, its tests and its agents.

- When `spec/` or `tools/spec` changes on `main` here, the `Mirror` workflow replaces them in emela-lang/emela with those of `main`, in a pull request on the branch `spec-mirror` with the label `spec-mirror`, and adds it to the merge queue. Its commit is emela-bot's, with the authors of the copied commits as co-authors. `spec/.source` there names the commit of this repository it copies.
- The copy is not reviewed again. A pull request of emela-lang/emela that changes them is refused by its CI.

## Status

| `status` | Meaning |
|---|---|
| `draft` | Under review in an open pull request |
| `accepted` | Adopted. Its changes are in `spec/`. It may be implemented as an experimental feature |
| `implemented` | Implemented and not experimental. No longer subject to veto |
| `rejected` | Rejected. Only in `proposals/rejected/` |
| `vetoed` | Adopted, then vetoed by the language's author. Only in `proposals/vetoed/` |

An LLM does not approve, reject, veto or merge a proposal, and opens pull requests only when asked.

## Front matter

```yaml
---
title: Arguments for handler init
authors: [Alliana]
status: draft           # draft, accepted, implemented; rejected and vetoed in their directories
issue: emela-lang/emela#374   # an issue the proposal came from, if any
touches: [effect.handler, effect.with, effect.layer, grammar.decl]
requires: []            # slugs of proposals that must be accepted first
related: []             # slugs of related proposals
pr: 12                  # written by emela-bot
decided: 2026-01-01     # written by emela-bot
implementation: emela-lang/emela#1234   # written by emela-bot
---
```

- `touches` lists the names of every section the proposal changes (`spec/README.md`, "Section names"). A new section is written with its planned name and `(new)` (`ext.c-host (new)`).
- `issue` names the repository of the issue (`emela-lang/emela#374`, `emela-lang/spec#3`).
- `pr` is the number of the proposal's pull request in this repository. Proposals adopted before this repository existed name their pull request in emela-lang/emela (`emela-lang/emela#380`).
- `implementation` is the implementation issue. emela-bot writes it when it opens the issue, and uses it to close the issue on a veto and to find the proposal when the issue is closed.

## Sections

In the order of `TEMPLATE.md`:

| Section | Contents |
|---|---|
| Summary | What changes, in two or three sentences. It becomes the entry in `spec/history.md` |
| Motivation | What the current specification cannot express or makes hard, shown with real code |
| Proposal | Syntax, meaning and typing rules, with the code users write first |
| Diagnostics | Diagnostics added, changed or removed. "Code to be assigned" when not decided |
| Compatibility | Whether programs that compile now stop compiling or change meaning, and how the change is released (`docs/release.md` in emela-lang/emela) |
| Implementation | The crates to change, and the results of any prototype |
| Alternatives | Syntax and design alternatives, and why they were not chosen |
| Prior art | Related concepts, and the languages or papers that have them, named by concept |
| Open questions | Undecided points, one per item. Empty before ready for review |
| Decision | The approving reviews, or the reasons of a rejection or a veto. Written by emela-bot |

Proposals adopted before changes to `spec/` were part of their pull request also have a "Specification changes" section, with the text that was pasted into the specification.

## Writing

- Use the requirement keywords and terms of `spec/glossary.md`.
- Do not explain by analogy with other languages or implementations ("the same as X", "like X"). Name the concept and state the rule. Mention other languages only in "Prior art", and even there lead with the concept.
- Put what is not certain in "Open questions" rather than hedging in the text.
- Refer to sections of the specification by name (`[effect.handler]`).
- Code examples match the output of `emela fmt`.
