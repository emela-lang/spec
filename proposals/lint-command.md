---
title: emela lint, which applies the quick fixes of the language server
authors: [Allianaab2m]
status: implemented
issue:
touches: [cmd, cmd.lint (new), module.pub-signature, lsp.project, lsp.code-action, diag, diag.list]
requires: []
related: [lsp-quickfixes, unused-type-parameter]
pr: 77
decided: 2026-12-28
implementation: emela-lang/emela#1371
---

# emela lint, which applies the quick fixes of the language server

## Summary

`emela lint` improves how code is written, using the result of type checking. It checks what `emela check` checks, and also reports lints: remarks on how a correct program is written. With `--fix` it applies, to the whole project, the quick fixes of the language server that are safe to apply without asking. The edits are defined in one place, `[lsp.code-action]`, so an editor and the command give the same result. The first lint is for the omitted annotations of a `pub fn`.

## Motivation

`emela fmt` settles what the syntax alone decides about how code looks. Nothing does so for what depends on types, E and R.

- `[module.pub-signature]` says that the linter warns when a `pub fn` omits its return type, fails or uses, but there is no linter. `emela check` of 0.29.3 reports nothing for this module:

```emel
import Std.Console.{Console}

error Bad(n: Int)

pub fn parse(n: Int) {
  out <- Console
  out.print_line("x")
  if n > 0 { n } else { fail Bad(n:) }
}
```

- An omitted annotation is inferred, so a change of the body changes the E and the R of a public API without a sign in its declaration.
- The language server can insert the inferred annotations, but the action is not tied to a diagnostic. It is found only by asking for the actions at the header of the function.
- A quick fix is applied at one place at a time, and only from an editor. It cannot be applied to a project, or checked in CI.
- `emela fmt` cannot insert the annotations. It reads only the syntax, and does not know the inferred type, E and R.

## Proposal

### Syntax

```sh
emela lint [path]          # report only
emela lint --fix [path]    # apply the automatic quick fixes, and report what remains
```

### Meaning

| Command | Reads | Reports | Rewrites |
|---|---|---|---|
| `emela fmt` | the syntax of each file | syntax errors | the layout |
| `emela check` | the types and effects of the project | errors and warnings | nothing |
| `emela lint` | the types and effects of the project | what `emela check` reports, and lints | with `--fix` |

- A lint has a warning code in the bands of `[diag.bands]`. `check`, `build`, `run` and `test` do not report lints. The warnings that they report today stay where they are.
- Lints are reported only when the check has no error, since what is inferred for a program with an error cannot be relied on.
- The exit code is 1 if any diagnostic remains, warnings and lints included, so CI can run `emela lint` as it is.
- There is no setting that turns off a lint.

### W3003, the omitted annotations of a pub fn

It is reported for a top-level `pub fn` with a body that omits its return type, or that omits its uses clause when the inferred R is not empty. It is not reported in these cases:

- The return type is written and only fails is omitted. That declares that there are no errors, and nothing is inferred (`[type.inference]`).
- The return type is written and the inferred R is empty. A pure function does not have to write `uses {}`.

Its quick fix is the insertion of the inferred annotations that the language server already has. A clause that cannot be written in the file (it names a type that is not imported) is reported and not inserted.

### Automatic and manual quick fixes

Each quick fix of `[lsp.code-action]` is automatic or manual. It is automatic when there is one way to fix the diagnostic, the edit keeps the meaning of the program, and the edit does not hide a sign of a mistake.

| Kind | Diagnostics |
|---|---|
| Automatic | W3003, E1402, E1403, E1404, E1405, W1401 / E1406, E2115, W4001 / E4014, W4101 / E4108, W4401, W5001 / E5002 |
| Manual: inserts `todo()` | E3102, E3301, E4001, E4006 |
| Manual: the author chooses | E2101, E2102, E3105 |
| Manual: widens a written declaration | E3201, E4301 |
| Manual: removes code, or changes the kind of an operation | W3002, W3101, W3301, E4017 |

If the fixes of E3201 and E4301 were automatic, a written fails or uses clause would no longer stop anything.

A proposal that adds a quick fix says which kind it is.

### --fix

The command checks, applies the automatic quick fixes, and repeats until none applies. It writes the files at the end. When the project had no error and the result has one, it reports an internal error and writes nothing. It does not format the files; `emela fmt` does.

### Language server

- Lints are published as diagnostics.
- `source.fixAll.emela` applies one round of the automatic quick fixes to a document. Whether it runs on save is a setting of the editor.

## Diagnostics

- W3003, new: a `pub fn` omits annotations. It is a lint.

## Compatibility

A command and a lint are added. No program stops compiling or changes its meaning, so it can be released in a patch. Editors show a new warning for a `pub fn` that omits annotations.

## Implementation

- emela-driver: `CodeAction` (`ide/actions.rs`) says whether it is automatic. `insert_annotations` is also used for the quick fix of W3003. An entry point collects the fixes of every file without a range. Lints are collected apart from the diagnostics of `check`.
- emela-cli: `emela lint`, the rounds and the writing of files.
- emela-lsp: the lints, and `source.fixAll.emela`.
- The quick fixes of E1405 and W4401 are implemented, but `[lsp.code-action]` does not list them. This proposal adds them to the list.

## Alternatives

- **`emela check --fix`.** `check` stays a command that writes no file. Lints in `check` would also be reported on every build of code that is still being written.
- **Inserting the annotations in `emela fmt`.** Formatting one file would need a check of the whole project, and the result would depend on whether the project has a type error.
- **A separate `emela fix` for deprecated forms.** Two commands would apply the same quick fixes.
- **Moving every warning to the linter, so that `check` reports only errors.** The warnings about deprecated forms (W1401, W4401) have to reach those who only build. Where the line runs can be decided by another proposal.
- **An omitted annotation is a compile error.** A `pub fn` that is still being written would not compile.
- **Exit code 0 when only warnings and lints remain.** CI would need another flag to stop on them.
- **Requiring `uses {}` when the inferred R is empty.** An effect added later would be E4301, but every pure function would carry `uses {}`.
- **A table `[lint]` in `Pome.toml` that turns lints off.** It is not needed for one lint, and can be added with more.
- **Automatic fixes for W3002 and W3301.** They remove code, which is more than how the code is written.
- **Adding the other rules at the same time** (names in `[lex.name]`, `..` in `[data.type]`, tail calls in `[fn.loop]`, and handlers that a with does not need). Each needs a code and a rule of its own, and they are added one at a time.
- **Refusing `--fix` when there are changes that are not committed.** `emela fmt` writes without asking, and `--fix` does the same.

## Prior art

Not surveyed.

## Open questions

## Decision

Adopted by Allianaab2m without the approvals of two members of the Core team. Approved by somnicattus.

somnicattus:

`04eab229` を読み，`spec/` の関連節と実装（`ide/actions.rs`・`ide/actions/quickfix.rs`）と突き合わせました．`emela fmt`・`emela check`・`emela lint` の役割分担，編集定義を `[lsp.code-action]` に集約する設計，自動・手動 quick fix の線引きともに明快で賛成です．approve します．

採択を止めるものではありませんが，細かい確認点が 3 つあります（採択後や実装時でも構いません）．

## 細かい点（採択を止めない）

1. **戻り値の型に hidden set が現れる `pub fn` の W3003**: `[module.pub-signature]` では戻り値型を省いた `pub fn` に常に W3003 が出ますが，`[lsp.code-action]` では戻り値型に hidden set（`E(f)`・`R(f)`）が現れるときに戻り値型と `fails` を挿入しません（例: `pub fn wrap(f: fn(Int) -> Int) { |x| f(x) }`）．公開 API に書けない型を残さないため W3003 を出す（quick fix なし）のが意図どおりであれば，proposal の W3003 節で挿入されない例に hidden set も添えておくと揃います．
2. **`[cmd.lint]` の single-file mode の範囲と `--fix` の終了条件**: `--fix` には single-file mode で指定ファイルだけ書き換える旨がありますが，lint の報告範囲の箇条書きにはプロジェクト時の扱いしかありません．また，single-file mode で `import` した別ファイルに `W1401` 等があると `emela check` はそれも報告するため，`--fix` の「自動 quick fix がなくなるまで繰り返す」は書き換え対象ファイルのものに限る形に揃えておくと曖昧さがなくなります．
3. **複数 edit の fix と同位置の空レンジ挿入の重なり判定**: `W4401`（`(use E).op()`）・`W5001`/`E5002`・`W4001`/`E4014`（record update）は離れた 2 つの edit を持ちます．また 1 文に `(use A).x()` と `(use A).y()` が並ぶと 2 つの `W4401` が文頭の同じ位置に空レンジ挿入します．`[cmd.lint]` の重なり判定で，複数 edit の扱い（各 edit 単位か全体の範囲か）と，同位置への空レンジ挿入どうしを重なりとみなす点が読めると実装の揺れを防げそうです．

## 確かめて問題がなかったこと

- Motivation の `parse` の例は `emela check`（エラー・警告なし）と `emela fmt --check` を通る．
- `[lsp.code-action]` の自動・手動の分類表は `quickfix.rs` の全 quick fix と W3003 を網羅しており，追記された E1405・W4401 も実装と一致する．
- `refactor.rewrite` と W3003 の quick fix は重複しない．
- `touches`・`related`・`Open questions` に問題はなく，CI（`check`・`label`）も通過している．
