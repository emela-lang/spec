---
title: emela compiler, the stages of the compiler for build tools
authors: [Alliana]
status: implemented
issue:
touches: [cmd, cmd.compiler (new), cmd.test.events (new), diag]
requires: []
related: [doctor-command, test-reporters]
pr: 41
decided: 2026-12-26
implementation: emela-lang/emela#1264
---

# emela compiler, the stages of the compiler for build tools

## Summary

Adds the command `emela compiler` for build tools. `check` only checks, and `emit` stops after it has written the output. Both write their result as one JSON object to standard output, and neither starts a C compiler, a JS host or wasmtime.

```sh
emela compiler check
emela compiler emit --target native --out-dir out
emela compiler emit --tests --filter parse
```

## Motivation

`emela build` and `emela test` compile and then run `cc` or the tests, in one step. That is enough for a person, and not for a tool that wants to act between the steps. Cidery, a build pipeline written in Emela, lost the following when it was made to run on the released compiler alone:

- Choosing the C compiler, or wrapping it. `EMELA_CC` replaces one program, and it is called once (`[target.native.cc]`).
- Skipping `cc` when the C output is the same. Today a change to a comment runs `cc` again.
- Running the tests on another host, and receiving the number of tests and the location of a failed assert as values. The output of `plain` (`[cmd.test.output]`) has what the program wrote mixed into it.
- Receiving the code and location of a compile error as values. Today a tool parses the text written for people, and that text is not part of the specification (`[diag]`).
- Building again only when a file that was read has changed. Today this is not known, so Cidery reads all of `src`, and reads `[replace]` of `Pome.toml` and the `#include`s of C files by itself.

There are two workarounds today:

- `EMELA_CC=true emela build --target native` makes the compiler write the C sources and run a `cc` that does nothing. The names and contents of the C files are not in the specification (`[target.native.output]`), so what to pass to `cc`, and how, is not known.
- `emela lsp` gives the diagnostics. It does not write the output.

## Proposal

### Meaning

The rules are in `[cmd.compiler]` and `[cmd.test.events]`. This section gives the reasons for the ones that are a choice.

#### The answer

- One JSON object on standard output, with the diagnostics in it and nothing on standard error, so that a tool reads one thing. The errors found before there is a project (a path that does not exist, a broken `Pome.toml`, a dependency that cannot be fetched) are in the same form.
- `rendered` is the text that `emela check` writes to standard error, so that a tool can show the diagnostics as the compiler does without rendering them itself.
- A path in the answer is absolute, except in `output`, where it is relative to `output.dir`. The files in `output` are what a tool passes on (to `cc`, to a bundler), and a path relative to `dir` stays valid when the directory is moved.
- `project` and `inputs` are present when `ok` is false, as far as they were determined, so that a tool can wait for the files to change before it tries again.

#### Columns

A column is counted in Unicode scalar values (code points), in the answer, in the text of diagnostics and in the locations of test failures. The implementation counts them this way today, and `[diag]` did not say how columns are counted. A column in UTF-8 bytes would make the answer and `rendered` disagree on the same line.

#### Inputs

`inputs` is what lets a tool skip a compilation: when the files and directories it lists are unchanged, the answer and the output are the same.

- `dirs` is needed besides `files`: a file added to `src` is checked even when nothing imports it, and a file added next to a host file is copied to the output.
- A directory that was looked for and does not exist is listed in `dirs`, and the condition compares the existence of the directories as well as their entries. `check` of a project without `test/` passes, and adding `test/` with a test that does not compile makes it fail.
- The condition names everything else the answer depends on: the arguments, the current directory (paths in the arguments may be relative), the compiler, the environment variables of `[cmd.compiler]`, and the home directory when `EMELA_POME_CACHE` is not set. The cache of Pomes is then under the home directory (`[module.pome]`), and the files of dependencies are listed by absolute path. No other environment variable changes the answer.
- `check` and `emit --tests` read the test root and `[dev-dependencies]` (`[cmd.build]`, `[cmd.test.out-dir]`), and `emit` does not, so `inputs` differs between them.
- When the answer depends on something that the condition does not name, `inputs` is null. This is the case of a dependency that could not be fetched: the network or a proxy may let the next try pass without any file changing. It is also the case of a file or directory that exists and could not be read, and of output that could not be written: permissions, a file in the way of the output directory, or a read-only output file may change without any listed file changing. A tool reruns the command every time `inputs` is null.
- A path given that does not exist may later become a file or a directory, so it is listed in both `files` and `dirs`.
- The files that a C source of a host includes are not listed. The C compiler reads them, not `emela compiler`, so a tool asks the C compiler for them (`-MD`).

#### emit

- `emit` writes what `emela build` (with `--tests`, `emela test`) writes before it starts another program, so a tool that runs `cc` or the tests itself gets the same program.
- For a library-only project, `emit` without `--tests` writes nothing, as `emela build` does, and `output` is null. With `--tests` it writes the test program, as `emela test` does.
- `emit` reports the diagnostics of `emela build` (with `--tests`, `emela test`), not those of `emela check`: a build reports errors that `check` does not, such as a path in the test root (E2006), an entry that is not found (E2007), or an external function without `@external` for the target (E5001). A tool that runs only `emit` gets every error that the build would report.
- `entry` is the file that a host is started with, so a tool does not guess it from the target and the flags: the JS module (`serve.mjs` for an HTTP service, the launcher module with `--tests`) or `main.wasm`. It is null for `native`, because what runs is `cc.executable`, not a C source.
- `cc` describes the call of the C compiler that `emela build` makes when `EMELA_CC_ARGS` is not set. `emela compiler` reads neither `EMELA_CC` nor `EMELA_CC_ARGS`: which compiler to run, and with which extra flags, is for the tool to decide.
- Extra compile flags go after `flags`, and extra libraries after `libs`, so that a library is linked after the sources that use it.
- A C compiler lets a later flag override an earlier one of the same kind, so a flag that a tool adds can undo what the emitted C relies on (`-fstrict-aliasing` against `-fno-strict-aliasing`, `-ffast-math` against IEC 60559 arithmetic). The flags that do this cannot be listed: besides those two there are `-m32`, `-mfpmath=387`, a `-D` that redefines a macro of the runtime, `-include`, and flags of the linker. So `[target]` does not hold for an executable built with a flag, added by a tool, that changes how the emitted C and the runtime are compiled or linked, whether the results differ or it ends abnormally, and those flags are not listed. The tool chose the flags. An include path or a library for the C of a host, the usual reason to add a flag, does not change the emitted C with the compilers that the implementation is tested with, but an `-I` that shadows a header of the runtime can, so no kind of flag is excepted from the rule. `EMELA_CC_ARGS` is answered the same way in a separate proposal (emela-lang/spec#55, for emela-lang/spec#51).
- `wasmtime` gives the arguments that `emela run` and `emela test` pass to wasmtime, because they depend on what `main.wasm` imports (`[target.wasm.run]`): without them a tool would read the imports of the component itself to know whether to give access to the network.
- `--experimental-<name>` is taken as by `emela check`, so a project that uses an experimental feature can be compiled by a tool.

#### Result lines

- A program written by `emit --tests` writes a line for each test as it ends, and `done` after the last. A tool runs it on any host and reads the results as values.
- A result starts at `event_prefix` wherever it is in a line, and the text before it on that line is what the tests wrote. A test that writes no newline at the end would otherwise hide the result that follows it. This is how `emela test` reads the results today.
- `event_prefix` is the fixed string U+001E followed by `emela-test ` (with a space). A prefix with a part that changes for each build would make the output depend on more than `inputs`. A test that writes the prefix itself makes a reader misread the results; U+001E is a control character that ordinary output does not contain.
- Each result line is written whole and flushed before the next test starts, so a result is not lost when the program ends early.
- When `done` is missing, the exit code says nothing more: the first selected test without a result is the one that was running (an early exit, `[cmd.test.outcome]`).

#### The form of the answer

`api` starts at 1, and goes up when a key is removed or changes its meaning, and when a key with a listed set of strings (`severity`, `outcome`) gets a new one, because a tool cannot act on a value it does not know. That may happen in any release. Only tools read the answer, and they can stop on an `api` they do not know. Adding a key does not change `api`.

## Diagnostics

- [ ] None are added. The existing diagnostics are returned as JSON.

## Compatibility

- A new command. No program that compiles today changes, and no existing command changes its behavior.
- `[diag]` now says that columns are counted in code points. This is what the implementation does.
- What the implementation could change freely so far (the flags of the C compiler, the result lines of the tests) is now handed over in a specified form. The values of the flags and the names of the C files stay unspecified.

## Implementation

- The prototype is in the branch `experimental/compiler-api` of emela-lang/emela. It is a hidden command. Its `api` is 2, and goes back to 1.
- emela-driver: `build` and `test` are split into the steps up to writing the output and the steps after it, and `emela compiler` uses the first. The answer is made in `command/compiler.rs`.
- emela-cli: the subcommand `compiler`.
- The prototype is behind this proposal, and is brought in line with it after adoption, in the implementation issue. It does not return `inputs` (it returns `sources`, the `.emel` files that were read) or `wasmtime`, it returns the C source as `entry` for `native`, and it still has `digest` and `--no-opt`, which this proposal leaves out. It counts `column` in bytes of UTF-8, returns an empty list as `packages` for the targets other than `js`, and returns `output.dir` and the `location.path` of E9003 as relative paths when `--out-dir` is relative.
- Checked so far:
  - On all three targets, `emit` writes the same files as `emela build`.
  - It works with an empty PATH (it starts no other program).
  - A native `--tests` program built as `cc` says runs, and writes the same result lines as JS.
- To be checked in the implementation:
  - The files of `emit` and `emit --tests` are those of `emela build` and `emela test` on all three targets.
  - The answer for errors: a path that does not exist, a broken `Pome.toml`, a dependency that cannot be fetched.
  - `inputs` notices an added file in `src` and next to a host file, a change to `[replace]`, a dependency Pome, and a file that `@external` points to.
  - A test that writes no newline at the end, and a test that writes `event_prefix`.
  - `wasmtime.args` of a program that uses `SystemTcp`, and of an HTTP service.
- Cidery replaced the C compiler, skipped `cc` when the output was the same, and showed test results on top of the prototype. The released version of Cidery does not do this yet.

## Alternatives

- Add flags to the existing commands (`emela check --format json`, `emela build --emit-only --format json`). This follows `emela doctor --format json` and adds no command, but three commands would get flags that only tools use, and rules for combining them.
- Return only the `.emel` files that were read (the `sources` of the prototype). Changes to `Pome.toml` and to host files, and added files, would go unnoticed.
- Change the form of the answer only in minor releases. Only tools read it, and `api` tells them whether they can.
- Have `emela build` write a file with the same contents as the answer to the output directory. With an error there is no output directory to write to, and a file left by an earlier build would be taken for the result.
- Add a request for the output to `emela lsp`. A single build would need a long-running process and a protocol.
- Publish the compiler as a Rust crate. Tools written in Emela or JS could not use it, and it would commit to the internal types of the compiler.
- Count columns in UTF-8 bytes. The answer and `rendered` would disagree on a line with characters outside ASCII, and so would the locations of test failures.
- Make `event_prefix` contain a value that changes for each build, so that no test can write it by chance. The output would then change between builds of the same inputs.
- Add `last`, flags that the tool puts after its own, to select again what the emitted C relies on (`-fno-fast-math -ffp-contract=off`). It covers only the flags known to break it, so it would not make `[target]` hold, and a key whose contents guarantee nothing is not worth committing to. It can be added later without a change of `api`.
- Describe two calls of the C compiler, one for the emitted C and the runtime and one for the C of the project, and give the tool's flags only to the second. `[target.native.cc]` compiles everything in one call, and `cc` would no longer be the call that `emela build` makes.
- Return whether a wasm program uses the network as a boolean. A tool would then have to know the flags of wasmtime that it stands for, and follow `[target.wasm.run]` when they change.
- Return `digest`, a hash of the paths and contents of the files written. A tool can compute it from `files`.
- Take `--no-opt`, to compile without the optimization passes, and `--profile` (`[cmd.profile]`). `emela build` has no `--no-opt`, and `emit` follows `emela build`. Both can be added later without changing the rest.
- `emela build --dry-run`, which writes nothing and runs no `cc` (a local draft, build-dry-run). A tool that wants only the diagnostics that depend on the target runs `emit` with a temporary `--out-dir`.

## Prior art

- Returning the diagnostics and artifacts of a compiler as JSON, one per line: `--message-format=json` of Cargo.
- Handing the command line for an external compiler over as data, without running it: compilation databases (`compile_commands.json`).
- Streaming test results one at a time in a form for programs: the Test Anything Protocol, and `go test -json`.

## Open questions

## Decision

Adopted by Allianaab2m without the approvals of two members of the Core team. Approved by somnicattus.

somnicattus:

1146404 を読みました．4 回目のレビューと補足で挙げた点は，すべて反映されていると確かめました．

- 読み書きできないときの `inputs`: 「a file or directory that exists could not be read, or the output could not be written」で，4 回目のレビューの表の 3 つの場合（`--out-dir` のパスにある普通のファイル，読み取り専用の `main.mjs`，読む権限のない `src/main.emel`）と，補足の `Pome.toml`・`Pome.lock` を読めない場合が，どれも null になります．「that exists」があるので，無いファイルを `inputs.files` に入れる規則とも重なりません
- `emit` の診断: 4 回目のレビューの細かい点 1 に挙げた E2006，E2007，E5001 は，`emela build` の診断として `emit` が返すことになりました．`rendered` を，`emit` では診断を返す command の文としたことも，型エラー（E3001）が 1 つあるプロジェクトで `emela check`，`emela build`，`emela test` がどれも最後に件数の行（`1 error`）を書くので，「including the last line with the counts」と合います
- 標準入力と引数: `[cmd.test.events]` に足した文は，`[cmd.test.output]` の「Standard input is not passed to the program: `SystemStdin` reads an empty input, and `SystemArgs` returns `[]`」と合っています
- Implementation の，試作が遅れている点の 3 つと，プロジェクトが決まる前の E9001 で無い `path` を `inputs.files` と `inputs.dirs` の両方に入れることも，入っています

### 細かい点（採択を止めるものではありません）

1. proposal の emit の節の「an `-I` that shadows a header of the runtime can」は，#55 の Meaning と同じ文です．#55 のレビューに書いたとおり，`EMELA_CC_ARGS` の `-I` で隠れるのは runtime が `#include <...>` で読む標準のヘッダ（`math.h`，`stdint.h`）で，`emela_runtime.h` と `emela.h` は隠れませんでした．ビルドツールが `flags` の後に足す `-I` は試していませんが，`#include "..."` は `-I` のディレクトリより先に読む側のファイルのディレクトリを探すので，同じ結果になるはずです．#55 の文を直すなら，こちらも同じに直すことになります．
2. `[target]` の文から `[cmd.compiler]` もたどれるようにする点（#55 の 1 回目のレビューの細かい点 3）は，#55 のレビューに書きました．こちらが #55 より後に入るなら，こちらの PR で `[target]` の文に `[cmd.compiler]` を足すことになります．
