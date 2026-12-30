---
title: Flags of EMELA_CC_ARGS are outside the rules of [target]
authors: [Alliana]
status: implemented
issue: 51
touches: [target, target.native.cc]
requires: []
related: [native-target]
pr: 55
decided: 2026-12-26
implementation: emela-lang/emela#1247
---

# Flags of EMELA_CC_ARGS are outside the rules of [target]

## Summary

`[target]` requires the same program to give the same observable results on every target. A flag in `EMELA_CC_ARGS` can break this for the native executable (`-ffast-math` turns `0.0 / 0.0` into `1.0`, and makes `dbg` of an infinity end abnormally). This proposal says that `[target]` does not hold for an executable built with a flag that changes how the emitted C and the runtime are compiled or linked, without listing those flags.

## Motivation

- `[target.native.cc]` passes the words of `EMELA_CC_ARGS` at the end of the command line, and gives them precedence over the flags that emela chose. A C compiler lets a later flag override an earlier one of the same kind.
- emela-lang/spec#51 shows the results with gcc 15.2.0 and clang 21.1.8. `-ffp-contract=fast` changes the rounding of a product and a sum. `-ffinite-math-only` and `-ffast-math` lose NaN, change the results of `Float.compare`, `Float.max` and `Float.min`, and end the program at `dbg(inf)` (exit code 134 or 139).
- The specification says nothing about this case, so it reads as a promise that the implementation cannot keep.
- The flags that break the rules cannot be listed. Besides the floating-point flags there are `-fstrict-aliasing` (the runtime relies on `-fno-strict-aliasing`), `-m32`, `-mfpmath=387`, a `-D` that redefines a macro of the runtime, `-include`, an `-I` that shadows a header, and a library given with `-l` that defines a symbol of the C library.

## Proposal

### Meaning

- A flag in `EMELA_CC_ARGS` that changes how the emitted C, the runtime and the bundled C sources are compiled or linked MAY make the executable give results that differ from the other targets, or end abnormally. `[target]` does not hold for such an executable.
- Which flags do so is not listed. The one who passes a flag is responsible for knowing what it does to the emitted C.
- The usual uses keep working as before: a version of C for the sources of the project (`-std=c23`), an include path and a library for a host (`-I`, `-l`), a sanitizer, and `-O0`. None of them changes the results of the emitted C with the compilers that the implementation is tested with, but the specification does not promise it. An `-I` that shadows a header of the runtime can change them, so no kind of flag is excepted from the rule.
- `emela build`, `emela run`, `emela test` and `emela doctor` do not warn that a flag of `EMELA_CC_ARGS` may break `[target]`.
- `[cmd.compiler]` of emela-lang/spec#41 (compiler-command) gives the same answer, in the same words, for the flags that a build tool adds to `cc.flags`.

Changes to the specification:

- `[target]`: after "The same program MUST give the same observable results on every target", add "For the native target, this does not hold for an executable built with some flags of `EMELA_CC_ARGS` (`[target.native.cc]`)."
- `[target.native.cc]`: after the bullet on `EMELA_CC_ARGS`, add the first two bullets of the meaning.

## Diagnostics

- [ ] None.

## Compatibility

- No program changes its meaning. An executable built without `EMELA_CC_ARGS` keeps the guarantee of `[target]`.
- The implementation may keep passing flags that protect the emitted C (`-ffp-contract=off`, emela-lang/emela#1184) before `EMELA_CC_ARGS`. A flag in `EMELA_CC_ARGS` still takes precedence over them.

## Implementation

- No change to the compiler. emela-lang/emela#1184 passes `-ffp-contract=off` before `EMELA_CC_ARGS`, so an explicit `-ffp-contract=fast` or `-ffast-math` there takes precedence.

## Alternatives

- Pass the flags that emela chose (`-fno-fast-math -ffp-contract=off -fno-strict-aliasing`) again after `EMELA_CC_ARGS`. This undoes only the flags known to break the emitted C, so `[target]` would still not hold, and it stops the C of a host from using those flags on purpose.
- Report a diagnostic for the flags that change floating-point arithmetic. They cannot be listed (`-Ofast`, `-funsafe-math-optimizations`, `-fno-signed-zeros`, and those of later compilers), and the build tool of `[cmd.compiler]` passes its flags without emela.
- Compile the emitted C and the runtime in one invocation, and the C of the project and of Pomes in another, and give `EMELA_CC_ARGS` only to the second. This changes "compiled and linked by one invocation" of `[target.native.cc]`, and the linker flags still apply to the whole executable. A flag that the emitted C should get (`-O0` in CI) would need another variable.
- Say that every flag of `EMELA_CC_ARGS` puts the executable outside `[target]`. The rule depends on what a flag does to the emitted C, the runtime and the bundled C sources, not on its being set. A flag that changes nothing there gives no reason to drop the guarantee.

## Prior art

- C compilers document that `-ffast-math` may give incorrect results for programs that depend on IEEE or ISO rules for math functions, and leave the choice to the one who passes it.

## Open questions

## Decision

Adopted by Allianaab2m without the approvals of two members of the Core team. Approved by somnicattus.

somnicattus:

3436d62 を読みました．前回のレビューで挙げた点は，次のとおり反映されていると確かめました．

- 1（host の C のための `-I` と `-l` で保証が残るのかの食い違い）: どの種類の flag も規則から外さない，という答えに揃いました．Meaning，Alternatives，PR の本文と，#41 の proposal（1146404 の emit の節）が同じ答えになっています
- 細かい点 1（doctor）: 「do not warn that a flag of `EMELA_CC_ARGS` may break `[target]`」になり，`EMELA_CC_ARGS` の値を表示する `[cmd.doctor]` と食い違わなくなりました
- 細かい点 2（emela-lang/emela#1184）: Compatibility と Implementation が #1184 を指すようになりました

### 細かい点（採択を止めるものではありません）

1. Meaning に足した「An `-I` that shadows a header of the runtime can change them」の「a header of the runtime」は，runtime 自身のヘッダ（`emela_runtime.h`）とも読め，その読み方では試した結果と合いません．native の build で `EMELA_CC_ARGS` に `-I<dir>` を渡し，`<dir>` に `#error` だけを書いたヘッダを 1 つずつ置いて試しました（Ubuntu 26.04，gcc 15.2.0 と clang 21.1.8 のどちらも同じ結果）．

   | `<dir>` に置いたヘッダ | 結果 |
   |---|---|
   | `math.h` | 置いたヘッダが読まれて E9103 |
   | `stdint.h` | 置いたヘッダが読まれて E9103 |
   | `emela_runtime.h` | 読まれず，build が通る |
   | `emela.h` | 読まれず，build が通る |

   生成した C と runtime は，runtime 自身のヘッダを `#include "..."` で読むので，`-I` のディレクトリより先に，読む側のファイルと同じディレクトリにあるものが見つかります．`-I` で隠れるのは，runtime が `#include <...>` で読む標準のヘッダです．「An `-I` that shadows a header that the runtime includes (`<math.h>`)」のように書くと，試した結果と合います．#41 の proposal の emit の節にも同じ文があります．

2. `[target]` の最初の段落では，足した文が「The same program MUST give the same observable results on every target.」と「To make this possible, ...」の間に入ったので，「To make this possible」の「this」が，直前の「this does not hold」の文を指すとも読めます．例外を最初の文の中に入れると，「this」は規則を指したままになります．

   > The same program MUST give the same observable results on every target, except for a native executable built with some flags of `EMELA_CC_ARGS` (`[target.native.cc]`). To make this possible, the meaning of numbers and strings is defined independently of the targets.

   前回の細かい点 3（#41 が採択されると，ビルドツールが足す flag でも保証が外れるので，`[target]` から `[cmd.compiler]` もたどれるようにする）は，まだどちらの PR にも入っていません．#41 と #55 のうち後に入るほうの PR で，この文を「... built with some flags of `EMELA_CC_ARGS` (`[target.native.cc]`) or of a build tool (`[cmd.compiler]`)」のようにする，という理解でよいでしょうか．
