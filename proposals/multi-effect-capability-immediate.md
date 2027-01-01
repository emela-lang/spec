---
title: Count a multi-effect capability in R by the effect of the operation called
authors: [somnicattus]
status: draft
issue: emela-lang/emela#1337
touches: [effect.use, type.effect-bound]
requires: []
related: [handler-field-capability]
---

# Count a multi-effect capability in R by the effect of the operation called

## Summary

複数の effect を実装する handler の capability（`with both = Both(...)` や仮引数 `b: use Now + Later`）について，R の中で中断の有無（`Immediate`，E4302・E4303，および中断可能な関数の lowering）をどの effect で判定するかを定義する．

- 操作を呼ぶ（`both.now()`，`both.later()`），操作を関数値として取り出す（`both.later`），または handler メンバーを開く（`both.M(...)`）とき，R に入る capability は**呼んだ操作（または開いた handler メンバー）が属する effect** として数える．同じ capability に対して複数の effect の操作を呼んだ場合は，呼んだすべての effect として数える．
- クロージャやローカル `fn` が capability を取り込む（capture）だけでは，中断する effect としては数えない（escape 検査 E4405 と `Pure` 検査 E4302 の対象としては引き続き R に残る）．
- `with` の項目が init の引数として capability を取り込む場合（`captures(H)`），量化された関数型（`fn(use F1 + ... + Fm) -> T`）の呼び出し，および handler のフィールドに持つ capability（既存の `[effect.use]`）については，宣言された型（`use E1 + ... + En` や capability-bound 型）のすべての effect として数える．

## Motivation

### 今の扱い（emela#1337）

現状の仕様には，複数の effect を持つ capability が R にあるとき，どの effect として中断の有無を判定するかが明記されていない．

- `[effect.use]` は「Whether a call of its operation may suspend (E4303) is decided by its effect.」と単数形で書いており，handler フィールドの capability についてだけ「宣言した型のすべての effect として数える」と定めている．
- `[type.effect-bound]` は「An effect set is Immediate when all its elements are Immediate.」と定めているが，要素が複数の effect の capability のときの扱いは書いていない．

その結果，実装（main `a4fde646`）では次の不整合と不具合が起きている（emela-lang/emela#1337）：

1. `with both = Both(...)` の capability が，handler の頭に書いた先頭の effect（handler メンバーなら effect の宣言順の先頭）1 つだけで判定されてしまい，`Now + Later` の順だと `both.later()`（`suspend fn`）を呼ぶタスクが deadlock し，`atomically(|| both.later())` が E4302 をすり抜ける．
2. `Later + Now` の順だと，中断しない `both.now()` だけを呼ぶ `atomically(|| both.now())` も E4302 になる．
3. 関数の仮引数 `b: use Now + Later` では，呼んだ操作によらずすべての effect として数えられ，`atomically(|| b.now())` が E4302 になる．
4. `handler Waiter(s: use Slow)` に，`with c = Fixed`（`handler Fixed: Counter + Slow`）の `c` を渡す `atomically(|| with Waiter(s: c) { 0 })` が，先頭の `Counter` だけで判定されて E4302 を見逃す．

### 提案者の決定

操作を呼ぶ側ではどちらの effect に属する操作かが静的に分かるため，「呼んだ操作の effect として数える」方向を採る．capability のすべての effect として数える扱いにすると，`Now` の操作だけを呼ぶ場面でも `use Now` の仮引数で受けるようなワークアラウンドが必要になる．

関数の仮引数（`b: use Now + Later`）についても，本体が見える通常の関数・ローカル `fn`・クロージャでは同様に呼んだ操作の effect 単位で推論し，本体が見えない境界（量化された関数型の呼び出し・handler フィールド・`captures(H)`）では安全側として宣言された型のすべての effect として数える．

なお，中断の有無を effect 単位（`[type.effect-bound]`）ではなく操作単位（`suspend fn` かどうか）で判定する方向性は別件であり，この proposal では扱わない．

## Proposal

### Meaning

1. **操作呼び出し・関数値・handler メンバーの展開**:
   capability `c`（`with` で束縛した capability，関数の仮引数，narrowing された capability を含む）に対して effect `E` の操作 `c.op(...)` / `c.op` または handler メンバー `c.M(...)` を参照すると，R に加わる `c` は effect `E` として中断の有無（`Immediate`，E4302，E4303，lowering）を判定される．
   同じ capability `c` に対して複数の effect `E1`, `E2` の操作を呼んだ場合（`c.now() + c.later()`），R にある `c` は `E1` と `E2` の両方の effect として数えられる．

2. **関数呼び出しを通じた伝播（本体が見える関数 vs 見えない境界）**:
   関数 `fn f(b: use E1 + E2)` の本体で `b` の操作のうち `E1` のみを呼んだ場合，`f` の推論された R において `b` は `E1` として数えられる．`f(both)` を呼ぶ側でも，渡された `both` は `E1` として数えられる．
   同様に，`fn wait_later(b: use Later) -> Int { b.later() }` に `both: use Now + Later` を渡したとき，`wait_later(both)` の R において `both` は `Later` として数えられる．
   なお，型表示（`uses { b }` や hover）では従来どおり capability 名のみを表示し，どの effect 経由かは表面構文に出さない．
   一方，量化された関数型（`f: fn(use F1 + ... + Fm) -> T`）の呼び出し `f(both)` では，呼び出し側から `f` の本体がどの操作を呼ぶかは分からないため，その仮引数型に書かれたすべての effect `F1, ..., Fm` として数える（`fn(use Now) -> Int` なら `Now`，`fn(use Later) -> Int` や `fn(use Now + Later) -> Int` なら `Later` を含む）．

3. **クロージャ・ローカル `fn` による capture**:
   クロージャやローカル `fn` が capability `c` を取り込むだけでは，`c` は中断する effect を持たないものとして扱う（`Immediate` の判定に影響しない）．ただし `c` は引き続き R の要素であるため，escape 検査（`[effect.escape]`，E4405）と `Pure` 制約（`[type.effect-bound]`，E4302）の対象になる．

4. **`captures(H)` と handler フィールド**:
   `with H(a)` や `with E.M(a)` の `captures(H)` では，init の仮引数の型（`use F1 + ... + Fm` や capability-bound 型）に書かれたすべての effect として数える．たとえば `both: use Now + Later` を `Holder(c: use Now)` に渡せば `Now`（`Immediate`），`Waiter(s: use Later)` に渡せば `Later`（非 `Immediate`）として数える．
   handler の操作本体と `release` におけるフィールドの capability の扱い（宣言された型のすべての effect として数える）は `[effect.use]` の既存規則のまま変えない．

5. **順序からの独立**:
   handler の頭に書いた effect の順（`Now + Later` / `Later + Now`）や effect の宣言順によって，型検査および実行の結果は変わらない．

## Diagnostics

- 新しい診断コードは追加しない．
- これまで `Now + Later` の順で E4302 をすり抜けていた `atomically(|| both.later())`，`atomically(both.later)`，`atomically(|| wait_later(both))`，`atomically(|| with Waiter(s: c) { 0 })` 等が，effect の順によらず E4302（`NotImmediate`）になる．

## Compatibility

- `handler Both: Now + Later` のように先頭の effect が `Immediate` で後続に非 `Immediate` がある handler に対して，これまで E4302 をすり抜けていたプログラム（中断しうる操作を `R: Immediate` に渡しているもの）はコンパイルエラー（E4302）になる．これらは本来不正であり，実行時に deadlock になりえた．
- 逆に，`Later + Now` の順や仮引数 `b: use Now + Later` で `Now` の操作だけを呼んでいたプログラムは，これまで E4302 になっていたものが通るようになる．
- 既存の `emela-types` テストスイート（422 件）での影響：
  - `handlers::field_capability::where_r_is_checked` で，これまで見逃していた `on_click(|| with Waiter(s: c) { 0 })`（`on_click` は `R: Immediate` の関数を受ける，テストの中の通常の関数．`c` は `Counter + Slow` の handler の capability）が E4302 として報告されるようになる．
  - 既存の正常なテストがエラーになるケースはない．

## Implementation

- `emela-types`:
  - `CapElem.tag` を `Option<Tag>` にし，`Row` が同一 `CapId` でも effect ごとに区別して保持できるようにする（`with` での除去や `SetKind::Caps` での包含は引き続き `CapId` 単位，表示は `CapId` で重複除去）．
  - 仮引数の capability セットに対する効果付き参照を `RowElem::BoundCap(u32, Option<Tag>)` で表し，呼び出し側の具体化（`substitute_row` / `place_instance_sets`）で `RowDiff` を通じて effect を伝播する．
  - `receiver_uses` が集合変数（`RowElem::Var`）に対しても `RowDiff` で呼んだ操作の effect を付与する．
  - `captured_caps` は effect タグを付けずに（`None`）R へ入れる．
  - `arg_caps`（`captures(H)`）と量化された関数型の呼び出し（`body/calls.rs`）は，仮引数型に現れるすべての effect でタグ付けする．
- `emela-core`:
  - `lower/suspend.rs` と `lower/types.rs` が `CapElem { tag: Some(..) }` と `RowElem::BoundCap(_, Some(..))` を見るように更新する．

## Alternatives

- **capability のすべての effect として数える**:
  `both.now()` でも `Later` として数えられ，`atomically(|| both.now())` がどちらの順でも E4302 になる．実装は単純だが，複数 effect の handler のうち `Immediate` な操作だけを `R: Immediate` で使うために仮引数で狭める等のワークアラウンドが必要になり，`State[A] + Watch[A]` のような組み合わせ（spec#71）の書き手側でも `Immediate` を保てなくなる．
- **中断の有無を effect 単位ではなく操作単位で判定する**:
  `Queue.try_offer` のように非 `Immediate` な effect の中の非 `suspend` 操作も `Immediate` として扱えるが，`[type.effect-bound]` 全体の再設計（emela-lang/spec#46 相当）になるため別件とする．

## Prior art

## Open questions

- 既存実装のコメント（`CapElem::tag`, `receiver_uses`）がすでにこの方向を意図しているため，proposal として進めるか，`spec/` の fix PR として進めるか．

## Decision
