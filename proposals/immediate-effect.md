---
title: Immediate[E], the non-suspending view of an effect, and unifying Async into Io
authors: [somnicattus]
status: draft
issue:
touches:
  - glossary.terms
  - glossary.context
  - kw.non-keyword
  - module.resolution
  - grammar.type
  - fn.loop
  - effect.decl
  - effect.immediate
  - effect.use
  - effect.with
  - effect.layer
  - effect.escape
  - effect.async
  - effect.label
  - effect.host
  - effect.host-access
  - effect.external
  - type.inference
  - type.rules
  - type.effect-bound
  - ext
  - ext.call
  - ext.boundary
  - ext.export
  - test.constraints
  - lib.prelude
  - lib.layers
  - lib.http-service
  - api.prelude
  - api.std.process
  - api.std.clock
  - api.std.http
  - api.std.tcp
  - api.std.platform
  - target.js.module
  - target.native.export
  - target.impl-hint
  - cmd.pome
  - lsp.hover
  - lsp.completion
  - lsp.code-action
  - diag.list
  - open.next
requires: []
related:
  - host-side-effects
  - host-effects
  - multi-effect-capability-immediate
  - generic-effects-by-capability
  - remove-labels
---

# Immediate[E], the non-suspending view of an effect, and unifying Async into Io

## Summary

- 中断しうる操作を持つエフェクト `E` に対して，その非 `suspend` 操作のみを表す制限バリアント **`Immediate[E]`** を `R`（`uses` 句および集合型引数）に導入する．中断しうる `E` は `R` に「待たない側」と「待つ側」の 2 つの要素を持ち，`Immediate[E]` は待たない側だけを，`E` は両方を表す略記とする．`R` の包含は今までどおり集合の包含で，部分型は増えない．`fn` 操作や非 `suspend` handler member は `Immediate[E]`（capability では `Immediate[c]`）を，`suspend fn` や `suspend handler` は `E`（capability では `c`）を `R` に送出し，`Immediate[E]`・`Immediate[c]` は制約 `Immediate` を満たす．capability 型（`use E`）の構文は変えない．
- **`Async` をエフェクトから廃止し，`Io` を唯一の host effect に統一する**．`@external suspend fn` は `Io`（非 `Immediate`）を，`@external fn` と `dbg` は `Immediate[Io]`（`Immediate`）を送出する．`Io` も `Immediate[Io]` も `with` では取り除けず，エントリー（ホスト）まで残る．移行措置として 1 マイナーバージョンの間は `Async` を `Io` の非推奨エイリアスとして残す．
- `with H { body }` は，`init`・`release`・非 `suspend` 操作の依存を常時要求しつつ，`H` の `suspend` 操作由来の依存は `body`（または同じ `with` 内の別項目の発火した依存）が `E`（非 `Immediate` 側）を使うときに限って要求する．名前のない項目では，`body` の `R` か，同じ `with` 内の別項目が必要とするものに，`Immediate` も `Pure` も付かない集合型パラメータがあるときも，使われたものとして要求する．
- `uses` 句を書いた関数でも，capability 仮引数は，本体の `R` にあるものだけを `R` に入れる．
- ホストとの境界の関数型は，外部関数の戻り値と `@export` fn の仮引数・戻り値でも，`Immediate` に限る．
- `fn` 操作および非 `suspend` handler member の実装に対する E4303 は，「本体の `R` が `Immediate` であること」の 1 条件に単純化する．

```emel
@intrinsic
pub fn dbg[A](value: A) -> A uses { Immediate[Io] }

fn stamp() -> Instant uses { Immediate[Clock] } {
  clock <- Clock
  clock.now()
}

fn read_now() -> Instant uses { Immediate[Io] } {
  with SystemClock {
    stamp()
  }
}

fn run_atomic(q: use Queue[Int]) -> Bool {
  atomically(|| q.try_offer(1)) # R of closure is { Immediate[q] }, which is Immediate
}
```

## Motivation

### 今の扱い 1: `Immediate` がエフェクト単位のため，待たない操作まで非 `Immediate` になる

現行仕様（`[type.effect-bound]`）では，1 つでも `suspend fn` または `suspend handler` member を持つエフェクト全体が非 `Immediate` とみなされる．そのため，実際には一切待たない `fn` 操作を呼ぶだけのコードが E4302 や E4303 で弾かれてしまう（`a4130fde` の `emela check` で確認済み）．

```emel
# 現行仕様での問題例（clock.now() は fn であり待たない）
fn stamp() -> Instant uses { Clock } {
  clock <- Clock
  clock.now()
}

handler Audited: Logger {
  fn info(msg) {
    _ts = stamp() # E4303: calling `stamp` may suspend because it uses effect `Clock`
    ()
  }
}

# 外部の同期コールバックや R: Immediate 制約でも同じ問題が起きる
fn run_atomic(q: use Queue[Int]) -> Bool {
  # E4302: effect `Queue` may suspend, but `R` of `atomically` must be `Immediate`
  atomically(|| q.try_offer(1))
}
```

この粗さのしわ寄せとして，現行仕様には次のような歪みや特例が積み上がっている：

- `[effect.decl]` の E4303 が「本体の `R` が `Immediate` である」か「本体に中断しうる呼び出しがない」の 2 条件に分かれ，外側の `clock.now()` と内側の `with InstantClock { clock.sleep(1) }` の混在や，`stamp()` 経由の呼び出しが通らない．
- `[fn.loop]` で，`fn` 操作の本体に `for` を書くとリスト走査だけでも E4303 になり，別関数へ切り出すワークアラウンドを要求している．
- `emela-lang/spec#89`: `fn` 操作の本体の `loop` 式が待たない操作しか呼ばなくても E4303 になってしまう．
- `emela-lang/spec#79`: 非 `suspend` の handler member が開く内側の effect に `suspend fn` があると，外側の effect が `Immediate` とみなされたまま中断がすり抜ける．
- `emela-lang/spec#72`: `Clock.now()` を `Immediate` にするために `Clock` を読み取りと待機へ分割せざるを得ない議論が起きている．
- `emela-lang/spec#91`: 複数 effect を実装する handler の capability について，呼んだ操作の effect 単位での `Immediate` 判定や capture の特例が別途必要になっている．
- `Std.Semaphore.try_with_permits` は非 `suspend` の `TryPermits` しか開かないのに，`Semaphore` が非 `Immediate` であるため `R: Immediate` な場所から呼べない．

### 今の扱い 2: `Async` と `Io` の二重管理と特例

`host-side-effects`（採択済み）により，ホストへ到達しうることを表す `Io`（`Immediate`）が導入され，既存の `Async`（非 `Immediate`）と合わせて 2 つの host effect が並存する形になった（`[effect.host]`・`[effect.host-access]`）．

その結果，「`Async` を含む集合は `Io` も含む」「表示・E4301・E4302 では `Async` と並んだ `Io` を隠す」という `Async` 専用の包含・表示規則が `[effect.host-access]`・`[type.inference]`・`[diag.list]` に散在している．しかし `Async` が表しているのは「ホスト側で待機しうる I/O」にほかならず，`Clock` と `Immediate[Clock]` の関係と構造がまったく同じである．

### 現行仕様で取れる回避策と限界

- `Clock` を `WallClock` と `Sleeper` に分けるようなエフェクト分割は，1 つの資源（`Queue`・`Semaphore`・`Tasks`）の同期操作と待機操作まで分割する羽目になり，capability を 2 本受け渡す必要が生じる．
- `fn` 操作の本体で `stamp()` を使わず `clock.now()` を直接書き並べる，あるいは `for` を別関数へ逃がす（`[fn.loop]`）回避策は抽象化を壊すうえ，`R: Immediate` 制約（`atomically(|| q.try_offer(1))` 等）には使えない．

## Proposal

### Syntax

新しい予約語・記号・文法規則は追加しない．

`Immediate[E]` は現行 `[grammar.type]` の `effect_item`（`type_ref "[" type "]"`）および `type_arg`（`type`）としてそのまま構文解析される（現行の `emela fmt` でも文法エラーなく整形できることを確認済み）．

- **書ける場所（`R` の要素としてのみ）**:
  - `uses` 句の要素: `uses { Immediate[Clock] }`，`uses { Immediate[Io], ProcessHost }`
  - 集合型引数: `Handler[Timeout, Immediate[Clock]]`，`Spawn[F, { Immediate[Io], ProcessHost }]`
- **書けない場所（コンパイルエラー）**:
  - capability 型（`use Immediate[Clock]`）：本提案では capability 型 `use E` の構文は拡張しない（提案者の決定；将来の後方互換な拡張の余地は残す）．
  - handler の頭や handler member の宣言（`handler H: Immediate[Clock]`，E4003）：ハンドラは常にエフェクト `Clock` 全体を実装する．
  - 効果エイリアス（`c <- Immediate[Clock]`）：`c <- Clock` と書き，非 `suspend` 操作だけを呼べば `Immediate[Clock]` が推論される．
  - ラベルの元エフェクト（`effect L of Immediate[Clock]`，E4201）：ラベルは `effect L of Clock` と宣言し，非 `suspend` 操作が `Immediate[L]` を送出する．
  - capability-bound 型の宣言（`type Handle uses Immediate[Files]`）．
  - `with` の項目や `by` の右辺（`with Immediate[Clock]` 等）．
- **`Immediate[...]` の引数に書けるもの**:
  - エフェクト名（型引数・モジュール修飾を含む），またはラベル名．
  - 通常の型（`Immediate[Int]`），ホスト種別（`Immediate[ProcessHost]`），集合型パラメータ（`Immediate[R]`），ネスト（`Immediate[Immediate[Clock]]`），および引数の個数が 1 でない形（`Immediate[]`，`Immediate[A, B]`）はコンパイルエラーとする．
  - すでに本質的に `Immediate` なエフェクト（`Immediate[State[Int]]`・`Immediate[Logger]`・`Immediate[External]` 等）は，冗長警告を出したうえで `E` と同じものとして扱う（提案者の決定）．
- 名前 `Immediate` は現行どおりインポート不要で参照できる（`[module.resolution]`）．制約位置（`[R: Immediate]`）では集合制約として，`R` の要素位置（`Immediate[E]`）ではエフェクトの非中断バリアントとして解決する．

### Meaning

#### 1. `Immediate[E]` と 2 つの要素

- あるエフェクト `E` が **中断しうる（may suspend）** とは，`E` が次のいずれかを満たすことをいう：
  1. `E` が host effect `Io` である．
  2. `E` が `suspend fn` 操作または `suspend handler` member を宣言している．
  3. `E` が宣言する handler member `M` の開くエフェクト（`effects(M)`）の中に，中断しうるエフェクトがある（推移閉包；提案者の決定）．開いたハンドラで待つ関数の `R` には `E` しか残らないので，待つことを `E` の待つ側で表す．待たない操作だけを使う関数は，`uses { Immediate[E] }` と書く．
  4. `E` がラベル `effect L of U` であり，`U` が中断しうる．
- 中断しうるエフェクト `E` は，`R` に **待たない側** と **待つ側** の 2 つの要素を持つ．`E` の capability `c` も同じく 2 つの要素を持つ（提案者の決定）．
  - **`Immediate[E]`**（`Immediate[c]`）は，待たない側の要素だけを表す．
  - **`E`**（`c`）は，両方の要素を表す略記である．`uses { Clock }` は，待たない側と待つ側の両方を持つ集合を書いたものになる．
  - 待つ側だけを表す書き方はない．待つ側を持つ集合は，常に待たない側も持つ．`R` に待つ側を足すものは，待たない側も足す．
- `R` の包含は，今までどおり要素の集合の包含である．要素どうしの順序は定めない．「部分型は E と R の包含だけ」（`[intro.premises]`・`[type.not]`）という原則は変わらない．次のことは，上の定義から出る．
  - `{ Immediate[E], E }` は `{ E }` と等しい．表示では `Immediate[E]` を省く．
  - `uses { Immediate[E] }` の関数は `uses { E }` が期待される場所へ渡せる（逆は E4301）．
  - 2 つの要素に分かれるのは `R` の中だけである．`with` の上書き判定・layer の重複（E4102）・ハンドラ実装の対象は，エフェクト `E` そのものである．
- `Immediate[E]` と集合型パラメータ `R` を並べた関数型（`g: fn() -> () uses { Immediate[Clock], R }`）に，`E` の待つ側を使う関数を渡せる（提案者の決定）．待つ側は `R` に入り，待つ側を持つ集合は待たない側も持つので，`R` は `{ Clock }` になる．待つ側を受けたくない関数は，次のどちらかで書く．
  - `uses { Immediate[Clock] }`：`Clock` の待たない側だけを許す．待つ側を使う関数は E4301 になる．
  - `[R: Immediate]` を付けた `uses { Immediate[Clock], R }`：ほかのエフェクトも許すが，待たないものに限る．待つ側を使う関数は E4302 になる．
- 以下で「`E`（非 `Immediate` 側）が `R` に現れる」とは，`E` の待つ側の要素が `R` にあることをいう．capability についても同じである．

#### 2. `Async` の廃止と `Io` への統一

- `Async` を廃止し，**`Io` を唯一の host effect** とする（`[effect.host]`・`[effect.host-access]`）．節名の安定性のため，`[effect.async]` は `[task.deferred]` と同様に廃止された旨を記す見出しとして残す．
- 移行措置として，1 マイナーバージョンの間は `Async` を `Io` の非推奨エイリアスとして残し（非推奨警告を出し，`Io` への書き換えを助言する），次のマイナーバージョンで削除する（`[open.next]` に記録する；提案者の決定）．
- `Io` は中断しうる host effect であり，その非中断バリアントが **`Immediate[Io]`** である．
- 外部関数の呼び出し（および関数値参照・返される関数型）が `R` に足す要素（`[ext.call]`）：

  | 宣言 | `R` に足す要素 |
  |---|---|
  | `pure fn` | なし |
  | `fn` | `Immediate[Io]`，`External`，および `uses` のホスト種別 |
  | `suspend fn` | `Io`，`External`，および `uses` のホスト種別 |

  外部関数が返す関数型には，返した外部関数が `suspend fn` であっても `Immediate[Io]` を足す．今も，`suspend fn` が返す関数は `Async` を持たない．

- `Io` も `Immediate[Io]` も `with` では取り除けず，エントリーだけが供給する．`main`・テスト関数・`@export` fn・エントリーアダプタはすべて `Io`（したがって `Immediate[Io]` も含む）を供給する（`[effect.host]`）．
- 外部関数のコールバックの境界型（`[ext.boundary]`）：
  - 境界型の関数型の `R` に含められるエフェクトは `Io`（`Immediate[Io]` 含む），ホスト種別，および呼び出し時に渡す関数についてはそのモジュールの `External` に限る（E5003）．
  - 外部関数の仮引数のコールバックは引き続き `Immediate` が要求されるため，`Immediate[Io]` は通り，`Io` は E4302 になる．`pure fn` のコールバックは引き続き `Pure` が要求されるため，`Immediate[Io]` も `Io` も E4302 になる．
  - 境界型の関数型の `R` は，どこに書いても `Immediate` でなければならない（E4302）．外部関数の返す関数型と，`@export` fn の仮引数・戻り値の関数型にも，コールバックと同じ制約を広げる．境界をまたぐ呼び出しは，どちらの向きでも結果を待たないためである．エントリーアダプタの最初の仮引数は境界型ではないので，`Io` を書ける（`Http.serve`）．
- `native` ターゲットの `@export` fn（`[target.native.export]`，E5202）は，`R` に `Io`（非 `Immediate`）があるときコンパイルエラーとし，`Immediate[Io]` のみなら許可する．
- 現行仕様で `Async` 向けに置かれていた「`Async` があると `Io` を自動で含める・表示や E4301/E4302 で隠す」という特例は不要になり，「`E` は待たない側と待つ側の両方を表す」という一般規則に統合される（`uses { Async }` が `{ Async, Io }` を表していた規則を，すべての中断しうるエフェクトに広げた形になる）．

#### 3. 操作呼び出し・handler member・capture・量化関数型による導入

中断しうるエフェクト `E`（およびその capability `c`）に対する導入規則は次のとおり（中断しないエフェクトについては従来どおり `E` / `c` をそのまま足す）：

- `fn` 操作の呼び出し・関数値取り出し → `Immediate[E]`（または `Immediate[c]`）
- `suspend fn` 操作の呼び出し・関数値取り出し → `E`（または `c`）
- `suspend handler` member `E.M(...)` / `c.M(...)` を開く → `E`（または `c`）
- 非 `suspend` handler member `E.M(...)` / `c.M(...)` を `with` 項目で開く：
  - 基本として `Immediate[E]`（または `Immediate[c]`）を足す．
  - さらに，本体の `R` が「`M` の開いたエフェクト `F ∈ effects(M)`（名前付き項目ならその capability `x`）の非 `Immediate` 側」を含むとき，**`E`（または `c`）へ格上げして足す**．名前のない項目では，本体の `R` に `Immediate` も `Pure` も付かない集合型パラメータがあるときも格上げする（Meaning 4 の発火の条件）．
  - これにより，`effect Files { handler Open(path: String): ReadFile }` で `Open` 自体が非 `suspend` でも，`with f = Files.Open("a") { f.read() }` は `Files`（非 `Immediate`），`with f = Files.Open("a") { f.size() }` は `Immediate[Files]`（`Immediate`）になる（`emela-lang/spec#79` の解消）．
- クロージャまたはローカル `fn` が capability `c` を取り込む（capture）だけ → 外側の `R` には `Immediate[c]` を足す（`c` への操作呼び出しはクロージャ自身の `R` に入る）．
  - これにより，取り込みだけでは外側の `Immediate` 性を壊さず，かつ流出検査（E4405）・`Pure` 検査（E4302）・非 `@borrowed` 外部コールバック検査（E5003）の対象にはそのまま残る．
- `uses` 句を省いた関数では，capability 仮引数および capability-bound 型仮引数（`s: use Semaphore`，`t: Task[A]` 等）の集合は本体から決まる．本体が非 `suspend` 操作しか呼ばなければ呼び出し側には `Immediate[c]` が伝播し，`suspend` 操作を呼べば `c` が伝播する．
- `uses` 句を書いた関数では，今は，本体が使うかどうかによらず capability 仮引数の集合がまるごと `R` に入る（`[type.inference]`）．これを，`uses` 句を省いた関数と同じく，本体の `R` にあるものだけを，その側で入れるように改める（提案者の決定）．本体が使わない capability は入れない．仮引数の型は，その capability を受け取ることだけを示し，使うかどうかも，それで待つかどうかも示さない．また，`uses` 句に `q` は書けないので，コンパイラがいつも足すと，書いた人が言っていないことをシグネチャに足し，それを打ち消す書き方もないことになる．
- 本体のない宣言（trait の関数，`@intrinsic` の関数，`suspend fn` 操作）では，capability 仮引数の集合は両方の側が入る．`fn` 操作では，実装が待てないので（E4303），待たない側だけが入る．
- たとえば `Std.Semaphore.try_with_permits` のシグネチャは変えずに，呼び出し側へ `Immediate[s]` が伝播する．
- 本体が見えない**量化関数型**（`f: fn(use E) -> T uses {}` や `f: fn(Task[A]) -> T uses {}`，`[type.rules]`）の呼び出し `f(c)` では，`f` が `suspend` 操作（または `join`）を呼びうるものとして安全側に `c`（非 `Immediate` 側）を `R` に足す（`E` が中断しないエフェクトならそのまま `Immediate`）．

#### 4. `with` による消去と条件付き `requires`（提案者の決定）

- `with H { body }` は，`provides(H)` の各エフェクト `E` について **`E` と `Immediate[E]` の両方**を `body` の `R` から取り除く．名前付き項目 `with x = H { body }` も **`x` と `Immediate[x]` の両方**を取り除く．
- ハンドラ `H` の依存は，内側ハンドラ（handler member の実装）についても再帰的に次の 2 つに分ける（いずれも `self`・フィールドの capability・`H` のモジュールの `External` を除いた集合）：
  - **常時依存 `requires_base(H)`**: `init` の本体，`release` の本体，すべての `fn` 操作の本体，および各非 `suspend` handler member の内側ハンドラ `M` の `requires_base(M)` の和集合（これにより `ReadFile.size()` のような内側 `fn` 操作の依存も落ちずに含まれる）．
  - **中断時依存 `requires_suspend(H, E)`**: `H` が実装する各エフェクト `E` について，`E` の `suspend fn` 操作の本体，`E` の各 `suspend handler` member の内側ハンドラ `M` の全依存（`requires_base(M) ∪ ⋃_F requires_suspend(M, F)`），および `E` の各非 `suspend` handler member の内側ハンドラ `M` の中断時依存（`⋃_F requires_suspend(M, F)`）の和集合．
- さらに，ハンドラ `H` のフィールド（タプルやレコードなどフィールド型の深い位置を含む，`[effect.use]`）に保持された capability について，操作本体・`release`・内側ハンドラの `R` に現れるフィールド集合を **`init` の戻り値型 `Self(...)` で対応づけられた元の集合**（`init` 仮引数の capability 集合 `Bound(i)`，または `init` 内で開いた handler member `F.M(...)` の `F`）へ置換したうえで，上の `requires_base(H)` と `requires_suspend(H, E)` へ組み込む（`fn` 操作の本体は E4303 により非 `Immediate` な操作を呼べないため，非 `Immediate` な利用は `init`・`release`・`suspend` 操作／内側ハンドラに限られる；提案者の決定）：
  - **フィールドが `init` 内で開いた非 `suspend` handler member `F.M(...)` 由来の場合**：`init`・`release` からの非 `Immediate` 利用は `requires_base(H)` に `F` を，`E` の `suspend` 操作／内側ハンドラからの非 `Immediate` 利用は `requires_suspend(H, E)` に `F` を入れる（`emela-lang/spec#79` の `init` 経由版の解消）．
  - `init` 内で `F.M(a)` を開くときの引数 `a` の capability も，開いたものを待つ側で使えば待つ側が要る（`M` の実装が，その capability で待ちうるため）．
  - **フィールドが `init` の引数由来の場合（`captures(H)`）**：`captures_base(H)` にはまずすべての引数 capability `arg` について `Immediate[arg]` を常時入れる（一度も使われない引数でも流出 E4405・`Pure`・E5003 が効くようにするため）．そのうえで，上の置換によって `requires_base(H)`（`init`・`release`）に `Bound(i)` の非 `Immediate` 側が入れば常時 `arg` へ格上げし，`requires_suspend(H, E)`（`E` の `suspend` 操作／内側ハンドラ）に入れば `E` が発火するときに限って `arg` へ格上げする．
    - 例：`handler Wrapper(c: use Clock): MyClock` で `init`・`release` が中断せず `sleep` だけが `self.c.sleep` を呼ぶなら，`with Wrapper(c: clock) { mc <- MyClock; mc.now() }` の `R` は `{ Immediate[clock] }`（`Immediate`），`mc.sleep(1)` を呼べば `{ clock }` になる．一方 `release { self.c.sleep(1) }` を持つ `SlowRelease` では `with SlowRelease(c: clock) { ... }` の `R` に常時 `clock` が入る．
    - 複数エフェクト `E1 + E2` を実装する `handler TwoQueues(q1: use Queue[Int], q2: use Queue[Int]): E1 + E2` では，`E1` が `self.q1` だけを使い `E2` が `self.q2` だけを使う場合，`Self(q1:, q2:)` の対応により `E1` の非 `Immediate` 利用は `q1` のみを格上げし，`q2` は `Immediate[q2]` のまま保たれる（1 つのエフェクト `Pipe` の中に `q1` を使う `suspend fn wait1` と `q2` を使う `suspend fn wait2` が同居する場合は，エフェクト単位の 2 値判定として `Pipe` 発火時に両方とも格上げされる）．
- `init`・`release`・操作の本体が，`self` を `use E` の仮引数に渡すなどして，`H` 自身の `E` で待つときは，`requires_suspend(H, E)` もそこで要る．`release` で待つなら，本体が `E` で待たなくても常に要るので，`requires_base(H)` に入れる．内側ハンドラの `self` も同じである．
- 組み込みのハンドラ（`Tasks`・`Task.Background`・`Generator` など）は分けず，依存と取り込みをすべて常時必要とする．`Tasks` と `Task.Background` のタスクは `join` しなくても動き，`release` がその終わりを待つためである．
- `with H { body }` の `R` には：
  1. `requires_base(H)` を常に足す（`init` と `release` は `with` の出入りで必ず実行されるため，`init` や `release` が `Io` を要求するなら本体が空でも `Io` が残る）．
  2. 項目が供給する `E` が **発火する** ときに限り，`requires_suspend(H, E)` を足す．`E` が発火するのは，次のどれかのときである．
     - 名前のない項目で，`body` の `R` または同じ `with` 内の別項目の**発火した依存**（`requires_base` と発火済みの `requires_suspend`）に，**`E`（非 `Immediate` 側）** が現れる．
     - 名前付き項目 `with x = H { body }` で，`x` が `E` について非 `Immediate` に使われる．
     - 名前のない項目で，`body` の `R` または同じ `with` 内の別項目が必要とするものに，`Immediate` も `Pure` も付かない集合型パラメータ（省いた節に置かれる隠れた集合変数を含む）がある．別項目にあるのは，`with SystemClock, tasks = Tasks() { tasks.start(g) ... }` のように，`g` の集合型パラメータが `Tasks` の `R` に入る場合である（`body` の `R` には `tasks` しかない）．このときは，項目が供給する中断しうるエフェクトがすべて発火する（提案者の決定）．
- **集合型パラメータに隠れた操作**：`with` は，`body` の `R` にある集合型パラメータからは何も取り除かない（`[effect.with]`）．一方，実行時には，その中に隠れた `E` の操作にも，名前のない項目のハンドラが届く．隠れた操作が待つかどうかは本体から分からないので，待つものとして扱う．
  - 名前のない handler member の項目 `E.M(a)`，layer を展開した項目，ラベルの項目も，名前で供給するので同じ扱いになる．`E.M(a)` では `E` を格上げし（Meaning 3），引数の capability も下の `captures` の規則で格上げする．
  - 名前付き項目は，名前では何も供給しないので，隠れた操作は届かない．
  - 発火して足した依存は，同じ `with` の別の項目を続けて発火させる．
  - 待たない関数だけを受けるときは，集合型パラメータに `Immediate` を付ける．

  ```emel
  # `g` may sleep: `Io` is needed
  fn wrap[R](g: fn() -> () uses { R }) -> () uses { Io, R } {
    with SystemClock { g() }
  }

  # `g` cannot sleep
  fn wrap_immediate[R: Immediate](g: fn() -> () uses { Immediate[Clock], R }) -> ()
    uses { Immediate[Io], R } {
    with SystemClock { g() }
  }
  ```

- 例：
  - `SystemClock` は `init`/`release` がなく，`now` が `Immediate[Io]`，`sleep` が `Io` を要求する．よって `with SystemClock { clock <- Clock; clock.now() }` の `R` は `{ Immediate[Io] }`（`Immediate`），`with SystemClock { clock <- Clock; clock.sleep(1) }` の `R` は `{ Io }` になる．
  - 同じ `with` 内の連鎖でも，`with SystemClock, MyWrapper { w <- Wrap; w.fast() }`（`MyWrapper.fast` が `Immediate[Clock]`，`MyWrapper.slow` が `Clock`）では `MyWrapper` の `requires_suspend` が発火しないため，`SystemClock` にも `Clock` が届かず全体の `R` は `{ Immediate[Io] }`（`Immediate`）になる．
  - `InstantClock` は `sleep` も空なので，`with InstantClock { clock <- Clock; clock.sleep(1) }` の `R` は `{}`（`Immediate` かつ `Pure`）になる．
  - `init`・`release`・`fn` 操作が空で `suspend fn` だけが `Io` を要求するハンドラ（例：`SystemSleeper`）を `with SystemSleeper { 1 }` のように開いて `suspend fn` を呼ばない場合，`requires_base` も空なので `R` は `{}`（`Pure`）になる（`init` も `release` も走らず実際には何も起きないため，そのまま許容する；提案者の決定）．
- **粒度の境界（操作単位までは分けない）**：同じエフェクト内にある使っていない操作の依存が合流する点（`fn` 操作同士が `requires_base(H)` に合流する点，および 1 つのエフェクト内の複数 `suspend fn` 同士が `requires_suspend(H, E)` に合流する点）は，現行仕様がハンドラの全操作を 1 つの `requires(H)` に合流させているのと同じ意図的な近似であり，操作単位までの細分化は行わない（Alternatives）．現行仕様から精度が後退するケースはなく，非 `suspend` と `suspend` の 2 段階に分かれる分だけ改善する．
- **抽象 handler member 項目 `E.M(a)` / `c.M(a)` の `captures`**：
  - `M` が `suspend handler` の場合：`init`・`release` が引数 capability で中断しうるため，`captures` は各引数 capability `arg` について常時非 `Immediate` 側（`arg`）を足す．
  - `M` が非 `suspend` の場合：`init`・`release`・`fn` 操作は E4303 により非中断が保証されているため，`captures` は常時 `Immediate[arg]` を入れ，`M` の開いたエフェクト `F ∈ effects(M)`（名前付き項目ならその capability `x`）が発火するときに限って `arg` へ格上げする．
- **layer と初期化順・循環検査（`[effect.layer]`・`[dyn.with]`）**：
  - `layer` 宣言時点での循環依存（E4101）および `with` 項目の初期化順（`[dyn.with]`）は，本体に依存しない静的な性質として，従来どおり `requires_base(H) ∪ ⋃_E requires_suspend(H, E)`（全依存）で判定する．
- **ラベル項目（`[effect.label]`）**:
  - `with L { body }` は `E` と `Immediate[E]` を取り除き，`E` が発火すれば `L` を，そうでなければ `Immediate[L]` を要求する．
  - `with L by P { body }` は `L` と `Immediate[L]` を取り除き，`P` の規則に従う（`P` がハンドラなら `requires_base` + 条件付き `requires_suspend`．`P` がエフェクトかラベルなら，`L` が発火すれば `P` を，そうでなければ `Immediate[P]` を要求する）．
  - `default` のラベル `L` は，`E` を供給する項目が一緒に供給する．`L` が待つ側で使われたときも，その項目で `E` が発火する．

#### 5. 制約 `Immediate`・`Pure` と E4303

- **制約 `Immediate`（`[type.effect-bound]`）**:
  - 要素 `x ∈ R` が `Immediate` であるとは，次のいずれかを満たすことをいう：
    1. `x` がホスト種別（`ProcessHost`, `PageHost`）である．
    2. `x` が `Immediate[E]` または `Immediate[c]` である．
    3. `x` が中断しうるエフェクトでないエフェクト `E`（`State[S]`, `Logger`, `External` 等），またはその capability `c` である．
  - 集合 `R` が `Immediate` であるとは，すべての要素が `Immediate` であり，含まれる集合型パラメータがすべて `Immediate`（または `Pure`）制約を持つことをいう．
- **制約 `Pure`（`[type.effect-bound]`）**:
  - 現行どおり「すべての要素がホスト種別であること」．`Immediate[E]` も `Immediate[Io]` もエフェクトなので `Pure` は満たさない．`Pure ⇒ Immediate` はそのまま保たれる．
- **E4303（`[effect.decl]`）**:
  - `fn` 操作の実装本体，および非 `suspend` handler member の `init`・`release` の本体に対する規則を，次の **1 条件** に統一する：
    > 本体の `R` は `Immediate` でなければならない（E4303）．
  - これにより，`clock.now()`・`stamp()`・`for x <- Seq.from_list(...)`（`[fn.loop]` の特例も削除）・`loop` 式（`spec#89`）・`with InstantClock { clock.sleep(1) }`・`with SystemClock { clock.now() }` およびそれらの混在がすべて「本体の `R` が `Immediate` である」だけで一様に通る．

#### 6. 標準ライブラリ・ツール（`[lib]`・`[api]`・`[cmd.pome]`・`[lsp]`）

- `dbg[A](value: A) -> A uses { Immediate[Io] }`（`[api.prelude]`）．
- `Std.Http.serve`（`[api.std.http]`・`[lib.http-service]`）：`Async` を `Io` に置き換える（`Spawn[F, { Io }]`，`uses { Io, ProcessHost }`）．`Io` は `Immediate[Io]` を含むので，タスク内で `dbg` や `SystemRandom` を開く既存コードはそのまま通る．
- `Std.Semaphore`・`Std.Task`・`Std.Generator`・`Std.Seq`：シグネチャ変更なし（`try_with_permits` は本体推論により呼び出し側へ `Immediate[s]` が伝播する）．
- `System*` ハンドラおよび `Platform`・`Process` layer（`[lib.layers]`・`[api.std.*]`）：`Async` の記述を削除し，`Immediate[Io]`（常時）と `Io`（中断時）に分けて記す．
- **`[cmd.pome]`（semver 互換性）**：`uses` 句の要素を `E` から `Immediate[E]` へ狭める変更は後方互換（効果の削減と同じ扱い），`Immediate[E]` から `E` へ広げる変更は破壊的変更とする．
- **`[lsp.hover]`**：関数・クロージャの hover では非中断利用の capability を `uses { Immediate[q] }` のように表示する．ハンドラの hover の `uses` は全依存（`requires_base ∪ ⋃ requires_suspend`）を，本体によらず表示する．
- **`[lsp.code-action]`**：
  - E4301 quick fix で `uses { Immediate[Clock] }` に `Clock` を加えるとき，包含規則により `{ Clock }` へ畳み込む．
  - W4303 に対し，`Async` を `Io` へ書き換える quick fix（タイトルは ``Write `Io` `` の形）を提供する（提案者の決定）．W4302 に対しても，`Immediate[E]` を `E` へ書き換える quick fix を提供する．書き換えた結果と同じものが同じ集合にもうあれば，要素を取り除く．
  - この 2 つの quick fix は自動とし，`emela lint --fix`（`[cmd.lint]`）と `source.fixAll.emela` で適用する．直し方が 1 つで，プログラムの意味を変えず，間違いの手がかりを隠さないため，`[lsp.code-action]` の自動の条件を満たす．E4301 の quick fix は，今のまま手動とする．

### Typing rules

`[type.rules]` に次を加える・改める：

- `R` の要素：中断しうるエフェクト `E` と capability `c` は，それぞれ待たない側と待つ側の 2 つの要素を持つ（Meaning 1）．`R` の比較と包含の判定は，略記を展開した要素の集合に対して今までどおり行う．要素どうしの順序も，新しい部分型も加えない．
- 名前付きの型の型引数の中では，今までどおり集合の等しさで比べる．`Box[Immediate[Clock]]` と `Box[Clock]` は別の型である（Compatibility）．
- 操作呼び出し・handler member 展開・capture・量化関数型呼び出しの `R` は Meaning 3 に従う．
- `with H { e }` の `R`：
  - `R_rem = R_e ∖ { E, Immediate[E] | E ∈ provides(H) } ∖ { x, Immediate[x] | x は名前付き項目 }`
  - `R_cond = ⋃ { requires_suspend(H_i, E) ∪ captures_suspend(H_i, E) | H_i が E を供給し，E が発火する }`（発火の条件は Meaning 4）
  - `R_with = R_rem ∪ requires_base(H) ∪ captures_base(H) ∪ R_cond ∪ R_args`
  - 条件部（`R_src` を，本体の `R` か，同じ `with` の別項目が必要とするものとして，`E ∈ R_src ⇒ (requires_suspend(H_i, E) ∪ captures_suspend(H_i, E)) ⊆ R_with`）は単調であり，不動点反復で最小解が一意に定まる．
  - 集合型パラメータに `Immediate`・`Pure` が付くか（推論で付く場合を含む，`[type.effect-bound]`）は，条件部を適用する前に決める．条件部が足すのは具体的なエフェクトと capability だけなので，後から付く制約が増えることはない．
  - 同じ関数の中で推論している途中の集合は，解いた結果の要素で判定する．集合型パラメータとして扱うのは，解いた後も変数のまま残るものである．
- 型の表示（`[type.inference]`）：
  - `R` に `E` と `Immediate[E]` が両方入った場合は `E` のみ表示する．
  - `Io` と `Immediate[Io]` もこの一般規則だけで表示され，`Async` 専用の省略規則は削除する．

## Diagnostics

- [ ] **W4302（新規）**: すでに本質的に `Immediate` なエフェクトに `Immediate[E]` を書いた場合の冗長警告（提案者の決定）．メッセージ例：`` `Immediate[State[Int]]` is redundant: effect `State[Int]` cannot suspend``，``= help: write `State[Int]` ``．
- [ ] **W4303（新規）**: 移行期間（1 マイナーバージョン）の間，`Async` を書いた場合の非推奨警告（提案者の決定）．メッセージ例：`` `Async` is deprecated``，``= help: write `Io` ``（`Io` のエイリアスとして扱う）．LSP は `Io` への書き換えを quick fix として提供する（`[lsp.code-action]`）．
- [ ] **E4307（新規）**: `Immediate[...]` の引数が不正な場合（通常の型・ホスト種別・集合型パラメータ・`Immediate` のネスト・引数個数が 1 でない場合），および `use Immediate[E]`・`c <- Immediate[E]`・`type T uses Immediate[E]` など許されない位置に書いた場合．メッセージ：``the argument of `Immediate` must be an effect or a label`` / `` `Immediate[Clock]` can be written only in an effect set``．
- [ ] **E4003**: `Async` の記述を削除し，`Io` を唯一の host effect とする（移行期間中の `handler H: Async` は引き続き E4003）．`handler H: Immediate[Clock]` および handler member の `: Immediate[Clock]` も E4003 とし，``= help: write `Clock` `` を出す．
- [ ] **E4201**: `effect L of Immediate[Clock]` をエラーとし，``= help: write `effect X of Clock` `` を出す．
- [ ] **E4301**: `Async` の記述および `Async` があるときに `Io` を隠す特例を削除する．不足している要素が `Immediate[E]` だけで `uses` にない場合は `Immediate[E]` を名指しし，`uses { Immediate[Clock] }` に対して `Clock`（`sleep`）が不足する場合は ``effect `Clock` may suspend, but `uses` has only `Immediate[Clock]` `` のように差を示す．発火によって要る要素が不足するときは，``= note: `SystemClock` needs `Io` because the body may wait through `Clock` ``（集合型パラメータが原因なら ``because `R` may hide an operation that waits``）を項目に付ける．`Io` / `Immediate[Io]` が不足するときの由来注記（``= note: `Immediate[Io]` comes from `SystemRandom`, and a `with` does not remove it``）は現行 `Io` の注記を引き継ぐ．
- [ ] **E4302**: `Async` の記述と `Async` による `Io` 抑制特例を削除する．`Immediate` 制約違反では非 `Immediate` な要素（`Clock`, `Io` 等）を報告し，`Pure` 制約違反では `Immediate[Io]` や `Immediate[Clock]` も他のエフェクトと同様に報告する．外部関数の返す関数型と，`@export` fn の仮引数・戻り値の関数型にも出す（``effect `Io` may suspend, but functions returned by external function `get` must be `Immediate` ``，``functions passed to exported function `add` ``，``functions returned by exported function `make` ``）．
- [ ] **E4303**: 規則を「本体の `R` が `Immediate` であること」に単純化したのに合わせ，メッセージと助言から「`fn` 操作を直接呼ぶ」「`for` を別関数に切り出す」といった現行の回避策を削除する．原因箇所は `R` に非 `Immediate` 要素を導入した式（操作呼び出し・関数呼び出し・`with` 項目・handler member 展開）を指す．
- [ ] **E4402**: `Async` を削除し，`use Io`（移行期間中は `use Async` も同様）を host effect の `use` エラーとする．
- [ ] **E5002**: 外部関数の `uses` 句で `Async` の記述を削除し，`Io` と `Immediate[Io]` の助言を揃える（``= help: `Io` is added to every external `suspend fn`, and `Immediate[Io]` to every other external function that is not a `pure fn` ``）．
- [ ] **E5003**: 境界型のコールバックで許される host effect の記述を `Async` と `Io` から `Io`（`Immediate[Io]` を含む）に改める．
- [ ] **E5202**: `native` の `@export` fn の条件を「`Async` を含む」から「`Io`（非 `Immediate`）を含む」に改める（メッセージ文面 ``exported function `f` may suspend, which target `native` does not support`` はそのまま一致する）．

## Compatibility

### ユーザ定義・標準ライブラリのエフェクト（後方互換）

- `Clock`・`Queue`・`Semaphore`・`Tasks`・`Yield`・`Generator`・`Http`・`FileSystem` 等を使う既存の `uses { E }` および `use E` は，意味が変わらない（`E` は `Immediate[E]` を含むので，非 `suspend` 操作だけを呼ぶ関数が `uses { Clock }` と書いていても通る）．ただし，次の場合を除く．
- **通らなくなるプログラム（破壊的変更）**: 名前付きの型の集合型引数は，包含ではなく等しさで比べる（`[type.rules]`）．戻り値型を省いた関数が，非 `suspend` 操作だけを呼ぶ関数値を名前付きの型に入れて返すと，その集合型引数は `Clock` ではなく `Immediate[Clock]` と推論され，`Clock` を書いた型と合わなくなる（E4301）．

  ```emel
  type Box[R](f: fn() -> Instant uses { R })

  fn open_box(b: Box[Clock]) -> Instant uses { Clock } {
    (b.f)()
  }

  # now: Box[Clock], with this proposal: Box[Immediate[Clock]]
  fn make() {
    Box(f: || {
      clock <- Clock
      clock.now()
    })
  }
  ```

  - `open_box(make())` は今は通り，この提案の後は E4301 になる．戻り値型を `-> Box[Clock]` と書けば通る．1 つの本体の中で `Box(...)` を作って `open_box` に渡す形は，戻り値型がなくても通る．
  - 確かめ方：`Immediate[E]` の実装はまだないので，今の `emela`（`0.30.0-dev+8331f51`）で，同じ包含の関係にある `{}` と `{ Clock }`，`{ Io }` と `{ Async }` を使って，E4301 になることと，上の 2 つの形で通ることを `{}` と `{ Clock }` で確かめた．
- これまで E4302・E4303 で弾かれていた `atomically(|| q.try_offer(1))`・`atomically(|| Semaphore.try_with_permits(s, 1, || ...))`・`fn op() { stamp() }`・`fn op() { with SystemClock { clock.now() } }`・`fn op() { for x <- ... }` 等が新たに通るようになる．
- **通らなくなるプログラム（破壊的変更）**: 操作がすべて待たないエフェクトでも，handler member の開くエフェクトに `suspend fn` があれば，中断しうるエフェクトになる（Meaning 1 の 3）．`effect Files { fn size() -> Int  handler Open(path: String): ReadFile }`（`ReadFile` に `suspend fn read`）で，`uses { Files }` と書いた関数を `R: Immediate` に渡すプログラムは，今は通り，この提案の後は E4302 になる．`uses { Immediate[Files] }` と書けば通る．
- `uses` 句を書いた関数の `R` から，本体が使わない capability 仮引数が消える（`fn f(q: use Queue[Int]) -> Int uses {} { 1 }` の `R` は `{ q }` から `{}` になる）．`R` が小さくなるだけなので，関数を呼ぶ側や渡す側は，そのまま通る（名前付きの型の集合型引数だけは，上の `Box` と同じ理由で合わなくなりうる）．一方，`uses` 句を書いた公開関数でも，本体で capability 仮引数を使って待つように変えると，破壊的変更になる．`emela pome publish` は，この変化も比べる（`[cmd.pome]`）．
- これまで `spec#79` で E4302 をすり抜けていた「非 `suspend` handler member の内側で `suspend fn` を呼ぶ関数を `R: Immediate` に渡すコード」は正しく E4302 になる（本来不正なプログラム）．

### `Io` と `Async`（破壊的変更）

- **`uses { Async }`・`Spawn[F, { Async }]` 等**: 移行期間（1 マイナーバージョン）の間は `Async` を `Io` の非推奨エイリアスとして残すため，既存の `Async` 記述は非推奨警告を出しつつコンパイルが通り続ける．次のマイナーバージョンで `Async` を削除する（`[open.next]`）．
- **`uses { Io }`（`host-side-effects` で 0.30 向けに導入）**: これまで `Immediate` だった `uses { Io }` が非 `Immediate`（旧 `Async` 相当）へ変わり，同期 I/O を `Immediate` として表すには `uses { Immediate[Io] }` と書く必要がある．
  - 具体的には，`fn roll() -> Int uses { Io }` を `R: Immediate` な場所（外部コールバックや `fn` 操作の本体）から呼んでいるコード，あるいは `native` の `@export` fn で `uses { Io }` と書いているコードは `uses { Immediate[Io] }` へ変える必要がある．
  - なお `host-side-effects`（`Io`）は 0.30.0 向けに入ったばかりで未リリースのため，0.30.0 リリース前に採択・実装できれば，リリース済みの `Io` コードへの破壊は発生しない．
- **境界の関数型の `uses { Async }`・`uses { Io }`**：外部関数の返す関数型と，`@export` fn の仮引数・戻り値の関数型では，E4302 になる．`uses { Immediate[Io] }` と書けば通る．`uses { Async }` は，今も正しく動かない（`0.30.0-dev+8331f51`，js）．
  - 外部関数が返した関数が `Promise` を返すと，`Int` として表示した結果が `[object Promise]` になる．
  - `@export` fn の仮引数 `f` に，`2` に解決する `Promise` を返す関数を渡すと，`1 + f()` が `3` でなく `0` になる．
  - `@export` fn が返した関数をホストが呼ぶと，結果ではなく `Object [Generator] {}` が返る．

### ほかの proposal との関係

- `emela-lang/spec#83`（集合型パラメータを `..R` と書く案）は，記法だけを変えるので，この提案の規則に影響しない．発火の条件は集合の変数について定めており，`R`・`..R`・名前のない `..`・省いた節のどれで書いても同じである．採択されたら，この提案の例を合わせる．
  - 名前のない `..` には `Immediate` を付けられないので，待たない関数だけを受けるときは，名前を付けて `[R: Immediate]` と書く．
- `emela-lang/spec#91`（複数の effect を実装する handler の capability を，effect ごとに `Immediate` か判定する案）は，この提案に含まれる．capability の待つ側を effect ごとに持つので，同じプログラムが通る．この提案が採択されるまで draft のまま残し，採択されたら閉じる．
- `emela-lang/spec#74`（`with` の項目 `L by P` を `X by S` に広げ，`L` だけの項目・名前付きのラベル項目・`default` をなくす案）とは，どちらが先に採択されてもよいので，`requires` にはしない．この提案は今の書き方に対して書いており，#74 が先に採択されたら次のように合わせる．`X by S` は，`X` が発火すれば，`S` がエフェクトかラベル `Y` なら `Y` を，capability `c` なら `c` を要求し，そうでなければ `Immediate[Y]`・`Immediate[c]` を要求する．`S` がハンドラか handler member なら，今の `L by H`・`L by F.M(a)` と同じである．なくなる書き方の規則は消す．
- `emela-lang/spec#57`・`emela-lang/spec#37` も `requires` にしない．`with x = E` のように，`E` を供給するハンドラに名前を付ける項目が入る場合は，`x` が発火すれば `E` を，そうでなければ `Immediate[E]` を要求する．
- `emela-lang/spec#13`・`#39`・`#40`・`#95`・`#99` は本文に `Async` を書いている．後から採択されるほうが `Io` に合わせる．

### 実行時の挙動

- `Immediate[E]` は型・効果レベルの区別であり，実行時の証拠テーブルやハンドラ値には現れない．
- 次の 3 つは，コンパイルエラーも警告もなしに，実行結果が変わる．どれも，今は非 `Immediate` の `R` が `Immediate` になることで起きる．待たない計算はほかのタスクに切り替わらず（`[task.basic]`），待たない `@export` fn は値を返す（`[target.js.module]`）という今の規則が，そのまま当てはまった結果なので，規則は変えない．
  - **タスクの順序**：`R` が `Immediate` の `with` は，中が終わるまでほかのタスクに切り替わらない（`[task.basic]`）．外側の `Queue` に `q.try_offer(1)` だけをする `with Tasks()` は，今は外側のタスクと交互に動き，この提案の後は中だけで終わりまで動く．
  - **終わらなくなるループ**：内側の `with Tasks()` の中で `q.try_take()` を繰り返し，外側のタスクが値を入れるのを待つプログラムは，今は終わる（`(7, True)` と出る）．この提案の後は，外側のタスクが動けないので終わらない．同じことを `State` で書いたプログラムは，今もほかのタスクの変更を見られない．待つなら `q.take()` を使う．
  - **`@export(js, ...)` の戻り値**：`uses` を省き，`with SystemClock { clock <- Clock; clock.now() ... }` で時刻を読むだけの関数は，今は `Promise` を返し，この提案の後は値をそのまま返す（`[target.js.module]`）．ホスト側が `.then(...)` を呼んでいれば壊れる（`await` なら変わらない）．`uses { Io }` と書けば，今と同じく `Promise` を返す．
- 上の今の結果は，`0.30.0-dev+8331f51` の js ターゲットで確かめた．この提案の後の結果は，規則から導いたもので，実装はまだない．

## Implementation

- `emela-resolve`:
  - `HOST_EFFECTS` から `Async` を外し（移行期間中は `Io` への非推奨エイリアスとして解決），`Io` のみにする．
  - `Immediate` を制約位置だけでなく `R` の要素位置の組み込み形式 `Immediate[E]` として解決する．
- `emela-types`:
  - `RowElem` の `Tag`・`CapElem`・`BoundCap` に「非中断制限（`immediate: bool`）」を持たせ，`E`・`c` を待たない側と待つ側の 2 要素として扱う（内部の表し方は，2 つの要素でも 1 つの要素と印でもよい．包含と等しさの結果が Meaning 1 と一致すればよい）．複数 effect を実装するハンドラの名前付き項目でエフェクト単位の `requires_suspend(H, E)` を発火できるよう，`CapElem`・`BoundCap` は呼び出した操作の effect `Tag` も保持する（capture のみは `Tag` なし・`immediate: true`）．
  - ハンドラ情報に `requires_base` とエフェクトごとの `requires_suspend` を保持する（内側ハンドラも含めて再帰的に算出し，操作本体・`release` のフィールド集合 `Bound(visible..n)` は `init` の戻り値型 `Self(...)` で `init` 仮引数 `Bound(i)` や `init` 内で開いた handler member へ置換してそのまま組み込む）．
  - `body/errors.rs` の `solve_round`（不動点反復）に，単調な条件付き制約（`E ∈ sol(src) ⇒ requires_suspend(H, E) ⊆ sol(dst)`，および非 `suspend` handler member 展開時の `F ∈ sol(body) ⇒ E ∈ sol(with)`）を追加する．前提は，`sol(body)` だけでなく，同じ `with` の別項目の依存についても見る．名前のない項目では，そのどちらかに `Immediate`・`Pure` の付かない集合変数が残るときも前提が成り立つものとする．`self` で待つ `release` などの依存は，ハンドラ情報を作るときに `requires_base` へ入れる．集合変数の制約は，この条件付き制約を解く前に決める．
  - `body/suspend.rs` の E4303 検査を「本体の `R` が `Immediate` であること」へ一本化する．
  - `decl/signature.rs` の `add_external` で非 `suspend` の外部関数に `Immediate[Io]`，`suspend fn` に `Io` を付与する．
  - `uses` 句を書いた関数の capability 仮引数は，`uses` 句を省いた関数の推論と同じ方法で本体から決める．
  - 境界の関数型の `Immediate` 検査を，外部関数の戻り値と `@export` fn の仮引数・戻り値に広げる．
- `emela-core`:
  - `lib/core/prelude.emel` の `dbg` を `uses { Immediate[Io] }` に更新する．
  - `lower/suspend.rs` と `lower/types.rs` が新しい `Immediate` 判定を使うように更新する．
  - 証拠テーブルから `Io`・`Immediate[Io]` を除外する（`Async` 専用分岐の削除）．
- `emela-driver`:
  - ホバー・`emela doc` での `Immediate[E]` / `Immediate[q]` 表示，E4301・E4302・E4303・E5002・E5003・E5202 の診断文面更新，E4301 quick fix での `{ Immediate[E], E } → { E }` 畳み込み，W4302 と W4303 の quick fix（どちらも自動），`emela pome publish` の互換性判定更新．
- `std`:
  - `Std.Http`・`Std.Process` のシグネチャと `Async` 参照の更新．`Std.Clock` の「`now` だけを呼ぶ関数も中断しうる」というコメントの更新．

## Alternatives

- **`Immediate[E] ⊆ E` を，`R` の要素どうしの順序として定義する**:
  - 受け入れるプログラムは，2 つの要素と略記による定義と変わらない．
  - 選ばなかった理由：`R` の包含は，今は要素が含まれるかだけを見る．要素の間に順序を加えると，E と R の包含のほかに部分型を持たない（`[intro.premises]`・`[type.not]`）という原則に，新しい種類の部分型を足すことになる．`uses { Async }` が `{ Async, Io }` を表す今の規則と同じ種類の略記で書けるので，順序は要らない（提案者の決定）．
- **capability 型にも `use Immediate[E]` を導入する**:
  - `use E` から `use Immediate[E]` への絞り込みを許せば，`Std.Semaphore.try_with_permits` のシグネチャ自体に非中断が現れ，量化関数型 `fn(use Immediate[Queue[Int]]) -> () uses {}` でも非中断を保証できる．
  - 現段階で採らない理由：通常の関数・クロージャ・`try_with_permits` は `R` 側の `Immediate[c]` 推論だけで十分に機能する一方，`use Immediate[E]` を入れると capability 型構文・narrowing（E4403）・操作禁止（E4401）・`with c.M(...)` の特別扱いが増え，capability-bound 型（`Task[A]`）との非対称性も生じる．`use Immediate[E]` は将来必要になったときに完全後方互換で追加できるため，本提案では `R` 側に絞る（提案者の決定）．
- **操作単位の集合（`uses { Pipe.wait1 }` 等）まで細分化する**:
  - 1 つのエフェクト `Pipe` の中に `q1` で待つ `suspend fn wait1` と `q2` で待つ `suspend fn wait2` が同居している場合でも，`wait1` だけ呼んだときに `q2` を非 `Immediate` にせず済む．
  - 選ばなかった理由：関数を跨いで精度を保つには `uses` 句や関数型に操作名の集合を持ち込む必要があり，言語の概念とシグネチャが大きく膨らむ．逆に `with` 本体の中だけで操作単位に見ると，式を別関数へ切り出した途端に E4302 が出る不安定さを生む．エフェクト単位の 2 値（`Immediate[E]` vs `E`）で割り切り，待機先を分けたい場合はエフェクト自体を分けるほうが単純で予測しやすい．
- **拡大側にマークを付ける（`E`＝非中断，`suspend E`＝中断あり，`E ⊆ suspend E`）**:
  - `Io`（非中断）と `suspend Io`（中断あり）で現行の `Io` の意味を維持でき，E4303 も同様に単純化できる．
  - 選ばなかった理由：`Clock`・`Http`・`Queue`・`Yield` 等を使う既存の `uses` 句がすべて破壊され，仮に capability 型へ広げた場合にも `Yield` や `Generator`（`suspend` 操作しか持たない）で `use suspend Yield[Int, ()]` のように毎回 `suspend` を書く羽目になる．
- **`{ Immediate[E], R }` の `R` に `E` の待つ側が入る呼び出しをエラーにする**:
  - `Immediate[E]` を書き出した関数型には，待つ側を使う関数を渡せなくなる．
  - 選ばなかった理由：「`R` は `E` の待つ側を含まない」という，今の Emela にない種類の制約が要る．また，`fn two[R](g: fn() -> () uses { Immediate[Clock], R }, h: fn() -> () uses { R })` で `h` だけが待つ呼び出しも，`h` のために `R` が `Clock` を持つので止まってしまう．待つ側を受けたくないことは，`[R: Immediate]` で書ける（提案者の決定）．
- **`requires(H)` をハンドラ全体で一括のままにする（条件付き `requires_suspend` を入れない）**:
  - 型推論に条件付き制約を足さずに済む．
  - 選ばなかった理由：`with SystemClock { clock <- Clock; clock.now() }` が `SystemClock.sleep` 由来の `Io`（非 `Immediate`）を引きずってしまい，外部の同期コールバック（`on_click`）や `fn` 操作本体の中で `SystemClock` を開いて時刻を読むことすら E4302 / E4303 になる．
- **`with ~SystemClock` / `with immediate SystemClock` のように `with` 側で明示的に開く**:
  - 推論を単純に保ちつつ `with ~SystemClock { clock.now() }` を `Immediate` にできる．
  - 選ばなかった理由：`with FakeClock { with ~SystemClock { clock.now(); clock.sleep(1) } }` のような入れ子で，`clock.sleep(1)` が外側の `FakeClock` に抜けて 1 つのエフェクトが 2 つのハンドラに分裂しないよう，新しい遮断（masking）機構が必要になり，`with` 構文も増える．
- **別の記法・名前（`Sync[E]`，`sync E`，`immediate E`，`~E`，`!E`）**:
  - `!E` は否定・除外（`E` を使わない）と誤読されやすい．`~E` は記号の意味が初見で読みにくく，語を好む Emela の文体と離れる．
  - `sync E`・`immediate E` の前置修飾は将来 `use` 等へ広げたとき `+` との結合範囲が曖昧になりやすい．
  - `Sync[E]` は短いが，Prelude に新しい組み込み名が増え（シャドーイング W2102 の原因），既存の集合制約名 `Immediate` と語彙が 2 本に分かれる．提案者の決定として，既存の制約名と語彙・組み込み名を統一でき，文法追加も不要な **`Immediate[E]`** を採る．
- **`Async` を残したまま，ユーザエフェクトにだけ `Immediate[E]` を導入する**:
  - `Io` と `Async` の互換性を完全に保てる．
  - 選ばなかった理由：`Async` が表すのは「待機しうるホスト I/O」そのものであり，`Io` と `Immediate[Io]` に統合したほうが host effect が 1 つになって仕様全体の特例が減る．

- **`uses` 句を書いた関数には，今のまま，capability 仮引数の両方の側を入れる**:
  - 本体を見なくても `R` が決まり，本体に待つ操作を足しても `R` は変わらない．
  - 選ばなかった理由：`try_with_permits` のように待たない関数が，`uses` 句を書いただけで待つ関数とみなされる．待たないと伝えるには，`uses` 句を省くしかない（提案者の決定）．

- **開く先のエフェクトが中断しうることを，handler member の宣言に印で書かせる**:
  - `effect Files { handler Open(path: String): ReadFile }` だけを見て，`Files` が中断しうると分かる．
  - 選ばなかった理由：開くエフェクト `ReadFile` は宣言に書いてあり，中断しうるかはその宣言で決まる．ラベル `effect L of Clock` も，印を書かずに `Clock` の宣言で決まる．印を足すと，同じことを 2 か所に書かせ，食い違いのエラーも要る．

## Prior art

- **エフェクト集合の包含（effect containment）と操作の性質による分割**: 1 つのエフェクトの操作を性質（ここでは中断しないこと）で分け，分けた側を `R` の別の要素として，集合の包含で扱う設計．

## Open questions

なし．

## Decision
