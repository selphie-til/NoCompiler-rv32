# Phase 4 設計案：RV32 の型検査器と健全性証明

2026-12-03 時点。対象はブランチ `feat/rv32-esp32c61` の `057fbe26`。これは設計案で、コードは変更していない。実装は人間の承認の後に始める。

行数は `wc -l`、語長や命令長への依存の件数は正規表現による数え上げ（`2 ^ 64`、`BitVec 64`、`ofNat 64`、`read64` など、および `4 * `、`pcOf`、`aligned … 4`）で、目安にとどまる。見積もりはすべて AArch64 の実績からの外挿で、測ったものではない。

## 目的と、すでに決まっていること

目的は、ESP-IDF のファームウェア ELF から切り出した RV32IMC 関数のバイト列について `nocompiler safe check|prove --target riscv32` が動き、`prove` が Lean のカーネル検査を通った定理を出すことである。Phase 6 の最初の対象は、`examples/rv32/esp-idf/main/nc_targets.c` の `nc_sum`、`nc_qmul`、`nc_pixel_index` の 3 関数である。

設計の前提になる判断は `AGENTS.md` の記録にある。RV64 に触れない RV32 サブツリーを作る。C 命令もモデル化する。`safe` を先に進める。証明はファームウェア ELF の関数のバイト列を対象にする。割り込み、DMA、他タスクについての仮定は定理の外に置く（`docs/isa/trust.md:69-79`）。A 拡張は扱わず、ABI は ILP32 の整数とポインタに限る。

## 現状

### RV64 の検査器と健全性証明

Lean の検査器は、デコードしたコードイメージに対して、命令ごとの状態型の記録（record）を命令単位・辺単位で検査し直す（`lean/NoCompiler/Typed/CheckBase.lean:4-33`）。記録は Rust の検査器が書き出すヒントで、信頼しない。

- 関数の記述は `Fn`（`CheckBase.lean:750-778`）。点は命令の番号 `k` で、番地は `pcOf k = entry + 4k`（`CheckBase.lean:792`）。
- 健全性定理は `Fn.check_sound`（`Typed/Sound/Main.lean:607-628`）。`f.check c = true` と、各 callee が自分の領域で `Meets` を満たすことを仮定して、`Meets c D f.entry T f.sig` を結論する。呼び出しのない関数には `Fn.check_sound_leaf`（`Main.lean:630-636`）があり、領域は `[(f.entry, 4 * f.size)]` である。
- `Meets` の中身は `VerifiedImg`（`Typed/Sem.lean:166-167`、`Spec.lean:100-101`）。入口条件 `Entry` は pc、`exit = none`、`ra ∉ D`、`ra` の 4 バイト境界、`sp` の 16 バイト境界を要求する（`Spec.lean:93-98`）。戻り時に保存されるレジスタは sp、gp、tp、s0〜s11 である（`Spec.lean:27`）。
- 機械との対応は `VerifiedImg.hw`（`Spec.lean:157-166`）で、`Code.Loaded`、`Protected`、`aligned c.base 4` を仮定する。

`safe prove` は `crates/nocompiler-rel/src/kernel.rs` にある。アセンブリを clang でアセンブルして ld.lld でリンクし（`kernel.rs:166-176`）、Rust の検査器に記録を書き出させ、リンク後の `.text` を 4 バイト語の列にして `def code` を作る（`kernel.rs:188-213`）。証明する定理は次の 1 行だけである（`kernel.rs:241`）。

```lean
theorem chk_<f> : fn_<f>.check code = true := by decide +kernel
```

`Meets` は生成されるモジュールには書かれない。`Fn.check_sound` を当てはめれば `Meets` になる、という読み方を台帳が記録している（`kernel.rs:429`）。

### 語長と命令長への依存

| ディレクトリ | ファイル | 行 | 64 ビット依存の件数（該当ファイル） | 4 バイト命令依存の件数 | theorem |
| --- | --- | --- | --- | --- | --- |
| `NoCompiler/` 直下 | 10 | 1,714 | 106（9） | 15 | 112 |
| `Typed/` | 18 | 4,475 | 149（13） | 10 | 120 |
| `Typed/Sound/` | 47 | 10,495 | 422（28） | 226 | 398 |

64 ビットと 4 バイト命令の前提は、次の場所で定義に入っている。

- 値の型：`HasInt` は「64 ビット語が e mod 2^64」（`Typed/Lang.lean:99-101`）。語のフィールドは 8 バイト（`Lang.lean:106-115`）。`Lang.lean` 自体が RV64 の `NoCompiler.Spec` を import している（`Lang.lean:1`）。
- 署名の意味：`BytesCap.region` は `BitVec.ofInt 64`（`Sem.lean:47-48`）、フィールドは 8 バイト境界の `read64`（`Sem.lean:76-77`）、能力の妥当性は `b + n ≤ 2^64`（`Sem.lean:85`）。
- 検査器：`eqMod` は 2^64 を法とする（`CheckBase.lean:119-120`）。`STy.hyps` が能力から `b + n ≤ 2^64` を仮定に足す（`CheckBase.lean:272-279`）。フレームの退避スロットは 8 バイト（`CheckBase.lean:741-747`）。入口の sp の事実に 2^64 を使う（`CheckBase.lean:813-819`）。
- 構造検査：`structOk` は `entry` の 4 バイト境界と `4 * size < 2^64` を要求する（`Typed/Check.lean:711`）。`nc_qmul` の入口 `0x4200626e` は 4 で割って 2 余るので、この検査を通らない。

`Typed/Sound/` を機能で分けると次のようになる（ファイル名による分類）。

| 区分 | ファイル | 行 |
| --- | --- | --- |
| 論理（不変条件、含意、改名、合同、順位、辺） | `Inv` `Congr` `Rename` `Rank` `Edge` `Runner` `Step` `Values` | 2,010 |
| 算術の規則と語の補題 | `Arith*` 9 本、`Word`、`WordFacts` | 2,427 |
| メモリアクセス | `Addr` `Mem` `MemAccess` `MemLoad` `MemStore` | 709 |
| 分岐 | `Branch` | 154 |
| フレーム | `Frame*` 5 本 | 547 |
| 戻り | `Ret` | 362 |
| 呼び出し | `Call*` 10 本 | 1,641 |
| システムコール | `Ecall` | 276 |
| バイト内容の追跡 | `Track*` 3 本 | 1,628 |
| 本体と複数関数 | `Main` `Prog` | 741 |

語長に依存しないのは、`Lin`、`Presburger`、`Search`（計 815 行）、`Lang.lean` の `IExpr` と `Constr` と署名の構文、`Core/Reach.lean`、`Core/Rank.lean` である。含意判定の健全性 `STy.ent_sound`（`Typed/Sound/Inv.lean:512-519`）は、評価と仮定の成立だけに言及する。語長が影響するのは完全性で、健全性ではない。ただし仮定の成立を与える `STy.hyps_holds`（`Inv.lean:199`）は 64 ビットの `Cap.valid` を要求する。

### AArch64 の前例

AArch64 は検査器と健全性証明を自前で持ち、共有層は import で使っている。

- 共有したもの：`A64/Check.lean:2` が `Typed.Check` を、`A64/Sem.lean:2` が `Typed.Sem` を import する。健全性証明は `Typed/Sound/` の `Inv`、`Congr`（`A64/Sound/Basic.lean:2-4`）、`Word`（`Values.lean:2`）、`FrameGeom`、`Addr`（`Ret.lean:2-3`）、`CallSpec`、`Addr`、`MemStore`、`CallStep`（`Call.lean:3-6`）を import する。機械は RV64 の `Step.lean` から `Region`、`Perm`、`Code`、`Dom` を使う（`A64/Machine.lean:4`）。
- 共有できた理由は語長が同じことである。`A64/Sem.lean:4-8` は、能力の意味をそのまま使い、レジスタとメモリの読み方だけを差し替えると述べている。
- 共有の量：import の推移閉包には `Typed/Sound/` の 39 ファイル 7,660 行が入る。ただし A64 側の本文が名前で参照する `Typed/Sound/` の定義は、448 個中 43 個（名前の照合による数え上げで、同名の別定義を含む）で、多くは `hasInt_*`、`Congr`、`Rename`、`Addr`、`Inv` の補題である。閉包の数字は共有を大きく見せる。
- 自前で書いたもの：`A64/Check.lean` 1,460 行（独自の `Ty`、`Fn`、規則）、`A64/Sound/` 24 ファイル 10,070 行、`A64/` 直下 2,598 行、`A64/Ext/` 177 行。`safe` 側の合計は約 12,800 行。Rust は `crates/nocompiler-typed/src/a64/` が 7,389 行。
- 一般化したもの：`Core/Reach.lean`（a94a9df3 で 70 行）と `Core/Rank.lean`（fbe4ba57 で 153 行）。

AArch64 は狭い範囲から始めた。最初の 3 コミット（a94a9df3、fbe4ba57、767164d4、いずれも 2026-12-01）で、`sum` が `A64.Fn.check_sound` によって `Meets` を満たすところまで進んだ。この時点の命令は `movz`、`mov`、`add`/`sub`/`subs`、`cbz`/`cbnz`、`b`、`b.eq`/`b.ne`、64 ビットの `ldr`、`ret` で、ストアはなく、ループは入れ子なしの区間だった（767164d4 の `A64/Check.lean` 冒頭）。Lean の規模は `A64/` が 2,070 行（うち `Sound/` 1,426 行、`Check.lean` 376 行）、`Core/` が 223 行。記録は手書きで、`TypedTests/A64Sum.lean` が `decide` で受理を確かめ、5 つの誤った変種が拒否されることも確かめた。Rust の最初のコミット（5225994d）は 2,388 行の追加で、うち `a64/parse.rs` が 805 行、`a64/check.rs` が 926 行だった。コミットの時刻は作業量の目安にならない。

### Rust の検査器

- 入力はアセンブリのテキストである。`check.rs` は `asm::Program`（`asm.rs` が `#:` 注釈付きのテキストから作る）を受け取る（`crates/nocompiler-typed/src/check.rs:8`、`276`）。ELF から切り出した関数には、新しい入力経路が要る。
- 命令は RV64IM + Zba + Zbb で、C を含まない（`isa.rs:1-3`）。
- 2^64 は `lin.rs:21` の `TWO64` で、`check.rs` に 21 件、`a64/check.rs` に 14 件、`sig.rs` に 3 件、`export.rs` に 1 件ある。注釈の `u64`/`i64` は `sig.rs:127-131`、語のフィールドの 8 バイトは `sig.rs:162` で決まる。
- レジスタ名と、`in` で型を付けられないレジスタ（x0、ra、sp）は、すでに RV32 と RV64 で共通である（`target.rs:64-78`、`79-84`、`87-95`）。
- 注釈の付き方：`inv` と `join` はラベルに、`with` は次の命令に付く（`docs/typed/syntax.md:47-48`）。
- AArch64 は `syntax.rs`、`sig.rs`、`lin.rs`、`presburger.rs`、`formula.rs` と書き出しの補助を共有し、構文解析、検査器、書き出しを `a64/` に持つ（`a64/check.rs:10-19`、`a64/export.rs:8-9`）。

### Phase 2 と Phase 3 で作った RV32 の部分

- 状態は `regs`、`pc`、`mem` だけで、終了状態を持たない（`lean/NoCompiler/RV32/Machine.lean:25-28`）。分岐先は 2 バイト境界（`Machine.lean:141-143`）。誤整列のロードとストアは後続を持たない（`Machine.lean:160-168`）。`exec i len s` は命令長を受け取り、次の pc とリンク値に使う（`Machine.lean:147-171`）。
- コードは 16 ビットの parcel の配列（`RV32/Step.lean:63-83`）。奇数オフセット、デコード不能、末尾をはみ出す 32 ビット命令は `fetch` が `none` を返す。`Step c P` はイメージから命令を取り、アクセスが権限内であることを要求する（`Step.lean:98-100`）。`HwStep` はメモリから命令を取り、pc の 2 バイト境界を要求する（`Step.lean:93-95`）。イメージを載せたメモリが同じ命令を返すことは証明済み（`Code.fetchMem_eq`、`Step.lean:119`）。
- C 命令はデコード時に基本命令へ展開される（`RV32/Compressed.lean:201-213`）。検査器が見る命令は `Instr` の 10 個の構成子と長さ 2 または 4 である（`RV32/Isa.lean:49-59`）。
- Rust：デコーダ `crates/nocompiler-rv/src/rv32.rs`、ELF32 からシンボルの範囲を切り出して `NoCompiler.RV32.Code` にする `rv32_elf::function`（`rv32_elf.rs:197`）、`nocompiler safe disasm FILE --function SYM --lean`。検査と証明のコマンドは `Target::unsupported` で終了コード 3 を返す（`crates/nocompiler-typed/src/target.rs:14-16`、`54-59`）。

最初の対象 3 関数は、コミット済みのフィクスチャ（`tests/rv32/fixtures/esp32c61.txt:3441-3504`）では次のとおりである。

| 関数 | 番地（mod 4） | バイト数 | 命令（展開後） | メモリ | ループ |
| --- | --- | --- | --- | --- | --- |
| `nc_sum` | `0x42006254`（0） | 26 | `addi`（`c.li`）、`add`（`c.mv`、`c.add`）、`bne`、`slli`、`lw`（`c.lw`）、`addi`（`c.addi`）、`jal x0`（`c.j`）、`jalr x0, 0(ra)`（`c.jr`） | 4 バイトのロードのみ | 1 つ。頭はオフセット 4、後ろ向きの辺は 0x18 から。出口（オフセット 8 と 0xa）がループ区間の中にある |
| `nc_qmul` | `0x4200626e`（2） | 16 | `mul`、`mulh`、`srli`、`slli`、`add`、`jalr` | なし | なし |
| `nc_pixel_index` | `0x40801888`（0） | 26 | `sltiu`、`beq`（`c.beqz`）、`addi`、`mul`、`add`、`jalr` | なし | なし |

3 関数とも呼び出し、ストア、スタックフレームを持たない。

### 足りないもの

1. ILP32 の関数仕様：`Entry`（`ra` の境界、`sp` の 16 バイト境界）、`Preserved`、`Spec`、`Done`（終了の分岐がない）、`VerifiedImg`。32 ビットの `Dom`。`Core.Reach` を RV32 の `Step` で具体化した `Reach`/`Exec`。
2. 32 ビットの署名の意味：D1〜D5 を 32 ビットで述べ直したもの（`HasInt` を 2^32 で、領域を `BitVec 32` で、妥当性を `b + n ≤ 2^32` で）。
3. 妥当性定理：`Step` と `HwStep` の対応と `Exec.hw_safe`、`hw_final`、`hw_terminates` に相当するもの。
4. 可変長命令に合わせた点の番号付けと構造検査。
5. Lean の検査器と健全性定理。
6. Rust の検査器、記録の書き出し、注釈の読み込み、`safe prove` の RV32 経路。
7. `trust.md` の RV32 節の更新（署名の意味のファイル、`Code.Loaded` の読み方）。

## 全体方式の選択肢

どの案でも、点の番号付け（下の「共通の設計項目」1）と、32 ビットの署名の意味（同 2）は新しく書く必要がある。RV64 と AArch64 はどちらも 4 バイト固定命令なので、この部分の前例はない。

Phase 1 の案 C（64 ビット上への埋め込み）は、Phase 1 の判断（RV32 サブツリーの新設）で除外されているので、ここでは扱わない。

### (a) 共有層を語長と命令長でパラメータ化する

`Word`、`HasInt`、`Region`、`Field` の幅、`pcOf`、`Entry.retAligned` を ISA の構造で受け取るように、`Typed/` と `Typed/Sound/` と RV64 の `Step`、`Spec`、`Lemmas`、`Mem` を書き換え、RV64、AArch64、RV32 で具体化する。

- Lean：64 ビット依存のある 50 ファイル（直下 9、`Typed/` 13、`Typed/Sound/` 28）と、命令長依存の 251 件を書き換える。`omega` と `bv_omega` が具体的な 2^64 を前提にした証明は、幅を変数にすると通らなくなるものが出る。その割合は分からない。
- Rust：`check.rs`（4,137 行）、`sig.rs`、`lin.rs` の `TWO64` を幅でパラメータ化する。
- 既存への影響：RV64 の信頼の根拠（`Lang.lean` の `HasInt`、`Sem.lean`、`Spec.lean` の `Entry`、`Step.lean` の `Region`）が変わる。AArch64 も `Typed/Sound/Word`、`Addr` などを使うので作り直しになる。各段階で RV64 と AArch64 の全ゲートを通し直す必要があり、本家の取り込みは難しくなる。
- 規模：既存の約 1.7 万行への改修。新しく書く量は少ないが、改修範囲が最も広い。
- 呼び出しと環境：RV64 の呼び出し規則と `MeetsP` がそのまま使える。ただし下の「呼び出し」の問題（イメージに callee のバイトがない）は残る。環境の仮定は `trust.md` のまま定理の外に置くが、フレームの規則も最初から RV32 に入るので、割り込みの仮定（現在の sp より下だけを書く）と検査器の関係は最初に決める必要がある。
- 最初の到達点：パラメータ化が全体で通るまで RV32 の証明は出ない。
- Phase 1 の判断（RV64 に触れない）を覆す必要がある。

### (b) RV64 の検査器と証明を RV32 サブツリーに丸ごと写す

`Typed/` の語長依存部分と `Typed/Sound/` 全体、RV64 の `Lemmas`、`Mem`、`Arith`、`Adequacy`、`Spec` を `RV32/` 以下に写し、32 ビットと可変長命令に書き換える。

- Lean：写す量は約 1.48 万行（`Typed/` から汎用の 815 行を除いた 3,660 行、`Typed/Sound/` 10,495 行、直下の約 700 行）。そのうえで 64 ビット依存の 677 件と命令長依存の 251 件を書き換え、`Ecall`、`Env` と RV64 だけの命令（`*w`、Zba、Zbb）を除く。機械的な写しにはならない。`pcOf k = entry + 4k` を前提にした本体の帰納（`Main.lean`、`TrackStep.lean` に命令長依存がそれぞれ 58 件と 46 件）を可変長に直す必要がある。
- Rust：`check.rs` 4,137 行、`export.rs` 1,558 行、`isa.rs` 807 行（テキスト入力を残すなら `asm.rs` 1,430 行も）を写して直す。
- 既存への影響：RV64 と AArch64 のファイルは変えない。
- 規模：最も大きい。AArch64 の `safe` 側全体（約 12,800 行）を上回る見込み。
- 呼び出しと環境：呼び出し、フレーム、トークン、`take`/`give`、`partial` が最初から揃う。ただし `nc_*` はどれも使わない。呼び出し規則は、関数 1 つを切り出したイメージでは callee の仮定が成り立たないので、イメージの形を決めるまで `proved_assuming` の結果は空虚になる（共通の設計項目 6）。フレームも最初から入るので、割り込みの仮定（現在の sp より下だけを書く）が最初の単位から関わる。
- 最初の到達点：全体を写し終えて証明が通るまで、`nc_*` の証明は出ない。

### (c) AArch64 と同じ形で狭い RV32 検査器を新設し、順に広げる

RV32 サブツリーに独自の型、`Fn`、規則、健全性証明を書く。語長に依存しない共有層（`IExpr`、`Constr`、`Sig` の構文、`Lin`、`Presburger`、`Search`、`STy` の含意判定と代入、`Loop`、`Core.Reach`、`Core.Rank`）は import して使う。最初は呼び出し、ストア、フレームのない葉関数に限り、`nc_*` の証明の後に範囲を広げる。

- Lean：新しいファイル（名前は案）。`RV32/Spec.lean`（`Entry`、`Preserved`、`Spec`、`Done`、`VerifiedImg`、`Dom`、`Reach`/`Exec`）、`RV32/Sem.lean`（32 ビットの D1〜D5）、`RV32/Adequacy.lean`、`RV32/Lemmas.lean`、`RV32/Check.lean`、`RV32/Sound/`。テストは `TypedTests/RV32*.lean`。
- 含意判定の再利用：`STy` を `caps := []` で作り、32 ビットの能力の事実（`0 ≤ b`、`0 ≤ n`、`b + n ≤ 2^32`）を `facts` に入れる。そうすれば `STy.hyps` は `facts` だけになり、`STy.ent_sound` がそのまま使える。AArch64 は `caps` を渡している（`A64/Check.lean:442`）ので、この点は前例と違う。`STy.entEqMod` は 2^64 を法とするので使わず、2^32 の `dvd` を `STy.ent` に直接渡す。
- Rust：`crates/nocompiler-typed/src/rv32/`（検査器、記録の書き出し、注釈の読み込み、CLI）を新設する。注釈の構文解析（`syntax.rs`）、署名（`sig.rs`）、`lin.rs`、`presburger.rs`、`formula.rs`、書き出しの補助（`export.rs` の `lean_formula`、`lean_sig` など）は共有する。命令は `nocompiler-rv` の `rv32_elf::function` から取る。
- 既存への影響：変更するのは登録や分岐の箇所に限られる見込み。`lean/NoCompiler.lean` の import 行、`target.rs` の `unsupported`、`cli.rs` と `lib.rs` の分岐、`kernel.rs` の RV32 経路。RV64 と AArch64 の定義と証明は変えない。
- 規模（外挿）：最初の到達点までの Lean は約 2,700〜4,200 行。内訳の目安は、`Spec` 約 110 行（`A64/Spec.lean` 112）、`Sem` 約 170 行（`Typed/Sem.lean` 169）、`Reach` と `Dom` 約 60 行、メモリとレジスタの補題 150〜300 行（RV64 の `Lemmas` 192、`Mem` 103）、32 ビットの語の補題 100〜300 行（`Sound/Word` 96、`WordFacts` 229）、アドレスと領域の補題約 150 行（`Sound/Addr` 151）、妥当性定理 180〜550 行（RV64 178、A64 551）、検査器 400〜600 行（A64 の初版 376）、健全性 1,400〜2,000 行（A64 の初版 1,426）。AArch64 の初版より多いのは、語、アドレス、署名の意味の 64 ビット版を AArch64 が無償で使えたからである。Rust は約 1,500〜2,000 行（A64 の初版 2,388 行からアセンブリ構文解析 805 行を引き、注釈の読み込みを足す）。
- 呼び出しと環境：最初の範囲には呼び出しがない。広げるときの問題は下の「呼び出し」に書く。環境の仮定は `trust.md` のまま定理の外に置く。
- 最初の到達点：下の作業単位 U1〜U6 で `nc_*` の 3 関数が `proved` になる。

### 比較

| | (a) パラメータ化 | (b) 丸ごと写す | (c) 狭く新設して広げる |
| --- | --- | --- | --- |
| RV64 / AArch64 のファイルの変更 | 定義と証明の大部分 | なし | 登録と分岐だけ |
| Phase 1 の判断との関係 | 覆す必要がある | 合う | 合う |
| 新しく書く Lean | 少ない（改修は約 1.7 万行） | 約 1.48 万行を写して直す | 最初の到達点まで約 2,700〜4,200 行 |
| `nc_*` が証明できる時期 | 改修が全部通った後 | 写し終えた後 | U6 |
| 最初から使える機能 | RV64 と同じ | RV64 と同じ | 葉関数、ロード、ループ |
| 前例 | なし | なし | AArch64 |

## 共通の設計項目

### 1. 点の番号付けと構造検査

RV32 の点は parcel の番号 `k` にし、番地を `pcOf k = entry + 2k`、領域を `[(entry, 2 * size)]`（`size` は parcel の数）とする。記録は命令の先頭の番号にだけ型を持つ。構造検査は次を確かめる。

- 記録の点が、オフセット 0 から `decodeAt` の長さでたどった命令の先頭とちょうど一致する。
- 分岐先、ジャンプ先、次の命令 `k + len/2` が、すべて記録の点である。32 ビット命令の 2 番目の parcel への分岐は拒否する。
- `entry` は 2 バイト境界（`nc_qmul` のため）、`2 * size < 2^32`。

`nc_sum` の点は 0、1、2、4、5、6、8、9、10、11、12 で、3 と 7 は 32 ビット命令の途中なので型を持たない。

代わりに命令の先頭オフセットの一覧を `Fn` に持たせる方法もある。parcel の番号は RV64 の `pos`、`τ`、`Loop` の扱いをそのまま写せるので、こちらを推奨する。

### 2. 32 ビットの署名の意味

`RV32/Sem.lean` に、`Typed/Sem.lean` と同じ構成で 32 ビット版を書く。信頼の根拠になるファイルが 1 つ増える。

- `HasInt`：語が e mod 2^32。
- `BytesCap.region`：`BitVec.ofInt 32`。妥当性は `0 ≤ b`、`0 ≤ n`、`b + n ≤ 2^32`。
- トークン（`TokDef`、`TokEnv`）は 32 ビットのメモリについて定義し直す。最初の範囲ではトークンを使う関数を拒否する。
- 語のフィールドは `Lang.lean` で 8 バイトと定義されている（`Lang.lean:115`）。最初の範囲ではフィールドを持つ能力を拒否する。4 バイトの語のフィールドの扱いは広げるときに決める（質問 8）。
- 構文は `Typed.Sig` をそのまま使う。`Sig.inRegs` の `Reg` は RV64 の `Fin 32` で、RV32 の `Reg` も `Fin 32` なので、同じ型として扱える。

### 3. ILP32 の入口と出口

- `Entry`：pc が入口、`ra ∉ D`、`ra` は 2 バイト境界、`sp` は 16 バイト境界。2 バイト境界は Phase 2 の `jumpTo`（`Machine.lean:141-143`）と同じ IALIGN=16 に合わせたもので、C 有効の呼び出し元が渡す戻り番地を含む。
- `Preserved`：sp、gp、tp、s0〜s11（RV64 の `preservedRegs` と同じ番号、`Spec.lean:27`）を推奨する（質問 4）。psABI の callee-saved は sp と s0〜s11 だが、gp と tp も保つことを要求すれば呼び出し元への約束が強くなり、`nc_*` の証明には影響しない。
- `Done`：`pc = ra`、`Preserved`、事後条件。RV32 の状態は終了を持たないので、RV64 の `onExit` の分岐はない。

### 4. 妥当性定理

`RV32/Adequacy.lean` で、`Code.Loaded`、`Protected`、`aligned c.base 2` のもとで、`Exec` が成り立つ状態からの `HwStep` の実行が `Step` の実行と一致し、領域内で止まらず、終わりで `Done` が成り立ち、無限に続かないことを示す。`Code.fetchMem_eq` は証明済みなので、残るのはストアがコードを書き換えないこと（`Protected`）と、`exec` が決定的であることの利用である。

`Code.Loaded` は「ELF の関数のバイトがその番地から読める」という仮定である。`.flash.text` の関数は外部フラッシュをキャッシュと MMU で `0x42000000` 以降に写して実行し、`.iram0.text` の関数はブートローダが SRAM にコピーする。どちらの場合も、この仮定は定理の外にあるローダとハードウェアの設定についての仮定として `trust.md` に書く。

### 5. 生成するモジュールの定理

RV64 は `check = true` だけを証明する。RV32 では、同じモジュールに次の形の定理も書くことを推奨する（質問 6）。

```lean
theorem chk : fn.check code = true := by decide +kernel
theorem meets (T : TokEnv) : Meets code [(fn.entry, 2 * fn.size)] fn.entry T fn.sig :=
  Fn.check_sound fn code T chk
```

こうすると、結果の主張がモジュールの中で読める。`#print axioms` の確認も `meets` に対して行う。

### 6. 呼び出し（最初の範囲の外）

RV64 と AArch64 の呼び出し規則は、callee が同じコードイメージ `c` の上で `Meets` を満たすことを仮定する（`Fn.check_sound` の `hcall`、`A64/Sound/Prog.lean:28` の `Lib.Ok`）。関数 1 つだけを切り出したイメージでは、callee の番地で `Step` が命令を取れないので、この仮定は成り立たない。成り立たない仮定のもとでは、呼び出し元の定理は空虚に真になる。`proved_assuming` と報告しても意味のない結果になる。

ESP-IDF のファームウェアでは、`.flash.text`（`0x42…`）と `.iram0.text`（`0x408…`）が離れており、ROM の関数（`0x4000_0000` 以降）のバイトは ELF にない。呼び出しを扱うには、複数の区間からなるコードイメージにするか、callee の契約を別の形で述べる必要がある。どちらにするかは、葉関数の証明の後に改めて決める（質問 7）。

## 注釈の渡し方

ファームウェアから切り出した関数にはアセンブリのソースがない。注釈は信頼しない（`trust.md:84`）ので、置き場所が間違っていれば検査が拒否するだけで、健全性には影響しない。

| 案 | 内容 | 利点 | 欠点 |
| --- | --- | --- | --- |
| N1. 関数ごとの `.ann` ファイル | `safe annotate` と同じ書式（`docs/typed/cli.md:118-130`）。先頭が署名、`[at .L<sym>_<offset>]` がその点の `inv`/`join`/`with`。ラベル名は `safe skeleton` の RISC-V の規則（`cli.md:108`）と同じにする。Rust の検査器は `rv32_elf::function` のデコード結果を直接読み、再アセンブルしない | 新しい部品は `.ann` の読み込みだけ。バイト列はファームウェアのものだけを使う | オフセットはビルドごとに変わりうる。変わったら注釈を書き直す（検査が拒否するので気づける） |
| N2. RV32 の `skeleton` と `annotate` | ELF から `#! target riscv32` の注釈付きアセンブリを作り、それを検査する。`verify-text` でバイト列と照合する | 既存の手順と同じで、人が読みやすい | RV32 のアセンブリ構文解析（C の綴りを含む）と、clang による再アセンブルの照合が要る。clang が選ぶ圧縮形は GCC と一致するとは限らない。Lean はバイト列を検査し直すので、テキストは冗長な運び手になる |
| N3. C ソースに書いてファームウェアに埋め込む | 注釈を文字列のセクションとして ELF に入れる | 注釈がファームウェアと一緒に動く | ループの頭のオフセットはソースからは分からない。ファームウェアのビルドを変える |
| N4. 推論 | 署名だけを書き、ループ不変条件を推論する | 書く量が少ない | 第一期の範囲を超える |

推奨は **N1**。`.ann` のラベルは関数先頭からのバイトオフセット（16 進）を名前に含み、Lean の記録の点はその半分の parcel 番号になる。変換は Rust 側で行う。N1 の `.ann` ファイルは N2 のラベル規則と同じ名前を使うので、後で N2 を表示用に足しても書き直さずに済む。`safe disasm --function` はすでにオフセットを表示する。

`nc_sum` の `.ann` は、たとえば次のようになる（未検査の例で、構文は既存の注釈言語のまま）。

```text
#: fn nc_sum [p, n]
#:   in     a0: int(p), a1: int(n)
#:   borrow p ↦ bytes[4n] ro
#:   where  4 ∣ p
#:   out    a0: int
#:   stack  0
[at .Lnc_sum_4]
#: inv [i] a5: int(i), a4: int where 0 ≤ i ≤ n decreases n − i
```

コマンドの形は、たとえば `nocompiler safe check --target riscv32 esp32c61.elf --function nc_sum --ann nc_sum.ann` とし、`safe prove` も同じ引数を取る。注釈言語の `u64`/`i64`（`sig.rs:127-131`）に相当する `u32`/`i32` は今はない。最初の到達点では `where 0 ≤ x < 2^32` と書けば足りるので、構文の追加（共有の `syntax.rs` と `sig.rs` の変更）は後で決める（質問 8）。

## 推奨

全体方式は **(c)**、共有層は import して使い（質問 2 の (i)）、注釈は **N1**。

理由は次のとおり。

- (c) だけが、RV64 と AArch64 に触れずに、最初の作業単位から `nc_*` に向かって検査できる成果を出せる。AArch64 は同じ順序で、最初の 3 コミット（Lean 約 2,300 行）で `sum` の健全性証明まで進んだ。
- (b) は RV32 の第一期に使わない機能（呼び出し 1,641 行、追跡 1,628 行、システムコール 276 行、フレーム 547 行）まで写して直すことになり、`nc_*` の証明が最後まで出ない。
- (a) は RV64 の信頼の根拠を変え、Phase 1 の判断を覆す。

(c) の弱点は、広げるたびに RV64 にある規則を RV32 用に書き直すことである。AArch64 は同じ道で 12,800 行まで育った。RV32 で呼び出しとフレームまで広げると、同程度の量になる見込みがある。

## 推奨案の作業単位

各単位は、終わりに確認を 1 つ持つ。Lean の単位では、毎回 `lake build`（既定ターゲット。`TypedTests` を含む）と、`AGENTS.md` の混入確認（`sorry|admit|axiom|native_decide` の件数が基準値のまま）を行う。Cargo と Lake は同時に走らせない。

| 単位 | 内容 | 終わりの確認 |
| --- | --- | --- |
| U1 | `RV32/Spec.lean`（`Dom`、`Reach`/`Exec` を `Core.Reach` で具体化、`Entry`、`Preserved`、`Spec`、`Done`、`VerifiedImg`）と `RV32/Sem.lean`（32 ビットの D1〜D5、`Meets`）。手で書いた証明で、`c.jr ra` だけの 2 バイトの関数が空の署名の `Meets` を満たすことを示す | `TypedTests/RV32Spec.lean` がカーネルで通る。RV64 と AArch64 のビルドが変わらない |
| U2 | `RV32/Adequacy.lean`（`Step` と `HwStep` の対応、`Exec.hw_safe`/`hw_final`/`hw_terminates`、`VerifiedImg.hw`） | U1 の関数に `VerifiedImg.hw` を当てはめた例がカーネルで通る |
| U3 | `RV32/Check.lean` の最初の範囲（parcel 番号の構造検査、整数レジスタの型、`addi`/`add`/`slli`/`srli`/`sltiu`/`mul`/`mulh`、分岐、`jal x0`、`jalr x0, 0(ra)` の戻り）と、その健全性 `Fn.check_sound`（RV32 の最初の範囲には呼び出しがないので、RV64 の `_leaf` の区別は要らない） | `TypedTests/RV32Check.lean`（`RV32Qmul.lean` と `RV32PixelIndex.lean` に分けず 1 ファイル）：フィクスチャ ELF のバイト列（`safe disasm --lean` の出力）と手書きの記録で `check = true` が `decide` で通り、`Meets` が得られる。誤った変種（2 番目の parcel への分岐、戻り先が `ra` でない、`s0` を書き換える）が `false` になる |
| U4 | `ro` 能力からのロード（`lw`、`lh`、`lhu`、`lb`、`lbu`、境界と整列の検査）と、ループ（不変条件、減少量、`Core.Rank`） | `TypedTests/RV32Sum.lean`：`nc_sum` が `Meets` を満たす。バッファが 4 バイト短い、`4 ∣ p` がない、減少しない測度、の変種が拒否される。ループ区間の中にある出口（オフセット 8）がこの規律で受理されるかもここで確かめる |
| U5 | Rust の RV32 検査器（`nocompiler-typed/src/rv32/`）：ELF の関数と `.ann` を読み、`checked` を報告し、記録を Lean に書き出す。`safe check --target riscv32` の拒否を外す | `cargo test`（`nocompiler-typed`）でフィクスチャの 3 関数が `checked`、誤った `.ann` が拒否される。書き出した記録を Lean が受理する照合テスト（CI の `core` で lake を使う） |
| U6 | `safe prove --target riscv32`：ELF のバイト列から `def code` を作り、`chk` と `meets` を証明し、公理を確認し、台帳に書く。clang と ld.lld は使わない | CI で 3 関数が `proved`（標準の公理だけ）。手元では `safe prove --mem 4G` で同じ結果。`trust.md` の RV32 節を更新する |

U6 の後に Phase 6 の文書化に進むか、範囲を広げるかを人間が決める。広げる候補は次の順を想定する。それぞれの前に方式を相談する。

- U7：`rw` 能力へのストア（`sw`、`sh`、`sb`）と、事後条件のフレーム。
- U8：スタックフレーム（`addi sp, sp, -n`、4 バイトの退避スロット、`c.swsp`/`c.lwsp`）。割り込みの仮定（現在の sp より下だけを書く）と、検査器が現在の sp より下に触れないことを定理にするかどうかも、ここで決める。
- U9：呼び出し（共通の設計項目 6）。
- その後：`partial`、4 バイトの語のフィールド、`u32`/`i32` の構文、トークン。

## 人間が決めること

1. 全体方式
   - (a) 共有層を語長と命令長でパラメータ化する
   - (b) RV64 の検査器と証明を RV32 サブツリーに丸ごと写す
   - (c) AArch64 と同じ形で狭い検査器を新設し、順に広げる（推奨）
2. RV32 の検査器が共有の `Typed` 層を import してよいか
   - (i) よい。AArch64 と同じ。`RV32/` の機械モデル（`Isa`、`Compressed`、`Machine`、`Step`）は今後も RV64 を import しないが、検査器と証明の層は `Typed/CheckBase.lean` などを通して RV64 の定義を推移的に import する（推奨）
   - (ii) よくない。汎用部分（`Lin`、`Presburger`、`Search`、`IExpr`、`Constr`、`Sig`、`STy` の含意判定、約 2,000 行）を `RV32/` に写す
   - (iii) よくない。本家のファイルを分割し、汎用部分を RV64 に依存しないモジュールに移す（本家のファイルの変更になる）
3. 注釈の渡し方
   - N1 関数ごとの `.ann` ファイル（推奨）
   - N2 RV32 の `skeleton`/`annotate`/`verify-text`
   - N3 ファームウェアへの埋め込み
4. ILP32 の入口と保存レジスタ
   - (i) `ra` は 2 バイト境界、`sp` は 16 バイト境界、保存は sp、gp、tp、s0〜s11（推奨）
   - (ii) 同じ境界で、保存は sp と s0〜s11 だけ（psABI の callee-saved）
5. 最初の到達点の署名の強さ
   - (i) 安全性だけ。`nc_qmul` と `nc_pixel_index` は `out a0: int`、`nc_sum` はバッファの能力と整列（推奨）
   - (ii) 線形で書ける範囲の機能的な事後条件も含める（`nc_pixel_index` の 0〜24 と −1 など）
6. 生成するモジュールの定理
   - (i) `check = true` に加えて `Meets` を明示する（推奨）
   - (ii) RV64 と同じく `check = true` だけ
7. Phase 4 の範囲
   - (i) U1〜U6（葉関数）で区切り、ストア、フレーム、呼び出しはそれぞれ改めて相談する（推奨）
   - (ii) Phase 6 の前にフレームと呼び出しまで含める
8. 後で決めること（今は決めなくてよい）：4 バイトの語のフィールドを `Lang.lean` の `Field` に幅を足して表すか、RV32 の意味のファイルで読み替えるか。`u32`/`i32` を共有の注釈構文に足すか。

## このコミットで変えない文書への提案

- `docs/isa/trust.md` の「Trusted (RV32)」に、署名の意味（`RV32/Sem.lean` と `Typed/Lang.lean` の構文）、関数仕様（`RV32/Spec.lean`）、`Code.Loaded` の読み方（フラッシュの XIP 写像と IRAM へのコピー）、`Protected` の行を足す。U1、U2、U6 で行う。
- `AGENTS.md` の進捗表と判断の記録は、人間の決定の後に更新する。

## 分からないこと

- 件数は正規表現による数え上げで、`Word` を通した間接的な依存（`Rename.lean` や `Ret.lean` のように明示的な 64 を含まないが RV64 の `State` を使うファイル）は数えていない。
- 見積もりは AArch64 の行数からの外挿である。32 ビットの補題で `omega` と `bv_omega` がどこまで自動で通るかは試していない。
- `decide +kernel` が RV32 の記録（`Array Half` からのデコードを含む）をどれだけの時間とメモリで検査するかは測っていない。
- `nc_sum` の出口がループ区間の中にある形を、RV64 と同じループの規律で受理できるか。`Typed/Sound/Rank.lean:1-6` によれば、区間内の前向きの辺は「終わりまでの距離」で減り、戻りは辺ではないので受理できると読めるが、確かめていない（U4 で確かめる）。
- ESP-IDF のコードが gp や tp を関数の中で書き換えるか。ESP-IDF のソースは確認していない。質問 4 の (i) を選び、書き換える関数があれば、その関数は拒否される。
- ROM の関数や別の区間の関数を呼ぶ関数について、callee の契約をどう述べれば空虚にならないか。案はまだない。
- 割り込みの仮定が ESP-IDF のすべての割り込み経路で成り立つか（Phase 0 からの持ち越し）。
- 構造検査で「シンボルの範囲をオフセット 0 から線形にデコードし切れる」ことを要求するのが、実際のファームウェアの関数に厳しすぎないか（関数内のデータやパディングがあれば拒否される）。`nc_*` の 3 関数は満たす。必要になれば設計を見直す。

## 出典

- RV64：`lean/NoCompiler/{Spec,Adequacy,Step,Lemmas,Mem}.lean`、`lean/NoCompiler/Typed/{Lang,Sem,CheckBase,Check}.lean`、`lean/NoCompiler/Typed/Sound/{Main,Inv,Rank}.lean`、`crates/nocompiler-rel/src/kernel.rs`、`crates/nocompiler-typed/src/{target,sig,lin}.rs`
- AArch64：`lean/NoCompiler/A64/{Check,Sem,Spec,Machine}.lean`、`lean/NoCompiler/A64/Sound/{Basic,Values,Ret,Call,Prog}.lean`、`crates/nocompiler-typed/src/a64/`、コミット a94a9df3、fbe4ba57、767164d4、5225994d
- RV32：`lean/NoCompiler/RV32/{Isa,Compressed,Machine,Step}.lean`、`crates/nocompiler-rv/src/{rv32,rv32_elf}.rs`、`tests/rv32/fixtures/esp32c61.txt`
- 文書：`docs/rv32/phase0.md`、`docs/isa/trust.md`、`docs/typed/{syntax,cli}.md`、`AGENTS.md`

## U3 の進捗メモ（中断時点、2026-12-03）

コミット済み（`cd lean && lake build` 通過、混入確認は 4 件のまま）：

- `lean/NoCompiler/RV32/Check.lean`：`Ty`（レジスタの型と事実）、`Fn`（点は parcel 番号、`pcOf k = entry + 2k`）、規則表 `Instr.effect`（`addi`/`add`/`slli` は線形、`srli`/`sltiu`/`mul`/`mulh` は未知の語、分岐、`jal x0`、`jalr x0, 0(ra)`、他は拒否）、前向きの辺だけを許す `edge`、構造検査 `structOk`（偶数の entry、`2 * size < 2^32`）と `pointsOk`（記録の点がデコードした命令の先頭とちょうど一致）、`check`。
- `lean/TypedTests/RV32Check.lean`：`nc_qmul` と `nc_pixel_index` の手書き記録で `check = true`（`decide +kernel`、ファイル全体の elaboration は約 3 秒、最大 RSS 約 580 MB）。負例は、戻り先が `ra` でない、`s0` の上書き、自分への `c.j 0`（後ろ向きの辺）、偽の事後条件、書かれない out レジスタ、奇数の entry、命令途中の点、型のない命令先頭、命令途中への分岐で、すべて `check = false` で、原因の命令または構造検査を `instr`/`structOk`/`pointsOk` の個別の例で確認している。

未着手（健全性証明）：`Fn.check_sound`（`check = true → Meets c [(entry, 2 * size)] entry T sig`）と、その `Meets` をテストで得ること、`#print axioms` の確認。予定した構成は `RV32/Sound/Basic.lean`（`Env`、`Holds`＝regs/facts/prot、`entryVal`、`sub`/`edge` の健全性）、`Sound/Rules.lean`（`Effect` の構成子ごとの補題、`pcOf (k + len/2)`、`target`、32 ビットの `HasInt` 補題 `add`/`sub`/`smul`/`lit`/`addi`、`word_eq`）、`Sound/Main.lean`（戻りの `Done`/`Post`、`Core.Reach.wf` を `size - k` で使う本体）。A64 の `Sound/{Basic,Values,Rules,Ret,Main}`（コミット fbe4ba57、767164d4）が雛形で、`STy.ent_sound` は `caps := []` で `hyps = facts` となり直接使える。`Constr.eqMod`、`STy.entEqMod`、`STy.hyps_holds` は 64 ビットなので使わない。`decodeAt` の長さが 2 か 4 であることの補題、または `ruleAt` での `d.len % 2 = 0` の検査が要る。詰まった補題はない。U4 は `Holds` に `mem` を足し、`sigOk` を `ro` の borrow に広げ、`loops` と `Core.Rank` を入れる。

## U3 の完了（2026-12-03）

U3 は完了した。`Fn.check_sound` を証明し、`TypedTests/RV32Check.lean` の `qmul_meets` と `pixel_meets` が `Fn.check_sound` を `qmul_check`、`pixel_check` に当てはめて `Meets` を得る。どちらの `#print axioms` も `[propext, Classical.choice, Quot.sound]` だけである。混入確認は 4 件のまま。`lake build` は全体で約 73 秒（キャッシュあり）。

```lean
theorem Fn.check_sound (f : Fn) (c : Code) (T : TokEnv) (h : f.check c = true) :
    Meets c [(f.entry, 2 * f.size)] f.entry T f.sig
```

定理の形は前の進捗メモの計画のとおりで、変えていない。`Check.lean` の変更はドキュメントコメント 1 行（`Form.Sat` への参照を `write_sound` に直した）だけで、検査の振る舞いは変わっていない。`decodeAt` の長さが 2 か 4 であることは検査を足さず `RV32/Sound/Word.lean` の補題で示した。

### 追加したファイル（`lean/NoCompiler/RV32/Sound/`、約 850 行）

| ファイル | 内容 |
| --- | --- |
| `Word.lean` | 32 ビットの `HasInt` 補題（`add`、`shl`、符号拡張、`word_eq`、`congr'`）。`decodeAt_len`、`fetch_len`。`pcOf` の算術（`pcOf_len`、`pcOf_aligned`、`target_sound`、`pcOf_mem`） |
| `Basic.lean` | `Holds`（`regs`、`facts`、`prot` の 3 つ）。`ent`/`entEq`/`reg`、`Holds.fresh`、`setReg`、`addFacts`、`setAny`、`sub_sound`、`edgeOk_sound`、`edge_sound` |
| `Rules.lean` | `Instr.effect` の逆引き（`effect_branch`/`effect_jump`/`effect_ret`）、`write_sound`、`eqMod32_holds`、`brFacts_sound`、`Lands`、`succs_sound` |
| `Entry.lean` | `sigOk_spec`、`structOk_spec`、`entryVal`、`init_holds`、`entryCaps`/`exitCaps`/`fresh` が空であること |
| `Ret.lean` | `exec_ret`、`kept_eq`、`ret_sound`（`Spec.Done` と `Sig.Post`） |
| `Main.lean` | `At`、`point_sound`、`Fn.check_sound`。停止は `Core.Reach.wf` を `size - k` に使う（前向きの辺だけなので `Core.Rank` は使わない） |

`pointsOk` は健全性の証明に使っていない。記録された各点は `instr` が個別に検査し、辺は記録のある点にしか行けないので、`pointsOk` がなくても定理は成り立つ。`pointsOk` は「分岐が 32 ビット命令の途中に着地しない」という、ハードウェア側の対応（`HwStep` と `Step` の fetch の一致）と読みやすさのための検査として残す。

### U4 に必要なこと（ロードとループ、`nc_sum`）

- `Holds` に `mem : s.mem = s0.mem`（ストアのうちは不変）を足す。`Ty` に capability の列を足し、`Ty.sty` の `caps` と `hyps` を使う。`STy.hyps_holds` は 64 ビットの `Cap.valid` に結びついているので、RV32 の `Cap.valid` 用に作り直す。`hyps` が出す `base + len ≤ 2^64` は RV32 の `≤ 2^32` より弱いが健全。検査器が 2^32 の上限を使う必要があれば、その事実を `Ty.sty` の `facts` に足す。
- `cap_congr` と `field_holds_congr` を RV32 の `Cap.valid`/`Field.holds`（`read32`）に移す。`Ret.lean` は `exitCaps = entryCaps`（`exitCap_eq`）と `Separated` の合同から、`Pre` の有効性と分離を `Post` に持ち越す。ここは A64 の `Ret.lean` の `exitCaps_eq` と `separated_congr` が雛形。
- `sigOk` を `ro` の `borrow` に広げる。`Entry.lean` の `sigOk_spec` と `entryCaps_nil`/`exitCaps_nil` はその分だけ書き換える。`perm_caps`（`Spec.perm` の `rd` が capability の領域を覆う）は A64 の `Entry.lean` が雛形。
- ロードの規則：`InstrOk P (.load ..)` は `P.canRead (ea s rs1 off) width` で、バイトごとの `readable` である。A64 の `capFor_sound` の対応物（`Region.mem` のラップアラウンドを `0 ≤ base`、`base + len ≤ 2^32` で抑える）を書く。`exec` は `aligned a width` でないと `none` を返すので、規則は整列も検査して、`a % width = 0` を型から出す必要がある（`4 ∣ p` の事実と `ea` の足し算）。値は未知の語として `setAny` で書く。
- ループ：`Fn` に `loops`、`edge` に後ろ向きの辺（頭、区間、`Core.Rank` の測度）を足す。`Lands` に `∀ x < f.fresh, ι' x = ι x` を戻す（測度の式がこの範囲の変数だけを読むため。U3 では測度がないので外した）。`edgeOk_sound` は A64 の版（前向きの辺で測度が不変、後ろ向きの辺で測度が減る）に戻し、`Main.lean` の順位は `size - k` から `Core.rank` に替える。`Fn.spans` と `spans_apart`、`spans_meas` は A64 の `Basic.lean`/`Main.lean` が雛形。
- 出口がループ区間の中にある形（`nc_sum` のオフセット 8）を `Core.Rank` の規律が受理するかは、設計文書の「分からないこと」のとおり U4 で確かめる。

## U4 の完了（2026-12-03）

U4 は完了した。`Fn.check_sound` の主張は U3 のまま（仮定も増やしていない）で、検査器が `lw`/`lh`/`lhu`/`lb`/`lbu`（`ro` の借用バイト列からだけ）とループを受理するようになった。`TypedTests/RV32Sum.lean` の `sum_meets` が `nc_sum` の `Meets` を `Fn.check_sound` から得る。`#print axioms` は `[propext, Classical.choice, Quot.sound]` だけ。混入確認は 4 件のまま。`lake build` は全体で約 67 秒（キャッシュあり）、`RV32Sum.lean` 単体の elaboration は約 11 秒、最大 RSS 約 790 MB。追加した Lean は 735 行、削除は 117 行（`RV32/` に約 540 行の追加（純増は約 420 行）、テスト 194 行）。`RV64`、`A64`、共有の `Typed/` と `Core/` のファイルは変えていない。

```lean
theorem Fn.check_sound (f : Fn) (c : Code) (T : TokEnv) (h : f.check c = true) :
    Meets c [(f.entry, 2 * f.size)] f.entry T f.sig
theorem sum_check : sum.check sumCode = true := by decide +kernel
theorem sum_meets (T : TokEnv) : Meets sumCode [(0x42006254, 26)] 0x42006254 T sumSig
```

### `nc_sum` の署名と事実

```text
fn nc_sum [p, n]            -- p = 変数 0、n = 変数 1
  in     a0: int(p), a1: int(n)
  borrow p ↦ bytes[4n] ro   -- guard なし、heap なし、fields なし、outFields なし
  where  4 ∣ p
  out    a0: int            -- outVars [20]、post は tt
  stack  0
inv at parcel 2 [i] a5: int(i), a4: int(s) where 0 ≤ i ≤ n decreases n − i   -- i = 21、s = 22、fresh = 30
```

`n` の範囲を署名に足す必要はなかった。借用能力の妥当性（`0 ≤ p`、`0 ≤ 4n`、`p + 4n ≤ 2^32`）が `Fn.globFacts` に入り、そこから `n ≤ 2^30` が出る。`bne a5, a1` は 2^32 を法とする比較で、本体への辺の事実は `¬ (2^32 ∣ i − n)` である。これと `0 ≤ i ≤ n ≤ 2^30` から `i < n` が出て、ロードの上限 `4i + p + 4 ≤ p + 4n` に使う。出口の辺（`bne` の落ち）は `i ≡ n` を事実として持つが、署名が安全性だけ（`out a0: int`、`post = tt`）なので `i = n` は導かない。出口の型（parcel 4）は事実を持たない。ロードの整列は `4 ∣ p`（`Fn.globFacts` の `sig.pre`）と `ea = p + 4i` から `STy.ent` が示す。

### 出口がループ区間の中にある形（設計の「分からないこと」）

`Core.Rank` の規律は受理する。`Core/` の変更は要らなかった。`nc_sum` のループは `[2, 12]`（`bne` から `c.j` まで）で、出口の `c.mv`（parcel 4）と `ret`（parcel 5）が区間の中にある。`ret` は辺ではないので `rank_lt` は問われない。出口への辺 2 → 4 は区間の中の前向きの辺で、`rank_lt` が要求するのは測度が変わらないことだけである。これは `edgeOk` が「ループ区間の内側の辺（頭への後ろ向きの辺を除く）では測度の変数を束縛しない」ことを検査して保証する。証明は `edgeOk_sound` の第 3 成分（A64 の同名の補題と同形）で、`sum_check` が実際に通ることで確かめた。

### U3 の定義の変更

- `Ty.sty`、`Ty.ent`、`Ty.entEq`、`Ty.sub` を `Fn.sty`、`Fn.ent`、`Fn.entEq`、`Fn.sub` に移した。仮定は `f.globFacts ++ S.facts`。`Fn.globFacts = sig.pre :: (各借用のバイト列の `0 ≤ base`、`0 ≤ len`、`base + len ≤ 2^32`)`。型は事実を繰り返さなくてよい（入口の型 `initTy` の `facts` は `[]` になった）。`Holds` に `glob` を足した。保護された変数だけを読むので、`Holds.fresh` と `sub_sound` が引き継ぐ（`hgv` を取る）。
- `Fn.loops : List Typed.Loop := []`。`edgeOk` は後ろ向きの辺（`k' ≤ k`）を、`loopAt k'` が頭で `k` を含むループについて、`0 ≤ meas` と `meas.subst θ < meas` が示せるときだけ許す。前向きの辺と区間の内側の辺は測度の変数を束縛しない。`edge` の発見法は A64 の版（後ろ向きの辺でループ頭の `vars` を束縛する）。点の順序は parcel 番号のままで、`tau` はない。
- `structOk` に、ループの範囲（`head ≤ last < size`）、測度の変数が `fresh` 未満、入れ子か離れているか、を足した。`structOk_spec` の組が 2 つ増えた。
- `sigOk`：`borrow` を許す。`borrowOk` は、guard が `tt`、`outFields = []`、バイト列（`heap = false`、`fields = []`、`mode = .ro`）、`base`、`len` の変数が `params` の中、を要求する。`take`、`give`、`partial` は拒否のまま。`sigOk_spec` の第 1 成分は `borrow = []` から `∀ b ∈ borrow, borrowOk …` に変わった。
- `Effect.load`（`Instr.load` の 5 種）と `Fn.loadOk`。ストアは `Instr.effect` の `_ => .reject` のまま。
- `Lands` が `ι` を取り、`∀ x < f.fresh, ι' x = ι x` を返す（測度は `fresh` 未満の変数だけを読む）。`Fn.rk` は `Core.rank f.spans f.size`。停止は `Core.rankLt_wf` から。
- `ret_sound` は `Sig.Pre` を取る（`exitCaps` の妥当性を入口の妥当性から持ち越すため）。`entryCaps_nil` と `exitCaps_nil` は `entryCaps_eq` と `exitCaps_eq`（`exitCaps = entryCaps = borrow.map (·.cap)`）に替わった。
- モジュールの順：`Entry` が `Rules` の前に来て、`Load.lean`（`mem_region`、`load_sound`）が `Rules` の前に入る。`NoCompiler.lean` の import を更新した。

`Holds` に `mem` は足していない。借用はフィールドなしの `ro` バイト列だけなので、妥当性（`Cap.valid`）はメモリの内容に依らず、`cap_valid_iff` が範囲の不等式だけに落とす。ストアとフィールドを入れる U7 で要る（`Holds.mem` と `cap_congr`/`field_holds_congr` の RV32 版）。ワードのフィールド（Q8）は決めていない。`sigOk` が `fields = []` を要求するので、フィールドを持つ能力は拒否される。

### 受理の規則（U5 の Rust が同じにすること）

- ロード `lb`/`lbu`/`lh`/`lhu`/`lw rd, off(rs1)`：`rs1` に型 `a`（`x0` は `0`）が要る。アドレスは `e = a + off`（`off` は符号拡張した値）。幅 `w = 1, 1, 2, 2, 4`。ある借用 `base ↦ bytes[len]` について、`Ψ ⊢ base ≤ e` と `Ψ ⊢ e + w ≤ base + len`、`w > 1` なら `Ψ ⊢ w ∣ e`。`Ψ` は `Fn.globFacts` とその点の事実。結果は未知の語：`rd` に新しい変数 `x = max fresh (S.maxVar + 1)` を割り当て、事実 `0 ≤ x`、`x + 1 ≤ 2^32` を `facts` の先頭に足す（`Ty.setAny`）。`rd = x0` のときも新しい変数と事実は足される（レジスタは変わらない）。
- ループ：頭は記録の点（parcel 番号）で、`Loop := { head, last, vars, meas }`。`last` は最後の後ろ向きの辺の元の点。`vars` は角括弧に書いた変数。括弧の外の `a4: int` のレジスタには新しい変数を作ればよく、`edge` が後ろ向きの辺で束縛する（`changed`）。
- 辺：U3 と同じ。Lean が `θ` を見つけて再検査するので、記録に `θ` は要らない。

### U5 が出力する記録の形

U5 の Rust の検査器が書き出し、Lean の一致テストが読む `Fn`（Lean のレコードそのまま）。

```lean
structure Fn where
  sig : Sig                           -- Typed.Sig。borrow は borrowOk の形だけ
  entry : Word                        -- 2 バイト境界
  size : Nat                          -- parcel 数
  regVar : List (Reg × Var)           -- keptRegs（ra、sp、gp、tp、s0、s1、s2〜s11）の順、変数はすべて異なる
  loops : List Loop := []             -- head、last、vars、meas（IExpr）
  types : List (Nat × Ty)             -- 命令の先頭の parcel 番号ごと。命令の途中には書かない
  fresh : Nat                         -- 保護された変数と meas の変数より大きい
  entryCerts : CertMode := .search
structure Ty where
  regs : List (Reg × IExpr)           -- 型のないレジスタは任意の語、x0 は常に 0
  facts : List Constr                 -- 点ごとの事実。sig.pre と借用の範囲は書かない（globFacts）
  certs : CertMode := .search
```

- 借用は `Borrow := { cap := { guard := .tt, kind := .bytes { base, len, mode := .ro, heap := false, fields := [] } }, outFields := [] }`。`nc_sum` は `base = var p`、`len = 4 · var n`（`IExpr.smul 4`）。
- 点の型は「その点の命令の前の型」。規則が計算する直後の型と辺の部分型の検査（`Fn.sub`）が通ればよく、レジスタの並びや事実の順は意味を持たない。記録の型が規則の計算結果より弱いのは構わない。未知の語の変数の番号（`freshAt`）も Lean と同じにする必要はない：`nc_sum` の記録で 30 を 31 に付け替えても `check = true` のまま通る（辺の発見法が型の変数を束縛し直す。測定済み）。ただし、記録の中で他の変数と衝突させないこと。
- ループ頭の型は、頭で保持するレジスタの型（変数）と、その変数の事実だけを持てばよい（`nc_sum` では `0 ≤ i ≤ n`）。
- 一致テストは、`.ann` と ELF から書き出した記録（Lean の式）で `sum.check code = true` を `decide +kernel` で通す形が最小である。誤った `.ann` が拒否されることも確かめる。

### 負例（`TypedTests/RV32Sum.lean`）

借用が 4 バイト短い（`instr 9` が拒否）、`4 ∣ p` がない・`2 ∣ p` だけ（`instr 9`）、定数の測度・増える測度（`instr 12`）、ループの宣言がない後ろ向きの辺（`instr 12`）、進まないループ（`c.addi a4, 1` に替えて `i` が変わらない、`instr 12`）、ストア（`c.sw`、`instr 9`）、能力と無関係なレジスタ経由のロード（`instr 9`）、`rw` の借用と自由変数の長さ（`structOk` が拒否）。原因の点より前の命令はすべて受理されることも確かめている。

### 次（U5 に渡すこと以外）

U7（ストア）で `Holds.mem`、`cap_congr`、`field_holds_congr`、`Frame` が要る。`lh`/`lb` などで結果の範囲（符号なしは `0 ≤ x < 2^(8w)`）を型に持たせるのは、署名が機能的な事後条件を要求するようになってから決める（質問 5 の (ii)）。

## U5 の完了（2026-12-03）

Rust の検査器と `.ann` の読み込み、Lean の記録の書き出し、Lean との一致テストを入れた。Lean のファイルは変えていない。

### コマンド

```sh
nocompiler safe check ELF --target riscv32 --function SYM --ann FILE.ann [--export-lean OUT.lean]
```

- フラグ名は `--function`（ELF の関数名。`safe disasm` と `safe skeleton` と同じ名前）、`--ann`（`safe annotate` と同じ形式の注釈）、`--export-lean`（既存のフラグ。riscv32 では記録の Lean モジュールを書く）。ELF を読むので `--target riscv32` は省略できる。
- 出力は `nc_sum: checked (N queries, T µs)` か、拒否した命令ごとに `nc_sum: REJECTED nc_sum+0x12 (0x42006266): [load] 理由`（関数の先頭からのバイト位置、アドレス、規則名）。終了コードは受理 0、拒否 1、不正な入力（`.ann` の構文エラーは `FILE:行: [annotation] ...`、関数なし、ELF でない）3、`--function`/`--ann` を riscv32 以外に付けた誤用 2。
- riscv32 の型付きアセンブリ（`#! target riscv32`、`--target riscv32` とテキスト、`--image`）と、ELF に `--function`/`--ann` の片方しかない場合は検査せず 3 で止まる。`--prove --certs --lean-dir --ledger --states --object --export-json` も 3。`safe prove`、`link`、`skeleton`、`verify-text`、`equiv`、`verify` は従来どおり Phase 4 の拒否メッセージで 3（`crates/nocompiler-cli/tests/rv32.rs` で確認）。

### `.ann` ファイル（`tests/rv32/fixtures/`）

`nc_sum.ann`（ループ頭 `.Lnc_sum_4` に `inv [i] a5: int(i), a4: int where 0 ≤ i ≤ n decreases n − i`）、`nc_qmul.ann`（注釈は署名だけ）、`nc_pixel_index.ann`（合流点 `.Lnc_pixel_index_16` に `join`）。ラベルは関数の先頭からのバイト位置（16 進）で、2 バイト単位で parcel 番号に直す。命令の途中や関数の外のラベルは拒否する。

### Rust の構成（`crates/nocompiler-typed/src/rv32/`）

| ファイル | 内容 |
| --- | --- |
| `ann.rs` | `.ann` の読み込み。`#:` の継続行、`[header]`、`[at LABEL]`、行番号つきの誤り |
| `infer.rs` | ELF の関数と `.ann` から記録（`check::Fn`）を作る。署名の解決（`sig::resolve_for`）、保持レジスタの変数、命令の先頭、後ろ向きの辺、ループの自然な本体（出口がループ区間の中にある `nc_sum` の `mv a0,a4` を除く）、点ごとの型（辺を前向きに流して 1 本なら継承、複数なら `join` を要求） |
| `check.rs` | `RV32/Check.lean` の写し。`Effect` 表（`effect`）、`Fn::{struct_ok, points_ok, init_ty, instr, succs, edge, sub, instantiate, ret_ok, check}`。判定の部分は `Presburger.prove` |
| `lean.rs` | 記録を Lean モジュールにする（`def code`、`sig`、`types`、`fn`、`theorem chk`、受理なら `meets` と `#print axioms`、拒否なら最初に落ちる連言の `example`） |
| `cli.rs`、`mod.rs` | `safe check` の riscv32 経路、`check_function` |

規則の対応は、Lean の `structOk` が `struct_ok`（署名の誤りは `[sig]`、他は `[struct]`）、`pointsOk` が `points_ok`（`[points]`）、入口の辺が `edge(None, init_ty, 0)`（`[edge]`）、命令ごとの `Instr.effect` が `effect`（範囲外は `[profile]`）、分岐先が `target_of`（`[target]`）、`edgeOk` と `sub` と `instantiate` が同名の関数（`[edge]`、後ろ向きの辺は `[rank]`）、`loadOk` が `[load]`、`retOk` が `[ret]`。`First` は最初に落ちる連言を示し、Lean 側の `example` の形と一致する。

### 検査

- `cargo test --release -p nocompiler-typed --test rv32_check`：13 件。三つの関数が受理され、変種（借用が 4 バイト短い、整列なし、測度が動かない・増える、ループの宣言なし、ループの事実なし、頭のレジスタの型違い、`rw`、`ensures false`、未型の `out`、`join` なし、誤った出口の制約）が、決めた規則と位置で拒否される。注釈の誤り（命令の途中のラベル、範囲外、別の関数のラベル、`decreases` なし、未知の変数、保持レジスタ、`u64`、`with`、別の関数名、構文エラー）は行番号つき。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-typed --test rv32_lean`：15 件（受理 3、拒否 12）の記録を Lean に渡し、受理は `check = true` と `Meets`（公理は `propext`、`Classical.choice`、`Quot.sound` だけ）、拒否は `check = false` と最初に落ちる連言を Lean が認める。不一致は 0 件。`lake` か `lean/` のビルドがないと `SKIPPED rv32 ...` を出して通り、`NOCOMPILER_REQUIRE_RV32_ORACLES` があれば失敗する（`nocompiler-rv/tests/common` を `#[path]` で共有）。約 30 秒、`lake env lean` を 1 ファイルずつ走らせる。
- `cargo test --locked --release --workspace --lib --bins --no-fail-fast`：22 スイートで 549 件成功、失敗 0。`-p nocompiler-cli --test rv32`：10 件成功。`cargo fmt --all --check`、`cargo clippy --release --workspace --all-targets -- -D warnings`：問題なし。

### Lean と Rust の差

- 一致テストの 15 件では、Lean が受理して Rust が拒否した例、その逆の例はない。
- Rust は `infer.rs` が作る記録だけを渡す。Lean の `Fn` は任意の記録を受けるが、Rust の入力は `.ann` で、スタック領域、`with` のヒント、`u64`/`i64`、保持レジスタや `x0` への注釈、`rw` でない借用の外の能力、トークンは `.ann` の段階で拒否するか `[sig]` で拒否する。未知の語の変数の番号は Lean の `freshAt` と一致しない（記録の中で衝突しなければ Lean は受理する）。
- Rust の `check` は `Presburger.prove`（Omega 検査の完全版）で判定し、Lean は `decide +kernel` で再計算する。どちらも同じ θ の再検査をするので、Lean が拒否する記録を Rust が受理した場合は一致テストが失敗する。それを保証する証明はない。

### U6 に必要なこと

- `safe prove --target riscv32 ELF --function SYM --ann FILE`：`lean::module` の出力をそのまま使い、`kernel.rs` の流れ（メモリ上限、タイムアウト、`lake env lean`）で検査する。記録は ELF のバイト列から作る `def code` を含むので、「実機のバイト列についての定理」になる。
- `#print axioms meets` の結果が標準の 3 つだけであることを機械的に確かめる（テストはすでにその形）。`sorry` と `native_decide` がないこと、台帳（`--ledger`）の扱いは AArch64 と RV64 の `prove` と同じ形にする。
- `docs/isa/trust.md` に RV32 の節（`Meets` の仮定、割り込みと他タスクと DMA の仮定、Rust の検査器は診断で最終判定は Lean）を足す。
- `proved` と `checked` を出力で区別する（`checked` は Rust だけ）。

## U6 の完了（2026-12-03）

`safe prove` を RV32 の ELF 関数に対して入れた。Phase 4 の最後の単位。Lean のファイルは変えていない（`grep` の件数は 4 のまま）。

### コマンド

```sh
nocompiler safe prove ELF --function SYM --ann FILE.ann [--target riscv32] [--mem 4G] [--timeout SECS] [--log-dir DIR] [--out ROWS.jsonl] [--ledger OUT.json]
```

- フラグは `safe check` と同じ（`--function`、`--ann`、`--target`）に、`safe prove` の既存フラグ（`--mem`、`--timeout`、`--log-dir`、`--out`、`--ledger`）。ターゲットは ELF から読む。ELF が 1 つで RV32 のとき `crates/nocompiler-rel/src/kernel/rv32.rs` が引き受け、他の入力は従来の経路のまま（RV64 と AArch64 の出力は変わらない。`examples/typed/sum.s` は `ld.lld` がないので、変更前と同じく `link failed`）。
- 流れ：`rv32::cli::load`（`safe check` と同じ読み込みと検査）→ Rust が拒否したら Lean は走らせず `REJECTED` 行と `not proved` で終了 1 → 受理なら `rv32::lean::module` の出力（`def code` は ELF の parcel）を `lean::audit` で監査 → `kernel.rs` の `run_job`（`prove` から切り出した、メモリ上限・タイムアウト・`lake env lean`・結果の分類）で Lean を 1 回走らせる。ドライバは複製していない。
- `proved` の条件は 3 つ全部：(1) 文面の監査（`sorry`、`admit`、`axiom`、`native_decide`、`ofReduceBool`、`trustCompiler`、`unsafe`、`implemented_by`、`extern`、`opaque`、`macro`、`syntax`、`elab`、`run_cmd`、`initialize`、`set_option` が語として現れない。定理がちょうど `chk` と `meets` の 2 つで、生成器が書く文面と一致する）、(2) Lean がエラー行なしで通る、(3) `Lean.collectAxioms` が `RV32Prove.fn_<sym>.meets` について `propext`、`Classical.choice`、`Quot.sound` の部分集合を返す（`Evidence`/`AxiomPolicy::Kernel`。RV64 の経路と同じ）。シンボル名はコメントに無害化して書く（ELF のシンボルは任意のバイトを持てる）。
- 出力と終了コード：`nc_sum: proved (theorem RV32Prove.fn_nc_sum.meets; axioms propext, Classical.choice, Quot.sound; 2.5 s)`（Linux では peak メモリも）。失敗は `nc_sum: NOT PROVED (audit-failed|not-proved|lean-error|heartbeats|timeout|out-of-memory): 最初のエラー行`。0 proved、1 not proved、2 使い方（RV32 の ELF が 2 つ、別ターゲットへの `--function`/`--ann`）、3 入力が不正（`.ann` の構文、関数なし、`--function` と `--ann` の欠け、`--ledger-from`、型付きアセンブリ）。`checked`（Rust のみ）と `proved` は別の語。
- 台帳（`--ledger`）：サポートした（約 30 行）。他のターゲットと同じ形で、1 関数分。`status` は `proved`、`checked`（Lean が証明できなかった）、`rejected`。`evidence` に定理、公理、`callees_assumed: []`。`--ledger-from` は RV64 と AArch64 の結果から作る機能なので、riscv32 では 3 で拒否する。
- `safe check --prove` など riscv32 に効かないフラグの拒否メッセージは、`safe prove` を指すように直した。型付きアセンブリ（`#! target riscv32`）の `safe prove` と他のコマンドは従来どおり Phase 4 の拒否メッセージ。

### 生成される Lean（`nc_sum`、抜粋）

```lean
import NoCompiler.RV32.Sound.Main
namespace RV32Prove.fn_nc_sum
def code : NoCompiler.RV32.Code := ({ base := 0x42006254#32, halves := #[0x4781#16, 0x4701#16, ..., 0xb7f5#16] } : NoCompiler.RV32.Code)
def sig : NoCompiler.Typed.Sig := { params := [0, 1], inRegs := [...], borrow := [...], ... }
def types : List (Nat × NoCompiler.RV32.Ty) := [ ... ]
def fn : NoCompiler.RV32.Fn := { sig := sig, entry := 0x42006254#32, size := 13, regVar := [...], loops := [...], types := types, fresh := 21 }
theorem chk : fn.check code = true := by decide +kernel
theorem meets (T : NoCompiler.RV32.TokEnv) :
    NoCompiler.RV32.Meets code [(fn.entry, 2 * fn.size)] fn.entry T fn.sig :=
  fn.check_sound code T chk
#print axioms meets
end RV32Prove.fn_nc_sum
```

`Evidence::module` が前に `import Lean` を、後ろに `collectAxioms` の報告を足す。

### 測定（macOS arm64、Lean 4.35.0、`/usr/bin/time -l`）

| 関数 | 結果 | 時間 | 最大 RSS |
| --- | --- | --- | --- |
| `nc_sum` | `proved` | 2.5 秒（最初の 1 回は oleans が冷えていて 41 秒） | 1.67 GB |
| `nc_qmul` | `proved` | 1.7 秒 | 1.45 GB |
| `nc_pixel_index` | `proved` | 1.9 秒 | 1.48 GB |

支配的なのは Lean が `NoCompiler.RV32.Sound.Main` の import を読む時間で、`decide +kernel` 自体は短い（原因は推定。import だけのファイルの時間は測っていない）。`--mem 200M` は `NOT PROVED (out-of-memory)`、`--timeout 1` は `NOT PROVED (timeout)`、どちらも終了 1（手動で確認）。

### 検査

- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32`：12 件成功。新しい 2 件：`safe_prove_proves_firmware_functions`（3 関数が `proved`、出力の形、`--out` の行、`--ledger`、`--log-dir` に残したモジュールの文面、`--target` なしでも通る。Lean が必要で、ない手元では `SKIPPED rv32 ...`、変数があれば失敗。約 13 秒）と `safe_prove_riscv32_does_not_prove_a_wrong_annotation_or_a_misuse`（誤った `.ann` は終了 1 で `proved` を出さず Lean も走らない、構文エラーは 3、使い方の誤り 7 通り。Lean 不要）。
- `cargo test --release -p nocompiler-typed`：全部成功（`rv32_check` は 14 件、新しい 1 件は文面の監査：`native_decide`、`sorry`、`admit`、`axiom`、`unsafe`、別の定理、弱い文面、`chk` の改変、コメントを閉じるシンボル名を拒否する）。`rv32_lean` は 1 件（約 26 秒）。
- `cargo test --locked --release --workspace --lib --bins --no-fail-fast`：22 スイートで 549 件成功、失敗 0（CI の環境変数つき、約 77 秒）。`cargo fmt --all --check`、`cargo clippy --release --workspace --all-targets -- -D warnings`：問題なし。
- CI の `core`：`ci.yaml` の「RV32 CLI」の手順は `-p nocompiler-cli --test rv32` を `NOCOMPILER_REQUIRE_RV32_ORACLES=1` で走らせ、その前に `lake build` がある。新しいテストはその手順で動く（手順名だけ直した）。増える時間は約 15 秒（`safe prove` を 4 回走らせる）。
- 実機の CI での確認は push 後。

### 残ること

- Lean が受理して Rust が拒否する、あるいは逆の例は 3 関数と変種にはないが、「Rust が受理して Lean が拒否」の経路（`NOT PROVED (not-proved)`）は、CLI からは再現する入力がなく、テストしていない（文面の監査と `run_job` の分類は RV64 と共通）。
- peak メモリは Linux でだけ報告される（`/usr/bin/time`）。
- 次の段階（Phase 6 の実証、ストア、フレーム、呼び出し）は別に判断する。

## pre_sat の完了（2026-12-04）

前提を満たす入口状態が存在することの証拠を、`safe prove` が生成するモジュールに加えた。`proved` は、この証拠がなければ出ない。`AGENTS.md` の 2026-12-04「前提が矛盾した署名」の判断を実施したもの。

### 述べること

`Meets` は「前提を満たす入口状態のすべてについて」の形なので、そのような状態がなければ任意のコードで成り立つ。モジュールは `meets` の隣に次の定理を置く。

```lean
theorem pre_sat (T : NoCompiler.RV32.TokEnv) :
    ∃ (a : NoCompiler.Typed.Val × NoCompiler.RV32.TokFp) (s : NoCompiler.RV32.State),
      NoCompiler.RV32.Entry [(fn.entry, 2 * fn.size)] fn.entry s ∧
        (NoCompiler.RV32.Sig.spec fn.sig T).pre a s :=
  fn.pre_sat code T chk wit (by decide +kernel)
```

- `meets` の `VerifiedImg` の仮定部分（`Entry D entry s` と `(Sig.spec σ T).pre a s`）と同じ `D`、同じ `entry`、同じ `T` を使う。`meets` が `∀ T` なので `pre_sat` も `∀ T`。`Cap.valid` は `T` をトークンとヒープの容量でしか読まず、`sigOk` がそれらを排除するので、証拠は `T` に依らない。具体的な `TokDef` を作る必要もない。
- `a = (valuation, fun _ => [])`、状態のメモリはすべて 0。メモリの項目（`fields`）は第一期にないので、メモリの内容は前提に効かない。
- `theorem proved` は `meets` と `pre_sat` の連言で、`Lean.collectAxioms` の報告はこの 1 つについて取る（`Evidence` は報告を 1 行しか受けないため。推移的に両方の公理を含む）。定理の数は `chk`、`meets`、`pre_sat`、`proved` の 4 つ。`lean::audit` は 4 つの文面を固定する。

### Lean（`lean/NoCompiler/RV32/Sound/Sat.lean`）

`structure Wit`（パラメータの値、sp、ra）と、そこから作る入口状態 `Wit.state`（`pc = entry`、ra と sp、`in` のレジスタはその式の値、他は 0）。`Fn.satOk w : Bool` は有限・整数の検査だけで、`decide +kernel` が具体的な証拠で評価する。`Fn.pre_sat` は `check = true` と `satOk = true` から `Entry` と `Sig.Pre` を導く。アドレス全体への量化（スタック領域との分離）は `mem_nat`（ラップアラウンドなし）で整数の区間の交わりに落とし、`satOk` が検査する。借用は読み取り専用で排他的でないので `Separated` は自明。

### Rust（`crates/nocompiler-typed/src/rv32/witness.rs`）

- `Fn::glob_facts`（入口の制約と借用範囲のアドレス空間内の事実）が充足可能かを Presburger の手続き（`prove(hyps, False)` が `Refuted` なら充足可能）で調べる。`Proved`（充足不能）なら `[sig] the precondition has no satisfying assignment found (…)` で拒否する。
- 手続きはモデルを返さない。変数を 1 つずつ決める。小さい数のリスト（0、1、2、…）の中で、他が充足可能なまま残る最初の値を取り、どれも合わなければ二分探索で最小値（なければ最大値）を取る。決めるたびに充足可能性が保たれるので、最後の割り当てがモデルになる。
- ra は `entry + 2 * size`（コードの外で偶数）、sp は 16 の倍数で `stack` 以上かつスタック領域が借用範囲と交わらない最初の候補。`witness::check` は `Fn.satOk` の Rust 版で、Lean が拒否する証拠は出力する前に Rust が見つける。
- `safe check` は証拠を探さないので、矛盾した `.ann` でも `checked` と言う（`Fn::check` は Lean の `Fn.check` と一致させる対象なので変えない）。`safe check --export-lean` は証拠があれば `pre_sat` と `proved` を書き、なければ stderr に警告して `chk` と `meets` だけを書く。

### 検査

- 3 関数は `proved`（公理は `propext`、`Classical.choice`、`Quot.sound`）。`tests/rv32/fixtures/nc_sum_contradiction.ann`（`nc_sum.ann` に `∧ 0 < 0` を足したもの）は `nc_sum: REJECTED [sig] the precondition has no satisfying assignment found (the entry constraint and the borrowed ranges contradict each other)` と `not proved`、終了 1、Lean は走らない。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32`：13 件（新しい 1 件が矛盾した前提の拒否 4 通りと `safe check` の `checked`。Lean 不要）。`-p nocompiler-typed`：`rv32_check` に証拠の探索と監査の変種、`rv32_lean` に値が 0 でない証拠（`p = 123456`、`4000000000 ≤ p`）と最初の sp に当たるスタックの 3 件、sp を奇数にした証拠を Lean が拒否すること、`0 < 0` の偽造した証拠を Lean が拒否することを足した。

