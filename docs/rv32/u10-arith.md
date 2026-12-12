# U10：算術の規則表

2026-12-04。RV32 の検査器（`lean/NoCompiler/RV32/Check.lean` の `Instr.effect`）に、RV32IM のレジスタを書くすべての命令の規則を入れた。それまでは `addi`、`add`、`slli`、`srli`、`sltiu`、`mul`、`mulh` だけで、`lui`、`andi`、`sub`、`or` などは `[profile]` で拒否していた（[`coverage.md`](coverage.md) の `RULE`）。

信頼の根拠は変えていない（`Step`、`Spec`、`Sem`、`Machine`、`Isa`、`Adequacy`、共有の `Typed`、RV64、AArch64 に差分なし）。規則は既存の RV32 の `exec` に対して証明した。

## 規則表

`Form` は命令が書く値の型の付け方である。正確な線形式（`Form.ty`。sp の規則が必要とする）か、新しい変数 `x` と `x` についての事実（`Form.tyx`）。変数 `x` は `Fn.freshAt` から取り、どのレジスタの型にも現れない。`x` の事実はすべて `0 ≤ x < 2^32` を含意する。

| 命令 | `rd` の型 | 条件 |
| --- | --- | --- |
| `lui rd, imm` | `imm << 12`（定数） | |
| `addi`、`add`、`slli` | 線形式（U3 から） | |
| `sub rd, a, b` | `a - b` | 両方の型が分かる |
| `xori rd, a, -1`（`not`） | `-1 - a` | `a` の型が分かる。ほかの `xori` は未知の語 |
| `sll rd, a, b` | `a · 2^(c mod 32)` | `b` が定数 `c` |
| `mul rd, a, b` | `a · c`（`c` は負でもよい） | どちらかが定数 `c`。定数どうしなら積 |
| `andi`、`and`（定数 `c`、符号拡張した語を `0 ≤ c < 2^32` に直す） | `c = 2^k − 1`：`x` と `0 ≤ x < 2^k`、`2^k ∣ a − x`（`a mod 2^k`） | `a` の型が分かる場合は `2^k ∣ a − x` を足す |
| | `c = 2^32 − 2^k`：`a − x`、`0 ≤ x < 2^k`、`2^k ∣ a − x`（`a` を `2^k` の倍数に切り下げる） | `a` の型が分かる。ポインタを下位ビットで切った値が、同じポインタに添字 `x` を足した形になる |
| | その他の定数：`0 ≤ x ≤ c` | |
| | 定数がない：未知の語 | |
| `srli rd, a, n`、`srl rd, a, b`（`b` が定数 `c`） | `x`、`0 ≤ x < 2^(32 − n)`（`n = c mod 32`） | `b` が定数でない `srl` は未知の語 |
| `remu rd, a, b` | `b = c = 2^k`：`a mod 2^k`（`and` の下位マスクと同じ）。その他の `c > 0`：`0 ≤ x ≤ c − 1` | `b` が定数 `c`。`c = 0` と定数でない `b` は未知の語 |
| `slt`、`sltu`、`slti`、`sltiu` | `x`、`0 ≤ x ≤ 1` | |
| `or`、`xor`、`ori`、`srai`、`sra`、`div`、`divu`、`rem`、`mulh`、`mulhsu`、`mulhu` | 未知の語（`0 ≤ x < 2^32`） | |

`Instr.effect` は全域になった。RV32IM の命令でレジスタを書くものは、`jal`/`jalr`（リンクレジスタが `ra` か `x0`）、`auipc`、ロードを除き、すべて `.write rd form` である。`ecall`、`fence`、CSR、A 拡張、Zb、Zcb、Zcmp、Zcmt はデコーダが拒否し、`Instr.effect` に届かない。

## 健全性

`lean/NoCompiler/RV32/Sound/Arith.lean`（新規、463 行）。`Rules.lean` の `write_sound` は `form.Writes s v`（`exec` が計算する語 `v`）を返し、`writeTy_holds` が `Form.sound` で型を示す。

| 補題 | 内容 |
| --- | --- |
| `Form.Writes` | 各形が `s` で書く語を `exec` と同じ式で述べる |
| `Form.sound` | 全形の主定理：`RegsFresh S s ι x` と `form.Writes s v` から、ある `t` で `HasInt (setVal ι x t) v (form.tyx S x).1` かつ `form.tyx S x` の事実がすべて成り立つ |
| `Form.ty_sound` | 線形式の形（sp の規則が使う） |
| `regsFresh_of_holds`、`hasInt_of_litOf` | `x` が既存の型に現れないこと、`litOf` が定数の語を与えること |
| `hasInt_sub`、`hasInt_mul_lit`、`hasInt_not`、`hasInt_lit_toNat` | 線形式の形の `HasInt` |
| `and_low_val`、`and_high_val`、`and_le_right` | ビット演算の補題：マスク `2^k − 1` は `u % 2^k`、マスク `2^32 − 2^k` は `u − u % 2^k`（`testBit` で証明）、`u &&& w ≤ w` |
| `lowTy_sound`、`maskTy_sound`、`remuTy_sound` | マスクと `remu` の型。`dvd_sub_mod`（`2^k ∣ a − x`）を使う |
| `shr_lt`、`bool32_le`、`any_sound` | `srli`/`srl` の上限、比較の 0/1、未知の語 |

公理は標準の 3 つ（`TypedTests/RV32Arith.lean` の `#print axioms`）。`sorry`、`admit`、新しい `axiom`、`native_decide` はない（grep は 4 件のまま）。

## 足さなかったもの

どれも検査器の型の言語（線形式と Presburger の事実）では表せるが、条件つきの関係で、エッジの含意の検査に範囲の推論が要る。1 つずつ判断する。

- `srli` の関係 `2^n · x ≤ a < 2^n · x + 2^n`（商）。`and`、`divu`、`srl` の `x ≤ a`（演算の結果はオペランド以下）。これがあると `a >> 2` を添字にした範囲の検査が通るが、`a` が `2^32` 未満の事実（`0 ≤ a`）に依る。
- `or`/`xor`/`ori` の範囲（定数が小さいときの上界、`or` の下界）。`sra`/`srai` の符号つきの範囲。`div`/`rem`/`mulh*` は `a` と `b` の符号つきの解釈が要り、規則に見合う関数が少ない。
- `slt` の結果から分岐の事実を作る（`slt` の後の `beqz`）。分岐の規則（`brFacts`）に属し、`beq`/`bne` だけが事実を与える今の形は変えていない。

## Rust との差

`crates/nocompiler-typed/src/rv32/check.rs` が `Form`、`effect`、`form_ty`、`form_tyx`、`write_ty` を Lean と同じ形で持つ。Rust の `Lin` は項を正規化し（係数 0 の項を落とす）、Lean の `IExpr` は落とさないことがある。Rust の `lit_of` が定数と見る型を Lean の `litOf`（項が空）が定数と見ない場合が、原理的にはある（たとえば 0 を掛けた式を含む型）。そのとき Rust の記録は線形式を主張し、Lean の `writeTy` は有界の語を出すので、Lean がその記録を拒否する。`safe prove` は `proved` にならないだけで、偽の `proved` にはならない（Lean が最終判定）。この食い違いが起きる入力は見つかっていない。`rv32_lean` の一致検査が 38 件の追加ケース（受理 18、拒否 20）で両者の判定を突き合わせている。

## テスト

- `lean/TypedTests/RV32Arith.lean`（新規、`lake env lean` で 9.6 s）：規則表を命令ごとに（`Instr.effect`）、`Form.tyx` を各規則の各場合（マスク 3 種、定数が左右、`sll` の量の mod 32、負の定数の `mul`、定数でない場合の未知の語、`remu` の 2 の冪とその他と 0）に具体の型で、`walk` が命令列から記録を作る 17 の直線コードの関数を `check = true` と `Meets`（`check_sound`）で、各関数にもっと強い主張の変種を `check = false`（`ret` で拒否され、それより前は通る）で。`RV32Check.lean` の `nc_pixel_index` の記録は、`mul` が定数 5 の線形式を与えるように更新した。
- `crates/nocompiler-typed/tests/arith/mod.rs`（`rv32_check.rs` と `rv32_lean.rs` が共有）：同じ 18 のプログラム（上の 17 と、添字を `andi 3` で切って引数のポインタに足し `lbu` するもの）の parcel と `.ann`、20 の主張の変種。`rv32_check`（受理と、`ret` か `load` での拒否）は 36 件で 0.02 s、`rv32_lean`（Rust が作った Lean のモジュールを Lean に通し、判定が一致し、受理する側の公理が標準の 3 つであること）は 2 件で 52 s（追加は約 10 s）。
- `crates/nocompiler-cli/tests/rv32.rs` の `safe_prove_proves_the_surveyed_firmware_functions` に、U10 で通る 3 関数（`esp_ptr_byte_accessible`、`__log10Pow2`、`s_compare_reserved_regions`）の閉じた集合を足した。テストの時間は約 6 s から約 7 s（手元、`safe prove` は単独で 2 s 前後、3 関数の集合で約 2 s）。

## 実際の関数

`tests/rv32/fixtures/` に `.ann` を置き、`safe prove`（手元、macOS arm64）で `proved`（公理は標準の 3 つ）。

| 関数 | 使う規則 | 主張 | 時間 |
| --- | --- | --- | --- |
| `esp_ptr_byte_accessible` | `lui`、`add`、`sltu` | 結果は 0 か 1 | CI の集合 |
| `__log10Pow2` | `lui`、`addi`、`mul`（定数）、`srli` | 結果は `0 ≤ r < 2^14` | CI の集合 |
| `s_compare_reserved_regions` | `lw` 2 つ、`sub` | 2 つの 4 バイトの借用を読む | CI の集合 |
| `systimer_us_to_ticks` | `srli`、`slli`、`add` | 安全のみ | 1.6 s（CI には入れない） |
| `spi_flash_chip_gd_get_caps` | `lbu`、`sltiu`、`slli`、`ori` | 25 バイトの借用を読む | 1.7 s（CI には入れない） |

5 関数を 1 つの閉じた集合にすると 3.0 s、3 関数だと 2.1 s で、残りの 2 関数は単独でも約 1.7 s の `safe prove` で通る。CI のテストの増加を 1 s に抑えるため、CI に入れたのは 3 関数だけにした（残りの 2 関数も同じ集合に足せる）。

## 到達範囲の変化

`scripts/rv32/coverage.py` の模型を U10 の規則表に合わせた（`lui` は定数、`sub`、`xori -1`、`sll`/`mul` は線形式、下位マスクと比較と `remu` は有界の語、上位マスクの切り下げはポインタを保つ）。受理されうる関数は 77 から 106 になり、`RULE` を阻害要因に持つ関数は 0 になった（先の「規則表を完全にしたうえで」の予測と一致する）。詳細は [`coverage.md`](coverage.md) の「U10 の後」。

## 詰まったところ

なし。ただし範囲つきの条件つき関係（「足さなかったもの」）は、受理できる関数の形を狭めている。たとえば `a >> 2` で添字を作る関数や、`and` の結果が `a` 以下であることを使う関数は、その関係を足すまで通らない。
