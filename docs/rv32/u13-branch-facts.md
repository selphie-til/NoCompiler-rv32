# U13：比較の分岐の事実

2026-12-05。RV32 の検査器で、比較の分岐（`bltu`、`bgeu`、`blt`、`bge`）が `beq`/`bne` と同じく両方の腕に事実を足すようにした。範囲の `assert`（`assert(x <= 5)` が `bgeu` になるもの）の後ろにある `__assert_func` への経路を、U11 の規則で死んだ経路として受理できる。添字を比べてから読む関数でも、比較の事実で添字の範囲を示せる。

信頼の根拠は変えていない（`RV32/{Step,Spec,Isa,Compressed,Machine,Adequacy}.lean`、共有の `Typed`、RV64、AArch64 に差分なし）。定理の文面と、`lean::audit` が固定する文面も変えていない。

## 規則

レジスタの型 `e` は、語を 2^32 で割った余りとしてしか語を決めない（`HasInt`：`w.toNat ≡ e (mod 2^32)`）。一方、`bltu` は語を符号なしの数（`toNat`、`[0, 2^32)`）として比べ、`blt` は符号つきの数（`toInt`、`[-2^31, 2^31)`）として比べる。型の式 `e` がその範囲（以下、窓）にあるときに限り、語の読みは `e` そのものになる。

`lean/NoCompiler/RV32/Check.lean`：

```lean
def inWindow (lo : Int) (e : IExpr) : Constr := .and (.le (.lit lo) e) (.lt e (.lit (lo + 2 ^ 32)))

def cmpRead (lo : Int) (e : IExpr) : IExpr × Option Constr :=
  match litOf (some e) with
  | some c => (.lit (lo + (c - lo) % 2 ^ 32), none)
  | none => (e, some (inWindow lo e))

def ltFacts (lo : Int) (a b : IExpr) : Constr × Constr :=
  let (a', ga) := cmpRead lo a
  let (b', gb) := cmpRead lo b
  let g := andCond ga gb
  (onlyIf g (.lt a' b'), onlyIf g (.le b' a'))
```

`onlyIf none p = p`、`onlyIf (some g) p = ¬g ∨ p`、`andCond` は 2 つの条件の連言（片方がなければもう片方）。

| 分岐 | 窓 `lo` | 分岐する側 | 落ちる側 |
| --- | --- | --- | --- |
| `bltu a, b` | 0 | `a' < b'` | `b' ≤ a'` |
| `bgeu a, b` | 0 | `b' ≤ a'` | `a' < b'` |
| `blt a, b` | -2^31 | `a' < b'` | `b' ≤ a'` |
| `bge a, b` | -2^31 | `b' ≤ a'` | `a' < b'` |

どの事実も、定数でないオペランドが窓にあるという条件 `g` の下で述べる（`¬g ∨ …`）。

- 定数：型が定数 `c`（`litOf`）なら、窓の中の代表元 `lo + (c − lo) mod 2^32` として読み、条件を付けない。`lui a5, 0xfffff` の型は `0xfffff000` だが、`blt` では `-4096` と読む。`li a5, -1` は `bltu` では `0xffffffff` と読む。
- それ以外の型：式そのものとして読み、窓にあることを条件にする。条件は事実の一部なので、分岐の時点で確かめる必要がない。後の含意の検査で、点の事実（入口の制約など）から条件が導ければ、事実 `a' < b'` が使える。
- 型のないレジスタ（未知の語）を比べる分岐は、従来どおり事実を与えない。疑似命令（`bgtu`、`bleu`、`bltz`、`bgez`、`blez`、`bgtz`）はオペランドを入れ替えた 4 つの命令か `x0` との比較で、`x0` の型は定数 0 である。RVC に比較の分岐はない。

`esp_mspi_get_io` の `li a5, 5; bgeu a5, a0` では、落ちる側（`__assert_func` への経路）の事実は `¬(0 ≤ x ∧ x < 2^32) ∨ 5 < x` になる。入口の制約 `0 ≤ x ∧ x ≤ 5` と矛盾するので、その点は死んでいる（U11 の `dead`）。`x ≤ 5` だけでは矛盾しない。x = −1 は語 `0xffffffff` で、`bgeu` は分岐しないので、実機でも `__assert_func` が呼ばれる。

### 条件つきの事実にした理由

もう 1 つの案は、分岐の時点で窓に入ることを含意の検査（`f.ent S (inWindow lo e)`）で確かめ、成り立つときだけ素の事実 `a < b` を足すものだった。採らなかった理由は 2 つある。

- 足す事実が含意の手続きの強さに依る。Rust と Lean の手続きは同じではない（u11-noreturn.md の「Rust」。Rust の `relevant` は推移的に閉じ、Lean は 4 回の拡張で止まる）。Rust が窓を示せて Lean が示せない入力では、Rust の記録が Lean の導けない事実を使うことになる。条件つきの事実は型だけから決まる式なので、Rust と Lean が同じ事実を足す。
- 既存の関数のすべての比較の分岐で、カーネルの含意の検査が 2 回ずつ増える。

条件つきの事実は選言で、後の含意の検査の選言標準形を大きくしうる。共有の手続きは、まず選言を含まない事実だけで問い（`decide2`）、それで通らないときに選言を含む全事実で問う。選言を含まない事実だけで通る問いの結果は変わらない。ほかの選言の事実が要る問いは、選言標準形の上限（256）に当たって通らなくなることが原理的にはありうる。既存の `proved` の関数は、CLI のテストですべて `proved` のままだった。比較の分岐を含む U12 の集合（`xPortCheckValidListMem` の `bgeu` を含む 11 関数）の `safe prove` は、U12 の 4.0〜4.1 s に対し 4.0〜4.2 s だった（手元、温まった状態）。

## 健全性

`lean/NoCompiler/RV32/Sound/Rules.lean` の「Comparisons (unit U13)」。

| 補題 | 内容 |
| --- | --- |
| `cmpRead_spec` | 条件の下で、`cmpRead lo e` の読みは窓 `[lo, lo + 2^32)` にあり、`e` と 2^32 を法として等しい |
| `cmpRead_toNat` | `HasInt ι w e` と条件から、`w.toNat` は `cmpRead 0 e` の読みに等しい |
| `cmpRead_toInt` | 同じく、`w.toInt` は `cmpRead (-2^31) e` の読みに等しい（`BitVec.toInt_eq_toNat_cond`） |
| `onlyIf_holds`、`andCond_holds` | `¬g ∨ p` は、`g` から `p` が出れば成り立つ。連言の条件は両方の条件を与える |
| `ltFacts_sound` | 読み `rd`（`toNat` か `toInt`）について、`rd x < rd y` なら 1 つめの事実、そうでなければ 2 つめの事実が成り立つ |
| `ltFacts_u`、`ltFacts_s` | `x.ult y` と `x.slt y` の真偽から `ltFacts_sound` を使う |
| `brFacts_sound` | 4 つの比較の場合を足した。文面は変えていない |

`brFacts` は点の型 `S` だけの関数のままなので、`succs` と `point_sound` の分岐の場合は変えていない。公理は標準の 3 つ（`TypedTests/RV32Cmp.lean` の `#print axioms`）。`sorry`、`admit`、新しい `axiom`、`native_decide` はない（grep は 4 件のまま）。

## Rust

- `crates/nocompiler-typed/src/rv32/check.rs`：`cmp_read`、`lt_facts`、`br_facts` が Lean と同じ式を作る。条件は `Formula::Or(vec![Not(g), p])`、窓は `Formula::And(vec![lo ≤ e, e < lo + 2^32])` で、Lean の記録に書き出すと右に入れ子の 2 項の `.or`、`.and` になり、Lean の式と同じ形になる（Lean の `coversS` が正規形の違いを吸収する）。係数のあふれ（`i128`）では事実を足さない。Rust が狭くなるだけである。
- `[call]` の拒否の文面に、「比較は窓の中のオペランドについてだけ事実を与える（`0 ≤ x ∧ x ≤ 5`、`x ≤ 5` では足りない）」を足した。
- `infer.rs` は変えていない。記録の型は `succs`（`br_facts` を使う）から作る。

Rust と Lean の差は、U10 の `lit_of` と同じものだけである。Rust の `Lin` は係数 0 の項を落とし、Lean の `IExpr` は落とさないことがあるので、Rust が定数と見る型を Lean が定数と見ない場合が原理的にはある。そのとき Rust の事実は条件なし、Lean の事実は条件つきになる。Lean は自分の事実から Rust の記録を確かめるので、Lean が記録を拒否するだけで、偽の `proved` にはならない。この食い違いが起きる入力は見つかっていない。

## テスト

- `lean/TypedTests/RV32Cmp.lean`（新規、`lake env lean` で 5.4 s）：事実の形（各窓での定数の読み、変数の条件、型のないレジスタ）。`pmu_lp_system_analog_param_default` の実際の parcel と手書きの記録で、落ちる側の型が死ぬこと、`check = true`、`Meets`（`check_sound`、公理は標準の 3 つ）。拒否：`where x ≤ 1`（x = −1）と `where -3 ≤ x ∧ x ≤ 1`（符号なしの比較に符号つきの範囲）で落ちる側が死なず、`check = false`。符号つきの比較：`lui` の定数 `0xfffff000` は `-4096` と読むので、`0 ≤ p ≤ 5` では `blt a0, a5` の分岐する側が死に、落ちる側が生きる（符号なしで読むと逆になる）。`li a5, -1; blt a5, a0` の落ちる側は `0 ≤ p < 2^31` では死に、`0 ≤ p < 2^32` では死なない。
- `crates/nocompiler-typed/tests/cmp/mod.rs`（`rv32_check.rs` と `rv32_lean.rs` が共有）：手書きの 5 関数。`cmp_u`（`bgeu`）、`cmp_s`（`blt`）、`cmp_wrap`（`lui` の定数との `blt`）は、比較が除く経路に範囲外の `lw` を置く。`bounds_u`（`bgeu`）、`bounds_s`（`bge`）は、添字と長さを比べてから借用の範囲を `lbu` で読む。拒否の変種 7 つ：窓の外（`p ≤ 5`、`n < 2^32` だけで添字の範囲なし）、符号なしの比較に符号つきの範囲（`-3 ≤ p ≤ 5`）、符号つきの比較に符号なしの範囲（`cmp_s` と `bounds_s`。`bounds_s` では i = 2^31 + 5 が負と読まれ、範囲外を読む）、1 つずれ（`p ≤ 6`）、定数の読み違い（`cmp_wrap` の `0 ≤ p ≤ 5`）。`bounds_u` の変種のほかは、実機でも安全でない。
- `rv32_check`：2 件追加（49 件）。5 関数の受理と死んだ点の位置（`cmp_*` は `lw` の点だけ、`bounds_*` はなし）、7 つの変種が `+0x6` の `[load]` になること。
- `rv32_lean`：一致検査に 12 件（受理 5、拒否 7）を足した。すべて Rust と Lean の判定が一致し、受理する側の公理は標準の 3 つ。`lean_decides_what_rust_decides` は手元で 93.7 s。
- `crates/nocompiler-cli/tests/rv32.rs`：`safe_prove_proves_the_surveyed_firmware_functions` の 4 関数の集合に、`esp_mspi_get_io`、`pmu_hp_system_power_param_default`（`mul`）、`pmu_hp_system_clock_param_default`（`slli`）を足した（集合は 3 つのまま。Lean の実行の回数は増えない）。手元で 4 関数の 2.8〜3.9 s が 7 関数で 4.3〜4.7 s（負荷平均 4〜10 で揺れが大きい）。残る 5 つの `pmu_*` は同じ形なので入れていない。`safe_prove_refuses_an_assert_whose_comparison_gives_no_fact`（新規）：`esp_mspi_get_io` を `x ≤ 5` だけ、または `-3 ≤ x ≤ 5` にすると、`safe check` と `safe prove` の両方で `+0x16` の `[call]`（終了コード 1、Lean は走らない）。

## 実際の関数

`tests/rv32/fixtures/` に `.ann` を置き、`safe prove`（手元、macOS arm64）で `proved`（公理は標準の 3 つ）。時間は温まった状態の単独の実行。8 関数を 1 つの集合にすると 4.5〜4.8 s。

| 関数 | 形 | 主張 | 時間 |
| --- | --- | --- | --- |
| `esp_mspi_get_io`（`0x42000bf6`） | `bgeu 5, a0` の後ろに `__assert_func`、その後 flash の 6 バイトの表を `lbu` | 安全のみ。表の 6 バイトを借用する（下記） | 1.9 s |
| `pmu_hp_system_power_param_default` | `bgeu 2, a0`、`mul 12` | 結果は `0x420123f0 + 12x` | 1.8 s |
| `pmu_hp_system_clock_param_default` | `bgeu 2, a0`、`slli 4` | 結果は `0x420123c0 + 16x` | 1.8 s |
| `pmu_hp_system_digital_param_default` | `bgeu 2, a0`、`slli 2` | 結果は `0x420123b4 + 4x` | 1.8 s |
| `pmu_hp_system_analog_param_default` | `bgeu 2, a0`、`mul 12` | 結果は `0x42012390 + 12x` | 1.9 s |
| `pmu_hp_system_retention_param_default` | `bgeu 2, a0`、`slli 3` | 結果は `0x42012378 + 8x` | 1.8 s |
| `pmu_lp_system_power_param_default` | `bgeu 1, a0`、`mul 12` | 結果は `0x42012360 + 12x` | 1.9 s |
| `pmu_lp_system_analog_param_default` | `bgeu 1, a0`、`mul 12` | 結果は `0x42012348 + 12x` | 1.9 s |

入口の制約はどれも `0 ≤ x ∧ x ≤ N`（`N` は `assert` の上限）。`pmu_*` の結果は線形式（`mul` か `slli` を定数で、`lui`/`addi`、`add`）なので、表の要素の番地そのものを主張にした。主張は 2^32 を法とするが、`0 ≤ x ≤ N` では番地は 2^32 未満である。

`esp_mspi_get_io` の表は引数で渡されない。署名のパラメータ `t` を表の番地に固定し（`where t = 1107369612`、`0x42011e8c`）、`borrow t ↦ bytes[6] ro` で 6 バイトを借用する。呼び出し元がその 6 バイトを読めることが前提になる。`lbu` の番地は型 `t + x`（`lui`/`addi` の定数と引数の和）で、`0 ≤ x ≤ 5` から借用の範囲に入る。模型（coverage.py）はこの番地を「引数のポインタと定数」（`arg_const`）に数えている。

## 到達範囲の変化

`scripts/rv32/coverage.py` の既定を `--n1-branches all` にした（比較の分岐も死にうる点を作る）。`--n1-branches eq` は U13 より前の検査器の模型で、そのときの自己検査は U13 で証明した 8 関数で食い違う。

| 項目 | U12 の後 | U13 の後 |
| --- | --- | --- |
| 受理されうる関数（閉じた呼び出し集合） | 115 | **123** |
| 死にうる経路を持つ関数（命令） | 34（152） | 71（336） |
| `CALL:noreturn` を持つ関数 | 144 | 108 |
| 自己検査 | 通る（20 関数） | 通る（`proved` の 28 関数が候補） |

増えた 8 関数は上の表の 8 つで、すべて `proved` にした。U11 の後の見積もり（`--n1-branches all` で +8、当時は 109 から 117）と数が合う。U12 の状態で `--n1-branches all` と `eq` を比べた差も、この 8 関数だった。詳細は [`coverage.md`](coverage.md) の「U13 の後」。

## 残ること

- `slt`/`sltu` の結果を `beqz`/`bnez` で調べる形（u10-arith.md の「足さなかったもの」）は、まだ事実を与えない。`slt` の結果は 0 か 1 の新しい変数で、比較との関係を持たない。
- 窓の条件は入口の制約か、点の事実から導ける必要がある。ロードした値（`0 ≤ x < 2^32`）は符号なしの窓に入るが、符号つきの窓には入らない。符号つきの比較でロードした値を使う関数は、`lb` などの符号拡張の値の範囲を足すまで通らない。
- `esp_mspi_get_io` で使った書き方（パラメータを定数の番地に固定して借用する）で、flash の読み出し専用の表（模型の `GLOBAL:flash-load`、15 関数）を読む関数も書ける見込みがある。試していない。
- CI での確認はまだしていない（push は操作者が行う）。

## 詰まったところ

なし。`nomatch h, …` が `nomatch` の複数の判別子と読まれる構文の問題があり、括弧で解いた。
