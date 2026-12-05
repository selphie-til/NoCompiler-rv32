# U11：到達しない点（終わらない callee、n1）

2026-12-05。RV32 の検査器に、事実が互いに矛盾する型（死んだ型）を扱う規則を入れた。死んだ型からの辺と、死んだ型を持つ点の命令は、規則を確かめずに受理する。これで、引数についての `assert` の後ろにある `__assert_func` や `abort` への呼び出しを、callee に何も求めずに受理できる。U9 で承認した選択肢 (n1)（[`phase5-widening-design.md`](phase5-widening-design.md) の「終わらない callee（P4）の選択肢」）の実装である。

信頼の根拠は変えていない（`RV32/{Step,Spec,Isa,Compressed,Machine,Adequacy}.lean`、共有の `Typed`、RV64、AArch64 に差分なし）。定理の文面と、`lean::audit` が固定する文面も変えていない。

## 規則

`lean/NoCompiler/RV32/Check.lean`：

```lean
def dead (S : Ty) : Bool := S.facts.any fun p => f.ent S (.not p)

def edgeOk (k : Option Nat) (S S' : Ty) (k' : Nat) (θ : Subst) : Bool :=
  f.edgeOk0 k S S' k' θ || (decide (k' < f.size) && f.dead S)

def instr (c : Code) (k : Nat) : Bool :=
  match f.tyAt k with
  | none => true
  | some S => (match c.fetch (f.pcOf k) with
               | some d => f.ruleAt k S d
               | none => false) || f.dead S
```

- `dead S`：`S` の事実のどれか `p` について、点の事実と大域の事実（`globFacts`。入口の制約と借用の範囲）から `¬p` が導ける。判定は共有の Presburger の手続き（`STy.ent`）で、callee の名前は見ない。
- 目標を `ff` にしなかった理由：`STy.ent` は目標と変数を共有する事実だけを仮定に残す（`relevant`）。`ff` は変数を持たないので、変数を含む事実はすべて落ち、`0 < p < 2^32` と `2^32 ∣ p` の矛盾も示せない（手元で `decide +kernel` が `false` を返した）。`¬(2^32 ∣ p)` を目標にすれば `p` を含む事実が残る。AArch64 の 50a28521 は `ent S .ff` を使っているが、RV32 ではこの理由で使えない。
- `edgeOk` は元の本体を `edgeOk0` とし、`dead S` の場合を足した。分岐の矛盾した腕からの辺は、行き先の型も測度も確かめずに受理する。行き先が生きている合流点でも同じである。
- `instr` は通常の規則が先で、失敗したときだけ `dead S` を確かめる。生きている点の多くは通常の規則で通るので、カーネルの負担は死んだ点と、拒否される点にだけ増える。
- 記録は、死んだ点に型 `{facts := [.ff]}` を与える。`dead` は `p = .ff` で `¬ff` を導くので、この型は死んでいる。死んだ点の後続は確かめないので、呼び出しの後ろの命令や、シンボルの末尾から落ちる制御にも何も求めない。

## 健全性

| 補題 | 内容 |
| --- | --- |
| `Holds.not_dead`（`RV32/Sound/Basic.lean`） | 死んだ型を満たす状態はない。`p` が成り立ち、`ent` の健全性で `¬p` も成り立つ |
| `edgeOk_sound` | `dead S` の場合は `Holds S` から矛盾。文面は変えていない |
| `edge_lt`、`point_sound`（`RV32/Sound/Main.lean`） | 同じく、`dead` の場合を `Holds.not_dead` で閉じる |

`Fn.check_sound` の不変条件は「到達した点では、その点の型が成り立つ」である。死んだ型は成り立たないので、実行は死んだ点に着かない。`check_lock_nonzero` の表（`callees`）に `__assert_func` は入らず、`Fn.check_sound` の `hnc : f.callees = []` はそのまま「前提を満たす入口から、この関数は何も呼ばない」を意味する。公理は標準の 3 つで、`sorry`、`admit`、新しい `axiom`、`native_decide` はない（grep は 4 件のまま）。

空虚な結果を防ぐ仕組みは変わらない。入口の制約そのものが矛盾していれば、すべての点が死んで `check` は通るが、`pre_sat` の証人が見つからず `REJECTED [sig]` になる（`nc_sum_contradiction.ann`、`check_lock_nonzero` で `where 0 < p ∧ p < 0` の変種、どちらも CLI のテスト）。

## Rust

- `crates/nocompiler-typed/src/rv32/check.rs`：`Fn::dead`、`edge` と `instr` の `dead` の場合を Lean と同じ順で持つ。`dead` は先に `false` を目標に全事実で問い（Rust の手続きは変数のない目標では全事実を残す）、成り立つときだけ各事実の否定を問う。Lean の `dead` が成り立てば `false` も Rust で導けるはずなので、この前置きで受理が広がることはない（予算切れで Rust が狭くなることはある）。
- `crates/nocompiler-typed/src/rv32/infer.rs`：分岐の腕の型が死んでいれば、その辺は `Ty::bottom()`（`false` だけ）を運ぶ。合流点では `bottom` の辺を数えない（AArch64 の 50a28521 と同じ考え方）。届く辺がすべて `bottom` の点は `bottom` になり、注釈があっても使わず、命令に関係なく次の命令と分岐先に `bottom` を渡す。辺が 1 本も届かない点は、従来どおり「`join` を足せ」という誤りにする。
- `[call]` の拒否の文面に、「呼ばれない呼び出しは、入口の制約で経路を除けば callee なしで受理する。語の範囲も書く（`0 < p ∧ p < 2^32`。`p ≠ 0` では足りない）」を足した。

Rust と Lean の手続きは同じではない。Rust の `relevant` は推移的に閉じるが、Lean は 4 回の拡張で止まる。Rust が死んだと判定し Lean が判定できない型があれば、`safe check` は `checked`、`safe prove` は `proved` にならない（偽の `proved` にはならない）。他のすべての含意と同じ扱いで、`rv32_lean` の一致テストが U11 の 8 件を突き合わせている。食い違う入力は見つかっていない。

## ハザードの確認

1. callee の列挙：Rust の `call_targets` は命令を順に読むだけだが、表に入るのは集合の関数と `--assume` の関数だけで（`check_set_assuming` の `by_entry`）、集合の外の `__assert_func` は表に入らず、集合への所属も契約も求めない。Lean の `callAfter` は点ごとに表を引き、死んだ点では呼ばれない。`Prog.ok` と `Prog.okA` が求めるのは表の項だけである。したがって `check_lock_nonzero` 単独の記録は `callees = []` で、`n == 1` の経路（`lean::module`、`MEETS_THEOREM` の `rfl`）を通る。
2. AArch64 の 50a28521：`edgeOk0 || ent S .ff` と、Rust の合流で矛盾した入力を無視する形。RV32 も同じ形にしたが、判定は上記の理由で `¬p` にした。
3. 判定は名前ではなく `dead`（共有の手続き）による。`__assert_func` かどうかは見ない。
4. 死んだ点の後続：`instr` の `dead` の場合は後続の辺を確かめない。記録では後続も `bottom` になる。`dead_tail`（呼び出しが関数の最後の命令）で、シンボルの末尾から落ちる場合も確かめた。
5. 分岐の事実：`bne a0, zero` は、Lean の `brFacts` で、分岐する側に `¬(2^32 ∣ p − 0)`、落ちる側に `2^32 ∣ p − 0` を足す。Rust の `br_facts` も `Formula::Dvd(2^32, a − b)` とその否定で、形は同じである。`blt`、`bge`、`bltu`、`bgeu` は両方とも事実を与えない。

## テスト

- `lean/TypedTests/RV32Noreturn.lean`（新規、`lake env lean` で 2.3 s）：`check_lock_nonzero` の実際の parcel に手書きの記録を与え、`dead` の判定 4 つ（落ちる側は死ぬ、`p ≠ 0` だけでは死なない、`bottom` は死ぬ、入口の型は死なない）、`check = true` と `Meets`（`check_sound`、公理は標準の 3 つ）、拒否 3 つ（`where p ≠ 0`、入口の制約なし、生きている `ret` を `bottom` と主張する記録）。
- `crates/nocompiler-typed/tests/noreturn/mod.rs`（`rv32_check.rs` と `rv32_lean.rs` が共有）：手書きの 4 関数。`dead_load`（死んだ経路に範囲外のロード）、`dead_join`（死んだ腕が生きた合流点に入る）、`dead_call`（`check_lock_nonzero` と同じ形）、`dead_tail`（呼び出しが最後の命令）。拒否の変種 3 つ（`dead_load` の `where p ≠ 0` と `where 0 ≤ p ∧ p < 2^32`、`dead_join` で `p = 0` を許し合流点に `join a1: int` を置いたもの）。
- `rv32_check`：4 件追加（40 件）。受理と、記録の死んだ点の位置、`callees` が空であること。経路が生きていれば `[load]`、`[ret]`、記録が作れない（`[annotation]`、`[call]`）。Rust の検査器が、生きた点を `bottom` と主張する記録を `[edge]` で拒否すること。`check_lock_nonzero` の `where p ≠ 0` が `+0xc` の `[call]` になること。
- `rv32_lean`：一致検査に 8 件（受理 5、拒否 3）を足した。すべて Rust と Lean の判定が一致し、受理する側の公理は標準の 3 つ。
- `crates/nocompiler-cli/tests/rv32.rs`：`safe_prove_proves_the_surveyed_firmware_functions` の 3 関数の集合に `check_lock_nonzero`、`regdma_link_get_config_mode`、`esp_partition_get` を足した（6 関数で手元 3.2 s、前は 2.1 s）。`safe_prove_refuses_a_call_to_a_noreturn_function_that_may_be_made`（新規）：`where p ≠ 0` と `where true` は `safe check` と `safe prove` の両方で `+0xc` の `[call]`（終了コード 1、Lean は走らない）、`where 0 < p ∧ p < 0` は `REJECTED [sig]`。

## 実際の関数

`tests/rv32/fixtures/` に `.ann` を置き、`safe prove`（手元、macOS arm64）で `proved`（公理は標準の 3 つ）。時間は 2 回目以降の実行で、最初の冷えた実行は `check_lock_nonzero` が 36.9 s、`regdma_link_get_config_mode` が 10.5 s だった（大半はファイルの読み込み）。

| 関数 | 形 | 主張 | 時間 |
| --- | --- | --- | --- |
| `check_lock_nonzero`（`0x408015c0`、IRAM） | `bne a0` の後ろに `jal __assert_func` | 安全のみ。`where 0 < p ∧ p < 2^32` | 1.6 s |
| `regdma_link_get_config_mode`（`0x42005670`） | `bne a0` の後ろに `auipc`/`jalr` で `__assert_func`、その後 `lw`、`srli`、`andi 15` | 4 バイトの借用を読み、結果は `0 ≤ r ≤ 15`。`where 4 ∣ p ∧ p ≠ 0` | 2.0 s |
| `esp_partition_get`（`0x42006a2c`） | 同じ形、その後 `lw 16(a0)` | 20 バイトの借用を読む。`where 4 ∣ p ∧ p ≠ 0` | 1.8 s |

後の 2 つは `p ≠ 0` で足りる。借用の範囲が大域の事実 `0 ≤ p` と `p + 4 ≤ 2^32` を与えるので、`2^32 ∣ p` と矛盾する。借用のない `check_lock_nonzero` は語の範囲を `where` に書く必要がある。3 関数を 1 つの集合にすると 1 回の `safe prove` で 3 行とも `proved` になる。

## 到達範囲の変化

`scripts/rv32/coverage.py` の模型を n1 に合わせた（`dead_points`）。模型は事実を知らないので、数えるのは「入口の制約しだいで死にうる点」である。関数の中で、出口（`ret`、外へのジャンプなど）に着けない点（終わらない関数の呼び出しで終わる点）を集め、そこへのどの入り方も `beq`/`bne` の腕で、比べる 2 つのレジスタが引数、その線形式、定数、注釈された値のどれかであるものを死んだ点とする。死んだ点の命令は阻害要因に数えない。ほかの入り方（落ちる制御、`blt`/`bltu` の腕、ロードした値や callee が返した値での分岐）が 1 つでもあれば、その点は生きているとし、`CALL:noreturn` は残る。入口が出口に着けない関数（必ず終わらない関数）は対象外。上限であり、その事実と矛盾する入口の制約が呼び出し元で成り立つこと、`.ann` にそれを書くことは別である。

| 項目 | U10 の後 | U11 の後 |
| --- | --- | --- |
| 受理されうる関数（閉じた呼び出し集合） | 106 | **109** |
| 死にうる経路を持つ関数（命令） | | 34（152） |
| `CALL:noreturn` を持つ関数 | 175 | 144 |
| 自己検査 | 通る | 通る（`proved` の 11 関数が候補。`esp_mspi_get_io` が `CALL:noreturn` を持つ） |

増えた 3 つが上の 3 関数で、3 つとも `.ann` を書いて `proved` にした。U10 の後の「1 つ足すと増える数」で終わらない callee（n1）は +18 だったが、n1 の模型（`beq`/`bne` だけ）で実際に増えるのは +3 である。`CALL:noreturn` が外れた 31 関数のうち 28 は、周辺レジスタ、ROM の呼び出し、大域の読み書き、callee の阻害要因などがほかに残る。

`--n1-branches all`（比較の分岐も事実を与えるとした仮定、未実装）では 117（+8 さらに）、死にうる経路を持つ関数は 71、`CALL:noreturn` が残る関数は 108 になる。`esp_mspi_get_io` の `assert(x <= 5)` は `bgeu` で、今の規則では事実がない。

## 残ること

- `brFacts` は `beq` と `bne` だけが事実を与える。`blt`、`bge`、`bltu`、`bgeu` に事実（`a < b` とその否定。符号つき・符号なしの語の解釈が要る）を足せば、範囲の `assert` の後ろの呼び出しも受理できる。模型では +8。u10-arith.md の「足さなかったもの」の `slt` の後の `beqz` と同じ系統である。
- 終わらない関数が生きた経路で呼ばれる場合（入口が出口に着かない関数、ロードした値の検査の後の `abort` など）は (n2) か (n3) が要る。今は従来どおり `[call]` で拒否する。
- 呼び出し元が前提（`a0 ≠ 0`）を満たすことは、呼び出し元の検査で示す。`check_lock_nonzero` を呼ぶ関数を閉じた集合で証明するときは、呼び出しの点で `p ≠ 0` が導ける必要がある。
- CI での確認はまだしていない（push は操作者が行う）。

## 詰まったところ

なし。`ent S .ff` が変数を含む矛盾を示せないことを、実装の前に `decide +kernel` の小さな例で確かめ、規則を `¬p` の形にした。
