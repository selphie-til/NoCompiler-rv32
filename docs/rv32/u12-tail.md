# U12：末尾呼び出し

2026-12-05。RV32 の検査器に末尾呼び出しの規則を入れた。末尾呼び出しは、関数の外へリンクせずに飛ぶ命令である。`jal x0`（`c.j`）で関数の parcel の外へ飛ぶものと、値が分かっている定数のレジスタを通る `jalr x0`（`auipc t1` + `jalr x0`）を扱う。飛び先は、閉じた集合の関数（`--function`）か、仮定した関数（`--assume`、`proved_assuming`）に限る。ROM への末尾呼び出しと、値の分からないレジスタを通る末尾呼び出しは、従来どおり拒否する。

信頼の根拠は変えていない（`RV32/{Step,Spec,Isa,Compressed,Machine,Adequacy}.lean`、共有の `Typed`、RV64、AArch64 に差分なし）。定理の文面と、`lean::audit` が固定する文面も変えていない。

## 規則

`lean/NoCompiler/RV32/Check.lean`：

```lean
def tailOk (k : Nat) (S : Ty) (i : Instr) : Bool :=
  (match i with
   | .jal rd _ => decide (rd = 0)
   | .jalr rd _ _ => decide (rd = 0)
   | _ => false) &&
  match f.callTarget k S i with
  | none => false
  | some t =>
    match f.callees.lookup t with
    | none => false
    | some (g, _) =>
      match callInst S g with
      | none => false
      | some θ =>
        calleeSigOk g && decide (t.toNat % 2 = 0) && decide (g.stack ≤ f.sig.stack) &&
          (g.inRegs.all fun p => ...) && f.ent S (g.pre.subst θ) && f.keptOk S &&
          f.exitOk (f.afterCall { S with slots := [] } g θ)

def instr (c : Code) (k : Nat) : Bool := ...
  | some d => f.ruleAt k S d || f.tailOk k S d.instr
```

- 飛び先：`callTarget` は呼び出しと同じ関数で、`jal` は即値から、`jalr` は値が定数のレジスタから番地を求める。その番地を関数の表（`callees`）で引く。表にない番地（集合の外、ROM）は `false` になる。
- 呼び出しと同じ条件：callee の署名に能力がなく `partial` でない（`calleeSigOk`）、飛び先が偶数、callee の `in` レジスタの型と入口の制約が導ける。
- `ret` と同じ条件（`keptOk`）：`ra`、`sp`、`gp`、`tp`、`s0`〜`s11` が入口の値に戻っている。これでフレームは畳まれ、callee はこの関数の呼び出し元へ戻る。
- スタック：callee の `stack` がこの関数の `stack` 以下（`g.stack ≤ f.sig.stack`）。sp が入口の sp に戻っているので、両者は同じ sp から測る。呼び出しと違って 16 バイト境界は問わない。入口の sp は `Entry` で 16 バイト境界である。
- 出口（`exitOk`）：callee が戻った後の型（`afterCall`。スロットは空にする。フレームはもうない）から、この関数の `out` レジスタと出口の制約が導ける。
- `retOk` を `keptOk`（保存レジスタ）と `exitOk`（`out` と出口の制約）に分けた。`retOk S := f.keptOk S && f.exitOk S` で、`ret` の判定は変わらない。
- `instr` は通常の規則が先で、失敗したときだけ `tailOk` を確かめる。Lean の `||` はカーネルでも左が `true` なら右を評価しないので、末尾呼び出しのない点の負担は増えない。

呼び出しと違い、callee の領域がこの関数の領域から離れていること（`Dom.apart`）は求めない。健全性に要らないからである。callee の領域は呼び出しと同じく `fullDom` の一部（`hcalls` の `Dg.sub D`）である。

## 健全性

| 補題 | 内容 |
| --- | --- |
| `exit_sound`（`RV32/Sound/Ret.lean`） | `exitOk S` と `Holds S` から、署名の `Post`（`out` と出口の制約）。`ret_sound` の後半を切り出した |
| `kept_eq` | `keptOk S` と `Holds S` から、保存レジスタが入口の値に等しい。仮定を `retOk` から `keptOk` に変えた |
| `instOf_slots`（`RV32/Sound/Tail.lean`） | `callInst` はレジスタの型だけを読む。スロットを空にした型でも同じ代入になる |
| `tail_shape`、`tail_exec` | `tailOk` が受理する命令は `jal x0` か `jalr x0` で、実行は `pc` を飛び先にするだけ |
| `tail_sound` | 本体。1 ステップの後、`VerifiedImg.call` で callee の `Meets` を使う |
| `point_sound`（`RV32/Sound/Main.lean`） | `tailOk` が `true` なら `tail_sound`、そうでなければ従来どおり |

`tail_sound` の流れ：`keptOk` から `ra` と `sp` は入口の値に等しい。したがって飛んだ後の状態は、callee の `Entry`（`ra` が callee の領域の外、`ra` が 2 バイト境界、`sp` が 16 バイト境界）を満たす。callee の許可は、この関数の許可の中に入れ子になる（`nest_call`、callee のスタック領域は入口の sp から `g.stack` バイト下まで）。callee が戻った状態では `pc` が入口の `ra`、保存レジスタが飛ぶ前の値（＝入口の値）、callee の出口の制約が成り立つ。`afterCall_holds` でスロットのない型が成り立ち、`exit_sound` でこの関数の `Post` が成り立つ。これは `Spec.Done` そのものである。公理は標準の 3 つで、`sorry`、`admit`、新しい `axiom`、`native_decide` はない（grep は 4 件のまま）。

## 循環と `callees = []`

- 循環：末尾呼び出しの飛び先は呼び出しと同じ表に入る。`Prog.ok` は表の各項が「リストで後ろにある関数」であることを求めるので、表をたどる循環は書けない。Rust では `call_targets` が末尾呼び出しの飛び先も返すので、集合の呼び出しグラフ（`callee_first_order`）に入り、循環は `[call]`（"the functions call each other in a cycle"）で拒否する。関数が自分の入口へ `jal x0` で飛ぶものは、関数の中への後ろ向きの辺で、末尾呼び出しではない（ループの `inv` が要る）。`TypedTests/RV32Tail.lean` に、飛び先を呼び出し元より前に置いた集合と、callee の表が呼び出し元を指す集合が `Prog.ok = false` になる例を置いた。
- `callees = []`：単独の関数の経路（`n == 1` かつ仮定なし。`lean::module`、`Fn.check_sound` の `hnc : f.callees = []`）では表が空である。`tailOk` は表を引くので、空の表では末尾呼び出しは受理されない。Rust の `call_targets` は末尾呼び出しの飛び先を表に入れるので、末尾呼び出しを持つ関数は単独では `[call]` で拒否され（集合の外）、集合のモジュールを通る。`TypedTests/RV32Tail.lean` に、空の表で `tailOk = false` になる例を置いた。

## Rust

- `crates/nocompiler-typed/src/rv32/check.rs`：`tail_ok` が `Fn.tailOk` と同じ順で確かめる。`tail_shaped`（`jal x0` で飛び先が関数の外、`ret` でない `jalr x0`）の点では、`rule_at` は `tail_ok` だけを見る。`ret_ok` は `kept_ok` と `exit_ok` に分けた。拒否はすべて `[call]` で、文面は "a tail call (a jump without link out of the function): " で始まる。フレームが残っていれば "the frame must be torn down first"、出口が導けなければ "this function's exit must follow from the callee's" を足す。
- Rust は Lean より狭い。終わらない callee（出口の制約が偽）への末尾呼び出しは、呼び出しと同じく拒否する（U9 の決定）。Lean はこれを受理する（callee の `Meets` が `Done` に着かないだけ）。
- `crates/nocompiler-typed/src/rv32/mod.rs`：`call_targets` が、関数の外への `jal x0` と、`auipc` の定数を通る `jalr x0` の飛び先も返す。これで末尾呼び出しの飛び先が、集合の呼び出しグラフ、循環の検査、callee の表に入る。
- `crates/nocompiler-typed/src/rv32/infer.rs`：変更なし。末尾呼び出しの点には後続がない（関数の外への `Jump` の後続は誤りで無視され、`jalr x0` の効果は `Reject`）。
- `crates/nocompiler-rel/src/kernel.rs`：Lean の実行の判定を、`error` を含む行ではなく `error:` の診断で行うようにした（別のコミット）。`esp_efuse_check_errors` の集合で、公理の報告の行（`'RV32Prove.set_esp_efuse_check_errors.proved' depends on axioms: ...`）が関数名の `error` に当たり、証明できた実行が `lean-error` になっていた。U12 より前からの不具合である。

## テスト

- `lean/TypedTests/RV32Tail.lean`（新規、`lake env lean` で 3.6 s）：`flash_init_state`（`0x40800554`、IRAM）の実際の parcel と、その 2 つの callee の手書きの記録。閉じた集合の `Prog.ok` と `Meets`（公理は標準の 3 つ）。`tailOk = false` の例：表にない飛び先（表から消したもの、空の表）、sp が戻っていない、`ra` を落とした・別の値、`s0` が別の値、callee の `stack 32`、callee の出口 `r ≤ 2` に対しこの関数が `r ≤ 1`、ROM の飛び先、値の分からないレジスタの `jalr x0`、`jal ra`。定数のレジスタの `jalr x0` は `true`。循環 2 つが `Prog.ok = false`。
- `rv32_check`：7 件追加（47 件）。3 つの集合の受理と、表に飛び先が入ること。単独の `xPortCheckValidTCBMem` が `+0x0` の `[call]` で、飛び先の名前と `--function` を示すこと。出口の不一致、callee の `stack 16`、ROM（`multi_heap_aligned_alloc_offs` の `auipc t1` + `jalr x0` が `0x40000498` へ飛ぶもの）、フレームを畳む前（`addi sp, sp, 16` を `c.nop` に）、`ra` を戻す前（`lw ra` を `c.nop` に）、値の分からないレジスタ（`jal x0` を `jalr x0, 0(a1)` に）。
- `rv32_lean`：`lean_decides_tail_calls`（新規、1 つの Lean ファイル、手元 6.6 s）。受理する 3 つの集合は Lean も証明し（公理は標準の 3 つ）、Rust が拒否する 5 つの変種（出口、スタック、フレーム、`ra`、レジスタ）は Lean の `Prog.ok` も拒否する。
- `crates/nocompiler-cli/tests/rv32.rs`：`safe_prove_proves_the_surveyed_firmware_functions` の 2 つの集合に U12 の 8 関数を足した（集合は 3 つのまま。Lean の実行の回数は増えない）。手元の温まった実行で、U11 の 6 関数の集合（3.2 s）は 11 関数で 4.0〜4.1 s、`__esp_sys_init_fn_init_libc_stdio` の集合は 5 関数で 2.3 s。`safe_prove_assuming_a_callee_says_proved_assuming` に、仮定した callee への末尾呼び出し（`esp_efuse_check_errors`、`proved_assuming`）を足した。`safe_check_refuses_a_tail_call_outside_the_set`（新規）：単独の `xPortCheckValidTCBMem` は `safe check` と `safe prove` の両方で `[call]`（終了コード 1、Lean は走らない）、飛び先を足すと 3 関数とも `checked`。

## 実際の関数

`tests/rv32/fixtures/` に `.ann` を置き、`safe prove`（手元、macOS arm64）で `proved`（公理は標準の 3 つ）。時間は温まった状態の 1 回で、集合の全関数に同じ時間が付く。最初の冷えた実行は 12.1 s だった。`lake env lean` に直接かけると、冷えた実行は 9.7 s（CPU 18%）、続けると 1.5 s だった。差は `import Lean` の読み込みの待ちで、集合の大きさとは関係がない。

| 集合 | 形 | 主張 | 時間 |
| --- | --- | --- | --- |
| `esp_efuse_check_errors` → `esp_efuse_utility_check_errors` | `c.j` で隣の関数へ。callee は `a0 := 0; ret` | 結果は 0 | 1.6〜1.8 s |
| `xPortCheckValidTCBMem`、`xPortcheckValidStackMem` → `xPortCheckValidListMem` → `esp_ptr_byte_accessible` | `c.j` の後、`auipc t1` + `jalr x0` で IRAM の関数へ（2 段の末尾呼び出し） | 結果は 0 か 1 | 2.0 s |
| `flash_init_state` → `spi_flash_init_chip_state`、`mspi_timing_flash_tuning` | フレームを作って `c.jal`、`ra` を戻して sp を上げ、`jal x0` | 安全のみ（`stack 16`） | 1.8 s |

`esp_efuse_check_errors` を `--assume esp_efuse_utility_check_errors=...` で証明すると `proved_assuming`（2.7 s）。

## 到達範囲の変化

`scripts/rv32/coverage.py` の模型で、ELF の関数への末尾呼び出し（`TAIL:direct`）を阻害要因から外し、飛び先を callee に加えた。末尾呼び出しの点で sp が入口の sp でなければ `FRAME:inconsistent` とする（`ret` と同じ）。`TAIL` に残るのは ROM と、関数の先頭でない番地への末尾呼び出しである。

| 項目 | U11 の後 | U12 の後 |
| --- | --- | --- |
| 受理されうる関数（閉じた呼び出し集合） | 109 | **115** |
| `TAIL` を持つ関数（最初の阻害要因 / いずれか） | 170 / 201 | 12 / 20 |
| 自己検査 | 通る（11 関数） | 通る（`proved` の 20 関数が候補） |

増えた 6 関数のうち 5 つ（`esp_efuse_check_errors`、`xPortCheckValidTCBMem`、`xPortcheckValidStackMem`、`xPortCheckValidListMem`、`flash_init_state`）は上の表のとおり `proved` にした。残る `vTaskGetSnapshot` は証明できていない。共有のエピローグ（`0x40804c9c`）へ後ろ向きの `j` で戻るので、そこにループの `inv`（`decreases` つき）が要る。`inv` の頭は前向きの辺から `a1` と `a5` を引き継ぐが、後ろ向きの辺の元（呼び出しの後の `join`）ではこの 2 つに型がない（呼び出しで消える）。`join` で `a1: int` と書くと、今度は呼び出しの後の辺で `a1` に型がない。模型はこの形を見ていないので、`vTaskGetSnapshot` は模型の誤りの側である。

`TAIL` が外れた 158 関数のほとんどは、ほかの阻害要因か、飛び先の阻害要因を持つ。自分の阻害要因が `CALLEE` だけの関数は 58 から 158 に増えた。U12 の後に 1 つ足すと増える数（受理されうる 115 から）は [`coverage.md`](coverage.md) の「U12 の後」にある。

## 残ること

- 終わらない callee への末尾呼び出し（Rust が拒否、Lean は受理）。U9 の決定に合わせて拒否のままにした。
- 呼び出し元のフレームを残したままの末尾呼び出し（スタックの引数を渡すものなど）は扱わない。`keptOk` が sp を入口の値に固定する。
- 仮定した callee（`--assume`）は発見法（screen）を通る必要があり、screen は callee 自身の末尾呼び出しを拒否する。仮定した callee が末尾呼び出しをするものは `--function` で集合に入れる。
- `vTaskGetSnapshot` の形（呼び出しの後、後ろ向きのジャンプで共有のエピローグへ）は、`inv` の頭が引き継ぐレジスタを捨てる手段がないので受理できない。注釈で頭のレジスタを `any word` にできれば足りる見込みだが、試していない。
- CI での確認はまだしていない（push は操作者が行う）。

## 詰まったところ

なし。`tail_sound` の組み立てで 3 か所の型の照合が自動で通らなかった（`spOk_same` の `Perm.stk`、`nest_call` の `sf` が別の項として推論されたこと、`callInst` がスロットを変えた型と定義上一致しないこと）。それぞれ型の明示、名前つき引数、補題 `instOf_slots` で解いた。
