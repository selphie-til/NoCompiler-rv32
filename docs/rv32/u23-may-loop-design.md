# U23 の設計案：終わらないかもしれないループ

2026-12-09 時点。対象はブランチ `feat/rv32-esp32c61` の `e4596fdb`。これは設計案で、コードは変更していない。推奨案は RV32 の信頼の根拠（`RV32/Spec.lean` と `RV32/Sem.lean` の結果の定義、`docs/isa/trust.md`）に定義を足す。定理が何を述べるかが変わるので、実装は人間の決定の後に始める（`AGENTS.md` の「解釈、範囲の拡大、破壊的変更は、選択肢と推奨案を示して人間の決定を待つ」）。推奨の答えでは、共有の `Typed`、`.ann` の構文、`Step`、`Machine` は変えない。今の `proved` と `proved_may_stop` の定理の文面と意味も変えない。

数え方は 3 通りあり、本文では出所を書き分ける。

- 模型：`scripts/rv32/coverage.py`（`e4596fdb`、`--rom tests/rv32/fixtures/esp32c61_rev100_rom.elf --no-build`、既定の `--rules strict` と `--n1-branches all`）。模型をモジュールとして読み込む作業用のスクリプトで、阻害要因の族を取り除いた閉包（`closure`）を取り、増えた関数と、ループの族を持つ関数から呼び出し元へ「終わらないかもしれない」が広がる範囲を数えた。スクリプトはコミットしていない。模型の数は上限である。
- 測定：`target/release/nocompiler safe check`（U22 の後のビルド）を作業用の `.ann` で走らせた結果と、`safe prove --log-dir` が書き出したモジュールを `lake env lean` で検査した時間。`.ann` とモジュールはコミットしていない。
- 逆アセンブル：`nocompiler safe disasm` の出力とシンボル表（`tests/rv32/fixtures/esp32c61.txt`）から読んだこと。検査器を走らせていないものは「推定」と書く。

## 目的

人間は、U22 の次に広げる規則として「終わらないかもしれない関数の結果」を選んだ（`AGENTS.md` の 2026-12-09「U22 の後に広げる規則」）。[`coverage.md`](coverage.md) の「U22 の後」では、既知の規則の族の外で止まる 369 関数の多くが、リストをたどるループ（`LOOP:list`）、定数の番地の語を待つループ（`LOOP:poll`、`LOOP:poll-loaded`）、CSR を読むループ（`LOOP:counter`）に着く。どれも、検査器が測度を示せないので後ろ向きの辺を拒否する（`[rank]`）。

今の `Meets` と `MeetsStop` は total で、どの実行も終わることを述べる。待つループは、周辺レジスタ、大域、CSR の値が各ステップの後に任意なので、モデルの中では終わらない実行を持つ。U20 の `proved_may_stop` と同じように、今の定理の横に新しい定義を足し、「どの実行も、有限の途中まで含めて安全で、戻るなら契約を満たす」という部分正当性の結果を出せるようにする。この文書は、その定義の形、検査器の規則、報告、対象のループ、Lean のカーネルの時間を問いごとに比べ、推奨案、作業単位、人間が決めることを示す。

## 要点

調べて分かったことのうち、設計の前提を変えるものを先に書く。

1. **今すぐの増分は +7、`mcycle` の読み出しを許せば +14 である（模型）。** 288 から `LOOP:poll` を取り除くと +5、`LOOP:poll-loaded` も取り除くと +7。`LOOP:list` と `LOOP:counter` は単独では 0。`LOOP:counter` は CSR の表に `mcycle` の読み出しを足すと +6（ROM の `ets_delay_us` の呼び出し元）で、両方で +14 になる。`--rom` なしでは 273 から +3。
2. **リストのループは、測度を外しても今は 1 つも増えない（模型と測定）。** `LOOP:list` を持つ 17 関数はすべて、ほかにメモリの阻害要因（`MEM:loaded-ptr-global` が 14、`MEM:loaded-ptr-other`、`MEM:unknown-base` など）を持つ。`vListInsert` は、リストの頭から読んだポインタを通すロード（`+0xe` の `lw a4, 4(a5)`）で推論が止まる（`safe check`、測定）。リストの項目のメモリを型で述べる規則（ヒープかリストの能力）が先に要る。
3. **待つループの対象は、測度のほかに止まる理由を持たない（測定）。** `vPortYield`（7 関数の閉じた集合）、`rtc_clk_cpu_freq_to_xtal`（ROM の `ets_update_cpu_frequency` と）、`spi_flash_hal_poll_cmd_done` を、ループの頭に `inv ... decreases 0` を書いた `.ann` で検査すると、どれも拒否の理由は後ろ向きの辺の `[rank]` だけだった。
4. **後の規則と組むと増分は大きい（模型、上限）。** 貪欲な順序の族をすべて取り除いた 482 に、4 つのループの族を足すと 557（+75）、さらに ROM の `RULE:jal-link` を足すと 649（+92）になる。`RULE:jal-link` は単独では 0 だが、貪欲な順序の上では +46 である。U23 の値は今の増分より、後の規則の前提になることにある。
5. **部分正当性は呼び出し元へ広がり、今の結果はどれも変わらない（模型）。** 終わらないかもしれない callee を呼ぶ関数は、それ自身も終わらないかもしれない。広がりを数えると、今の 288 のうち部分正当性になる関数は 0。U23 で増える 7（14）はすべて部分正当性の結果になる。上限の 649 では 121 が部分正当性、528 が total（`proved`、`proved_may_stop`）である。貪欲な順序の上で U23 が足す 75 は、すべて部分正当性である。
6. **前例があり、共有の `Typed` を変えずに写せる（ソース）。** RV64 は `VerifiedImgP` と `Typed.MeetsP`（`Typed/SemPartial.lean`）、AArch64 は `MeetsFP` を持ち、どちらも `Core.ExecP`（`Core/Reach.lean`、各 `n` について `n` 歩までの途中が安全）で述べる。`Typed.Sig` には `isPartial` の欄がすでにあり、`.ann` の構文解析器は `partial` と `decreases` のない `inv` を読む。RV32 は今 `partial` を「outside the profile」と拒否する（`check.rs`）。生成するモジュールはすでに `isPartial := false` を印字している。
7. **部分正当性の結果は、戻らない関数について空虚になりうる（定義から）。** `ExecP` は、どの入口からも戻らない関数について、事後条件が何であっても成り立つ。`pre_sat` はこれを除かない。Rust の発見法で戻りの経路を求めるか、`ensures false` を求める（質問 5）。
8. **集合のカーネルの判定を関数ごとに分けると速くなった（測定）。** 11 関数の閉じた集合のモジュールで、`Prog.ok` を 1 回の `decide +kernel` にすると 33.5 秒、最大常駐 2.75GB、関数ごとの `fn_i.check` に分けて結ぶと 13.2 秒、1.7GB だった。公理の報告は同じ。ただし 1 回ずつの測定で、ほかのアプリでメモリが不足した状態（圧縮 3.6GB）のものなので、差の一部はページングである。ただし、分けると今のすべての集合のモジュールの文面（`chk` の証明）が変わり、「モジュールが同じ」という U20 以来の確かめ方と衝突する（質問 10）。
9. **ROM の `RULE:jal-link` は U23 と別の単位にする（模型）。** 単独の増分は今 0、ROM の 422 関数が持つ。ループとは関係のない呼び出しの規則（`jal t0` で呼ぶレジスタ退避の共通処理）である（質問 9）。

## 現状

### ループの今の扱い

| 層 | 今の扱い | 場所 |
| --- | --- | --- |
| 結果の定義（信頼の根拠） | `VerifiedImg` と `VerifiedImgStop` は `Exec`（`Core.Reach` による。帰納的なので、どの実行も有限で終わる）で述べる。「a run either returns or never leaves `D`; the latter is excluded by `Reach`」 | `RV32/Spec.lean` |
| 意味 | `Meets`、`MeetsStop` | `RV32/Sem.lean` |
| 部分正当性の道具 | `Core.ReachP`、`Core.ExecP`、`ReachP.cycle`（測度のない不変条件の規則）、`ReachP.of_reach`、`bind`、`lift` は共有部分にある。RV32 は使っていない | `Core/Reach.lean` |
| 検査器 | 後ろ向きの辺は、ループの頭への辺で測度が非負かつ減るか（`edgeOk0`）、U16 の戻り処理の地点の集合に入るものだけ。健全性は `Core.Reach.wf` と `Core.Rank` | `RV32/Check.lean`、`RV32/Sound/Main.lean` |
| `partial` | 構文解析器は読む。Rust は署名の `partial` を拒否し（「`partial` is outside the profile」）、`partial` の callee の呼び出しも拒否する。Lean の `calleeSigOk` も `partial` の callee を拒否する | `rv32/check.rs`、`RV32/Check.lean` |
| `inv` | Rust は `decreases` のない `inv` を拒否する（「a loop head needs `decreases EXPR`」） | `rv32/infer.rs` |
| `--assume` の発見法 | `ret` に着けない点、ループの中の定数の番地のロード、ループの中の CSR の読み出しを拒否する（終わらない実行を持つ callee は total の契約を偽にするため） | `rv32::assume::screen` |
| 模型 | `LOOP:poll`、`LOOP:poll-loaded`、`LOOP:list`、`LOOP:counter`、`LOOP:kept` を名指す。それ以外のループは測度が見つかると仮定する | `scripts/rv32/coverage.py` |

### RV64 と AArch64 の前例

- RV64：`partial` の署名の関数は `Typed.MeetsP`（`VerifiedImgP`：`ExecP` で `Done`）を述べる。`partial` でない関数は `partial` の callee を呼べない（`Typed/Check.lean` の `structOk` の最後の条件）。健全性の証明は `Typed/Sound/Runner.lean`（114 行）の `Runner` で total と部分正当性の各規則の証明を共有する。`safe prove` が出すのは葉の関数だけで、`partial` の関数と total の関数を混ぜた集合は出さない（`docs/typed/checkers.md` の「RV64 partial proofs」）。
- AArch64：`MeetsFP`。健全性は点の補題を `pointP_sound` として複写し（約 130 行）、`Core.ReachP.cycle` で結ぶ（`A64/Sound/Main.lean` の `Fn.check_soundP`）。`partial` の関数のループは測度を要らない。

どちらも `Core.ExecP` の上に立つので、RV32 も同じ道具で書ける。

## 実際のループ

### 族ごとの増分（模型、`--rom`、288 から）

| 取り除く阻害要因 | 候補 | 増分 |
| --- | --- | --- |
| `LOOP:poll` | 293 | +5 |
| `LOOP:poll`、`LOOP:poll-loaded` | 295 | +7 |
| `LOOP:list` | 288 | 0 |
| `LOOP:counter` | 288 | 0 |
| `LOOP:counter`、`CSR:mcycle` | 294 | +6 |
| 4 つのループの族 | 295 | +7 |
| 4 つのループの族、`CSR:mcycle` | 302 | +14 |
| 上に `LOOP:kept` | 302 | +14（増えない） |
| `RULE:jal-link` | 288 | 0 |
| 4 つのループの族、`CSR:mcycle`、`RULE:jal-link` | 302 | +14 |

`--rom` なしでは 273 から、4 つのループの族で 276（+3：`spi_flash_hal_poll_cmd_done`、`spi_flash_hal_gpspi_poll_cmd_done`、`vPortYield`）。ROM の関数の候補は 613 から 624（4 つのループの族）、626（`mcycle` も）になる。

ループの族を持つファームウェアの関数（自分の阻害要因として）は、`LOOP:poll` 9、`LOOP:poll-loaded` 4、`LOOP:list` 17、`LOOP:counter` 0（ROM の `ets_delay_us` だけが持つ）である。そのうちほかの阻害要因を持たないのは、`LOOP:poll` の 5（`rtc_clk_cal`、`rtc_clk_cpu_freq_to_pll_160_mhz`、`rtc_clk_cpu_freq_to_rc_fast`、`rtc_clk_cpu_freq_to_xtal`、`vPortYield`）と `LOOP:poll-loaded` の 2 で、`LOOP:list` には 1 つもない。`rtc_clk_cal` は callee の ROM の `__udivdi3` で止まる。模型での理由は `__udivdi3` の `MEM:unknown-base`、検査器での理由は U17 の記録にある可変シフトの `srl` の型である（[`u17-rom-design.md`](u17-rom-design.md) の「U17 のまとめ」）。

### 後の規則と組んだとき（模型、上限）

「上に」の行は、557、649、654 の行を除き、それぞれ 482 に単独で足した数である。557、649、654 は上の行に積み上げた数で、[`coverage.md`](coverage.md) の累計（`LOOP:list` で 493、待つループも足して 536、`LOOP:counter` と `RULE:jal-link` も足して 649）とは足す順序が違う。

| 足すもの | 候補 |
| --- | --- |
| 貪欲な順序の族すべて（[`coverage.md`](coverage.md) の「U22 の後」） | 482 |
| 上に `LOOP:list` | 493 |
| 上に `LOOP:poll`、`LOOP:poll-loaded` | 508 |
| 上に `LOOP:counter` | 500 |
| 上に `RULE:jal-link` | 528 |
| 上に 4 つのループの族 | 557 |
| 上に 4 つのループの族と `RULE:jal-link` | 649 |
| 上に 4 つのループの族、`RULE:jal-link`、再帰（`CALL:recursive`） | 654 |

`CSR:mcycle` は貪欲な順序の族（`CSR:*`）に含まれる。

### 増える関数（模型、`--rom`、4 つのループの族と `CSR:mcycle`）

| 関数 | 番地、大きさ | 自分のループ | callee |
| --- | --- | --- | --- |
| `spi_flash_hal_poll_cmd_done` | `0x408024d2`、8 | `LOOP:poll-loaded`（`host->spi + 0` を待つ） | なし |
| `spi_flash_hal_gpspi_poll_cmd_done` | `0x40801fa0`、14 | `LOOP:poll-loaded` | なし |
| `rtc_clk_cpu_freq_to_xtal` | `0x40800cfe`、108 | `LOOP:poll`（`0x60096120` のビット 0） | ROM の `ets_update_cpu_frequency`（末尾呼び出し、total） |
| `rtc_clk_cpu_freq_to_rc_fast` | `0x4080353c`、94 | `LOOP:poll` | 同上 |
| `vPortYield` | `0x40804808`、60 | `LOOP:poll`（`port_xSchedulerRunning`、`port_uxCriticalNesting`、INTPRI の `+0x90`） | `esp_crosscore_int_send_yield`（`proved_may_stop`）、`vPortYieldFromISR`（末尾呼び出し、`proved`） |
| `rtc_clk_cpu_set_to_default_config` | `0x40800d96`、28 | なし | `rtc_clk_cpu_freq_to_xtal`（部分正当性） |
| `rtc_clk_cpu_freq_set_xtal` | `0x40803a74`、16 | なし | `rtc_clk_cpu_set_to_default_config`（部分正当性） |
| `rtc_clk_cpu_freq_to_pll_160_mhz` | `0x4080359a`、184 | `LOOP:poll` | `pvt_auto_dbias_init`、`pvt_func_enable`（`mcycle` が要る） |
| `pvt_auto_dbias_init`、`pvt_func_enable`、`rtc_clk_8m_enable`、`rtc_clk_fast_src_set`、`rtc_dig_clk8m_enable`、`rtc_dig_clk8m_disable` | | なし | ROM の `ets_delay_us`（`LOOP:counter`、`mcycle` が要る） |

ROM で増えるのは、`ets_delay_us`、`ets_efuse_read`、`ets_sha_enable`、`phy_pwdet_wait_idle`、`phy_wait_freq_set_busy`、`uart_hal_init_reset`、`usb_serial_device_rx_one_char_block` と、その表の項である（模型）。

### 検査器での確かめ（`safe check`、測定）

| 対象 | `.ann` | 結果 |
| --- | --- | --- |
| `vPortYield` と `vPortYieldFromISR`、`esp_crosscore_int_send_yield`、`esp_crosscore_int_send`、`vPortEnterCritical`、`vPortExitCritical`、`vPortClearInterruptMaskFromISR` | `global` 6 行、`stack 64`、`+0x26` に `inv [] a5: int(0x600C5090) decreases 0`、`+0x36` に `join` | `vPortYield` だけが `[rank] the backward edge does not lower the measure 0 of the loop at offset 0x26`。ほかの 6 関数は `checked` |
| `rtc_clk_cpu_freq_to_xtal` と ROM の `ets_update_cpu_frequency`（`--rom`） | `in a0, a1`、`global s_ticks_per_us rw`、`stack 32`、`+0x58` に `inv` | `[rank]` だけ。callee は `checked` |
| `spi_flash_hal_poll_cmd_done` | `borrow p ↦ bytes[8] ro {4: int(0x60003000)}`、`+0x2` に `inv` | `[rank]` だけ |
| ROM の `ets_delay_us`（`--function rom:ets_delay_us`） | `global s_ticks_per_us ro`、`+0x10` に `inv`、`+0x4` に `join` | `csrrs a4, mcycle` の次の命令に入る辺がない（`[annotation]`）。`mcycle` が `csrRead` にないので、推論がその命令で止まる |
| `vListInsert` | 2 つの `rw` の借用、ループの頭に `inv` | `+0x10` に入る辺がない（`[annotation]`）。`+0xe` の `lw a4, 4(a5)`（`a5` はリストの頭から読んだポインタ）で推論が止まる |

`vPortYield` のループ（逆アセンブル）は、`esp_crosscore_int_send_yield(0)` で自分に CPU 間割り込みを起こした後、`port_xSchedulerRunning ≠ 0`、`port_uxCriticalNesting = 0`、INTPRI の `CPU_INTR_FROM_CPU_0`（`0x600C5090`）≠ 0 のあいだ回る。割り込みのハンドラ `esp_crosscore_isr` がその語を 0 にして初めて抜ける（IO-4）。

### 部分正当性の広がり（模型）

ループの族を自分で持つ関数を根にし、受理される関数の中で呼び出し元へ閉包を取った。

| 閉包 | 受理されうる | 部分正当性 | total（`proved`、`proved_may_stop`） |
| --- | --- | --- | --- |
| 今（U22 の後） | 288 | 0 | 288 |
| 4 つのループの族 | 295 | 7 | 288 |
| 上に `CSR:mcycle` | 302 | 14 | 288 |
| 貪欲な順序の族 | 482 | 0 | 482 |
| 上に 4 つのループの族 | 557 | 75 | 482 |
| 上に `RULE:jal-link` | 649 | 121 | 528 |

今 total の関数で部分正当性に変わるものはない（どの閉包でも、今の 288 のうち 0）。`vPortYield` に着く関数は 153 あり（[`coverage.md`](coverage.md)）、後の規則でそれらが受理されると、すべて部分正当性になる。

## 終わらない実行は実機で何を意味するか

部分正当性の定理は、有限の途中までの振る舞いを述べる。分けて考えることが 3 つある。

1. どの途中までも安全であること（権限の中だけを触る、詰まらない、sp の規則を守る）と、戻ったときの契約。定理が述べる。
2. 終わること。定理は述べない。待つループは、モデルの中では任意の値を読み続ける実行を持つ。
3. 実機で終わらなかったときに何が起きるか。定理の外である。ESP-IDF の既定では、タスクのウォッチドッグか割り込みのウォッチドッグがパニックを起こし、チップはリセットされる（推定。`esp_task_wdt` と `CONFIG_ESP_INT_WDT` の既定から。フィクスチャの設定は確かめていない）。

今の仮定との関係（`docs/isa/trust.md` を読んだ）：

- 割り込みの仮定（ハンドラは現在の sp より下と関数が権限を持たないメモリにだけ書き、レジスタを戻す）、`rw` の借用の排他性、LEND-1、FIELD-1 は、関数が走るあいだ成り立つことを求める。終わらない実行では、その期間が限りなく長くなる。仮定の文面は「during the call」なので意味は変わらないが、`trust.md` にそれを明記する。
- IO-3（書き込みがチップを止めない）と IO-4（CPU 間割り込みのハンドラは戻る）は、「`Meets` は関数が戻ると言うので、外れると実機で戻らない実行がある」という形で書かれている。部分正当性の結果は戻ることを述べないので、IO-3 と IO-4 が外れても定理は偽にならない。ハンドラが戻らなければ、関数の実行は有限の途中で切れ、その途中は定理が覆う。部分正当性の結果では、IO-3 と IO-4 は要らない（`trust.md` の文面からの推論で、`HwStep` の定義の上で確かめてはいない）。ただし IO-3 はコアを眠らせる書き込みも含む。眠った後にコアが再開する場合、問われるのは実行が終わるかではなく状態が保たれるかで、この推論はその場合を覆わない。
- ウォッチドッグのリセットとパニックも同じで、実行が途中で切れるだけである。
- 出力と台帳に並べるループの番地は、信頼しない記録（`decreases` のない `inv`）から取る。定理は、終わらないのがそのループだけだとは述べない（質問 1 の (m2) を採らない限り）。

## 選択肢

### 質問 1：定理の形

#### (m1) 部分正当性の定義を 1 組、停止の列を引数にして足す（推奨）

```lean
-- RV32/Spec.lean
abbrev ExecP (c : Code) (P : Perm) (D : Dom) (Q : State → Prop) : State → Prop :=
  Core.ExecP (Step c P) (InD D) Q

/-- (unit U23) `VerifiedImgStop` without termination: from every entry state with the precondition,
    every prefix of every run is safe, and where a run leaves `D` it has returned as `Done` says or
    reached one of `stops`. A run may go on for ever. -/
def VerifiedImgP {α : Type} (c : Code) (D : Dom) (entry : Word) (sp : Spec α)
    (stops : List Word) : Prop :=
  ∀ a s, Entry D entry s → sp.pre a s → ExecP c (sp.perm a s) D (sp.DoneOrStop stops a s) s

-- RV32/Sem.lean
def MeetsP (c : Code) (D : Dom) (entry : Word) (T : TokEnv) (σ : Typed.Sig)
    (stops : List Word) : Prop :=
  VerifiedImgP c D entry (Sig.spec σ T) stops
```

（形は案で、名前は実装時に決める。RV64 の `NoCompiler.VerifiedImgP` とは名前空間が違う。）

- `Spec.Done`、`Spec.DoneOrStop`、`Exec`、`VerifiedImg`、`VerifiedImgStop`、`Meets`、`MeetsStop` は変えない。部分正当性の関数だけが `MeetsP ... stops` を述べる。停止のない部分正当性の関数は `stops := []` を述べる（新しい結果なので、今の文面を保つ必要がない）。定義は total と部分正当性、停止の有無で 4 つに分けず、1 組にする。
- 証明する補題（信頼の根拠ではない）：`VerifiedImgStop → VerifiedImgP`（`Core.ReachP.of_reach`）、したがって `Meets → MeetsP []` と `MeetsStop S → MeetsP S`。`MeetsP` の停止の列の単調性。`VerifiedImgP.frame`、`hw`、`hwio`、`hwenv`（RV64 の `VerifiedImgP.hw` と同じ形：有限の `HwRun` で着いた生きた状態は進めて、その歩みは権限の中、終わった状態では `DoneOrStop`）。
- 定理が述べること：前提を満たす入口から、どの実行のどの途中までも、権限の中だけを触り、詰まらず、sp の規則を守る。`D` を出たときは、入口の `ra` に保持レジスタと事後条件つきで戻っているか、停止の番地にいる。終わるとは述べない。

#### (m2) (m1) に「終わらないのは名指したループの中だけ」を足す

信頼の根拠の定義に、ループの頭の番地の列 `heads` を足し、「`D` を出るか、`heads` のどれかの番地に着く」までの実行が有限であることを (m1) に足す。終わらない実行は `heads` を限りなく何度も通る、と読める。

- 定理は強くなる。`vPortYield` は「待つループでだけ止まりうる」と述べられる。
- 信頼の根拠に「着いた状態」の定義と `heads` の列が要り、callee の列を呼び出し元が持つ（停止の列と同じ）。検査器はループごとの印（質問 2 の (k2)）と、測度のあるループの順位の証明を部分正当性の関数でも保つことが要る。
- 見積もりは (m1) の 1.5〜2 倍（推定）。(m1) の後に段階的に入れられる（(m1) の定理は (m2) から導ける）。U23 では行わない。

#### (m3) `Exec` そのものを部分正当性にする

すべての定理が終了の主張を失う。今の `proved` を弱める。退ける。

#### (d) 拒否を続ける

増分は 0。

### 質問 2：検査器でどの後ろ向きの辺を測度なしにするか

#### (k1) 関数単位：`isPartial` の関数では、ループの頭への後ろ向きの辺に測度を求めない（推奨）

- `edgeOk0` の後ろ向きの辺の枝で、`f.sig.isPartial` なら測度の条件（`0 ≤ meas`、`meas θ < meas`）を外す。ループの構造（頭がループの区間の中、入れ子か離れている）はそのまま求める。RV64 と AArch64 と同じ。ループの測度の欄（共有の `Typed.CheckBase` の `Loop.meas`）は省けないので、`decreases` のない `inv` には Rust が `0` などの置き場の式を書き、部分正当性の健全性はそれを読まない。共有の `Typed` は変えない。
- `Fn` に欄を足さない。`isPartial` は共有の `Typed.Sig` にすでにあり、生成するモジュールは今も `isPartial := false` を印字する。部分正当性でない関数のモジュールは、文面が変わらない。
- total の健全性（`Fn.check_sound_stop_in` など）は `f.sig.isPartial = false` を仮定に足す。既定の引数 `(hp : f.sig.isPartial = false := by rfl)` にすれば、生成するモジュールの `meets` の行は同じ文面のまま。
- 部分正当性の健全性 `Fn.check_soundP`：点の補題を「1 歩進み、後続から戻りか別の点へ（どの途中までも）」の形で述べ、`Core.ReachP.cycle` で結ぶ（AArch64 の `pointP_sound` と同じ）。順位は使わない。
- (m1) の下では、部分正当性の関数の中の測度のあるループも Lean は測度を確かめない。定理はどちらにしても終了を述べないので、強さは (k2) と同じである。Rust は `decreases` のあるループの測度を今までどおり確かめるが、それは `checked` の水準の主張になる（報告に書く）。

#### (k2) ループ単位：`Fn.spins`（測度のないループの頭の列）

- `Fn` に `spins : List Nat := []`。後ろ向きの辺で行き先が `spins` にあれば測度を求めない。今の `Fn` の印字は `stops` と同じく空なら省くので、文面は変わらない。
- (m1) の下では、(k1) と同じ定理になる。(m2) を採るときに要る。
- 合成で callee の `spins` を呼び出し元が持つかは、(m2) を採るまで意味がない。

### 質問 3：部分正当性の指定の仕方

#### (o1) `.ann` に `partial` を書く（推奨）

- `#: partial fn NAME [...]`（`docs/typed/syntax.md` の `sig ::= ('unsafe' | 'extern' | 'partial')* 'fn' ...`）。共有の構文で、構文解析器は今も読む。
- `decreases` のない `inv` は `partial` の関数でだけ許す（RV64 と同じ）。`partial` でない関数に書くと、今と同じ「a loop head needs `decreases EXPR`」。
- `partial` の callee を呼ぶ関数（末尾呼び出しを含む）は、自分も `partial` でなければならない（RV64 の `structOk` の条件と同じ。Rust の拒否の文面は `partial` を足すよう案内する）。
- `.ann` を読めば、その関数が終わらないかもしれないことが分かる。台帳の結果と `.ann` が食い違わない。

#### (o2) 自動：`decreases` のない `inv` があるか、部分正当性の callee を呼べば、部分正当性にする

- U20 の停止の列と同じく、道具が決める。`.ann` に `partial` を書かない。
- 呼び出しの連鎖のどこか 1 つの `decreases` を省いただけで、上の関数がすべて黙って部分正当性になる。報告の状態の名前で分かるが、`.ann` からは分からない。

U20 で停止の列を自動にしたのは、停止の表が道具の定数で、利用者が書くものがなかったからである。部分正当性は、`.ann` を書く人が測度を省くことで生まれるので、(o1) の方が決定の出所が `.ann` に残る。

### 質問 4：対象のループ

#### (s1) `.ann` が `decreases` を省いたループすべて（推奨）

定理はどのループでも成り立つ。検査器はループの形を問わない。

#### (s2) 模型が分類した形（待つループ、リスト、CSR のループ）だけ

Rust が `coverage.py` と同じ発見法でループの形を確かめ、それ以外は拒否する。数えるだけの発見法を受理の条件にすることになり、正しい結果を拒否しうる。終わるのに測度を書けないループ（`LOOP:kept` のカウンタ）を部分正当性で逃げることは防げる。

#### (s3) 自動：Rust が測度を見つけられない辺すべて

推論が失敗した辺を黙って部分正当性にする。結果が知らないうちに弱くなる。退ける。

`LOOP:kept`（保存レジスタを進めるループ）は、測度の問題（`i >= 0 does not follow`）と型の問題（範囲のないポインタでのストア）を持つ。(s1) では、前者だけのループは `decreases` を省けば受理される。模型では今も貪欲な順序の上でも増分は 0 である（4 つのループの族に足しても 302 のまま）。

### 質問 5：戻らない関数で空虚になること

`ExecP` は、どの入口からも戻らない関数（`j .` で止まる、出口のないループ）について、事後条件が何であっても成り立つ。`pre_sat` は入口の状態があることしか示さない。

#### (v1) Rust の発見法で、生きた点からの戻りの経路を求める（推奨）

- `partial` の関数では、記録の生きた点のそれぞれから、制御の流れで `ret`、末尾呼び出し、停止の呼び出しのどれかに着けることを求める（`rv32::assume::screen` の「from every instruction reachable from the entry some `ret` is reachable」と同じ形）。待つループは出口の分岐を持つので通る。
- 署名が `ensures false` のときはこの条件を外す。終わらないことが目的の関数（FreeRTOS のタスクの本体 `while (1)`）は、`partial` と `ensures false` で「どの途中までも安全」だけを述べる。U20 の質問 7 と同じ考え方である。
- 発見法で、定理の外。経路があっても、値の上でそこを通らない実行はありうる。

#### (v2) 何もしない

結果は正しいが、戻らない関数の事後条件は空虚になる。報告に書くだけ。

#### (v3) Lean で求める

「戻る実行が 1 つはある」は、任意の値を読む状態の上では証人を作るのが難しい（周辺レジスタの値を選ぶ必要がある）。今は見積もれない。

### 質問 6：合成

推奨の答え（(m1)、(k1)、(o1)）での形を書く。

- 呼び出し：callee が total（`Meets`、`MeetsStop`）なら `ReachP.of_reach` で部分正当性にして続ける。callee が部分正当性（`MeetsP`）なら、呼び出し元も `partial` で、`ReachP` の呼び出しの補題（`Reach.bind`、`Reach.widen`、`VerifiedImg.call_widen`、`Reach.bindAt`、`VerifiedImgStop.call_widen`、`call_widenAt` の `ReachP` 版）で続ける。どれも `Reach` についての帰納法の証明で、`ReachP` の段数についての帰納法に写せる（`Typed/SemPartial.lean` の `ReachP.bind` が前例）。
- 末尾呼び出し：同じ。callee が部分正当性なら呼び出し元も部分正当性。
- 停止（U20）：`VerifiedImgP` は停止の列を引数に持つので、停止の列の合成（callee の列は呼び出し元の列に含まれる、`Prog.okAS`）はそのまま。
- 閉じた集合：`Prog.soundASStop` の部分正当性版 `Prog.soundASP`。各関数は自分の `isPartial` で `MeetsStop` か `MeetsP` を述べる。total の関数は部分正当性の callee を持たない（`calleeSigOk` の条件を「callee が `partial` なら呼び出し元も `partial`」に変える）ので、total の関数の証明は今と同じ。RV64 が出さない「total と部分正当性を混ぜた集合」を RV32 は出せる。
- `--assume`：仮定した callee の署名が `partial` なら、`hA` はその callee の `MeetsP` を述べ、呼び出し元も `partial` でなければならない。発見法は、`partial` の署名に限り、ループの中の定数の番地のロードと CSR の読み出しの拒否を外す（total の契約を偽にするという理由がなくなる）。生きた点から `ret` に着けることは (v1) と同じく求める。増分は数えていない（模型の発見法の写しを変えていない）。

### 質問 7：報告

#### (r1) 新しい状態 `proved_may_loop`、終了コード 0（推奨）

- 状態の優先順位は `proved_assuming` > `proved_may_loop` > `proved_may_stop` > `proved`。組み合わせの名前は作らない。停止とループは欄として並べる。
- 行：`vPortYield: proved_may_loop (loops vPortYield+0x26@0x4080482e; stops __assert_func@0x40804036; closed set of 7: ...; theorem ...; axioms ...; 12.3 s)`。`loops` は自分の記録の `decreases` のない `inv` の頭と、部分正当性の callee の名前（`may loop via rtc_clk_cpu_freq_to_xtal`）。
- `--out` の行と台帳は `result`／`status: proved_may_loop` と `loops`（`function`、`offset`、`address`）、`partial_callees`。仮定もあるときは `proved_assuming` のまま、`loops` を同じく並べる。
- `proved` と `proved_may_stop` は今までどおり「必ず終わる」を意味する。CI のテストの期待は黙って弱くならない。
- 終了コード 0 の理由：`.ann` に `partial` を書くことが、終了を主張しない結果を受け入れる意思表示になる（`proved_assuming` の 2026-12-04 の理由と同じ）。

#### (r2) 状態は `proved_may_stop` か `proved` のまま、`loops` の欄だけ足す

終了を述べない結果が `proved` と同じ名前になる。退ける。

#### (r3) 終了コードを 1 にする、または `--allow-loop` を要る

(o1) で `.ann` が `partial` を書いているので、二重の指定になる。

### 質問 8：`mcycle` の読み出し

`ets_delay_us`（ROM）は `mcycle`（`0xB00`）を読んで待つ。`csrRead` は `cycle`（`0xC00`）を含むが、`mcycle` を含まない（`RV32/Step.lean`）。U19 は、どの選択肢でも `ets_delay_us` の終了を示せないので `mcycle` を表に入れなかった（[`u19-zicsr-design.md`](u19-zicsr-design.md) の要点 6）。部分正当性ではその理由がなくなる。

- (c1) U23 で `csrRead` に `mcycle` の読み出しを足す（信頼の根拠の表の変更。仮定 CSR-2「表の CSR の読み出しに副作用はない」の対象が増える。`mcycle` は `cycle` の元で、読み出しの副作用はない：TRM のレジスタ 2.37、RISC-V 特権仕様の `norm:mcycle_op`、U19 の出典の表）。+7（`ets_delay_us` の 6 つの呼び出し元と `rtc_clk_cpu_freq_to_pll_160_mhz`、模型）。書き込みは今までどおり拒否する。
- (c2) U23 では足さない。+7 のまま。

推奨は (c1)。表の変更は 1 語で、読み出しの意味は `cycle` と同じく「各ステップの後に任意」である。ただし信頼の根拠の変更なので、人間の決定が要る。

### 質問 9：ROM の `RULE:jal-link`

`RULE:jal-link` は、ROM の関数が `jal t0` で呼ぶレジスタ退避の共通処理（`__riscv_save_N`、`__riscv_restore_N`）である。ループとは関係がない。

| | 増分（模型） |
| --- | --- |
| 今の状態から単独 | 0 |
| 4 つのループの族と `mcycle` の上 | 0 |
| 貪欲な順序の族の上 | +46（482 から 528） |
| 貪欲な順序の族と 4 つのループの族の上 | +92（557 から 649） |
| 持つ関数 | ROM の 422（ファームウェアは 0） |

- (j1) 別の単位にする（推奨）。今の増分が 0 で、規則の種類（`ra` 以外のリンクレジスタ、callee が呼び出し元のフレームに書く）が U23 と違う。増えるのは後の規則（大域を貸す、レジスタ越しの呼び出しなど）を足した後である。
- (j2) U23 に含める。今は何も増えない。

### 質問 10：Lean のカーネルの時間

#### 観察

- U22b：パラメータの番地を含む `.ann` の集合で、`fn_i.check code` を 1 つずつ `decide +kernel` にすると各 10 秒前後、2 つの定理に分けると合わせて 22 秒、`Prog.ok code [fn_2, fn_4]` を 1 回の判定にすると 60〜100 秒で終わらなかった（[`u22-callee-cap-design.md`](u22-callee-cap-design.md) の「U22b の完了」）。CLI のテストは 10 関数を 1 回で 61 秒、2 つの集合に分けて 18 秒と 19 秒だった（`crates/nocompiler-cli/tests/rv32.rs` のコメント）。
- 今回の測定（macOS arm64、RAM 8GB、ほかのアプリでメモリの圧縮が 3.6GB の状態）：`esp_crosscore_int_send_yield` の集合の 5 関数、`vPortYieldFromISR`、U21 の 5 関数からなる 11 関数の閉じた集合を `safe prove --log-dir` で書き出し、`lake env lean` で検査した。`theorem chk : Prog.ok code prog = true := by decide +kernel` のままで 33.5 秒（ユーザー 11.9 秒、システム 13.9 秒）、最大常駐 2.75GB。`chk` を `theorem chk_i : fn_i.check code = true := by decide +kernel`（11 個）と、`simp only [Prog.ok, Prog.okAS, prog, chk_0, …, Bool.true_and]` の後に残る結びの条件の `decide +kernel` に分けると、13.2 秒（ユーザー 10.7 秒、システム 0.6 秒）、1.7GB。`#print axioms proved` は同じ（`propext`、`Classical.choice`、`Quot.sound`）。システム時間の差は、メモリの不足によるページングと読める（推定）。
- この 11 関数は時間切れになる集合ではない。時間切れの例（U22b の TIMG1 のパラメータの集合）では試していない。
- `pmu_lp_system_init`（U22d で `safe prove --timeout 600` が時間切れ）は 1 関数のモジュールで（呼び出しは停止の 2 つだけ）、関数ごとに分けても変わらない。点ごとに分けた形（`structOk`、`fieldsOk`、`pointsOk`、入口の辺、150 個の `fn.instr code k`）は、メモリの不足で結果が出なかった（「分からないこと」）。

#### 選択肢

- (p0) 何もしない。U23 の対象の集合は小さい（`vPortYield` の集合で 7 関数。そこから `vPortYield` を除いた 6 関数の `safe prove` は 17.8 秒、測定）。大きい集合は CLI のテストと同じく、手で分けて走らせる。
- (p1) 集合のモジュールの `chk` を関数ごとの定理に分ける（`Prog.okAS` から `f.check c` を外した結びの条件 `Prog.linksAS` と、補題 `Prog.okAS_of`：各関数の `check` と結びの条件から `Prog.okAS`。補題は Lean のライブラリで 1 度証明する）。定理の文面（`meets_i`、`pre_sat_i`、`proved`）は変わらない。変わるのは、すべての集合のモジュールの `chk` の証明と定理の数で、`lean::audit` が固定する定理の列（`chk_0` … `chk_n`、`links`、`chk`）を直す。確かめ方は「モジュールが同じ」から「`proved` の文面が同じで、監査の列を直した」に変わる。
- (p2) 1 関数の `chk` を点ごとに分ける（`Fn.check` の各部分と `fn.instr code k`）。RV64 の `check` の分割（`docs/typed/checkers.md` の「Certificates」）と、`lean.rs` が拒否の診断に書く `example : fn.instr code k = false` が前例。時間が縮むかは確かめていない。
- 推奨：U23 では (p0)。(p1) は時間の改善を測ったので、U23 の後に別の単位として人間の判断を仰ぐ（今の集合のモジュールの文面がすべて変わるため）。(p2) は `pmu_lp_system_init` で時間が縮むと確かめてから提案する。

### 質問 11：証明の組み方

信頼の根拠の外の話だが、行数と既存の証明への影響が違う。

- (q1) AArch64 と同じく複写する：部分正当性の点の補題、呼び出しと末尾呼び出しの規則（`call_sound`、`tail_sound`）の `ReachP` 版を書く。今の点の補題（`point_sound` 約 130 行）、`call_sound`（約 200 行）、`tail_sound`（約 125 行）の写しで、ほかに `Call.lean`、`Nest.lean`、`Stop.lean` の `Reach` の補題 6 つと適合性の 3 族。既存の証明は `isPartial = false` の仮定を通すだけ変える（推奨）。
- (q2) RV64 と同じく `Runner` で共有する：点の補題と呼び出しの規則を `Runner`（total か段数つきか）について一般に述べ直す。複写はなくなるが、今の `point_sound`、`call_sound`、`tail_sound` の証明を書き直す。定理の文面は変わらない。

見積もり（U20、U22 の行数からの推定）：(q1) で Lean 700〜1100 行、Rust 400〜700 行。(q2) は Lean の新しい行が 300〜500 行少ないが、既存の約 450 行を書き直す。

## 推奨

(m1)、(k1)、(o1)、(s1)、(v1)、(r1) を推す。`mcycle` は (c1)、`RULE:jal-link` は (j1)、カーネルの時間は (p0)、証明は (q1)。

- 今の `proved` と `proved_may_stop` の定理の文面と意味を変えない。部分正当性の関数だけが新しい定義 `MeetsP` と自分の停止の列を述べ、状態の名前で区別される。
- 共有の `Typed` と `.ann` の構文は変えない。`partial` と `decreases` のない `inv` は共有の構文にすでにある。
- 定理は待つループの意味（いつ抜けるかは環境しだい）を、安全と、戻ったときの契約として述べる。新しい仮定は要らない。今の仮定が関数の走るあいだ成り立つことを、終わらない実行について明記する。IO-3 と IO-4 は部分正当性の結果には要らない見込みである（推論で、確かめていない。U23a の部分正当性の適合性の補題で確かめる）。
- 今の増分は +7（`mcycle` で +14）と小さいが、後の規則と組むと +75〜92 になる（模型）。
- (m2) は (m1) の上に後から足せる。

## 作業単位

各単位はコミットを小さく分け、CI を通してから次へ進む。

### U23a：信頼の根拠（検査器は変えない）

- `RV32/Spec.lean`：`ExecP`、`VerifiedImgP`。冒頭の注釈の「a run either returns or never leaves `D`; the latter is excluded by `Reach`」に、部分正当性の結果は後者を除かないことを足す。
- `RV32/Sem.lean`：`MeetsP`。
- 補題（新しいファイル `RV32/Partial.lean`、名前は案）：`VerifiedImgStop → VerifiedImgP`、`Meets → MeetsP []`、`MeetsStop → MeetsP`、停止の列の単調性、`VerifiedImgP.frame`、`hw`、`hwio`、`hwenv`。`ReachP` の呼び出しの補題（`Reach.bind`、`Reach.widen`、`call_widen`、`bindAt`、`call_widenAt`、`VerifiedImgStop.call_widen` の版）。
- `docs/isa/trust.md`：RV32 の表の「Result definitions」の行と、新しい節「Results that may not terminate (unit U23a)」に、定義、述べないこと（終了、終わらないのが記録のループだけであること）、今の仮定が関数の走るあいだ成り立つことの明記。IO-3 と IO-4 が要らないことは、部分正当性の `hw`、`hwio`、`hwenv` の補題で確かめられたときだけ書く（眠らせる書き込みは別に扱う）。
- 終わりの確認：`lake build` が通る。`grep -rnwE "sorry|admit|axiom|native_decide" lean --include='*.lean' --exclude-dir=.lake` が 4 件のまま。`NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32` で今の結果がすべて同じ状態のまま、生成するモジュールの文面が同じ。

### U23b：`partial` の関数と total の callee

- `RV32/Check.lean`：`edgeOk0` の後ろ向きの辺で、`f.sig.isPartial` なら測度を求めない。`Fn.check_soundP`（点の補題の部分正当性版と `Core.ReachP.cycle`）。total の健全性に `isPartial = false` の既定の引数。total の callee は `MeetsStop → MeetsP` で合成する。
- Rust（`rv32/check.rs`、`infer.rs`、`ann.rs`）：署名の `partial` を受け入れる。`decreases` のない `inv` は `partial` の関数でだけ許す。(v1) の到達性の発見法。
- `rv32/lean.rs`：`partial` の関数の `meets` と `proved` は `MeetsP ... stops`（停止がなければ `[]`）。監査の固定。CLI と台帳の `proved_may_loop`、`loops`。
- `TypedTests/RV32Partial.lean`（名前は案）：手書きの parcel 列で、待つループが `MeetsP` を満たすこと。負例：`partial` でない関数の測度のない辺、`partial` の関数でも権限の外へ書くループ、ループの構造の外への後ろ向きの辺が `check = false`。
- 対象：`spi_flash_hal_poll_cmd_done`、`spi_flash_hal_gpspi_poll_cmd_done`（葉）、`rtc_clk_cpu_freq_to_xtal`、`rtc_clk_cpu_freq_to_rc_fast`（ROM の `ets_update_cpu_frequency` への末尾呼び出し、`--rom`）、`vPortYield`（7 関数の閉じた集合。停止の列 `__assert_func`）。
- 終わりの確認：5 関数が `proved_may_loop` になり、集合のほかの関数は今の状態（`proved`、`proved_may_stop`）のまま。

### U23c：部分正当性の callee、`--assume`、`mcycle`（(c1) のとき）

- `ReachP` の呼び出しと末尾呼び出しの規則、`Prog.soundASP`。`calleeSigOk` を「callee が `partial` なら呼び出し元も `partial`」に変える。
- `rv32::assume::screen`：`partial` の署名に限り、ループの中の定数の番地のロードと CSR の読み出しを通す。
- (c1) のとき：`RV32/Step.lean` の `csrRead` に `0xB00`。`check-decode.py` と `trust.md` の CSR の表。
- 対象：`rtc_clk_cpu_set_to_default_config`、`rtc_clk_cpu_freq_set_xtal`。(c1) のとき ROM の `ets_delay_us` と、`pvt_auto_dbias_init`、`pvt_func_enable`、`rtc_clk_8m_enable`、`rtc_clk_fast_src_set`、`rtc_dig_clk8m_enable`、`rtc_dig_clk8m_disable`、`rtc_clk_cpu_freq_to_pll_160_mhz`。
- 終わりの確認：上の関数が `proved_may_loop`。`partial` の callee を呼ぶ `partial` でない関数が拒否される。

### U23d：模型と文書

- `coverage.py`：`decreases` のない `inv` で受理できるループ（4 つの族）を阻害要因から外し、部分正当性の関数を別に数える（自分のループと、部分正当性の callee からの広がり）。`--assume` の発見法の模型も (質問 6) に合わせる。自己検査に U23b と U23c の結果を足す。
- [`coverage.md`](coverage.md) に「U23 の後」、この文書に各単位の完了と「U23 のまとめ」、[`docs/typed/cli.md`](../typed/cli.md) と [`docs/typed/syntax.md`](../typed/syntax.md) の RV32 の `partial`。
- 終わりの確認：`coverage.py` の自己検査が `--rom` の有無とも通り、候補が 288 から 295（(c1) で 302）、そのうち部分正当性が 7（14）になる（模型）。

## 人間が決めること

1. 定理の形
   - (m1) `ExecP` による `VerifiedImgP`、`MeetsP` を停止の列つきで 1 組足す。今の定義は変えない（推奨）
   - (m2) (m1) に「終わらないのは名指したループの中だけ」を足す（後から足せる）
   - (m3) `Exec` そのものを部分正当性にする（今の定理を弱める）
   - (d) 拒否を続ける
2. 検査器で測度を外す単位
   - (k1) `isPartial` の関数のループの頭への辺すべて。`Fn` は変えない（推奨）
   - (k2) ループごと（`Fn.spins`）。(m2) を採るときに要る
3. 指定の仕方
   - (o1) `.ann` に `partial` を書く。`partial` の callee を呼ぶ関数も `partial`（推奨）
   - (o2) `decreases` を省くと自動で部分正当性。呼び出し元にも自動で広がる
4. 対象のループ
   - (s1) `.ann` が `decreases` を省いたループすべて（推奨）
   - (s2) 模型が分類した形だけ（Rust の発見法で確かめる）
   - (s3) Rust が測度を見つけられない辺すべて（自動）
5. 戻らない関数で空虚になること
   - (v1) 生きた点から `ret`、末尾呼び出し、停止のどれかに着けることを Rust の発見法で求める。`ensures false` の署名は外す（推奨）
   - (v2) 何もしない（報告に書く）
   - (v3) Lean で求める（今は見積もれない）
6. `--assume` の callee
   - (a) `partial` の署名を許し、`hA` は `MeetsP`。発見法はループの中の定数の番地のロードと CSR の読み出しを、`partial` の署名に限り通す（推奨）
   - (b) U23 では許さない
7. 報告
   - (r1) `proved_may_loop`、終了コード 0。優先順位は `proved_assuming` > `proved_may_loop` > `proved_may_stop` > `proved`。行と台帳に `loops` と部分正当性の callee（推奨）
   - (r2) 状態を変えず、`loops` の欄だけ
   - (r3) 終了コード 1、または明示の指定
8. `mcycle` の読み出し
   - (c1) U23c で `csrRead` に `0xB00` を足す（信頼の根拠の表の変更、+7）（推奨）
   - (c2) 足さない
9. ROM の `RULE:jal-link`
   - (j1) 別の単位（推奨。今の増分 0、貪欲な順序の上で +46〜92）
   - (j2) U23 に含める
10. Lean のカーネルの時間
    - (p0) U23 では何もしない（推奨）
    - (p1) 集合の `chk` を関数ごとに分ける（11 関数で 33.5 秒から 13.2 秒、測定）。すべての集合のモジュールの文面が変わる。U23 の後に別の単位
    - (p2) 1 関数の `chk` を点ごとに分ける（未確認）
11. 証明の組み方
    - (q1) AArch64 と同じく複写する（推奨）
    - (q2) RV64 と同じく `Runner` で共有する（既存の証明を書き直す）
12. `trust.md`
    - (a) 部分正当性の節に、述べないことと、今の仮定と排他性が関数の走るあいだ（終わらなければ限りなく）成り立つことを書く。IO-3 と IO-4 が要らないことは、U23a の部分正当性の適合性の補題で確かめてから書く（推奨）
    - (b) 定義だけ書く

## 分からないこと

- `pmu_lp_system_init` の `chk` を点ごとに分けた形の時間。作業用のモジュールを `lake env lean -M 4096`（900 秒で打ち切り）で検査したが、900 秒（実時間）で打ち切られた。その間の Lean の CPU 時間は約 2 分 35 秒で、ほかのアプリでメモリが不足し（圧縮 3.6GB、空き 93MB）ページングしていた。プロファイラの出力（2 秒を超えた宣言）は 1 行も出なかった。結果は分からない（点ごとに分けても縮まない、という結果ではない）。
- 11 関数の測定はメモリが不足した状態のもので、時間の差の一部はページングである（システム時間の差）。最大常駐の差（2.75GB と 1.7GB）は、RAM 8GB の開発機では時間を左右する。
- 部分正当性の点の補題が、今の `point_sound` の規則の補題をそのまま使えるか（1 歩進む形で述べ直せるか）は確かめていない。AArch64 の `pointP_sound` からの推定である。
- IO-3 と IO-4 が部分正当性の結果に要らないことは、`trust.md` の文面と `ExecP` の定義からの推論で、`HwStep` と割り込みのモデルの上では確かめていない。
- ウォッチドッグの既定（タスクのウォッチドッグと割り込みのウォッチドッグがフィクスチャで有効か）は、フィクスチャの `sdkconfig` で確かめていない。
- `--assume` の部分正当性の callee を許したときの増分は数えていない。
- タスクの本体（`ensures false` と `partial`）が何関数あるか、ほかの阻害要因で止まるかは数えていない。
- 再帰（`CALL:recursive`）は部分正当性なら段数の帰納法で扱える見込みだが、設計していない。模型では今 0、貪欲な順序の上で +5。
- `rtc_clk_cpu_freq_to_rc_fast`、`rtc_clk_cpu_set_to_default_config`、`rtc_clk_cpu_freq_set_xtal`、`mcycle` の 7 関数は検査器で調べていない。区分は模型と逆アセンブルからの推定である。

## U23a の完了

2026-12-09。人間の決定（`AGENTS.md` の 2026-12-09「U23 の方式」の行。質問 1〜12 はすべて推奨の答え）に従い、U23a（信頼の根拠に定義と補題を足す。検査器は変えない）を実装した。コミットは `lean(rv32/U23a)`（定義と補題）と `docs(rv32/U23a)`（`trust.md` とこの記録）。設計案は U23a で Rust に何も置かないので、`rust(rv32/U23a)` のコミットはない（`git diff ea92b921 -- crates scripts` は空）。RV64、AArch64、共有の `lean/NoCompiler/Typed/`、`Step`、`Machine`、`Adequacy`、`Stop` は変えていない。`Exec`、`VerifiedImg`、`VerifiedImgStop`、`Meets`、`MeetsStop` の定義と、生成するモジュールの文面、`lean::audit` が固定する文面も変えていない。CI は走らせていない（push していない）。

### 信頼の根拠に足したもの

`lean/NoCompiler/RV32/Spec.lean`：

- `abbrev ExecP (c : Code) (P : Perm) (D : Dom) (Q : State → Prop) : State → Prop := Core.ExecP (Step c P) (InD D) Q`（`Exec` の後）。
- `def VerifiedImgP (c : Code) (D : Dom) (entry : Word) (sp : Spec α) (stops : List Word) : Prop := ∀ a s, Entry D entry s → sp.pre a s → ExecP c (sp.perm a s) D (sp.DoneOrStop stops a s) s`（`VerifiedImgStop` の後）。
- 冒頭の注釈に U23a の段落を足した。「a run either returns or never leaves `D`; the latter is excluded by `Reach`」は `VerifiedImg` について今も正しいので残し、`VerifiedImgP` は後者を除かないこと、どの入口からも `D` を出ない関数は事後条件によらず満たすことを書いた。

`lean/NoCompiler/RV32/Sem.lean`：

- `def MeetsP (c : Code) (D : Dom) (entry : Word) (T : TokEnv) (σ : Typed.Sig) (stops : List Word) : Prop := VerifiedImgP c D entry (Sig.spec σ T) stops`（`MeetsStop` の後）。

形は設計案（質問 1 の (m1)）のとおりである。

### 補題（信頼の根拠ではない）

新しいファイル `lean/NoCompiler/RV32/Partial.lean`（`RV32.Sound.Nest` を import する。`Perm.NestAt` と `Reach.bindAt` がそこにあり、`Call`、`Stop`、`Frame`、`Adequacy` も届く）。`lean/NoCompiler.lean` に `import NoCompiler.RV32.Partial` を足した。補題は `Core.ReachP (Step c P) (InD D)` の上で述べ、略記 `ReachP` をこのファイルに置いた（信頼の根拠には置かない）。

- 終わる結果から：`VerifiedImgStop.toP`（`Core.ReachP.of_reach`）、`VerifiedImg.toP`（任意の停止の列）、`MeetsStop.toP`、`Meets.toP`（任意の列）。
- 停止の列の単調性：`VerifiedImgP.mono`、`MeetsP.mono`。
- 記憶の枠：`ReachP.inv`、`ReachP.frame`、`VerifiedImgP.frame`（各 `n` について、途中が止まった状態で、権限が書かせないバイトは入口のまま）。
- 機械：`ExecP.hw_run`、`hw_safe`、`hw_final`、`hwio_run`、`hwio_safe`、`hwio_final`、`hwenv_run`、`hwenv_safe`、`hwenv_final` と、`VerifiedImgP.hw`、`hwio`、`hwenv`。`VerifiedImgStop.hw` などの 3 つの連言のうち初めの 2 つ（`D` の中の有限の実行は進めて、その歩みは権限の中。`D` を出た状態は `DoneOrStop`）で、終了の連言はない。証明は RV64 の `ExecP.hw_run`（`Typed/SemPartial.lean`）と同じく、`h (n + 1)` の `done` を `D.mem` で除き、`toStep` で歩みを得る形である。
- 呼び出し：`ReachP.bindNest`（`Reach.bind` の版）、`ReachP.bindNestAt`（`Reach.bindAt` の版）、`ReachP.widen`（`Reach.widen` の版）、`VerifiedImgP.call_widen`（`VerifiedImgStop.call_widen` の版）、`VerifiedImgP.call_widenAt`（`VerifiedImgStop.call_widenAt` の版）。続きの仮定は `Core.ReachP.bind` と同じ `∀ m ≤ n` の形（弱い仮定）にした。U23b の `Core.ReachP.cycle` による証明が、そのまま使える見込みである（未確認）。

公理（`#print axioms`、作業用のファイル）：`call_widen` と `call_widenAt` は `[propext, Classical.choice, Quot.sound]`（`ReachP.widen` の `classical` から）、ほかは `[propext, Quot.sound]`。

### 確かめたこと

macOS arm64（Lean 4.35.0、Rust 1.100.1）で、1 つずつ順に走らせた。

- `(cd lean && lake build)`：696 jobs で成功。`lake env lean NoCompiler/RV32/Partial.lean` は警告なし（`Call.lean` から写した `if_pos`/`if_neg` は、非推奨の警告を避けて `ite_eq_left`/`ite_eq_right` にした）。
- `grep -rnwE "sorry|admit|axiom|native_decide" lean scripts/rv32 --include='*.lean' --exclude-dir=.lake | wc -l`：4 のまま。
- `cargo build --locked --release -p nocompiler-cli`：成功。できたバイナリは変更の前（`ea92b921`）のものと `cmp` で同じ。
- `cargo test --locked --release -p nocompiler-typed -p nocompiler-rel`（CI と同じ 4 つの環境変数と `NOCOMPILER_REQUIRE_RV32_ORACLES=1`）：16 スイートで 190 件成功、1 件 ignored、失敗 0。成功のうち一部は、オラクル（`ld.lld`、`qemu-riscv64`、Sail）が手元にないため何も測らずに通った（未実行）。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32 -- --test-threads=2`：45 件成功、失敗 0（221.6 秒）。今の `proved`、`proved_assuming`、`proved_may_stop` はすべてそのままである。別に `safe prove` で `realtime_getres` と `esp_system_get_time_resolution` の閉じた集合を走らせ、新しいライブラリの上でカーネルが検査して `proved`（2.4 秒）だった。
- 生成するモジュールの文面：U22 の作業用の掃引（`u22b/sweep.txt` の 200 の集合）で、`safe check --export-lean` の出力を変更の前（`ea92b921` のバイナリ）と後で `diff -r` し、同じだった。197 の集合がモジュールを書き、残りの 3 つは前と同じ（`__udivdi3` と `__umoddi3` は単独では `REJECTED`、`nc_sum_contradiction` は ELF に同じ名前のシンボルがない）。Rust を変えていないので、同じであることは期待どおりである。今のモジュールが新しいライブラリでカーネルの検査を通ることは、上の CLI のテストが確かめた。
- `cargo fmt --all --check` と `cargo clippy --release --workspace --all-targets -- -D warnings`：成功。
- `check-decode.py`：走らせていない。デコーダと CSR の表を変えていない（`mcycle` は U23c）。

### `trust.md`

- RV32 の表の「Result definitions」と「The meaning of a signature」の行に `ExecP`、`VerifiedImgP`、`MeetsP` を足し、証明済みの適合性の一覧に `VerifiedImgP.hw`、`hwio`、`hwenv`（終了の主張なし）を足した。
- 新しい節「Results that may not terminate (unit U23a, decided 2026-12-09)」を「Stops」の後、環境の仮定の一覧の前に置いた。定義、述べないこと（終了、終わらないのが記録のループだけであること、どの入口からも戻らない関数では事後条件が空虚になること。(v1) の発見法は U23b の Rust で定理の外）、補題、まだどの結果も `MeetsP` を述べないこと、仮定を書いた。
- 仮定：関数が走るあいだ成り立つ仮定（割り込み、`rw` の借用の排他性、FIELD-1、LEND-1、IO-1、IO-2）は、終わらない実行では限りなく成り立つ必要がある。IO-3 と IO-4 は、`VerifiedImgP.hw*` が有限の機械の実行だけを述べ、終了の連言を持たないことから、チップのリセットや CPU の停止、戻らないハンドラ、ウォッチドッグで途中で切れた実行は、切れるまでの部分が `HwIoRun`（`HwEnvRun`）として定理に覆われる、と書いた。したがって部分正当性の結果は IO-4 と、IO-3 のうちリセットと停止の部分を要らない。これはモデルとチップの対応についての読みで（IO-3 そのものと同じ種類）、`HwStep` はリセットも割り込みも持たないので定理ではない、とも書いた。眠らせて再開する書き込みについては IO-3 が今も要る（実行は切れず、再開の後の歩みは、眠りがレジスタと関数の持つメモリを機械の 1 歩と同じく保つときだけ覆われる）。環境の仮定の一覧の IO の行と、新しい 1 行でこの節を指した。

### 設計案からの違い

- `mcycle`（質問 8 の (c1)）は、設計案の作業単位のとおり U23c に残した。U23a ではデコーダと CSR の表を変えていない。
- 設計案は `VerifiedImg.call_widen` と `VerifiedImgStop.call_widen` の版を別に挙げるが、1 つの `VerifiedImgP.call_widen`（停止の列つき）にした。停止のない callee は `stops := []`、終わる callee は `VerifiedImg.toP` か `VerifiedImgStop.toP` を通して使う。`Reach.bind` の版は `ReachP.bindNest`、`Reach.bindAt` の版は `ReachP.bindNestAt` と名付けた（`Core.ReachP.bind` と紛れないため）。
- 略記 `ReachP` は信頼の根拠（`Spec.lean`）ではなく `Partial.lean` に置いた。
- `TypedTests` は設計案の U23a にないので足していない（`TypedTests/RV32Partial.lean` は U23b）。U20a は手書きの例を足したが、U23a の定義を使う結果がまだないので、`MeetsP` を手で証明した例はない。

## U23b の完了

2026-12-09。人間の決定（`AGENTS.md` の 2026-12-09「U23 の方式」の行）に従い、U23b（`partial` の関数と total の callee）を実装した。コミットは `lean(rv32/U23b)`（`65f74814`、検査器の規則、健全性、`TypedTests/RV32Partial.lean`）、`rust(rv32/U23b)` の 2 つ（`da6448bd` が検査器・モジュール・監査・CLI、`757ae154` が 5 関数の `.ann` と CLI のテスト）と、この `docs(rv32/U23b)`。共有の `lean/NoCompiler/Typed/`、RV32 の `Isa`、`Machine`、`Step`、`Spec`、`Sem`、`Adequacy`、`Stop`、`Partial` は変えていない（信頼の根拠は U23a のまま）。CI は走らせていない（push していない）。

### Lean の規則と健全性

- `RV32/Check.lean`：`sigOk` は `partial` を受け入れる。`edgeOk0` の後ろ向きの辺（ループの頭への辺）は、ループの構造（`inLoop`）を今までどおり求め、測度の 2 つの条件を `f.sig.isPartial || ...` にした。`Prog.okAS` は callee の表の各署名に `!isPartial` を求める（U23b では callee は total。`calleeSigOk` も `partial` を拒否したまま）。
- `Sound/Basic.lean`：`edgeOk_sound` の最後の連言を `isPartial = false →（測度が 0 以上で下がる）` にした。
- `Sound/Main.lean`：
  - `point_step`：1 点の 1 歩目の形（`D` を出て `DoneOrStop`、または次の点の `At` と、`isPartial = false` のときだけ `RankLt`）。今の `point_sound` は `(hp : f.sig.isPartial = false)` を取り、これから導く。
  - `Reach.first`、`cycle_of_reach`（`Core.ReachP.cycle` を 1 歩目の分解から使う形）、`Fn.pcOf_inj`、共有の前置き `Fn.check_start`。
  - `Fn.check_soundP_in`、`Fn.check_soundP`：受理された関数は `MeetsP c f.dom f.entry T f.sig f.stops` を満たす。`partial` かどうかを前提に取らない（受理されたすべての関数について成り立つ）。
  - 終了を述べる定理（`Fn.check_sound`、`check_sound_in`、`check_sound_stop`、`check_sound_stop_in`）は `(hp : f.sig.isPartial = false := by rfl)` を既定の引数として足した。生成するモジュールの文面は変わらない。
- `Sound/Prog.lean`：`Prog.okAS_all`（帰納法で、各関数の `check`、呼び出しの表、`isPartial = false` なら `MeetsStop`）、`Prog.soundASP`、`Prog.soundAP`、`Prog.soundP`、`Prog.hA_nil`。今の `Prog.sound*` は同じ既定の引数を持つ。
- 設計案は「点の補題の部分正当性版」を AArch64 のように複製する（`pointP_sound`、質問 11 の (q1)）としていたが、複製ではなく 1 歩目の形の補題 `point_step` を 1 つ置き、total と部分正当性の両方をそこから導いた。証明の重複を避けるためで、主張は同じである。
- 公理：`Fn.check_soundP` と `Prog.soundP` を使う例は `[propext, Classical.choice, Quot.sound]`（`TypedTests/RV32Partial.lean` の `#guard_msgs`）。

`TypedTests/RV32Partial.lean`：手書きの待つループ（`c.beqz a0, 0; ret`、`partial`、測度なし）が `check = true` で `MeetsP` を満たす。`nc_sum` を `partial`（測度 0）にした記録も `MeetsP`、`Prog.soundP` で集合としても。負例（`check = false`）：同じ記録で `partial` でないもの、ループの宣言がないもの、ループの外からの後ろ向きの辺（`last` を短くした `nc_sum`）、能力なしにストアするループ。

### Rust

- `check.rs`：`partial` の署名を受け入れ、`partial` の関数の後ろ向きの辺では測度を確かめない。(v1) の発見法 `exits_ok`：`partial` で `ensures false` でない関数で、到達可能で死んでいない各点から、記録の生きた辺（呼び出しは次の命令へ）をたどって `ret`、末尾呼び出し、停止のどれかに着けなければ `First::NoExit`、`[ret]` で拒否する。Lean の `Fn.check` の連言ではなく、定理の外である。
- `infer.rs`：`decreases` のない `inv` は `partial` の関数でだけ許し、測度を 0 として `Loop.spin` に印を付ける（Rust の側だけ。Lean の `Loop` にはない）。`partial` でない関数では「`decreases EXPR` が要る、または関数を `partial` にする」と拒否する。
- `lean.rs`：`Claim`（`Meets`、`Stop`、`Partial`）でモジュールを書き分ける。`partial` の関数の `meets` と `proved` は `MeetsP ... stops`（停止がなくても `def stops` を置く）。`audit` と `audit_set` は各関数が `partial` かを受け取り、`def sig` の行の末尾 `isPartial := {flag} }` と `MeetsP` の文面を固定する。
- `mod.rs`：`partial` の署名の `--assume` の callee を拒否する。
- `kernel/rv32.rs`、`cli.rs`：`proved_may_loop`（終了コード 0）。優先は `proved_assuming` > `proved_may_loop` > `proved_may_stop` > `proved`。行の括弧の初めに `loops NAME+0xOFF@0xADDR`（停止の前）、`--out` の行と台帳に `loops`（`function`、`offset`、`address`）。`safe check` も `loops ...` を出す。`partial` の関数が total の callee を仮定するときは `proved_assuming` のままで、ループを並べる（`Prog.soundAP`）。

### 対象の結果

macOS arm64、`safe prove --mem 4G --timeout 600`、1 つずつ順に（`/usr/bin/time -l`、時間は実時間）。

| 集合 | 結果 | 時間 | 最大 RSS |
| --- | --- | --- | --- |
| `spi_flash_hal_poll_cmd_done`（葉） | `proved_may_loop`（`loops +0x2@0x408024d4`） | 12.4 秒（再実行で 11.7 秒。下） | 1.46 GB |
| `spi_flash_hal_gpspi_poll_cmd_done`（葉） | `proved_may_loop`（`loops +0x2@0x40801fa2`） | 1.7 秒 | 1.48 GB |
| `rtc_clk_cpu_freq_to_xtal` + ROM の `ets_update_cpu_frequency`（`--rom`、3 関数） | `proved_may_loop`（`loops +0x58@0x40800d56`、`stops abort`）。ほかの 2 つは `proved` | 7.6 秒 | 2.97 GB |
| `rtc_clk_cpu_freq_to_rc_fast` + 同上（3 関数） | `proved_may_loop`（`loops +0x4a@0x40803586`）。ほかの 2 つは `proved` | 7.0 秒 | 2.66 GB |
| `vPortYield` の 7 関数 | `vPortYield` が `proved_may_loop`（`loops +0x26@0x4080482e`、`stops __assert_func`）。`vPortYieldFromISR`、`vPortEnterCritical`、`vPortClearInterruptMaskFromISR` は `proved`、`esp_crosscore_int_send_yield`、`esp_crosscore_int_send`、`vPortExitCritical` は `proved_may_stop`（前と同じ） | 10.5 秒 | 3.07 GB |

5 関数とも公理は `propext`、`Classical.choice`、`Quot.sound`。`partial` の関数が total の callee を仮定する経路も、`rtc_clk_cpu_freq_to_rc_fast` に `--assume ets_update_cpu_frequency=...`（`--rom`）を付けて確かめた。モジュールは `Prog.soundAP` で `MeetsP` を述べ、結果は `proved_assuming (loops rtc_clk_cpu_freq_to_rc_fast+0x4a@0x40803586; assumes ...)`（5.8 秒、最大 RSS 2.68 GB）。CLI のテスト `safe_prove_proves_functions_that_may_loop` は 7 関数の集合、4 つの対象と ROM の callee を合わせた 6 関数の集合、この仮定の場合（3 回の Lean）を証明し、行、`--out` の行、台帳を確かめる（51 秒）。

`spi_flash_hal_poll_cmd_done` だけは、実時間 12.4 秒と 11.7 秒に対して user 0.7 秒、sys 1.2〜1.3 秒で、待ち時間の原因は分からない（同じ形の `spi_flash_hal_gpspi_poll_cmd_done` は 1.7 秒）。測ったときのスワップの使用は 3.26 GB / 4 GB と 3.47 GB / 5 GB だった。

### 確かめたこと

macOS arm64（Lean 4.35.0、Rust 1.100.1）で、1 つずつ順に走らせた。

- `(cd lean && lake build)`：696 jobs で成功（108 秒、最大 RSS 1.96 GB）。
- `grep -rnwE "sorry|admit|axiom|native_decide" lean scripts/rv32 --include='*.lean' --exclude-dir=.lake | wc -l`：4 のまま。
- `cargo build --locked --release -p nocompiler-cli`：成功。
- `cargo test --locked --release -p nocompiler-typed -p nocompiler-rel`（CI と同じ 4 つの環境変数と `NOCOMPILER_REQUIRE_RV32_ORACLES=1`）：失敗 0（202 秒、最大 RSS 2.02 GB）。`rv32_check` は 95 件（U23b の 4 件を含む。最後に足した監査のテストは単独で再実行した）、`rv32_lean` は 6 件。成功のうち一部は、オラクル（`ld.lld`、`qemu-riscv64`、Sail）が手元にないため何も測らずに通った（未実行）。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32 -- --test-threads=2`：46 件成功、失敗 0（301 秒、最大 RSS 3.42 GB）。今の `proved`、`proved_assuming`、`proved_may_stop` はそのまま。
- 生成するモジュールの文面：U22 の作業用の掃引（`u22b/sweep.txt` の集合）で、`safe check --export-lean` の出力を `4e557eaf` のバイナリと新しいバイナリで `diff -r` し、同じだった（197 の集合がモジュールを書く）。掃引に `partial` の関数はないので、total の関数のモジュールが変わらないことの確認である。
- `cargo fmt --all --check`、`cargo clippy --release --workspace --all-targets -- -D warnings`：成功。
- `scripts/rv32/coverage.py --no-build`：自己検査は `--rom` の有無とも ok。模型は変えていない（直しは U23d）。
- `check-decode.py`：走らせていない。デコーダと CSR の表を変えていない。

### 設計案からの違い

- 点の補題を複製せず、1 歩目の形の `point_step` から total と部分正当性の両方を導いた（上）。
- `Prog.okAS` に「callee の署名は `partial` でない」の連言を足した。total の呼び出し元は callee の `MeetsStop` を使うので、表の callee が `partial` だと total の合成が成り立たないため。部分正当性の callee は U23c。
- `partial` の関数が total の callee を `--assume` で仮定する場合も扱った（`Prog.soundAP`、結果は `proved_assuming` でループを並べる）。設計案は U23c に `--assume` を置くが、それは `partial` の callee の仮定のことと読んだ。`partial` の仮定の callee は Rust で拒否する。
- Rust の結果の種類は 1 つの `Claim` で書き分けた。

### 分からないこと、確かめていないこと

- (v1) の発見法は、記録が示す道があるかだけを見る。値の上で通らない道（変わらないレジスタを待つループ）は除かない（`trust.md` に書いた）。
- `spi_flash_hal_poll_cmd_done` の実時間が CPU 時間より 10 秒ほど長い理由（上）。
- 仮定の callee を持つ集合のモジュールの冒頭の注釈は、`partial` の関数があっても「`Prog.soundA` turns the accepted set into `Meets`」のまま（定理の文面と監査は `MeetsP` と `Prog.soundAP`）。注釈は監査の対象外で、total の関数のモジュールの文面を変えないために直していない。

## U23c の完了

2026-12-09。人間の決定（`AGENTS.md` の 2026-12-09「U23 の方式」の行。質問 8 は (c1)）に従い、U23c（部分正当性の callee、`partial` の署名の `--assume`、`mcycle`）を実装した。コミットは `lean(rv32/U23c)` の 2 つ（`eeaa9e72` が `csrRead` の `mcycle`、`28c9db37` が合成の規則と健全性）、`rust(rv32/U23c)` の 2 つ（`116852d2` が検査器・モジュール・発見法・報告、`39d068e4` が `.ann` と CLI のテスト）と、この `docs(rv32/U23c)`。信頼の根拠の変更は `RV32/Step.lean` の `csrRead` に `0xB00` を足した 1 語だけである。共有の `lean/NoCompiler/Typed/`、RV32 の `Isa`、`Machine`、`Spec`、`Sem`、`Adequacy`、`Stop` は変えていない。CI は走らせていない（push していない）。

### 信頼の根拠

- `RV32/Step.lean`：`csrRead` を `[0xC00, 0xF14, 0x300, 0x305, 0x347, 0xFB1, 0xB00]` にした（TRM のレジスタ 2.37）。Rust の `CSR_READ` も同じ。`trust.md` の CSR の表と CSR-2（`mcycle` の読み出しにも副作用はない。モデルでは各ステップの後に任意の値なので、`mcycle` を待つループは `partial` の関数でだけ受理する）を直した。

### Lean の規則と健全性

- `RV32/Partial.lean`（補題のファイル。信頼の根拠ではない）：`Runs c P D R`（`Reach` から `R` が出ること、`R` が事後条件について単調なこと）と、その 2 つの例 `Runs.reach`（`Reach`）、`Runs.prefixes`（`fun Q s => ∀ n, ReachP c P D Q n s`）。callee の結果から呼び出しの続きを作る形 `CalleeRuns R P Dg entry sp stops` と、`VerifiedImgStop.callRuns`、`VerifiedImgP.callRuns`（U23a の `call_widen`、`call_widenAt` から）。
- `Sound/Call.lean`、`Sound/Tail.lean`：`call_sound`、`tail_sound` を `Runs` を満たす任意の `R` について 1 度だけ述べ、callee の表の仮定を `CalleeRuns R ...` にした。結論は 1 歩目の形（`D` の中で進める、次の状態はすべて `R`）。
- `Sound/Main.lean`：`point_step` は `R` と `CalleeRuns` を受け取る。`point_sound`（total）は `Runs.reach` と `VerifiedImgStop.callRuns` で、`Fn.check_soundP_in` は `Core.ReachP.cycle`、`Runs.prefixes`、`VerifiedImgP.callRuns` で、callee の `MeetsP` から証明する。U23b の `cycle_of_reach` と `Fn.pcOf_inj` は要らなくなったので消した。
- `Check.lean`：`calleeSigOk` は `partial` を拒否しない。`Prog.okAS` の表の条件を「呼び出し元が `partial` か、callee が `partial` でない」（`f.sig.isPartial || !p.2.1.isPartial`）にした。U23b の条件を緩めただけなので、今のモジュールはそのまま検査を通る。
- `Sound/Prog.lean`：`Prog.okAS_all` の仮定を「total の仮定の callee は `MeetsStop`、すべての仮定の callee は `MeetsP`」にし、各関数の `MeetsP` も出す。`Prog.hA_stop`、`Prog.hA_loop`（`if isPartial then MeetsP else MeetsStop` の形から連言へ）、`Prog.soundALP`、`Prog.soundALStop`、`Prog.soundAL`。今の `Prog.sound*` の文面は変えていない。
- 設計案（質問 11 の (q1)）は `ReachP` 版の写しを書くとしていたが、`Runs` で 1 つにまとめた。写しを避けるためで、定理の文面は同じである。
- `TypedTests/RV32PartialCall.lean`：`flash_init_state` の記録（`chip` を呼び、`mspi_timing_flash_tuning` を末尾呼び出しする）で、callee を `partial` にした閉じた集合が `Prog.ok` と `Prog.soundP`（`fsP_meetsP`）。total の呼び出し元は `check = true` でも `Prog.ok = false`（`partial` の callee が 1 つあれば拒否）。`mspi_timing_flash_tuning` を `partial` の署名で仮定した `Prog.soundALP`（`fsA_meetsP`）と、同じ集合の total の関数の `Prog.soundAL`（`chipA_meets`）。total の呼び出し元は仮定の `partial` の callee を使えない（`Prog.okAS = false`）。公理は `[propext, Classical.choice, Quot.sound]`（`#guard_msgs`）。

### Rust

- `check.rs`：`callee_sig_ok` は `partial` を拒否しない。`Fn::partial_callee_ok` が、total の関数から `partial` の callee への呼び出しと末尾呼び出しを `[call]` で拒否する（「the callee `X` is `partial` ... so this function must be `partial` too」）。`Fn::partial_callees` が表の `partial` の callee を並べる。
- `lean.rs`：仮定の callee に `partial` があれば `Assuming::Loops`。`hA` は `ASSUME_LOOP_HYP`（`∀ p ∈ assumed, if p.2.1.isPartial then MeetsP ... else MeetsStop ...`）、定理は `Prog.soundAL`、`soundALStop`、`soundALP`、`chk` は `Prog.okAS`。新しい述語は作らず、モジュールに文面で書き、監査（`audit_set`）が固定する。`partial` の仮定の callee がない集合のモジュールは前と同じ。
- `mod.rs`：`partial` の仮定の callee を拒否しない。`assume.rs`：`partial` の署名に限り、ループの中の定数の番地のロードと CSR の読み出しを拒否しない。到達可能な各命令から `ret` に着けること（項目 4）はそのまま求める。
- `cli.rs`、`kernel/rv32.rs`：`loops` は自分のループの頭の後に、`partial` の callee ごとに `via NAME` を並べる。`--out` の行と台帳は `partial_callees`（名前）を持つ。ROM の表の項（`__call_ets_delay_us`）は実装の署名を `partial` も含めて引き継ぐので、表を通して `partial` の ROM 関数を呼ぶ関数も `partial` になる。

### 対象の結果

macOS arm64、`safe prove --rom ... --mem 4G --timeout 600`、1 つずつ順に（`/usr/bin/time -l`、時間は実時間）。どの `proved_may_loop` も公理は `propext`、`Classical.choice`、`Quot.sound`。

| 集合 | 結果 | 時間 | 最大 RSS |
| --- | --- | --- | --- |
| ROM の `ets_delay_us`（葉、`stub` なし） | `proved_may_loop`（`loops ets_delay_us+0x10@0x4001bf80`） | 10.0 秒 | 1.46 GB |
| `rtc_dig_clk8m_enable` + `ets_delay_us`（3 関数、表の項を含む） | 3 つとも `proved_may_loop`（`loops via __call_ets_delay_us`、表の項は `via ets_delay_us`） | 2.3 秒（初回 12.8 秒） | 1.63 GB |
| `rtc_dig_clk8m_disable` + 同上 | 同上 | 2.4 秒 | 1.65 GB |
| `rtc_clk_8m_enable` + 同上 | 同上 | 2.8 秒 | 1.77 GB |
| `rtc_clk_fast_src_set` + 同上 | 同上（`stops abort` も） | 3.2 秒 | 1.81 GB |
| `rtc_clk_cpu_set_to_default_config` + `rtc_clk_xtal_freq_get`、`rtc_clk_cpu_freq_to_xtal`、`ets_update_cpu_frequency`（5 関数） | `proved_may_loop`（`loops via rtc_clk_cpu_freq_to_xtal`、`stops abort, __assert_func`）。`rtc_clk_xtal_freq_get` は `proved_may_stop`、ROM の 2 つは `proved` | 17.7 秒 | 2.27 GB |
| `rtc_clk_cpu_freq_set_xtal` + `rtc_clk_cpu_set_to_default_config`、`rtc_clk_bbpll_disable` と上の 3 つ（7 関数） | `rtc_clk_cpu_freq_set_xtal` と `rtc_clk_cpu_set_to_default_config` が `proved_may_loop`、`rtc_clk_bbpll_disable` は `proved` | 34.2 秒 | 2.20 GB |
| `rtc_dig_clk8m_enable`、`--assume ets_delay_us=...` | `proved_assuming (loops via __call_ets_delay_us; assumes ets_delay_us@0x4001bf70: partial fn ...)`。モジュールは `Prog.soundALP` | 13.0 秒（初回 1.9 秒） | 1.57 GB |
| `pvt_func_enable` + `efuse_hal_blk_version` + `ets_delay_us` | Rust は `checked`（4449 問い合わせ）。Lean は時間切れ（`NOT PROVED (timeout)`、600 秒）。`ets_delay_us` を仮定して `--timeout 2400 --mem 5G` でも時間切れ | — | — |
| `pvt_auto_dbias_init` + 同上 | Rust は `checked`（12167 問い合わせ）。Lean は 600 秒で時間切れ | — | — |
| `rtc_clk_cpu_freq_to_pll_160_mhz` の 10 関数（上の 2 つ、`charge_pump_init`、`charge_pump_enable` を含む） | Rust は `checked`（自分の待つループと `via pvt_func_enable`、`via pvt_auto_dbias_init`）。Lean は 600 秒で時間切れ | — | — |

時間切れの 3 つの最大 RSS は `nocompiler` のプロセスの値（57 MB）しか取れていない（Lean の子プロセスは時間切れで止められるため）。原因は調べていない。質問 10 の `pmu_lp_system_init` と同じく、大きい 1 関数の `Fn.check` のカーネル検査の時間と推定する（`pvt_func_enable` は 272 バイト、`pvt_auto_dbias_init` は 454 バイト）。この 3 つの `.ann` はコミットしていない（`checked` までの `.ann` をテスト用のファイルに置かない前例に従った）。同じ実時間の中の CPU 時間が短い実行（`ets_delay_us` の葉の 10.0 秒に user 0.8 秒、仮定の 13.0 秒に user 1.0 秒）は、U23b の `spi_flash_hal_poll_cmd_done` と同じく理由が分からない。

目標の 9 関数（`ets_delay_us` と 8 つのファームウェアの関数）のうち、`proved_may_loop` になったのは `ets_delay_us`、`rtc_dig_clk8m_enable`、`rtc_dig_clk8m_disable`、`rtc_clk_8m_enable`、`rtc_clk_fast_src_set`、`rtc_clk_cpu_set_to_default_config`、`rtc_clk_cpu_freq_set_xtal` の 7 つ（ほかに `rtc_clk_bbpll_disable` が `proved`）。`pvt_func_enable`、`pvt_auto_dbias_init`、`rtc_clk_cpu_freq_to_pll_160_mhz` は時間切れ。

CLI のテスト `safe_prove_proves_callers_of_partial_callees` は、`ets_delay_us` の 4 つの呼び出し元を合わせた 6 関数の集合と、`rtc_clk_cpu_freq_set_xtal` の 7 関数の集合を証明し、行、`--out` の行、台帳（`loops`、`partial_callees`）を確かめ、`ets_delay_us` を仮定した場合、`partial` の仮定の callee（`partial` にした `vPortEnterCritical`）を持ち、`partial`（`esp_crosscore_int_send` を `partial` にしたもの）、停止しうるもの（`vPortExitCritical`）、total（`vPortClearInterruptMaskFromISR`）の 3 つからなる集合（`Prog.soundALP`、`soundALStop`、`soundAL` を 1 度ずつ使い、3 つとも `proved_assuming`。単独で 16.8 秒、最大 RSS 2.64 GB）と、total の呼び出し元の拒否（閉じた集合と仮定）を確かめる（4 回の Lean、43.3 秒、最大 RSS 2.64 GB）。

### 確かめたこと

macOS arm64（Lean 4.35.0、Rust 1.100.1）で、1 つずつ順に走らせた。

- `(cd lean && lake build)`：698 jobs で成功（`lean(rv32/U23c)` の後のビルドが残っていて、最後の実行は 0.4 秒）。
- `grep -rnwE "sorry|admit|axiom|native_decide" lean scripts/rv32 --include='*.lean' --exclude-dir=.lake | wc -l`：4 のまま。
- `scripts/rv32/check-decode.py`：成功（手元の llvm-mc 23。SYSTEM の 163840 語で差 0、Zicsr の形 122880）。CI の LLVM 18 では走らせていない。
- `cargo build --locked --release -p nocompiler-cli`：成功。
- `cargo test --locked --release -p nocompiler-typed -p nocompiler-rel --no-fail-fast`（CI と同じ 4 つの環境変数と `NOCOMPILER_REQUIRE_RV32_ORACLES=1`）：失敗 0（215 秒、最大 RSS 1.98 GB）。`rv32_check` は 96 件（U23c の 2 件を含む。U23b の「callee は `partial` でない」のテストは「`partial` の callee には `partial` の呼び出し元が要る」に書き換えた）、`rv32_lean` は 6 件（`lean_csr_tables_are_the_rust_tables` を含む）。成功のうち一部は、オラクル（`ld.lld`、`qemu-riscv64`、Sail）が手元にないため何も測らずに通った（未実行）。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32 -- --test-threads=2`：47 件成功、失敗 0（356 秒、最大 RSS 3.09 GB）。その後に U23c のテストへ混ぜた集合の Lean の実行を足し、そのテストだけを再実行して成功（43.3 秒）。
- `cargo fmt --all --check`、`cargo clippy --release --workspace --all-targets -- -D warnings`：成功。
- `scripts/rv32/coverage.py --no-build`：自己検査は `--rom` の有無とも ok。
- 生成するモジュールの文面：`u22b/sweep.txt` の集合に U23b の 5 つの集合（`partial` の関数を含む）を足した 205 の集合で、`safe check --export-lean` の出力と `safe check` の行を、`84cda094` のバイナリとテスト用の環境変数なしで作った新しいバイナリで `diff -r` し、同じだった（202 の集合がモジュールを書く）。仮定の callee を持つ 4 つの集合（`realtime_getres`（`Meets`）、`esp_clk_xtal_freq`（`MeetsStop`）、`rtc_clk_cpu_freq_to_rc_fast`（`partial` の関数と total の仮定）、`get_act_hp_dbias`）も同じだった。

### 設計案からの違い

- `call_sound`、`tail_sound`、点の補題の `ReachP` 版を写さず、`Runs` と `CalleeRuns` で total と部分正当性を 1 つの証明にした（上）。
- 仮定の callee の `hA` は、新しい名前の述語を作らず、`if p.2.1.isPartial then MeetsP ... else MeetsStop ...` を文面のまま書いた（信頼の根拠に定義を足さないため）。定理の名前は設計案の `Prog.soundASP` ではなく `Prog.soundAL`、`soundALStop`、`soundALP`。
- `loops` の `via` は、設計案の `may loop via NAME` ではなく `via NAME` とした（`loops` の中に並べるので `may loop` は重なる）。
- 目標のうち 3 関数は Lean の時間切れで `proved_may_loop` にならなかった（上）。

### 分からないこと、確かめていないこと

- 時間切れの 3 関数の原因（上）。質問 10 の (p1)、(p2) は試していない。
- 時間切れのときの Lean の最大 RSS。
- `AGENTS.md` の「Zicsr は U19 から、読み出しは `csrRead` の 6 個」は、U23c で 7 個になった。`AGENTS.md` は直していない（人間が直す）。
- `coverage.py` の模型の直し（`partial` の callee の広がり、`--assume` の発見法の写し）は U23d。U23c で変えたのは、`--rom` の自己検査が合うように `ets_delay_us` の阻害要因を `LOOP:counter` にしたことだけである。

## U23d の完了

2026-12-09。設計の U23d（模型と文書）を行った。コミットは `scripts(rv32/U23d)` の 4 つ（`8a6a0b14` がループの印と `partial` の広がり、`12962ae8` が `partial` の署名の `--assume` の発見法、`ef3d8b43` が (v1) の発見法、`ccd06ca5` が ROM の 6 関数の `.ann` と自己検査）、`docs(rv32/U23d)` の 3 つ（`69b3cafd` が [`coverage.md`](coverage.md) の「U23 の後」、`d5bf2461` とその後のものがこの記録）。Lean、Rust、検査器の規則は変えていない。CI は走らせていない（push していない）。

### 模型

数と内訳は [`coverage.md`](coverage.md) の「U23 の後」にある。要点だけ書く。

- 4 つのループの族（`LOOP:poll`、`LOOP:poll-loaded`、`LOOP:list`、`LOOP:counter`）は阻害要因ではなく、ループの頭ごとの印になった。印を持つ関数と `partial` の callee を持つ関数は `partial` で、呼び出し元へ不動点で広がる。
- 候補は `--rom` で 288 から 302、`--rom` なしで 273 から 276。そのうち `partial` は 14 と 3。今まで total だった候補で `partial` になったものはない。設計の終わりの確認（「候補が 288 から 302、そのうち部分正当性が 14」）と同じである。
- `partial` の署名の `--assume` の発見法（修正 2）と (v1) の発見法（修正 3）は、数を変えない。
- 自己検査（`--rom` の有無とも通る）に、U23b と U23c の `proved_may_loop` の集合（ループの頭、`partial` の callee、停止）、`checked` で Lean が時間切れになる 3 関数、`partial` の発見法だけを通る ROM の `ets_delay_us`、`proved` と `proved_may_stop` の関数が `partial` でないことを足した。U23d で証明した ROM の 6 関数（下）も足した。

### 文書

- [`docs/typed/cli.md`](../typed/cli.md) の RV32 の `partial` は U23b と U23c で書いてあった。[`docs/typed/syntax.md`](../typed/syntax.md) の `partial` は共有の構文の記述で、RV32 に固有の記述は要らなかった。どちらも変えていない。

### 確かめたこと

macOS arm64（Rust 1.100.1、Lean 4.35.0）で、1 つずつ順に走らせた。

- `python3 -I scripts/rv32/coverage.py --no-build`、`--rom tests/rv32/fixtures/esp32c61_rev100_rom.elf`：自己検査が通る。`--rules lenient`、`--n1-branches eq` の数と食い違いは [`coverage.md`](coverage.md) に書いた。
- `cargo build --locked --release -p nocompiler-cli`：変更なしで成功（ビルドはすでに `57430c2e` の後のもの）。`safe check` と `--export-lean` はこのバイナリで走らせた。
- `grep -rnwE "sorry|admit|axiom|native_decide" lean scripts/rv32 --include='*.lean' --exclude-dir=.lake | wc -l`：4 のまま。
- `cargo test`、`lake build` は走らせていない（Rust と Lean を変えていない）。
- 模型が新しく数えた ROM の 7 関数のうち、U23c で証明していなかった 6 つ（`phy_pwdet_wait_idle`、`phy_wait_freq_set_busy`、`usb_serial_device_rx_one_char_block`、`ets_efuse_read`、`ets_sha_enable`、`uart_hal_init_reset`）に `.ann` を書き、`safe check --rom` で `checked`、`safe prove --rom` で `proved_may_loop`（Lean の検査は 1.7〜8.8 秒、公理は 3 つ）。`.ann` は `tests/rv32/fixtures/` に置いた。`usb_serial_device_rx_one_char_block` は FIFO の語を読み、実機では 1 バイトを取り出す。安全性の定理はこの副作用を述べない。

### 設計案からの違い

- `LOOP:kept` を印に分ける案（出口の分岐で比べるだけの数を印にする）を数えたが入れなかった。候補は増えず、U21d で測った例は測度のほかの理由で拒否される（[`coverage.md`](coverage.md) の「U23 の後」）。設計の質問 4 の (s1) は検査器の規則としてはそのままで、模型の分類だけの話である。
- 模型の停止の列は、測った停止の列の一部であればよいとした（引数の分岐の先の `abort` を、模型は死んだ点と見る）。

### 分からないこと、確かめていないこと

- 修正 2 の発見法の写しが Rust の `rv32::assume::screen` と同じかは、`ets_delay_us` の 1 例でしか確かめていない。

## U23 のまとめ

U23a〜d で、RV32 の `safe` は「終わらないかもしれない関数」を部分正当性の結果として証明できるようになった。定理は `MeetsP`（`ExecP` による `VerifiedImgP`、停止の列つき）で、どの実行のどの途中までも安全で、戻るなら契約を満たし、停止の番地に着くこともあると述べる。終わることは述べない。今の `proved` と `proved_may_stop` の定理の文面と意味は変わっていない。

| 単位 | 内容 | 信頼の根拠の変更 |
| --- | --- | --- |
| U23a | `ExecP`、`VerifiedImgP`、`MeetsP` と補題（`RV32/Partial.lean`）、`trust.md` の節 | 定義を足した（`Spec.lean`、`Sem.lean`） |
| U23b | `partial` の関数のループは測度を要らない（`edgeOk0`）、`Fn.check_soundP`、`proved_may_loop`、(v1) の発見法 | なし |
| U23c | `partial` の callee と `partial` の仮定の callee（`Runs`、`CalleeRuns`、`Prog.soundAL*`）、`csrRead` の `mcycle` | `csrRead` に `0xB00` |
| U23d | 模型（ループの印、`partial` の広がり、`--assume` と (v1) の発見法の写し）と文書 | なし |

### 証明した関数

`proved_may_loop`（どれも公理は `propext`、`Classical.choice`、`Quot.sound`）。ファームウェアの 11 関数と ROM の 7 関数（と表の項 `__call_ets_delay_us`）である。

| 単位 | 関数 | ループ |
| --- | --- | --- |
| U23b | `spi_flash_hal_poll_cmd_done`、`spi_flash_hal_gpspi_poll_cmd_done` | 自分の待つループ（フィールドを通して SPI の語を読む） |
| U23b | `rtc_clk_cpu_freq_to_xtal`、`rtc_clk_cpu_freq_to_rc_fast`（`--rom`） | 自分の待つループ（PCR のビット） |
| U23b | `vPortYield`（7 関数の閉じた集合） | 自分の待つループ（INTPRI + 0x90、IO-4） |
| U23c | ROM の `ets_delay_us`（`--rom`） | `mcycle` の待ち |
| U23c | `rtc_dig_clk8m_enable`、`rtc_dig_clk8m_disable`、`rtc_clk_8m_enable`、`rtc_clk_fast_src_set` | `via __call_ets_delay_us` |
| U23c | `rtc_clk_cpu_set_to_default_config`、`rtc_clk_cpu_freq_set_xtal` | `via rtc_clk_cpu_freq_to_xtal`、`via rtc_clk_cpu_set_to_default_config` |
| U23d | ROM の `phy_pwdet_wait_idle`、`phy_wait_freq_set_busy`、`usb_serial_device_rx_one_char_block`、`ets_efuse_read`、`ets_sha_enable`、`uart_hal_init_reset`（`--rom`） | 自分の待つループ（CPU_APM の範囲の語、USB_SERIAL_JTAG、EFUSE、PCR のビット） |

候補（模型）は `--rom` で 288 から 302、`--rom` なしで 273 から 276。増えた 14（3）のうち、11（3）が `proved_may_loop`、3 が `checked` で Lean の時間切れである。ROM の関数の候補は 318 から 325 で、増えた 7 はすべて `proved_may_loop` である。

### Lean のカーネルで時間切れになる集合

Rust の検査器は受理し、`safe prove --timeout 600` が終わらない集合を並べる（次の判断の入力。設計の推奨では、(p1) は U23 の後の別の単位として人間の判断を仰ぐ）。大きさは模型の数え方（復号した命令の数）で、関数の数は閉じた集合の全部（ROM の関数と表の項を含む）。

| 集合（単位） | 関数 | 命令 | 最大の関数 | 結果 |
| --- | --- | --- | --- | --- |
| `pvt_func_enable`（U23c） | 4 | 126 | `pvt_func_enable` 105 | 600 秒で時間切れ。`ets_delay_us` を仮定して 2400 秒、5G でも時間切れ |
| `pvt_auto_dbias_init`（U23c） | 4 | 194 | `pvt_auto_dbias_init` 173 | 600 秒で時間切れ |
| `rtc_clk_cpu_freq_to_pll_160_mhz`（U23c） | 10 | 421 | 上の 2 つを含む | 600 秒で時間切れ |
| `pmu_lp_system_init`（U22d） | 1 | 118 | 同じ | 600 秒で時間切れ |
| `esp_task_wdt_impl_timer_feed`、TIMG1 をパラメータにした `.ann`（U22b） | 7 | 50 | `esp_task_wdt_impl_timer_feed` 20 | 600 秒で時間切れ。TIMG0 に固定して `proved` |
| （参考）`pmu_hp_system_init`（U22d） | 1 | 256 | 同じ | `checked`。`safe prove` を走らせていない |

### `chk` を関数ごとに分けること（質問 10 の (p1)）は効くか

測定は 1 つの作業用のモジュールで 2 回走らせた（合わせて約 15 分のカーネルの時間）。`pvt_func_enable` の集合を `safe check --export-lean` で書き出し、作業用の写しの `chk`（`Prog.ok code prog` の 1 回の判定）を関数ごとの `theorem chk_i : fn_i.check code = true := by decide +kernel` に置き換え、小さい 3 つを先に、`pvt_func_enable` を最後に置いた（`lake env lean -M 5120`、`set_option profiler true`）。生成器は変えていない。

| 作業用のモジュール | 結果 |
| --- | --- |
| `chk_3`（`ets_delay_us`）、`chk_2`（`__call_ets_delay_us`）、`chk_1`（`efuse_hal_blk_version`）だけ | 0.28 秒、0.33 秒、1.17 秒（型検査の時間）。全体で実時間 6.4 秒、最大常駐 1.0GB |
| 上の 3 つの後に `chk_0`（`pvt_func_enable`） | 900 秒で打ち切り（`gtimeout`）。その間にスワップの使用が 2.7GB から 7.0GB に増えた |

関数ごとの時間は 2 回目のもの（1 回目は `gtimeout` が打ち切ったので、プロファイラの出力が残らなかった）。小さい 3 つが 7 秒で終わるので、900 秒のほとんどは `pvt_func_enable` 1 関数の `Fn.check` の判定である。したがって、関数ごとに分けても `pvt_func_enable` の集合は終わらない。`pvt_auto_dbias_init` の集合と `rtc_clk_cpu_freq_to_pll_160_mhz` の集合も、1 関数の判定が大きい同じ形と推定する（`pvt_auto_dbias_init` は 173 命令。測っていない）。`pmu_lp_system_init` は 1 関数なので、関数ごとに分けても形が変わらない（測っていない）。

(p1) が効いた測定は、どれもパラメータの番地を含む集合か、集合が大きいものである。U22b の TIMG1 の集合では `fn_i.check` が 1 つずつ各 10 秒前後で、2 つの定理に分けて 22 秒、`Prog.ok code [fn_2, fn_4]` の 1 回の判定は 60〜100 秒で終わらなかった（[`u22-callee-cap-design.md`](u22-callee-cap-design.md)）。設計の 11 関数の集合は 33.5 秒から 13.2 秒になった（メモリ不足の状態での 1 回ずつの測定）。

時間切れの集合は 2 つの種類に分かれる。

- 1 関数の判定が大きいもの（`pvt_func_enable`、`pvt_auto_dbias_init`、それらを含む `rtc_clk_cpu_freq_to_pll_160_mhz`、`pmu_lp_system_init`）：(p1) では直らない。測ったのは `pvt_func_enable` だけで、`pmu_lp_system_init` は 1 関数なので形から、ほかの 2 つは推定である。点ごとに分ける (p2) か、`Fn.check` の判定そのものを速くする手立てが要る。(p2) は試していない。
- 判定が重なると線形より速く遅くなるもの（U22b の TIMG1）：(p1) で直る見込みがある（1 つずつなら各 10 秒前後、2 つの定理で 22 秒）。生成器を変えて集合全体を測ってはいない。U22c では `.ann` の書き方を変えて、1 回の判定のまま終わる形も見つかっている。

### 次の段階への数（模型）

- 次に 1 つ足すと増える数（302 から）：レジスタ越しの呼び出し 26、周辺レジスタ 13、callee に貸す規則の残り 9、読み出したポインタの残り 9、出所不明のポインタ 9、大域を貸す（L4）7、大域のフィールド 7。`RULE:jal-link` は単独では 0。
- 貪欲な順序の上限は 482 から 557（`partial` 75、total 482）。`RULE:jal-link` を足すと 649（`partial` 121）、自分を呼ぶ再帰も足すと 654。`--rom` なしでは 568 から 652。
- 既知の規則の族の外で止まる関数は 369 から 294。ほとんどが ROM の `RULE:jal-link`（`multi_heap_*_impl`、`ets_vprintf`、`esprv_intc_int_*`）に着く。`RULE:jal-link` も足した 649 の外の 202 のうち 164 は、ログとヒープの 14 関数の呼び出しの循環（`esp_log` ↔ `esp_log_impl_lock` ↔ `xQueueCreateMutex` ↔ `pvPortMalloc` ↔ `heap_caps_*`）に着く。検査器は互いを呼ぶ集合を拒否する（`[set]`）。

### 分からないこと

- 900 秒で打ち切った実行の CPU 時間は取れていない（`/usr/bin/time` は `gtimeout` の子孫の時間を数えなかった。U23b、U23c の短い CPU 時間の報告と同じ現象と推定）。スワップの使用が 7.0GB に増えたので、ページングが時間の一部を占める。
- `pvt_func_enable` の `Fn.check` のどの部分が重いかは調べていない。
- 循環に着く 164 関数を受理する方法（互いを呼ぶ集合の健全性。設計の「分からないこと」の再帰の項）は設計していない。

## 出典

- `AGENTS.md`（判断ポイントの記録：U14、U15、U19、U20、2026-12-09 の「U22 の後に広げる規則」）
- `lean/NoCompiler/Core/Reach.lean`（`Reach`、`Exec`、`ReachP`、`ExecP`、`ReachP.cycle`、`of_reach`）、`Core/Rank.lean`
- `lean/NoCompiler/RV32/Spec.lean`（`Exec`、`VerifiedImg`、`VerifiedImgStop`、`Spec.DoneOrStop`）、`Sem.lean`（`Meets`、`MeetsStop`）、`Step.lean`（`csrRead`）、`Check.lean`（`edgeOk0`、`Fn`、`Prog.okAS`）、`Call.lean`（`Reach.bind`、`Reach.widen`、`VerifiedImg.call_widen`）、`Stop.lean`、`Adequacy.lean`、`Sound/Main.lean`（`point_sound`、`Fn.check_sound_stop_in`）、`Sound/Call.lean`、`Sound/Tail.lean`、`Sound/Nest.lean`、`Sound/Prog.lean`
- `lean/NoCompiler/Typed/SemPartial.lean`（`VerifiedImgP`、`MeetsP`）、`Typed/Sound/Runner.lean`、`Typed/Lang.lean`（`Sig.isPartial`）、`Typed/Check.lean`（`structOk`）、`A64/Sound/Main.lean`（`pointP_sound`、`Fn.check_soundP`）、`A64/Spec.lean`
- `crates/nocompiler-typed/src/rv32/check.rs`、`infer.rs`、`ann.rs`、`lean.rs`、`crates/nocompiler-cli/tests/rv32.rs`
- `docs/isa/trust.md`（IO-3、IO-4、割り込みの仮定、RV64 partial correctness）、`docs/typed/checkers.md`、`docs/typed/syntax.md`、`docs/typed/cli.md`
- `scripts/rv32/coverage.py`、[`coverage.md`](coverage.md) の「U22 の後」
- [`u19-zicsr-design.md`](u19-zicsr-design.md)（`mcycle`、`ets_delay_us`）、[`u20-noreturn-design.md`](u20-noreturn-design.md)、[`u22-callee-cap-design.md`](u22-callee-cap-design.md)（U22b のカーネルの時間）
- `tests/rv32/fixtures/esp32c61.elf`、`esp32c61.txt`、`esp32c61_rev100_rom.elf`、フィクスチャの `.ann`（`esp_crosscore_int_send*`、`vPort*`、`ets_update_cpu_frequency`、`spi_flash_hal_check_status`）
