# U22 の設計案：callee に能力を渡す

2026-12-08 時点。対象はブランチ `feat/rv32-esp32c61` の `a13bf444`。これは設計案で、コードは変更していない。推奨案は RV32 の検査器（`RV32/Check.lean`）とその健全性の証明、信頼の根拠の外にある合成の補題（`RV32/Call.lean`）を変える。`RV32/Spec.lean`、`RV32/Step.lean`、`RV32/Sem.lean`、共有の `Typed`、`.ann` の構文は変えない。ただし U18 の決定（フィールドを持つ関数は呼び出しをしない、[`u18-loaded-ptr-design.md`](u18-loaded-ptr-design.md) の質問 4）を覆す案を含むので、実装は人間の決定の後に始める（`AGENTS.md` の「解釈、範囲の拡大、破壊的変更は、選択肢と推奨案を示して人間の決定を待つ」）。

数え方は 3 通りあり、本文では出所を書き分ける。

- 模型：`scripts/rv32/coverage.py`（`a13bf444`、`--rom tests/rv32/fixtures/esp32c61_rev100_rom.elf --no-build`、既定の `--rules strict` と `--n1-branches all`）。模型を写した作業用のスクリプトで、呼び出しごとの引数レジスタの値の種類（引数、スタックの番地、大域の定数、読んだポインタ、callee の戻り値、不明）と、callee がどの引数レジスタを基底にしてロード・ストアするかを記録した。スクリプトはコミットしていない。模型の数は上限である。
- 測定：`target/release/nocompiler safe check`（U21c の後のビルド。それより新しいソースの変更はない）を作業用の `.ann` で走らせた結果。`.ann` はコミットしていない。`safe prove` は走らせていない。
- 逆アセンブル：`nocompiler safe disasm` の出力とシンボル表（`tests/rv32/fixtures/esp32c61.txt`）から読んだこと。検査器を走らせていないものは「推定」と書く。

## 目的

人間は、U21 の次に広げる規則として「callee に能力を渡す」を選んだ（`AGENTS.md` の 2026-12-08「U21 の後に広げる規則」）。[`coverage.md`](coverage.md) の「U21 の後」では、`--rom` で受理されうる関数が 277 から +12 増え、スタックの番地を渡すことも含めると +18 増える（模型）。阻害要因は `CALLEE:cap`（callee が引数を通してメモリに触れる）と `FRAME:addr-escape`（スタックの番地を呼び出しに渡す、またはメモリに書く）である。停止の経路の検証（U20 の設計の (n4)）の前提でもある。

今の呼び出しの規則（`Fn.callAfter`、`Fn.tailOk`）は、callee の能力を「呼び出し元が覆う大域」に限る（U15b の `calleeSigOk`）。この文書は、引数の借用、スタックの範囲、フィールド、大域を callee に渡すときに何が要るかを調べ、選択肢、推奨案、作業単位、人間が決めることを示す。

## 要点

調べて分かったことのうち、設計の前提を変えるものを先に書く。

1. **模型の数は再現した（模型）。** `--rom` で 277 から `CALLEE:cap` を除くと +12、`FRAME:addr-escape` も除くと +18。唯一の阻害要因は 75（128）、いずれかを持つ関数は 206（263）。`--rom` なしでは 267 から +6（+7）。
2. **+18 は上限で、渡す規則だけで受理できるのは 7 である（測定と逆アセンブル）。** 18 関数を 1 つずつ検査器で調べた（下の「18 関数の分類」）。引数の借用を渡すだけで足りるのは 1（`systimer_hal_init`）、フィールドを渡す規則も要るのが 5（`esp_task_wdt_impl_*` の 3 つ、`modem_clock_modem_*_fe_configure` の 2 つ）、スタックの範囲を渡すのが 1（`esp_panic_handler_disable_timg_wdts`）。大域を渡す規則が要るのが 2（`esp_gpio_reserve`、`esp_mmu_map_init`）。残りの 9 は別の規則が要る。PAU と LP_WDT への書き込み（`ioDeny`、測定）、大域のフィールド (d)、変わるフィールド (a2)、join で保存レジスタに型を書けないこと（`mulShiftAll64`、測定）である。
3. **最も大きい実際の増分（5）は、フィールドを渡す規則で得られ、U18 の決定を覆すことを要する。** callee の署名がフィールドの値をパラメータで書くと、今の `callInst` はパラメータを `in` レジスタからしか決めないので拒否する（測定：`[call] the callee's parameter i is not given by an in register as int(i)`）。さらに、これら 5 つの呼び出し元は渡す範囲のフィールドを自分の署名に持つ必要があり、`fieldless`（U18 の質問 4 の決定）が呼び出しを拒否する。
4. **`FRAME:addr-escape` は模型の代理で、検査器の規則ではない（測定）。** 能力を持たない callee にスタックの番地を数として渡すことは、今も受理される。`esp_panic_handler_disable_timg_wdts` に能力のない callee の署名を与えると `checked` だった。
5. **健全性の境目（Lean のソースから）。** 引数の借用（フィールドなし）を渡すことは、今の `Perm.Nest`（callee の `rd` が呼び出し元の `rd ++ wr` に、`wr` が `wr` に入る）と `VerifiedImg.call`、`call_widen` で足りる。スタックの範囲を渡すと、callee の `wr` が呼び出し元の `P.stk` に入るので `Nest` が成り立たない。呼び出しの時点の sp 以上の `P.stk` のバイトを許す `Nest` の変種と、その合成の補題が要る（`RV32/Call.lean`、信頼の根拠の外）。大域を排他的な引数の借用として渡すことは、U15 の (h1) の下では健全でない。`call_widen` は、呼び出し元が任意にするバイトを callee が読まないことを求める。
6. **ROM の `systimer_hal_init` は名前で選べない（測定）。** ファームウェアにも同じ名前の関数があり、`--function systimer_hal_init` はファームウェアの関数を指す。2 回書くと `REJECTED [set] systimer_hal_init is named twice`、`--assume` では `REJECTED [assume] it is also named as a function of the set`。
7. **停止の経路（n4）は U22 だけでは届かない（模型）。** ファームウェアの `abort` には `LOOP:kept` が残り、ROM の `memset`、`itoa`、`strcat` を呼ぶ（`strcat` は長さの分からない文字列を読む）。`__assert_func` には `FRAME:inconsistent`（揃っていないスタックのアクセス）が残る。どちらも `esp_system_abort` から `panic_abort` の `unimp` に進む。
8. **RV64 の前例は、共有の `Typed` を変えずに写せる（ソース）。** RV64 の検査器は、callee の `borrow` 句を呼び出し元が持つ能力から貸す（`Typed/Check.lean` の `lends`、`lendFrom`、`fieldsLent`、`lendsApart`、`clearLent`、`afterBorrow`）。フレームの番地を取る範囲は `frame F slots k addr [o, o+l)` で書き、プロローグが能力を作る（`framePushNew`）。これは検査器の記録（`CheckBase.Frame`）で、`Sig` には入らない。RV32 の検査器は能力の集合を持たず、借用は署名に固定されているので、RV32 では「署名の借用、スタックの範囲、大域のどれが callee の範囲を覆うか」を呼び出しの点で確かめれば足りる。
9. **callee が番地を持ち続けるかは模型では数えられない（逆アセンブル）。** 模型は引数レジスタの値のストアを記録するが、数とポインタを区別しない。7 つの対象の callee（ROM の `wdt_hal_*`、ROM の `systimer_hal_init`、`modem_clock_hal_enable_*`）と、大域の 2 つの callee（`__atomic_fetch_or_8`、`memcpy` の使い方）は、ポインタの引数をメモリに書かない。定理の意味はこれに依らない（「callee が番地を持ち続ける」）。

## 現状

### 呼び出しの規則が今拒否するもの

`RV32/Check.lean` の呼び出し（`Fn.callAfter`）と末尾呼び出し（`Fn.tailOk`）は、次をすべて求める。

- `calleeSigOk g`：callee の借用はすべて大域（`globCap`：番地と長さが数の、ガードのない、フィールドのない範囲）。`take`、`give`、`partial` はない。
- `f.coverOk g`：callee の大域は、それぞれ呼び出し元の大域に入る（同じか強いモード）。
- `callInst S g`：callee のパラメータは、`in` 句が `int(y)` と書くレジスタの型から決まる。RV64 の `callInst` はバイトのフィールドからも決める（`Typed.fieldInst`）が、RV32 にはない。
- `f.fieldless`：呼び出し元の借用にフィールドがない（U18a）。
- `f.callStackOk S g`：sp が 16 の倍数で、入口の sp を超えず、callee の `stack` が呼び出し元の領域に入る。

呼び出しの後の型（`Fn.afterCall`）は、callee の `out` レジスタと事後条件を足し、保存レジスタとスタックのスロットをそのまま残す。スロットが残るのは、callee が呼び出しの時点の sp より上に触れないからである。

検査器の拒否の文面（測定）：

| 呼び出し元 | 文面 |
| --- | --- |
| `esp_gpio_reserve`（大域を `__atomic_fetch_or_8` に） | `[call] a tail call ...: the callee __atomic_fetch_or_8 has a signature a call cannot use: it borrows a range that is not a global variable` |
| `esp_task_wdt_impl_timer_feed`（フィールドつきの引数を `wdt_hal_*` に） | `[call] the callee's parameter i is not given by an in register as int(i)` |
| `esp_panic_handler_disable_timg_wdts`（スタックの範囲を `wdt_hal_*` に） | 同上 |
| `modem_clock_modem_private_fe_configure`（フィールドの指す範囲を末尾呼び出しで） | `[call] a tail call ...: the callee modem_clock_hal_enable_modem_private_fe_clock has a signature a call cannot use` |

模型（`coverage.py`）の 2 つの阻害要因は次のとおりで、検査器の規則とは 1 対 1 でない。

- `CALLEE:cap`：直接の callee が、引数レジスタの入口の値を基底にしてロードかストアをする（アクセスの種類 `arg_const`、`arg_indexed`）。大域だけに触れる callee は数えない（U15b で許した）。
- `FRAME:addr-escape`：呼び出しか末尾呼び出しの点で、引数レジスタにスタックの番地がある。またはスタックの番地をメモリに書く。callee がそれを使うかは見ない。検査器は、能力のない callee にスタックの番地を渡すことも、スタックの番地を借用に書くことも、今受理する。

### 信頼の根拠が今言うこと

- `Sig.spec`（`RV32/Sem.lean`）：権限は能力ごとに 1 つの範囲（`ro` は読むだけ、`rw` は書ける）とスタック領域。数の範囲の能力（`Cap.constRange`、大域）は `Spec.shared` にも入り、各ステップの後に任意の値になる（U15a）。パラメータを基底にする借用は共有にならない。
- `Sig.Pre`：能力は有効（範囲が `[0, 2^32]` に入り、フィールドが成り立つ）で、`Separated`（`rw` の範囲はほかと交わらない）、どの能力も自分のスタック領域 `[sp - stack, sp)` と周辺レジスタの窓に交わらない。
- `VerifiedImg.call`（`RV32/Call.lean`、信頼の根拠の外）：callee の権限が呼び出し元の権限に入れ子（`Perm.Nest`）で、callee の共有のバイトが呼び出し元の共有のバイトに等しいとき、呼び出し元は callee の `Done` と、callee が書けないバイトが変わらないこと（`VerifiedImg.frame`）を知って続く。`call_widen` は、呼び出し元の共有のバイトのうち callee が持たないものを足すが、callee がそれを読まないこと（`hX`：範囲、スタック領域、窓に入らない）を求める。
- `Perm.Nest` の `wr` は、callee の書ける範囲が呼び出し元の `P.wr` の範囲に入ることを求める。呼び出し元のスタック領域は `P.stk` で、`P.wr` ではない。
- 環境の仮定（`docs/isa/trust.md` の RV32 の節）：割り込みは現在の sp より下だけに書く。ほかのタスク、割り込み、DMA は、関数のバッファと生きたスタックを関数の実行中に書かない（書くバッファは読みもしない）。FIELD-1 は、フィールドを持つ借用についてこれを名指したもの。
- `docs/typed/cli.md` は「a callee is not lent a range of the caller's stack (a callee's only capabilities are global variables, unit U15b)」と書く。

### RV64 と AArch64 の前例

- RV64（`Typed/Check.lean`）：検査器の型 `STy` は、持っている能力の集合 `caps`（識別子と出所つき）を持つ。呼び出しでは、callee の `borrow` 句と `take` 句をパラメータの代入で具体化し、それぞれを持っている能力の 1 つから貸す（`lendFrom`：同じか強いモードで、範囲が入る）。callee の句のフィールドは、持っている能力の同じ番地のフィールドで、型が等しいこと（`fieldsLent`）。同じ能力から貸す 2 つの句は、どちらかが `rw` なら交わらない（`lendsApart`）。呼び出しの後、`rw` で貸した範囲に交わるフィールドを消し（`clearLent`）、callee の出口のフィールドを戻す（`restoreBorrow`）。`take` で貸した能力は callee のものになり、呼び出し元の集合から消える（所有の移転）。関数自身の借用からは `take` で貸せない（`callHeldOk`）。
- RV64 のフレーム：`frame F slots k, … addr [o, o+l), …` は、プロローグ（`addi sp, sp, -F`）が番地を取る範囲ごとに `rw` の能力を作り（`framePushNew`）、エピローグがその能力を全部取り戻すことを求める（`framePopCaps`）。これで callee に貸したフレームの範囲が呼び出しの後に戻ることを確かめる。`Frame` は検査器の記録（`Typed/CheckBase.lean`）で、`Sig` と `Sem` には入らない。
- AArch64（`A64/Check.lean`）：静的な能力について `Typed.Fn.lends` と `lendsApart` をそのまま使う（`A64/Sound/CallOwn.lean`）。
- RV32 との違い：RV32 の検査器は持っている能力の集合を持たない。借用は署名に固定で、関数の実行中ずっと同じである（`loadOk`、`storeOk` は署名の借用を見る）。スタックは「入口の sp 足す定数」のスロットで扱う（U8）。したがって RV32 では、識別子の管理なしに「callee の範囲を何が覆うか」を呼び出しの点で確かめれば足りる。所有の移転（`take`、`give`）は能力の集合を要るので、この形には入らない。共有（U15 の (h1)）は RV32 だけの概念で、RV64 に前例はない。

## 実際の呼び出し

### 渡すものの種類（模型）

`CALLEE:cap` を持つファームウェアの関数（206）について、能力のある callee に渡す引数（callee が基底に使う引数レジスタ）の値の種類を数えた。1 つの関数が複数の種類を渡すことがある。

| 渡すもの | 渡す関数 | そのうち callee が書く | 呼び出しの点 |
| --- | --- | --- | --- |
| 自分の引数（の借用） | 92 | 47 | 179 |
| スタックの番地 | 66 | 52 | 133 |
| 読んだポインタ | 55 | 22 | 122 |
| 大域の番地 | 37 | 15 | 101 |
| callee の戻り値 | 23 | 12 | 44 |
| 不明 | 20 | 9 | 37 |

渡すものが 1 種類だけの関数は、引数 56、スタック 34、読んだポインタ 27、大域 12。`CALLEE:cap` が唯一の阻害要因の 75 関数では、引数だけを渡すものが 36。

`FRAME:addr-escape` を持つ 132 関数のうち、66 はスタックの番地をそれを基底に使う callee に渡し、残りの 66 は使わない callee（ROM の表の項 `__call_*`、レジスタ越しの呼び出し、模型が受理しない callee）に渡す。9 関数はスタックの番地をメモリにも書く。

### 18 関数の分類

模型の +18 を 1 つずつ調べた。「検査器」の欄は測定、それ以外は逆アセンブルか推定である。「能力のない署名」は、callee に `in` 句だけの署名を与えて呼び出し元を調べたもの（呼び出し元のほかの命令が通るかを見る）。「区分」は下の選択肢の記号。

| 関数 | 渡すもの（callee） | 検査器 | ほかに要るもの | 区分 |
| --- | --- | --- | --- | --- |
| `systimer_hal_init` | 自分の引数の 4 バイト（`rw`）を ROM の `systimer_hal_init`（`__call_systimer_hal_init` 経由。`*hal = &SYSTIMER` と SYSTIMER への `sw`）に | ROM の ELF を `FILE` に渡すと、callee は `borrow h ↦ bytes[4] rw` で単独に `checked`（`peripheral writes SYSTIMER`）。ファームウェアの ELF では ROM の実装を名指せず、閉じた集合を作れない（要点 6） | CLI で ROM の実装を名指す | L1 |
| `esp_task_wdt_impl_timer_feed` | 引数 `obj` の 8 バイト（`twdt_ctx_hard_t` の先頭の `wdt_hal_context_t`：`+0` の `inst`、`+4` の `dev`）を ROM の `wdt_hal_write_protect_disable`、`wdt_hal_feed`、`wdt_hal_write_protect_enable` に | 能力のない署名で呼び出し元は `checked`。callee の 3 つはそれぞれ単独に `borrow h ↦ bytes[8] ro {0: int(i), 4: int(d)}`、`1 ≤ i ≤ 2`、`d` が TIMG0 か TIMG1 で `checked`（`peripheral writes TIMG0, TIMG1`） | フィールドからのパラメータ、呼び出し元のフィールドと呼び出し | L2 |
| `esp_task_wdt_impl_timer_restart` | 同じ範囲を `wdt_hal_enable` にも | 能力のない署名で `checked`。`wdt_hal_enable` は上と同じ署名で単独に `checked` | 同上 | L2 |
| `esp_task_wdt_impl_timeout_triggered` | 同じ範囲を `wdt_hal_handle_intr` にも | 能力のない署名で `checked`。`wdt_hal_handle_intr` は上と同じ署名で単独に `checked` | 同上 | L2 |
| `modem_clock_modem_adc_common_fe_configure` | `lw a0, 0(a0)` で読んだ `ctx->hal` の指す 8 バイトを、末尾呼び出しで `modem_clock_hal_enable_modem_common_fe_clock`（フィクスチャ、定数のフィールド 2 つ）に | 能力のない署名で `checked`。フィクスチャの署名では `[call] ... a signature a call cannot use` | 呼び出し元の 2 つ目の借用（基底がフィールドの値）とそのフィールド、末尾呼び出しの `fieldless` | L2 |
| `modem_clock_modem_private_fe_configure` | 同じ形で `modem_clock_hal_enable_modem_private_fe_clock` に | 同上 | 同上 | L2 |
| `esp_panic_handler_disable_timg_wdts` | フレームの `sp+0` の 8 バイト（`sw` で `1` と `0x60008000`）と `sp+8`（`2` と `0x60009000`）を、ROM の wdt の 3 関数に `ro` で | 能力のない署名で `checked`。callee は上と同じ署名で `checked` | スタックの範囲を渡す、スロットの型からフィールド | L3 |
| `esp_gpio_reserve` | 大域 `s_reserved_pin_mask`（8 バイト）を末尾呼び出しで `__atomic_fetch_or_8`（フィクスチャ、`borrow p ↦ bytes[8] rw`）に | 拒否は呼び出しの 1 つだけ。callee とその callee 2 つは `checked` | 大域を渡す | L4 |
| `esp_mmu_map_init` | 大域 `s_mmu_ctx + 4`（40 バイト、書く）とフレームの 40 バイト（読む）を `memcpy` に。`abort` と `__assert_func` も呼ぶ | 未検査（大域の `.ann` が大きい） | L3、L4、`memcpy` の証明（ループ） | L3+L4（推定） |
| `mulShiftAll64` | フレームの 8 バイトを 2 回 `__umul128` に `rw` で（積の上位を書く） | `__umul128` は `bytes[8] rw` で `checked`。呼び出し元は能力のない署名でも `+0x124` で `[annotation] s4 cannot be annotated`（2 つの経路で `s4` が `sh` と `0`） | L3 と、join で保存レジスタに型を書く規則 | 他 |
| `PAU_instance` | 大域 `pau_hal.1`（`dev` のフィールド）を `pau_hal_set_regdma_wait_timeout` に | callee は `{0: int(0x60093000)}` で `+0x28` の `sw` が `[store]`（PAU は `ioDeny`） | 大域のフィールド (d)、PAU を開ける | 他 |
| `__esp_sys_init_fn_init_disable_rtc_wdt` | フレームの `{inst, &LP_WDT}` を wdt の 3 関数に | callee は `{0: int(0), 4: int(0x600B1C00)}` で `+0xe` の `sw` が `[store]`（LP_WDT は `ioDeny`） | LP_WDT を開ける | 他 |
| `esp_panic_handler_feed_wdts` | フレームの TIMG0、TIMG1 と、大域 `rtc_wdt_ctx`（RWDT）を wdt の関数に | 未検査 | (d)、LP_WDT | 他（推定） |
| `reconfigure_ticks` | 大域 `iwdt_context` を wdt の関数に | 未検査 | (d) | 他（推定） |
| `tick_hook` | `reconfigure_ticks` への末尾呼び出し | 未検査 | (d) | 他（推定） |
| `esp_timer_impl_early_init` | 大域 `systimer_hal` を systimer の ROM 関数に（callee は `hal->dev` を読む）、フレームの `ops` を `systimer_hal_set_tick_rate_ops` に | 未検査 | (d) | 他（推定） |
| `check_chip_pointer_default` | `*a0` が 0 なら大域 `esp_flash_default_chip` を読んで `*a0` に書き、それを `esp_flash_chip_driver_initialized` に | 未検査 | 変わるフィールド (a2)、大域から読んだポインタ | 他（逆アセンブル） |
| `prvCopyDataFromQueue` | `pcReadFrom`（関数が `+12` に書く）の指す範囲を `memcpy` に | 未検査 | (a2) | 他（逆アセンブル） |

まとめ：L1 で 1、L2 で 5、L3 で 1、合わせて 7（`--rom` で 277 から 284）。`--rom` なしでは、ROM の callee を持たない `modem_clock_modem_*_fe_configure` の 2 つだけが増える。L4 を足すと `esp_gpio_reserve`（測定）と `esp_mmu_map_init`（推定）の 2 つ。

`MEM:loaded-ptr-call`（フィールドを持つ関数の呼び出し）だけを除くと +4（`pmu_hp_system_init`、`pmu_lp_system_init`、`spi_flash_hal_configure_host_io_mode`、`spi_flash_hal_gpspi_configure_host_io_mode`。模型）。4 つとも呼ぶのは `abort` か `__assert_func` だけで、検査器の `stopOk` は `fieldless` を見ない。模型は停止の呼び出しにも `fieldless` を当てているので、模型の欠陥と推定する（ソースを読んだ。検査器は走らせていない）。`spi_flash_hal_gpspi_configure_host_io_mode` のフィールドは SPI2 を、`spi_flash_hal_configure_host_io_mode` のフィールドはおそらく MSPI1 を指し（フィクスチャの `spi_flash_hal_check_status.ann` は同じ文脈の `+4` を `0x60003000` とする）、どちらも `ioDeny` の範囲なので、直してもおそらく受理されない（逆アセンブル、推定）。

## 渡すと何が要るか

### 引数の借用を渡す

呼び出し元の借用 `b'`（`[B', B'+L')`）から、callee の借用 `b` を θ で具体化した `[B, B+L)` を貸す。

- 範囲：`B' ≤ B`、`B + L ≤ B' + L'`、`0 ≤ L` が事実から従う。callee が `rw` なら `b'` も `rw`。
- 分離：callee の `Sig.Pre` の `Separated` のため、貸す範囲のうち `rw` のものは、ほかの貸す範囲（callee の大域を含む）と交わらない。数で決まらないものは事実から示す。
- 呼び出し元の大域との分離：callee の権限に入るバイトが呼び出し元の共有のバイトなら、`call_widen` の `hX` が成り立たない（callee はそのバイトが変わらないと仮定して読む）。呼び出し元の `rw` の引数の借用は `Separated` で大域と交わらないが、`ro` 同士は交わりうる。貸す範囲が呼び出し元のどの数の範囲とも交わらないことを事実から示す規則が要る。U18 の「フィールドのバイトが数の範囲と交わらないことは検査器が示す」と同じ形である。
- callee の `Sig.Pre` のほかの条件：範囲が `[0, 2^32]` に入る、callee のスタック領域と交わらない（呼び出し元の借用は呼び出し元のスタック領域と交わらず、callee のスタック領域はその中にある）、窓と交わらない（呼び出し元の `Pre`）。どれも呼び出し元の `Pre` から従う。
- 合成：callee の `rd` は呼び出し元の `rd ++ wr` に、`wr` は `wr` に入るので、今の `Perm.Nest` と `VerifiedImg.call`（大域があれば `call_widen`）で足りる。
- 呼び出しの後：呼び出し元の借用は署名に固定なので変わらない。スロットは、callee がスタック領域の sp より上に書けないので残る。
- 末尾呼び出し：同じ規則で貸せる。ROM の表の項 `__call_X` は実装の署名で集合に入り、実装への末尾呼び出しで同じ借用を 1 対 1 で貸す（`--rom` で必要になる）。

### スタックの範囲を渡す

callee の借用を θ で具体化した範囲が `[sp₀ + c, sp₀ + c + n)`（`sp₀` は入口の sp）なら、呼び出し元のフレームの範囲を貸す。

- 範囲：呼び出しの点の sp を `e` として、`e ≤ sp₀ + c`、`c + n ≤ 0`。つまり、範囲は呼び出し元のスタック領域の、呼び出しの時点の sp 以上にある。callee のスタック領域 `[e - stack_g, e)` とは交わらないので、callee の `Sig.Pre` の「能力が自分のスタック領域に交わらない」が成り立つ。
- 合成：callee の `wr` が呼び出し元の `P.stk` に入るので、今の `Perm.Nest` は成り立たない。次の変種が要る：callee の範囲は、呼び出し元の `rd ++ wr` に入るか、`P.stk` のうち呼び出しの時点の sp 以上に入る。`Step.nest_up` と `Step.nest_down` の対応は次の理由で保たれる。callee の実行中の sp はつねに `[e - stack_g, e]` にある（callee の `spOk`）。貸したバイト `x ≥ e` は、その範囲のどの sp についても `P.stackAt sp x` を満たすので、callee が `Pg.wr` で許されるアクセスは `P` でも許される。`P.lost sp sp' x` は `¬ P.stackAt sp' x` を要るが `sp' ≤ e ≤ x` なので起きず、`P.gained` も同様に起きない。`Pg` はそのバイトを `stk` に持たないので、`Pg` でも havoc しない。したがって U8-5 と U8-6 の havoc は、callee の実行中に貸したバイトには起きない。
- 割り込み：貸したバイトは呼び出しの間ずっと現在の sp 以上にある。環境の仮定（割り込みは現在の sp より下だけに書く）で覆われ、新しい仮定は要らない。
- 呼び出しの後：`ro` で貸した範囲は callee が書けないので、`VerifiedImg.frame` からスロットが残る。`rw` で貸した範囲に交わるスロットは消す。
- 末尾呼び出し：貸せない。`tailOk` は sp が `sp₀` に戻っていることを求め（`keptOk`）、フレームは callee のスタック領域の外（上）にもなく、呼び出し元の領域は返った後に意味を持たない。
- 呼び出し元の側に番地を取る範囲を書く構文は要らない。RV32 の検査器は sp を `sp₀ + 定数` で追うので、貸す範囲は呼び出しの点で式から分かる。RV64 の `frame ... addr` はプロローグで能力を作るための構文で、RV32 は能力の集合を持たない。RV32 の `.ann` の読み込み（`rv32/ann.rs`）は `frame` を受け付けない（ソース）。

### フィールドを渡す

callee の借用にフィールド `{o: int(t)}` があると、`Sig.Pre` は入口でその語が `t` であることを求め、FIELD-1 は callee の実行中に他の主体がその範囲を書かないことを仮定する。

- パラメータの決め方：`t` が callee のパラメータ `y` だけなら、`y` を `in` レジスタから決められない。呼び出し元がその番地に持つフィールドの型、またはスロットの型から決める（RV64 の `fieldInst` を語のフィールドに広げたもの。信頼しない手がかりで、`callAfter` が具体化の後に `Pre` を確かめる）。
- 確かめること：呼び出し元の借用の同じ番地にフィールドがあり、型が等しい（RV64 の `fieldsLent`）。スタックから貸すなら、その番地の 4 バイトのスロットの型が等しい。
- 呼び出し元のフィールド：引数の借用から貸すなら、呼び出し元は自分の署名にそのフィールドを持つ必要がある。U18a の `fieldless` はフィールドを持つ関数の呼び出しを拒否する。理由は「callee が呼び出し元の借用するメモリに書きうる」（U18 の質問 4）だった。U22 の後、callee が書けるのは、`rw` で貸した範囲、呼び出し元が覆う大域（数の範囲で、フィールドとは交わらないことを検査器が示している）、callee のスタック領域、窓だけである。`rw` で貸す範囲が呼び出し元のフィールドの語に交わらなければ、`VerifiedImg.frame` からフィールドの語は呼び出しの後も同じで、凍ったフィールドの意味（どの点でも同じ値）が保たれる。`fieldless` を「`rw` で貸す範囲はフィールドの語に交わらない」に置き換えられる。
- FIELD-1 との関係：引数の借用から `ro` で貸した範囲については、callee の FIELD-1 は呼び出し元の FIELD-1 と同じ範囲の同じ期間を言う。スタックから貸した範囲は、割り込みの仮定と「生きたスタックをほかの主体は書かない」で覆われる。
- `rw` で貸す範囲にフィールドがあるとき：callee の出口のフィールド（`outFields`）が入口と同じなら、呼び出しの後もフィールドが成り立つ。RV32 の `borrowOk` は出口のフィールドを「なし」か「入口と同じ」に限る。対象の 7 関数はどれも `ro` で貸すので、U22 では `rw` で貸す範囲のフィールドを拒否してよい。

### 大域を渡す

呼び出し元の大域（`Cap.constRange`、各ステップの後に任意）を、callee のパラメータを基底にする借用として貸す場合である。

- callee の `Meets` は、その範囲を共有として持たない。callee が範囲を読み、その値が実行中に変わらないことに依って安全なら、実機では偽になる。U15a で「番地を 1 つに固定した借用」を Rust で拒否したのと同じ問題で、`call_widen` の `hX`（呼び出し元が任意にするバイトを callee が読まない）が成り立たない。
- 抜け道 1（信頼の根拠を変えない）：RV32 の検査器は、フィールドのない借用から読んだ値をつねに任意の語として型付ける（`loadTyOf` に `fieldTy` が `none` を渡す）。したがって「検査器が受理した関数は、フィールドのない借用の範囲を共有に足しても `VerifiedImg` を満たす」という補題（`check` から）は成り立つ見込みが高い。ただし今の合成（`Prog.soundASStop`、`RV32/Sound/Prog.lean`）は callee の `MeetsStop` を使い、`check` の中身を見ない。補題を使うには、閉じた集合の帰納法を強い命題で回す必要がある。`--assume` の callee には `Meets` しかないので、大域を貸せない。
- 抜け道 2（信頼の根拠を変える）：RV32 の `Sig.spec` の `shared` に、`.ann` で印を付けたパラメータの借用を足す（共有の `Typed.Sig` は変えず、印は RV32 の記録に持つ）。または、フィールドのない借用をすべて共有にする。後者は今のすべての RV32 の定理の文面を変える（安全性は強くなるが、`ro` の範囲について枠の性質が弱くなる）。
- 対象は `esp_gpio_reserve` と `esp_mmu_map_init` の 2 つ。大域のフィールド (d) と一緒に設計するほうが、大域についての判断を 1 か所にまとめられる。

### callee が番地を持ち続ける

callee が貸された番地を大域や自分の `rw` の借用に書いて返ると、呼び出し元が返った後にほかの主体がその番地に書くことがありうる（FreeRTOS のリストにスタック上の項目をつなぐ、セマフォとスタック上の構造体を別のタスクに渡す）。

- 定理の意味：各関数の定理は「その実行の間のアクセスが権限に入る」で、ポインタの値の行き先は述べない。持ち続けることで定理が偽になることはない。
- 仮定への影響：呼び出し元の実行中に、ほかの主体が持ち続けられた番地を通して呼び出し元のバッファか生きたスタックに書くと、今の環境の仮定（「ほかのタスク、割り込み、DMA は関数のバッファと生きたスタックを書かない」）が破れる。新しい仮定は要らないが、貸した範囲についてこの仮定がもっともらしいかは、callee が番地を持ち続けるかに依る。
- 今の状態：スタックの番地を能力のない callee に数として渡すことは今も受理され（測定）、callee が大域の `rw` を持てばそこに書けるので、この問題は U22 の前からある。
- 確かめ方：閉じた集合の callee は検査器が型を持つので、Rust で「借用のパラメータを含む型の値をメモリに書く」ストアを見つけられる。式は線形なので、`xor` などで隠した値は見えない（発見法で、定理の外）。
- 対象の callee はどれもポインタの引数をメモリに書かない（逆アセンブル、要点 9）。

### 戻った後に分かること

- `rw` で貸したバイトは任意の値とする（スロットを消す）。callee の事後条件でメモリの値を述べる構文は RV32 にない（出口のフィールドは「なし」か「入口と同じ」）。対象の 7 関数は、戻った後に貸したバイトの値を使わないか（wdt、modem は `ro`）、使っても数として扱う（`mulShiftAll64` の積の上位）。
- `ro` で貸したバイトは変わらない（`VerifiedImg.frame`）。スロットとフィールドが残る。

### 空虚になる経路

U9 の P1〜P5（[`phase5-widening-design.md`](phase5-widening-design.md)）は callee の契約が空虚になる経路で、U9〜U20 で閉じた。能力を渡すことで新しく生じうるものを挙げる。

- V1（閉じた集合の callee）：呼び出し元は callee の `Pre`（借用の条件を含む）を呼び出しの点で示すので、示せなければ拒否になり、空虚にはならない。callee の `pre_sat` は今のとおり callee ごとに出る。
- V2（`--assume` の callee）：借用を持つ callee の実際のバイトについて契約を仮定すると、callee が借用の外に触れれば契約はモデルの中で偽になる（P5 と同じ形）。発見法（`rv32::assume::screen`）は定数の番地しか見ないので、パラメータを通したアクセスが範囲に入るかを確かめられない。U22 では `--assume` の callee の借用を今のとおり拒否する。
- V3（ROM の名前の衝突）：ROM の実装が名指せないので、`--function` で選んだのがファームウェアの関数だと気付かずに集合を組むことはない（`[set] named twice` で止まる。測定）。空虚にはならない。

## 選択肢

### (L1) 引数の借用を渡す（フィールドなし）

- 変えるもの：`calleeSigOk` は、パラメータを基底にする借用（ガードなし、`heap` なし、フィールドなし）を許す。`Fn.lendOk`（新設）は、callee の各借用を θ で具体化し、呼び出し元の借用か大域（今の `coverOk`）が覆うこと、`rw` の範囲同士とほかの範囲が交わらないこと、呼び出し元の数の範囲と交わらないことを事実から確かめる。`callAfter` と `tailOk` がそれを呼ぶ。`afterCall` は変えない。`RV32/Sound/Call.lean` の `callee_cover`、`nest_glob` を、パラメータの借用を含む形に広げる（`Perm.Nest` の `rd`、`wr`、callee の `Sig.Pre`）。Rust の `rv32/check.rs` を同じに直す。CLI に ROM の実装を名指す方法を足す（質問 7）。
- 信頼の根拠：変えない。`VerifiedImg.call` と `call_widen` をそのまま使う。
- 仮定：なし（今の環境の仮定のまま）。
- 増えるもの：`systimer_hal_init`（+1、CLI の変更の後）。ROM の表の項 `__call_*` の末尾呼び出しがすべて通るようになるので、L2、L3 の前提になる。
- 危うさ：呼び出し元の `ro` の借用と大域が交わる場合（上の「呼び出し元の大域との分離」）。規則で事実を求めて閉じる。

### (L2) フィールドを渡す

- 変えるもの：L1 に加え、`calleeSigOk` はフィールドのある借用（語のフィールド、型はパラメータか数）を許す。`callInst` は `in` レジスタで決まらないパラメータを、呼び出し元がその番地に持つフィールドの型から決める（信頼しない）。`Fn.fieldsLent`（新設）は、callee のフィールドごとに呼び出し元の同じ番地のフィールドがあり型が等しいことを確かめる。`f.fieldless` を、`rw` で貸す範囲が呼び出し元のフィールドの語と交わらないことに置き換える（呼び出しと末尾呼び出し）。`rw` で貸す範囲のうちフィールドを持つものは拒否する。健全性では、callee の `Pre` のフィールドを呼び出し元のフィールドの不変条件から示し、呼び出しの後のフィールドを `VerifiedImg.frame` から示す。
- 信頼の根拠：変えない。U18 の質問 4 の決定（フィールドを持つ関数は呼び出しをしない）を覆す（質問 2）。
- 仮定：FIELD-1 のまま。callee の FIELD-1 は、呼び出し元の FIELD-1（引数の借用から貸すとき）か、生きたスタックについての環境の仮定（L3 でスタックから貸すとき）に含まれる。
- 増えるもの：`esp_task_wdt_impl_timer_feed`、`esp_task_wdt_impl_timer_restart`、`esp_task_wdt_impl_timeout_triggered`、`modem_clock_modem_adc_common_fe_configure`、`modem_clock_modem_private_fe_configure`（+5）。
- 危うさ：呼び出し元が `rw` で貸した範囲を callee が書き、それが呼び出し元のフィールドの語だった場合。規則（交わらないこと）で閉じる。フィールドの値が周辺レジスタの番地なら、callee の `ioDeny` の検査がそれを見る（PAU と LP_WDT は拒否された。測定）。

### (L3) スタックの範囲を渡す

- 変えるもの：L1 に加え、`Fn.lendOk` は callee の範囲が `[sp₀ + c, sp₀ + c + n)` で、呼び出しの点の sp 以上、`c + n ≤ 0` のものをスタックから貸す（`ro` も `rw` も）。`afterCall` は `rw` で貸した範囲に交わるスロットを消す。L2 があれば、スロットの型から callee のフィールドとパラメータを決める。`tailOk` はスタックから貸すものを拒否する。`RV32/Call.lean` に `Perm.Nest` の変種（callee の範囲が呼び出しの時点の sp 以上の `P.stk` に入ってよい）と、それによる `VerifiedImg.call` と `call_widen` の版を足す（信頼の根拠の外）。`docs/typed/cli.md` の「a callee is not lent a range of the caller's stack」を直す。
- 信頼の根拠：変えない。
- 仮定：なし。貸したバイトは呼び出しの間ずっと現在の sp 以上にあり、割り込みの仮定で覆われる。
- 増えるもの：`esp_panic_handler_disable_timg_wdts`（+1。callee の署名にフィールドがあるので (L2) も要る。(L2) なしでは 0）。`mulShiftAll64` は join の規則も要る。スタックの番地をそれを使う callee に渡す 66 関数（模型）の前提で、停止の経路（`abort` は自分のフレームを `memset`、`itoa`、`strcat` に渡す）の前提でもある。
- 危うさ：callee が貸された番地を持ち続け、呼び出し元が返った後にほかの主体がそこへ書くこと（上の「callee が番地を持ち続ける」）。定理は偽にならないが、環境の仮定のもっともらしさに関わる（質問 4）。

### (L4) 大域を渡す

- (g0) 拒否を続ける。増分 0。
- (g1) 検査器が受理した関数について「フィールドのない借用の範囲を共有に足しても `VerifiedImg` を満たす」補題を `check` から証明し、閉じた集合の合成をそれで回す。大域は、閉じた集合の callee のフィールドのない借用にだけ貸せる。信頼の根拠は変えない。健全性の証明の各規則が、追加の共有のバイトの havoc を通す必要があり、作業は大きい。
- (g2) RV32 の記録に「共有の借用」の印を持ち、`Sig.spec` の `shared` に足す（`RV32/Sem.lean` の変更、信頼の根拠の変更）。`.ann` に RV32 だけの行（例：`shared p`）を足す。印のある借用はフィールドを持てない。
- (g3) フィールドのない借用をすべて共有にする（`RV32/Sem.lean` の変更）。今の RV32 のすべての定理の文面が変わる。
- 増えるもの：`esp_gpio_reserve`（測定で拒否は呼び出しの 1 つだけ）、`esp_mmu_map_init`（L3 と `memcpy` の証明も要る。推定）。

### (T) 所有の移転（`take`、`give`）

RV32 の検査器に、持っている能力の集合と識別子を足す（RV64 の `STy.caps`）。`Sig.Post` の Pool の条件は `RV32/Sem.lean` にすでにある。対象の 18 関数に、所有の移転を要るものはない（逆アセンブル）。ヒープ（`heap`、トークン）は今の RV32 の検査器が拒否する。U22 では扱わない。

### (A) `--assume` の callee に借用を許す

V2 の空虚の危うさがある。発見法は定数の番地しか見ない。今の模型では、`--assume` の callee を許しても候補は増えない（`--rom` なしで 267、`--rom` で 277。[`coverage.md`](coverage.md) の「U21 の後」、模型）。対象の 7 関数の callee はどれも閉じた集合で検査できる（測定：ROM の wdt の 3 関数、`modem_clock_hal_enable_*`、`__umul128`、`__atomic_fetch_or_8`）。U22 では許さない。

### 比較

| | 信頼の根拠 | 共有の `Typed` | U18 の決定 | 増分（`--rom`、277 から） | 主な危うさ |
| --- | --- | --- | --- | --- | --- |
| (L1) | 変えない | 変えない | そのまま | +1（CLI の変更の後） | `ro` の借用と大域の交わり（規則で閉じる） |
| (L1)+(L2) | 変えない | 変えない | 質問 4 を覆す | +6 | `rw` の貸しとフィールドの交わり（規則で閉じる） |
| (L1)+(L2)+(L3) | 変えない | 変えない | 質問 4 を覆す | +7 | 番地を持ち続ける callee（仮定のもっともらしさ） |
| 上に (L4)(g1) | 変えない | 変えない | 質問 4 を覆す | +9（推定） | 健全性の証明の作業量 |
| 上に (L4)(g2) | 変える（`Sem`） | 変えない | 質問 4 を覆す | +9（推定） | 印の付け忘れは拒否になるだけ |
| (T) | 変えない | 変えない | | 0 | |

## 推奨

(L1)、(L2)、(L3) を U22 で入れ、(L4) は大域のフィールド (d) と一緒に後で決める。理由は次のとおり。

- 3 つとも信頼の根拠と共有の `Typed` を変えずに入る。変わるのは検査器、健全性、信頼しない合成の補題、CLI である。
- 渡す規則だけで受理できる 7 関数のうち 5 つが (L2) に依る。(L2) なしの (L1)+(L3) は +1 にしかならない（`esp_panic_handler_disable_timg_wdts` の callee もフィールドを持つ）。(L2) は U18 の質問 4 を覆すが、そのときの懸念（callee が呼び出し元の借用に書く）は、`rw` で貸す範囲がフィールドに交わらないことを求める規則で閉じる。
- (L3) の増分は 1 だが、スタックの番地を使う callee に渡す 66 関数と停止の経路の前提で、合成の補題は信頼の根拠の外に置ける。
- (L4) は U15 の (h1) とぶつかり、(g1) は作業が大きく、(g2) と (g3) は信頼の根拠を変える。増分は 2 で、大域についての判断は (d) と同じ場所でするほうがよい。
- 番地を持ち続ける callee は、定理を偽にしないが仮定に関わるので、`trust.md` に名前を付けて書き、スタックを貸す callee について Rust の発見法で拒否する（質問 4）。

実際の増分の見込みは、`--rom` で 277 から 284（+7）、`--rom` なしで 267 から 269（+2）である（測定と逆アセンブル。`safe prove` はまだ）。

## 作業単位

各単位は、既存の RV64、AArch64、RV32 のビルドとテストが通り、CI の `core` で `safe prove` が対象を `proved` にした時点で終わる。

### U22a：引数の借用を渡す（L1）と ROM の実装の名指し

- Lean：`calleeSigOk` の拡張、`Fn.lendOk`、`callAfter` と `tailOk`。`RV32/Sound/Call.lean` と `Sound/Tail.lean` の証明。`TypedTests` に手書きの parcel：`ro` を貸す、`rw` を貸す、借用より広い範囲を貸すと拒否、`ro` の借用から `rw` を貸すと拒否、交わる 2 つの `rw` を貸すと拒否、大域と交わりうる `ro` を事実なしに貸すと拒否。
- Rust：`rv32/check.rs` を同じに直す。CLI で ROM の実装を名指す（質問 7）。拒否の文面に、渡せない理由（覆う借用がない、モードが弱い、交わる）を書く。
- 対象：ファームウェアの `systimer_hal_init` と ROM の `systimer_hal_init`（と表の項）の閉じた集合を `proved`。
- 終わりの確認：上の `proved`、今の `proved` の関数がすべて `proved` のまま（`safe_prove_proves_firmware_functions` と CI のテスト）。

### U22b：フィールドを渡す（L2）

- Lean：`callInst` のフィールドからの具体化、`Fn.fieldsLent`、`fieldless` の置き換え。健全性で callee のフィールドの `Pre` と、呼び出しの後のフィールド。`TypedTests`：フィールドを貸す、型の違うフィールドを貸すと拒否、フィールドの語に `rw` を貸すと拒否、フィールドを持つ関数が呼び出しをする。
- Rust：同じ。
- 対象：`esp_task_wdt_impl_timer_feed`、`esp_task_wdt_impl_timer_restart`、`esp_task_wdt_impl_timeout_triggered`（ROM の `wdt_hal_*` と表の項と）、`modem_clock_modem_adc_common_fe_configure`、`modem_clock_modem_private_fe_configure`（フィクスチャの `modem_clock_hal_enable_*` と）を `proved`。
- 終わりの確認：上の 5 関数の `proved`。`PAU_instance` の callee と `__esp_sys_init_fn_init_disable_rtc_wdt` の callee が `ioDeny` で拒否されることを CI のテストに入れる。

### U22c：スタックの範囲を渡す（L3）

- Lean：`RV32/Call.lean` に `Perm.Nest` の変種と `VerifiedImg.call`、`call_widen` の版（信頼の根拠の外）。`Fn.lendOk` のスタックの場合、`afterCall` のスロットの扱い、スロットの型からのフィールド。`TypedTests`：フレームを `ro` と `rw` で貸す、呼び出しの時点の sp より下を貸すと拒否、末尾呼び出しでスタックを貸すと拒否、`rw` で貸したスロットを戻った後に読むと任意の語。
- Rust：同じ。番地を持ち続ける callee の発見法（質問 4）。
- 対象：`esp_panic_handler_disable_timg_wdts`（ROM の wdt の 3 関数と）を `proved`。
- 終わりの確認：上の `proved`。`docs/typed/cli.md` と `trust.md` の文面。

### U22d：模型と文書

- `coverage.py`：渡すものの種類で `CALLEE:cap` を分ける（引数、スタック、大域、読んだポインタ、戻り値、不明）。読んだポインタの指す範囲を渡す呼び出し元にフィールドが要ることを数える。`FRAME:addr-escape` を、スタックの番地をそれを使う callee に渡すときだけにする。停止の呼び出しに `fieldless` を当てない（4 関数、上の段落）。join で保存レジスタが経路ごとに違う関数を新しい阻害要因にする（`mulShiftAll64`）。自己検査に U22a〜c の結果を足す。
- [`coverage.md`](coverage.md) に「U22 の後」、この文書に各単位の完了と「U22 のまとめ」。
- 終わりの確認：自己検査が `--rom` の有無とも通り、候補が 277 から 284 になる（模型）。

停止の経路（n4）は U22 の対象にしない。`abort` の `LOOP:kept`、ROM の `strcat` の長さ、`__assert_func` の `FRAME:inconsistent`、`panic_abort` の `unimp` が残る（要点 7）。U22c の後に `coverage.py` で数え直して記録する。

## 人間が決めること

1. U22 の範囲
   - (a) (L1)、(L2)、(L3)。信頼の根拠と共有の `Typed` は変えない（推奨。+7）
   - (b) (L1) だけ（+1）
   - (c) (L1) と (L3)。U18 の決定はそのまま（+1）
   - (d) (a) に (L4) も
2. U18 の質問 4（フィールドを持つ関数は呼び出しをしない）
   - (a) 覆す。`rw` で貸す範囲が呼び出し元のフィールドの語と交わらないときに、フィールドを持つ関数の呼び出しと末尾呼び出しを許す。`rw` で貸す範囲にフィールドがあれば拒否する（推奨）
   - (b) 覆さない（(L2) の 5 関数は増えない）
   - 元の決定の行は `AGENTS.md` に残し、経緯を書き足す
3. 大域を callee の引数の借用に貸すこと
   - (a) U22 では拒否のまま。大域のフィールド (d) と一緒に後で決める（推奨）
   - (b) (g1) 受理した関数がフィールドのない借用を共有にしても成り立つ補題で、閉じた集合だけ許す（信頼の根拠は変えない）
   - (c) (g2) RV32 の記録に共有の借用の印を持ち、`Sig.spec` の `shared` に足す（信頼の根拠の変更）
   - (d) (g3) フィールドのない借用をすべて共有にする（今の定理の文面がすべて変わる）
4. callee が貸された番地を持ち続けること
   - (a) `trust.md` に LEND-1（callee に貸した範囲を、呼び出し元の実行中にほかの主体が書かない。今の環境の仮定を貸した範囲について名指したもの）を書く。Rust の発見法で、借用のパラメータを含む型の値をメモリに書く callee にスタックを貸すことを拒否する（推奨）
   - (b) LEND-1 を書くだけ
   - (c) 何もしない（今の仮定に含まれる）
5. `--assume` の callee の借用
   - (a) U22 でも拒否のまま（推奨。V2）
   - (b) 許し、出力と台帳に並べる
6. `rw` で貸した範囲の、戻った後の値
   - (a) 任意の値（スロットを消す）（推奨）
   - (b) callee の出口のフィールドで値を述べる（構文と `borrowOk` の変更が要る）
7. ROM の実装がファームウェアの関数と同じ名前のとき
   - (a) `--function rom:NAME` と `--assume rom:NAME=FILE` で ROM の実装を名指す（推奨）
   - (b) 番地で名指す（`--function @0x4001ff98`）
   - (c) CLI は変えず、`systimer_hal_init` を対象から外す（U22a の対象がなくなる）
8. 模型の直し
   - (a) U22d で行う（停止の呼び出しの `fieldless`、`FRAME:addr-escape` の条件、渡すものの種類、join の保存レジスタ）（推奨）
   - (b) U22 の前に別の単位で行う
9. join で保存レジスタに型を書けないこと（`mulShiftAll64`、測定）
   - (a) U22 では記録だけにし、`LOOP:kept` と同じ族として後で決める（推奨）
   - (b) U22c に含める

## 分からないこと

- `esp_mmu_map_init`、`esp_panic_handler_feed_wdts`、`reconfigure_ticks`、`esp_timer_impl_early_init`、`check_chip_pointer_default`、`prvCopyDataFromQueue` は検査器で調べていない。区分は逆アセンブルからの推定である。
- `esp_task_wdt_impl_*` の文脈がどちらのタイマーグループを指すか（TWDT が TIMG0 か）はソースで確かめていない。`.ann` は `d` を TIMG0 か TIMG1 のパラメータにすれば足りる。
- `memcpy`（ファームウェア）のループに不変条件を書けるかは試していない。
- (g1) の補題が今の健全性の証明の形で成り立つか（各規則が追加の havoc を通せるか）は確かめていない。
- 呼び出し元の `ro` の借用が大域と交わる実例があるかは数えていない。規則は交わらないことを事実で求める。
- `Perm.Nest` の変種の証明は書いていない。上の議論は `Step`、`Perm.lost`、`Perm.gained`、`Perm.spOk` の定義からの推定である。
- 模型の「渡すものの種類」は、callee が基底に使う引数レジスタを callee の模型から引く。callee が受け取った番地をさらに別の callee に渡す場合（ROM の表の項）は、表の項自身は基底に使わないので数えない。

## U22a の完了

2026-12-08。人間の決定（`AGENTS.md` の「U22 の方式」）に従い、(L1) と質問 7 の (a) を入れた。信頼の根拠（`Spec`、`Step`、`Sem`、`Isa`、`Machine`、`Adequacy`、`Stop`）と共有の `Typed` は変えていない。変えたのは検査器（`RV32/Check.lean`）と、信頼の根拠の外にある健全性の証明（`Sound/Call.lean`、`Sound/Tail.lean`、`Sound/Main.lean`）だけである。CI は走らせていない（push していない）。LEND-1（質問 4）は作業単位の分け方どおり U22c に残した。

### 規則（`RV32/Check.lean`）

- `lendCap`：callee が貸してもらえる借用。ガードがなく、定数の範囲ではなく（大域は `globCap`）、入口と出口のフィールドがなく、ヒープでないバイトの範囲。
- `calleeSigOk`：callee の借用は `globCap` か `lendCap` のどちらか。大域どうしの分離（`globSep`）はここから外し、呼び出しの時点の `lendSep` に移した。
- `Fn.lendOk`（`Fn.coverOk` を置き換える。`callAfter` と `tailOk` の同じ位置）：callee の各借用について、大域なら今までどおり呼び出し元の大域が覆う（`coversCap`）。貸す範囲なら、callee のパラメータを呼び出し元の値（`callInst`）で置き換えた範囲を、呼び出し元の定数でない借用のどれかが含み、`rw` なら `rw` の借用が含む（`Fn.lendsFrom`：`B' ≤ B`、`0 ≤ L`、`B + L ≤ B' + L'` が事実から従う）。さらに呼び出し元のどの大域とも離れている（`Fn.missesGlobs`）。最後に callee の借用のどの 2 つも、両方 `ro` か、置き換えた範囲が事実から離れている（`Fn.lendSep`。大域どうしは `globApart`）。
- 大域しか持たない callee では、貸す範囲がないので問い合わせは増えない（`lendSep` の大域どうしは数で決める）。

### 健全性（`Sound/Call.lean`）

- `CalleeSpec.borrow` を「`globCap` か `lendCap`」にし、`sep` を外した。
- `CallerPerm`（呼び出し元の許可の形。`callerPerm_of_pre` で前提から作る）と `LendCtx`（呼び出しの時点で `lendOk` などが成り立つこと）を足した。`LendCtx.cover` が、callee の各範囲は呼び出し元の範囲（大域なら共有の範囲、貸す範囲なら引数の借用で、共有のバイト、スタックの領域、窓から離れている）の中にあり、モードが同じか強いことを示す。
- `LendCtx.nest`：callee の許可は呼び出し元の許可に入る（`Perm.Nest`）。`LendCtx.enter`：それに加えて callee の前提が成り立ち（範囲が正しく分離している）、`VerifiedImg.call_widen` が足すバイトを callee は読まず、呼び出し元のスタックの領域のうち callee が書けるのは callee 自身のスタックだけである。これでスロットは今までどおり呼び出しを越えて残る。
- `call_sound` は大域の補題（`perm_globs`）の代わりに `f.sigOk`、`CallerPerm`、パラメータの値の一致を受け取る。`Sound/Tail.lean` も同じ `LendCtx.enter` と `call_widen` を使う。
- 消した補題：`globSep_pairwise`、`callee_cap`、`callee_range_sh`、`callee_sep`、`callee_pre`、`perm_globs`、`callee_cover`、`nest_glob`。大域の場合は `LendCtx` の中で同じことを示す。
- `rw` で貸した範囲は、戻った後に callee が残した値を持つ。検査器は借用の範囲の中身を型に記録しないので、呼び出しの後の型は変わらない（質問 6 の (a)）。

### Rust と CLI

- `rv32/check.rs`：`lend_cap`、`callee_sig_ok`（大域か貸す範囲）、`lend_ok`（`cover_ok` を置き換える）。拒否の文は、覆う借用がない（`no argument borrow of this function is known to hold it`）、モードが弱い（`only a read-only borrow of this function holds it`）、大域と交わりうる（`which is not known to miss this function's global variable ...`）、callee の 2 つの範囲が交わりうる（`which are not known to be apart, and one of them is read-write`）。大域どうしが交わる文（`overlap and one of them is read-write`）は今までどおり。
- `--assume` の callee の借用は Rust で拒否する（質問 5 の (a)、`REJECTED [assume] it borrows a range that is not a global variable; ...`）。定理の外の方針で、Lean の `Prog.okA` は同じ規則で健全である。
- 質問 7 の (a)：`--function rom:NAME` と `--assume rom:NAME=FILE` が ROM の `NAME` を名指す（`rv32::ROM_PREFIX`、`bare_name`）。`--rom` がなければ終了コード 3。出力の行、集合、台帳は接頭辞つきの名前を使い、`.ann` の見出しは接頭辞なしの名前を書く。表の項の呼び出しの拒否の文は、実装と同じ名前の関数がファームウェアにあれば `rom:NAME` を案内する。
- `tests/rv32/fixtures/systimer_hal_init.ann`（ファームウェア、`stack 16`）と `systimer_hal_init.rom.ann`（ROM、`stack 0`）。どちらも `borrow h ↦ bytes[4] rw`、`where 4 ∣ h`。

### 対象の結果

```text
$ nocompiler safe prove esp32c61.elf --rom esp32c61_rev100_rom.elf \
      --function systimer_hal_init --ann systimer_hal_init.ann \
      --function rom:systimer_hal_init --ann systimer_hal_init.rom.ann
systimer_hal_init: proved (closed set of 3: systimer_hal_init, rom:systimer_hal_init, __call_systimer_hal_init; calls __call_systimer_hal_init; rom esp32c61_rev100_rom.elf sha256 c4ee94d3…; peripheral reads SYSTIMER; peripheral writes SYSTIMER; theorem RV32Prove.set_systimer_hal_init.proved; axioms propext, Classical.choice, Quot.sound; 13.4 s)
rom:systimer_hal_init: proved (closed set of 3: ...; 13.4 s)
__call_systimer_hal_init: proved (closed set of 3: ...; calls rom:systimer_hal_init; ...; 13.4 s)
```

手元（macOS、RAM 8GB）で 13.4 秒、最大常駐 1.8GB。一括証明の中では 3.0 秒（Lean のキャッシュが温まった状態）。ROM の `systimer_hal_init` だけの集合も `proved`（2.1 秒）。台帳（`--ledger`）の名前と集合も `rom:` を保つ。ファームウェアの関数の呼び出しは表の項 `__call_systimer_hal_init` への呼び出しで、表の項の `jal zero` が ROM の実装への末尾呼び出しなので、貸す規則は `callAfter` と `tailOk` の両方で働く。`--assume rom:systimer_hal_init=...` は `REJECTED [assume]`（終了コード 1）。

### テスト

- `lean/TypedTests/RV32Lend.lean`（手書きの parcel）：`rw` を `rw` で貸す（`Meets`）、`ro` を `ro` で貸す（`MeetsStop`）、末尾呼び出しで貸す（`Meets`）、入口の制約で大域から離した範囲を貸す（受理）。拒否：大域と交わりうる範囲（`rw` と `ro`。`ro` でも大域のバイトは各ステップの後に変わりうる）、callee の範囲にフィールド、呼び出し元にフィールド、大域から貸す（設計の質問 3）、借用より広い範囲、`ro` の借用から `rw`、交わりうる 2 つの範囲（一方が `rw`、両方 `rw`）。離れた 2 つの範囲は受理。定理の公理は標準の 3 つ。
- `crates/nocompiler-typed/tests/rv32_check.rs`：`a_call_lends_a_range_of_an_argument_borrow`（受理、拒否の 4 つの文、離す制約を書けば受理、`--assume` の拒否）。`a_call_the_rule_refuses_names_why` の「大域でない能力を持つ callee」は U22a で受理されるようになったので、呼び出し元の 12 バイトより広い 16 バイトを借りる callee（拒否のまま）に替えた。
- `crates/nocompiler-typed/tests/rv32_lean.rs`：`lean_decides_callee_globals` に、Rust の記録を Lean が同じに決める集合を 4 つ足した（`LendOk` は Lean が `proved`、`LendReadOnly`、`LendShort`、`LendGlobal` は Lean も `Prog.ok` を拒否）。Lean の実行は今までどおり 1 回。
- `crates/nocompiler-cli/tests/rv32.rs`：`safe_prove_proves_a_call_that_lends_a_range`（`--rom` なしの `rom:` は終了コード 3、`--assume` は 1、閉じた集合の 3 行が `proved`）。Lean の実行は 1 回。
- 結果（手元）：`lake build`（688 ジョブ）成功。`cargo test -p nocompiler-typed -p nocompiler-rel` 成功（`NOCOMPILER_REQUIRE_RV32_ORACLES=1`、`SKIPPED` なし）。CLI の `--test rv32` は 43 件成功（`--test-threads=2`、220 秒）。`coverage.py` の自己検査は `--rom` の有無とも ok（候補は 267 と 277 で変わらない。模型の直しは U22d）。`cargo fmt --check`、`cargo clippy -D warnings` 成功。`sorry|admit|axiom|native_decide` の件数は 4 のまま。Lean の ISA のファイルは変えていないので `check-decode.py` は走らせていない。
- 一括証明（`.ann` の 192 個）：OK は 185 から 187（増えたのは `systimer_hal_init` と `systimer_hal_init.rom`）。EXP は `__udivdi3`、`__umoddi3`。BAD の `nc_sum_contradiction` は一括証明のスクリプトが `.ann` の名前を記号の名前に使うためで、U20b 以降と同じ。

### 同じであることの確認

一括証明の 187 の集合について、`safe check --export-lean` の出力を U22a の前（Rust を変える前の `f1faf2c8` で作ったバイナリ）と後で比べた。前からある 185 の集合では、Lean のモジュールと `checked` の行（問い合わせの数を含む）がすべてバイト単位で同じ。違うのは新しい 2 つの集合だけで、前のバイナリは `rom:` を読めない（`no symbol named rom:systimer_hal_init`）。

### 残ること

- 呼び出し元の 2 つの借用から 1 つずつ貸し、一方が `rw` のとき、2 つが離れていることは呼び出し元の入口の制約に書かないと示せない（`Fn.globFacts` は `Separated` を持たない）。大域を持つ呼び出し元が範囲を貸すときも、離れていることを入口の制約に書く（`where 4 ∣ h ∧ (h + 4 ≤ 1082167332 ∨ 1082167336 ≤ h)`）。
- 表の項の呼び出しの拒否の文は、実装が借用を持つときも `--assume rom:NAME=FILE.ann` を案内する。その `--assume` は上のとおり拒否される。

## U22b の完了

2026-12-08。(L2) を入れた。信頼の根拠（`Spec`、`Step`、`Sem`、`Isa`、`Machine`、`Adequacy`、`Stop`）と共有の `Typed` は変えていない。変えたのは検査器（`RV32/Check.lean`）と、信頼の根拠の外にある健全性の証明（`Sound/Call.lean`、`Sound/Tail.lean`、`Sound/Main.lean`）だけである。CI は走らせていない（push していない）。U22c（スタックの範囲、LEND-1）と U22d（`coverage.py` の模型）には手を付けていない。

### 規則（`RV32/Check.lean`）

- `lendCap`：`ro` の範囲はフィールドを持ってよい。出口のフィールドは、ないか入口と同じ（Rust の書き出しは `->` のない借用の出口のフィールドを入口のものにする）。バイトのフィールドと、フィールドを持つ `rw` の範囲は貸さない。
- `Fn.callInst`（`Fn` の中に移した）：callee のパラメータを `in` レジスタで決め、決まらないものは、そのパラメータを型に持つ callee の最初のフィールドの番地にある呼び出し元のフィールドで決める（`Fn.fieldInst`、`instBy`）。信頼しない手がかりで、具体化の結果は以下の規則と `in` レジスタと入口の制約で確かめる。
- `Fn.missesFields`：`rw` で貸す範囲は、呼び出し元のどのフィールドの 4 バイトとも離れている。
- `Fn.fieldsLent`：callee の各フィールドは、貸す範囲の中にあり、4 バイト境界にあり、同じ番地にある呼び出し元のフィールドと 2^32 を法として等しい（`fieldTy` と `entEq`）。
- `Fn.lendOk` の貸す範囲の枝は `lendsFrom ∧ missesGlobs ∧ (ro ∨ missesFields) ∧ fieldsLent`。U18a の `fieldless`（フィールドを持つ関数は呼び出しをしない）は消した。`callAfter` と `tailOk` は同じ規則を使う。

### 健全性（`Sound/Call.lean`、`Sound/Tail.lean`）

- `lendCap_spec` は「フィールドがないか、`ro` でバイトのフィールドがない」を返す。`callee_shape` からフィールドの条件を外した。
- `LendCtx.callee_fields`：呼び出し命令の後の状態でも呼び出し元のフィールドは成り立つ（変わるのは窓と共有のバイトだけで、`FieldsClear` によりフィールドはどちらとも交わらない）。そこから callee のフィールドが入口で成り立つ。`LendCtx.enter` はこれを callee の前提に使う。
- `LendCtx.fields_kept`：callee は呼び出し元のフィールドのバイトを書かない。`rw` で貸した範囲はフィールドと離れ、大域と窓はフィールドが交わらないバイトで、callee のスタックは呼び出し元のスタックの領域の中にある。これで戻った後も `Holds.fields` が成り立つ。末尾呼び出しでは出口のフィールドに使う。
- `Fn.callInst_spec`、`instBy_spec`、`fieldTy_spec`、`fieldTy_vars`、`maxVar_lt` を足し、`fieldsHold_of_fieldless` を消した。`call_sound` と `tail_sound` は `FieldsClear` を受け取る（`Sound/Main.lean` が渡す）。
- 公理は標準の 3 つだけ。`sorry|admit|axiom|native_decide` の件数は 4 のまま。

### Rust と CLI

- `rv32/check.rs`：`lend_cap`、`field_inst`、`call_inst`、`misses_fields`、`fields_lent`、`lend_ok`。`fieldless` と `FIELDS_CALL` は消した。拒否の文は次の 5 つ。
  - パラメータが決まらない：`the callee's parameter `i` is not given by an `in` register as `int(i)`, nor by a field of this function at the address of a field of the callee of type `int(i)` (unit U22b)`
  - 値が違う：`... and the callee's field at + 4 is 0x60009000, but this function's field at o + 4 is 0x60008000 (mod 2^32)`
  - 呼び出し元にフィールドがない：`... where this function has no field to lend it ...`
  - `rw` の範囲がフィールドと交わりうる：`... which is read-write and is not known to miss this function's field word at h + 0 ...`
  - callee の `rw` の範囲にフィールド：`... it is read-write and has fields ...`
- `tests/rv32/fixtures/`：`esp_task_wdt_impl_timer_feed.ann`、`esp_task_wdt_impl_timer_restart.ann`、`esp_task_wdt_impl_timeout_triggered.ann`（ファームウェア、`stack 16`）、ROM の `wdt_hal_write_protect_disable.ann`、`wdt_hal_write_protect_enable.ann`、`wdt_hal_feed.ann`、`wdt_hal_enable.ann`、`wdt_hal_handle_intr.ann`（`stack 0`）、`modem_clock_modem_adc_common_fe_configure.ann`、`modem_clock_modem_private_fe_configure.ann`。

### 対象の結果

手元（macOS、RAM 8GB）。`--rom esp32c61_rev100_rom.elf` で、表の項 `__call_wdt_hal_*` は自動で集合に入る。

| 関数 | 集合 | 結果 | 時間 | 最大常駐 |
| --- | --- | --- | --- | --- |
| `esp_task_wdt_impl_timer_feed` | 7（ROM の 3 関数と表の項 3） | `proved` | 12.2 秒 | 2.3GB |
| `esp_task_wdt_impl_timer_restart` | 9（ROM の 4 関数と表の項 4） | `proved` | 17.1 秒 | 2.7GB |
| `esp_task_wdt_impl_timeout_triggered` | 7（ROM の 3 関数と表の項 3。最後は `t1` による末尾呼び出し） | `proved` | 5.5 秒 | 2.4GB |
| `modem_clock_modem_adc_common_fe_configure` | 2（`modem_clock_hal_enable_modem_common_fe_clock`） | `proved` | 5.3 秒 | 2.0GB |
| `modem_clock_modem_private_fe_configure` | 2（`modem_clock_hal_enable_modem_private_fe_clock`） | `proved` | 5.1 秒 | 2.5GB |

集合の各関数（ROM の `wdt_hal_*` と表の項を含む）がすべて `proved` になった。

タスクウォッチドッグの 3 関数の `.ann` は `{0: int(i), 4: int(0x60008000)}`、`1 ≤ i ∧ i ≤ 2` で、ROM の関数の `i` は `in` レジスタになく、呼び出し元のフィールドから決まる（`fieldInst`）。作業の指示は TIMG0 と TIMG1 の両方（`4: int(d)`、`d` は 0x60008000 か 0x60009000）だったが、レジスタの番地をパラメータにすると、検査器（Rust と Lean）は受理するのに Lean のカーネル検査が 600 秒で終わらなかった。そのため TIMG0 に固定した。TIMG1 は覆っていない。

- 試した形：`d = 0x60008000 ∨ d = 0x60009000`、`0x60008000 ≤ d ∧ d ≤ 0x60009000 ∧ 0x1000 ∣ d`、`... ∧ 4 ∣ d`。どれも timer_feed の集合が 300〜600 秒で時間切れ。
- ROM の関数を 1 つずつ証明すると通る（`wdt_hal_feed` は 20.0 秒、`write_protect_*` も `proved`）。
- 切り分け：同じモジュールで `fn_i.check code` を 1 つずつ `decide +kernel` にすると各 10 秒前後、2 つの定理に分けると合わせて 22 秒。ところが `Prog.ok code [fn_2, fn_4]` や `(fn_2.check code && fn_4.check code) = true` を 1 つの `decide +kernel` にすると 60〜100 秒で終わらない。1 回のカーネルの判定の中で、パラメータの番地を含む検査が重なると時間が線形より速く増える。原因は調べていない。直すには書き出すモジュールの形（`chk` を関数ごとに分けるなど）を変える必要があり、U22b の範囲の外なので、人間の判断を待つ。
- TIMG0 に固定した根拠：ファームウェアの `esp_task_wdt_impl_timer_allocate` は `wdt_hal_init(&hal, 1, 20000, 1)` を呼ぶ（0x42008380、表の項 `__call_wdt_hal_init` を通る）。ROM の `wdt_hal_init` は、インスタンス 1 のとき `inst` に 1、`mwdt_dev` に 0x60008000 を書く（0x4002035e〜0x4002036c）。どちらも逆アセンブルで確かめた。`i` を 1 に固定しないのは、ROM の関数の `i` を呼び出し元のフィールドから決める経路を対象の上で使うためである。

### テスト

- `lean/TypedTests/RV32LendField.lean`（手書きの parcel）：受理は、フィールドを貸す呼び出し（`MeetsStop`）、末尾呼び出し（`Meets`）、`in` レジスタにないパラメータをフィールドから決める呼び出し（`q = 7`）、フィールドを持つ関数がフィールドから離れた `rw` の範囲を貸す呼び出し（`Meets`）。拒否は、値の違うフィールド、呼び出し元にフィールドがない（`callInst ... = none` も確かめる）、オフセット 4 のフィールド、フィールドの語に重なる `rw` の範囲（`missesFields ... = false` も確かめる）。定理の公理は標準の 3 つ。`RV32Lend.lean` の「呼び出し元にフィールド」の拒否は、「callee の `ro` の範囲にフィールドがあり、呼び出し元にない」の拒否に替えた。`RV32Field.lean` の `fsWith` は、フィールドを持つ関数の呼び出しが受理されることを確かめる形にした。
- `crates/nocompiler-typed/tests/rv32_check.rs`：`a_call_lends_word_fields`（timer_feed の集合の受理、パラメータが決まらない、値が違う、`rw` の範囲がフィールドに重なると拒否し隣なら受理、callee の `rw` の範囲にフィールド、`PAU_instance` の callee（`pau_hal_set_regdma_wait_timeout`、`{0: int(0x60093000)}`）と `__esp_sys_init_fn_init_disable_rtc_wdt` の callee（`wdt_hal_write_protect_disable`、`{0: int(0), 4: int(0x600B1C00)}`）が `ioDeny` で `[store]` になる）。U18b の「フィールドを持つ関数は呼び出しをしない」のテストは受理を確かめる形にした。
- `crates/nocompiler-typed/tests/rv32_lean.rs`：`lean_decides_callee_globals` に 4 つの集合を足した（`LendFieldOk` は Lean が `proved`、`LendFieldWrong`、`LendFieldNone`、`LendFieldRw` は Lean も `Prog.ok` を拒否）。Lean の実行は今までどおり 1 回。
- `crates/nocompiler-cli/tests/rv32.rs`：`safe_prove_proves_a_call_that_lends_fields`（フィールドのない呼び出し元は終了コード 1、`esp_task_wdt_impl_timeout_triggered` の閉じた集合の 7 行が `proved`）。Lean の実行は 1 回。

- 結果（手元）：`lake build`（689 ジョブ）成功。`cargo test -p nocompiler-typed -p nocompiler-rel` は 189 件成功（`NOCOMPILER_REQUIRE_RV32_ORACLES=1`、`SKIPPED` なし）。CLI の `--test rv32` は 44 件成功（`--test-threads=2`）。U18b の `safe_prove_refuses_word_fields_it_cannot_prove` から「フィールドを持つ関数が呼び出しをする」の拒否を外した（U22b で受理されるため）。`coverage.py` の自己検査は `--rom` の有無とも ok で、表は変えていない（模型の直しは U22d）。`cargo fmt --check`、`cargo clippy -D warnings` 成功。`sorry|admit|axiom|native_decide` の件数は 4 のまま。Lean の ISA のファイルは変えていないので `check-decode.py` は走らせていない。
- 一括証明（`.ann` の 200 個）：OK は 187 から 197（増えたのは上の 5 関数と ROM の `wdt_hal_*` の 5 つ）。EXP は `__udivdi3`、`__umoddi3`。BAD の `nc_sum_contradiction` は U22a と同じ理由（一括証明のスクリプトが `.ann` の名前を記号の名前に使う）。

### 同じであることの確認

一括証明の 197 の集合について、`safe check --export-lean` の出力を U22b の前（U22a の Rust で作ったバイナリ）と後で比べた。フィールドを貸さない 192 の集合（U22a からある 187 と、ROM の `wdt_hal_*` だけの 5 つ）では、Lean のモジュールと `checked` の行（問い合わせの数を含む）がすべてバイト単位で同じ。違うのはフィールドを貸す 5 つの集合だけで、前のバイナリはこれを拒否する（`the callee's parameter `i` is not given by an `in` register`、`a tail call ...: the callee ... has a signature a call cannot use`）。

### 残ること

- TIMG1：上の「対象の結果」のとおり、レジスタの番地をパラメータにした `.ann` は Lean の検査が終わらない。書き出すモジュールで `chk` を関数ごとに分ければ線形に戻る見込みだが、確かめていない（同じモジュールの検査を 2 つの定理に分けると 22 秒だった）。モジュールの形と監査が固定する文面が変わるので、人間の判断が要る。
- 「呼び出し元にフィールドがない」の文（`where this function has no field to lend it`）は Lean のテスト（オフセット 4 のフィールド）で確かめた。ファームウェアの関数でこの文になる例は作っていない（フィールドから決まるパラメータが先に `fieldInst` で拒否されるため）。
- callee の `rw` の範囲はフィールドを持てない。フィールドを持つ範囲に書く callee（HAL の初期化など）は U22b の対象外である。

## U22c の完了

2026-12-08。(L3) を入れた。信頼の根拠（`Spec`、`Step`、`Sem`、`Isa`、`Machine`、`Adequacy`、`Stop`）と共有の `Typed` は変えていない。変えたのは検査器（`RV32/Check.lean`）と、信頼の根拠の外にある健全性の証明（新しい `Sound/Nest.lean`、`Sound/Call.lean`、`Sound/Tail.lean`）だけである。`Perm.Nest` の変種は設計では `RV32/Call.lean` に置く予定だったが、`VerifiedImgStop.call_widen`（`RV32/Stop.lean`）の版も要るので、両方を import する `Sound/Nest.lean` に置いた。CI は走らせていない（push していない）。U22d（`coverage.py` の模型）には手を付けていない。

### 規則（`RV32/Check.lean`）

- `Fn.stackRange`：callee の範囲を θ で具体化した `[B, B + L)` が、`B = sp₀ + c`（`offOf`）、`L` が数 `n`、その点の sp が `sp₀ + d` で `-stack ≤ d ≤ c`、`0 ≤ n`、`c + n ≤ 0` のとき、スタックの範囲 `(c, n)` を返す。数だけを見て、問い合わせはしない。
- `Fn.stackFieldsLent`：callee の各フィールドは語のフィールドで、範囲の中にあり、`c + off` が 4 の倍数で、`c + off` のスロットの型と 2^32 を法として等しい（`entEq`）。
- `Fn.lendOk` に引数 `stk` を足した。貸す範囲の枝は「引数の借用から（U22a、U22b の条件）」か「`stk` が真で、スタックから（`lendsStack`）」。`callAfter` は `stk = true`、`tailOk` は `stk = false`（末尾呼び出しではフレームがもうない）。スタックの範囲には `missesGlobs` と `missesFields` を求めない（スタックの領域は大域、窓、フィールドと交わらない。健全性で示す）。
- `Fn.keptSlot`、`afterCall`：`rw` でスタックから貸した範囲と交わるスロットを、呼び出しの後の型から消す。数で比べる。
- `Fn.fieldInst`：呼び出し元のフィールドがないときは、その番地のスロットの型を使う（`slotTy`。信頼しない手がかり）。
- 引数の枝が先なので、スタックを貸さない今の集合では、規則の判定も問い合わせも変わらない（下の「同じであることの確認」）。

### 健全性（`Sound/Nest.lean`、`Sound/Call.lean`、`Sound/Tail.lean`）

- `Perm.NestAt Pg P`：callee の各範囲は、呼び出し元の範囲の中にある（`rw` なら `rw` の範囲）か、各バイトが呼び出し元のスタックの領域にあって callee のスタックの領域の上端（呼び出しの時点の sp、`Perm.top`）以上にある。スタックの領域と共有のバイトの条件は `Perm.Nest` と同じ。
- `NestAt.readableAt`、`writableAt`、`instrOk`：callee の sp が自分の範囲にある（`spOk`）とき、callee が触れてよいバイトは呼び出し元もその sp で触れてよい。貸したバイトは上端以上、上端は sp 以上なので `Perm.stackAt` になる。状態の sp が効くのはここだけなので、`Step.nestAt_up` は callee の sp の条件を受け取る。callee の実行の各状態はこれを満たす（`Step.inv`）。
- `NestAt.stk`：sp の範囲と、sp の上げ下げで動くバイト（`Perm.lost`、`gained`）はスタックの領域しか読まないので、範囲を空にした `Perm.stkPart` について `Perm.Nest` が成り立ち、`RV32/Call.lean` の補題をそのまま使える。
- `Step.nestAt_down`、`Reach.bindAt`、`VerifiedImgStop.call_widenAt`：`Step.nest_down`、`Reach.bind`、`VerifiedImgStop.call_widen` の `NestAt` 版。
- `StackAt`、`stackRange_sound`：呼び出しの点では、sp の変数が入口の sp で 16 の倍数、sp は `sp₀ + d`（`Holds.reg`、`offOf_sound`、`spLe`）。そこから、スタックから貸す範囲は番地空間にあり、各バイトが呼び出し元のスタックの領域にあって呼び出しの時点の sp 以上にある。
- `LendCtx` に `stk` と呼び出しの時点の sp `e` を足した。`LendCtx.lent_cases`（どちらの枝か）、`cover`（範囲は呼び出し元の範囲の中か、スタックの領域の `e` 以上。`rw` なら `Fn.LentStk`）、`range_cases`（3 つ目の場合）、`nest`（`NestAt` を返す）、`enter`（呼び出し元のスタックで callee が書けるのは、自分のスタックの領域か `rw` で貸した範囲）、`callee_fields`（スタックの範囲のフィールドはスロットから。呼び出し命令の後もスロットの語は変わらない）、`fields_kept`（スタックのバイトはフィールドと交わらない）。
- `call_sound`：`hm2` は「callee のスタックの領域でも `LentStk` でもないバイトは変わらない」。`afterCall` に残すスロットは `keptSlot` で `rw` の範囲と離れるので変わらない。`Fn.callInst_spec` はスロットの型の変数も新しい変数より小さいことを示す（`Ty.le_maxVar_slot`）。
- `tail_sound`：U22b の `callInst_slots`（`rfl`）は、`fieldInst` がスロットを読むようになって成り立たない。末尾呼び出しの点では sp が入口の sp なので、`slotsAbove` によりスロットはない（`slots_nil`）。これで同じ結論を得る。
- 公理は標準の 3 つだけ。`sorry|admit|axiom|native_decide` の件数は 4 のまま。

### Rust と CLI

- `rv32/check.rs`：`stack_range`、`stack_fields_lent`、`kept_slot`、`lend_ok`（引数の枝を `lends_from_args`、組の分離を `lend_sep_msg` に分けた）、`field_inst`、`after_call`、`call_after` と `tail_ok`（`stk`）。
- 番地を持ち続ける callee の発見法（質問 4 の (a)、定理の外）：`Fn::keeps_borrow` は、検査した記録の各点で、自分のスタックの外へのストアの値の型が、借用の基底の変数を含むかを見る。型のない語は見ない。`Callee::keeps` は、その関数自身か、集合の中で呼ぶ関数のどれかがそうなら理由を持つ。`--assume` の callee は常に持つ。スタックの範囲を貸すのは `keeps` が `None` の callee だけ。表の項 `__call_X` は ROM の関数を呼ぶので、ROM の関数の理由を受け継ぐ。
- 拒否の文：
  - フィールドがスロットの型と違う：`... a range of this function's stack, and the callee's field at + 4 is 1610645504, but this function's slot at sp0 - 20 is 1610649600 (mod 2^32)`
  - スロットがない：`... where this function has no slot (a word it stored there with a known type) to lend it (unit U22c)`
  - 末尾呼び出し：`..., a range of this function's stack: the stack is lent at a call, not at a tail call (the frame is gone at the jump, unit U22c)`
  - 番地を持ち続ける callee：`..., a range of this function's stack, and the callee calls `wdt_hal_write_protect_enable`, which stores a0 at 0x40020654, a word that holds the address of a range it borrows; the address of the stack is not lent to a callee that may keep it (a heuristic, outside the theorem: LEND-1 in docs/isa/trust.md, unit U22c)`
  - 引数の借用の枝の文（`no argument borrow of this function is known to hold it`）の括弧書きを、スタックを貸す条件を言う形に変えた。
- `tests/rv32/fixtures/`：`esp_panic_handler_disable_timg_wdts.ann`（`stack 32`、引数なし）と、ROM の `wdt_hal_write_protect_disable.timg.ann`、`wdt_hal_disable.timg.ann`、`wdt_hal_write_protect_enable.timg.ann`。U22b の `wdt_hal_*.ann`（TIMG0 に固定）は変えていない。`.timg` の 3 つは `{0: int(i), 4: int(d)}`、`1 ≤ i ∧ i ≤ 2 ∧ 0x60008000 ≤ d ∧ d ≤ 0x60009000 ∧ 4 ∣ d` で、入口の制約に `4 ∣ h` を書かない（呼び出し元の `ent` はスタックの番地の境界を `spFacts` なしでは示せない。callee の中では +0 のフィールドが 4 バイト境界を与える）。
- `docs/isa/trust.md`：「Lending the stack」の項と LEND-1。`docs/typed/cli.md`：「a callee is not lent a range of the caller's stack」を直し、スタックを貸す段落を足した。

### 対象の結果

手元（macOS、RAM 8GB）。`--rom esp32c61_rev100_rom.elf` で、表の項 `__call_wdt_hal_*` は自動で集合に入る。

| 集合 | 結果 | 時間 | 最大常駐 |
| --- | --- | --- | --- |
| `esp_panic_handler_disable_timg_wdts` と ROM の `.timg` の 3 関数と表の項 3（7） | すべて `proved` | 39.6 秒 | 3.5GB |
| ROM の `.timg` の 3 関数だけ（3） | すべて `proved` | 17.0 秒 | 未計測 |
| ROM の `write_protect_disable`、`write_protect_enable` の `.timg` の 2 つ（2） | すべて `proved` | 8.0 秒 | 未計測 |
| ROM の `write_protect_enable` の `.timg` だけ（1） | `proved` | 15.2 秒 | 未計測 |

最大常駐は `/usr/bin/time -l` の値で、`nocompiler` と Lean を合わせた値である。

TIMG1 も覆った。U22b では、レジスタの番地をパラメータにした `.ann` は Lean の検査が 600 秒で終わらなかった。U22c の調査でも、`4: int(0x60007000 + 4096i)`（レジスタを `i` で決める形、`4 ∣ h` あり）の ROM の 2 関数の集合は 600 秒で終わらず（最大常駐 0.06GB、Lean は 0.5GB 前後で CPU を使い続けた）、1 関数なら 48.2 秒（最大常駐 2.5GB）だった。`d` を別のパラメータにして区間で縛り、`4 ∣ h` を外した形（上の `.timg`）では、1 関数 15 秒、3 関数 17 秒、7 関数 40 秒で終わった。U22b の「試した形」には同じ区間の形があり、そのときは timer_feed の集合が 300〜600 秒で時間切れだった。違いは、U22b の呼び出し元はフィールドを持ち `4 ∣ o` を入口の制約に持つこと、ROM の関数に `4 ∣ h` があることである。どれが効いているかは切り分けていない。

ほかに新たに受理される関数は調べていない。一括証明の集合（下の「同じであることの確認」）では受理と拒否が前と同じで、増えたのは新しい `.ann` の `esp_panic_handler_disable_timg_wdts` の集合だけである。`.ann` のない関数で増えるものの見積もりは U22d の模型で行う。

### テスト

- `lean/TypedTests/RV32LendStack.lean`（手書きの parcel）：受理は、フレームの 1 バイトを `rw` で貸す呼び出し（`Meets`、`afterCall` が ra のスロットを残すことも確かめる）と、フレームの語をフィールド付きで `ro` で貸し、callee のパラメータをスロットの型 7 から決める呼び出し（`MeetsStop`、`callInst` も確かめる）。拒否は、呼び出しの時点の sp より下の範囲と入口の sp をまたぐ範囲（`stackRange = none`）、末尾呼び出し（`lendOk ... false = false`、`true` なら受理）、ra のスロットを `rw` で貸す呼び出し（`afterCall` がスロットを消し、`ret` が拒否される）。定理の公理は標準の 3 つ。
- `crates/nocompiler-typed/tests/rv32_check.rs`：`a_call_lends_a_range_of_the_stack`（7 関数の集合の受理、callee のフィールドをスロットと違う数にすると拒否、ROM の `wdt_hal_write_protect_enable` の `sw zero, 100(a5)` を `sw a0, 100(a5)` に書き換えた ROM で発見法が拒否）。
- `crates/nocompiler-cli/tests/rv32.rs`：`safe_prove_proves_a_call_that_lends_the_stack`（`wdt_hal_disable` のレジスタを TIMG0 に固定すると 2 つ目の文脈で終了コード 1、`.timg` の集合の 7 行が `proved`）。Lean の実行は 1 回。

- 結果（手元）：`lake build`（693 ジョブ）成功。`cargo test -p nocompiler-typed -p nocompiler-rel` は 190 件成功（`NOCOMPILER_REQUIRE_RV32_ORACLES=1`、`SKIPPED` なし、237 秒、最大常駐 1.8GB）。CLI の `--test rv32` は 45 件成功（`--test-threads=2`、281 秒、最大常駐 2.8GB）。`coverage.py` の自己検査は `--rom` の有無とも ok で、表は変えていない（模型の直しは U22d）。`cargo fmt --check`、`cargo clippy -D warnings` 成功。`sorry|admit|axiom|native_decide` の件数は 4 のまま。Lean の ISA のファイルは変えていないので `check-decode.py` は走らせていない。`rv32_lean.rs`（Rust と Lean の判定の一致を 1 回の Lean で確かめるテスト）にはスタックを貸す集合を足していない。受理は CLI のテストが Lean で確かめ、拒否の Lean 側は `RV32LendStack.lean` の parcel だけである。

### 同じであることの確認

U22b の一括証明の集合（`scratchpad/u22b/sweep.txt` の 200 行）について、`safe check --export-lean` の出力を U22c の前（`bb861c6b` の Rust で作ったバイナリ）と後で比べた。書き出した Lean のモジュール 197 個はすべてバイト単位で同じ。`checked` の行は、問い合わせの数だけが 2 つの集合で 1 増えた（`vListInitialise` 31 から 32、`vTaskGetSnapshot` 187 から 188）。発見法が、借用の基底の変数を含む値のストアを見つけ、その点が死んでいないかを 1 回問い合わせたためである（どちらもリストの番地を自分の中に書く）。判定と書き出しは変わらない。

### 残ること

- 発見法は型のある語しか見ない。番地をマスクしたり、検査器が追わない命令で作った語を書く callee は見逃す。定理の外である（LEND-1）。
- フィールドのない `rw` の範囲をスタックから貸す関数はまだ実例がない（手書きの parcel だけ）。`mulShiftAll64` は join で保存レジスタに型を書けない件が残る。
- U22b の TIMG0 に固定した `.ann`（タスクウォッチドッグ）は変えていない。`.timg` の形で TIMG1 も覆えるかは試していない（呼び出し元の `4 ∣ o` などの違いがある）。

## U22d の完了

2026-12-09。設計の質問 8 の (a) のとおり、`scripts/rv32/coverage.py` の模型を U22a〜c に合わせて直し、[`coverage.md`](coverage.md) に「U22 の後」を書いた。検査器（Lean と Rust）、信頼の根拠、`.ann` のフィクスチャは変えていない。CI は走らせていない（push していない）。

### 模型の直し

直しは 4 つのコミットに分けた。数は `--rom` で、この順に積み上げたものである（`--rom` なしの数と内訳は [`coverage.md`](coverage.md) の「U22 の後」）。

| コミット | 直し | 候補（`--rom`） | 候補（`--rom` なし） |
| --- | --- | --- | --- |
| （U22c の後、`20e89a9e`） | | 277 | 267 |
| `4821496f` | 修正 1：`CALLEE:cap` を渡すものの種類で分ける（引数と、引数を根とするフィールドのポインタは貸せる。大域、戻り値、根が引数でない読んだポインタ、出所不明の語、フィールドを持つ `rw` の範囲は拒否） | 283 | 269 |
| `e51e8079` | 修正 2：`FRAME:addr-escape` を、借りる callee にスタックの番地を渡して L3 で貸せないとき（末尾呼び出し、添字つき、フレームの外、番地を持ち続ける callee）だけにする | 286 | 269 |
| `1c780dad` | 修正 3：`MEM:loaded-ptr-call`（U18a の `fieldless`）をなくす | 290 | 273 |
| `d05e89bc` | 修正 4：`JOIN:kept`（合流点で型を失う保存レジスタに、その後で型が要る） | 288 | 273 |

自己検査は各コミットで `--rom` の有無とも通る。自己検査には U22a〜c の集合、模型だけの候補 3 つ、`mulShiftAll64` の `JOIN:kept` を足した。

### 設計からの変更

- 修正 3：設計（「作業単位」の U22d）は停止の呼び出しにだけ `fieldless` を当てない案だった。U22b が検査器から `fieldless` を規則ごと消したので、模型も規則ごと外した。設計が推定した 4 関数（`pmu_hp_system_init`、`pmu_lp_system_init`、SPI の 2 つ）がそのまま増え、SPI の 2 つは推定どおり `ioDeny` で拒否された（測定）。
- 修正 4：設計の質問 9 の (a)（記録だけ）に従い、検査器は変えず、模型の阻害要因として記録した。最初は「合流点で値が違い、後で読まれる」とし、25 関数に付いた。`spi_flash_os_check_yield` のように値を借用にストアするだけの関数も含んでいた（型は要らない）。そこで「その後で型が要る（基底、呼び出しの引数レジスタ）」に狭め、8 関数になった。
- 自己検査の `__retarget_lock_close`：U21 までは `FRAME:addr-escape` を期待していた。修正 2 の後はフレームの語を `_lock_close` に貸せるので、期待を `CALLEE:blocked` に替えた。`_lock_close` の callee の連鎖（`vQueueDelete`）が拒否されるので、この呼び出しを検査器で確かめる閉じた集合は作れなかった。

### 対象の結果

`--rom` の候補は 277 から 288 になった（設計の見込みは 284）。U22 で `proved` にした 7 関数（`systimer_hal_init`、`esp_task_wdt_impl_*` の 3 つ、`modem_clock_modem_*_fe_configure` の 2 つ、`esp_panic_handler_disable_timg_wdts`）はすべて候補になった。ほかに増えた 5 関数は作業用の `.ann` で検査器にかけた（測定。`.ann` はコミットしていない）。

- `pmu_lp_system_init`、`pmu_hp_system_init`：`checked`。`pmu_lp_system_init` の `safe prove --timeout 600` は時間切れ（原因は調べていない）。`pmu_hp_system_init`（744 バイト）は `safe prove` を走らせていない。
- `spi_flash_hal_configure_host_io_mode`、`spi_flash_hal_gpspi_configure_host_io_mode`：文脈のフィールドが指す MSPI1、SPI2 へのストアが `[store]`（`ioDeny`）。
- `__esp_sys_init_fn_init_disable_rtc_wdt`：LP_WDT へのストア（U22b のテストで測定済みの `[store]`）。

減ったのは `__dtox_engine` で、U21d の測定で検査器が `[struct]` で拒否する模型だけの候補だった。

### 残ること

- 修正 1 の模型は、貸す範囲が呼び出し元の範囲に入るか（`lendsFrom`）、大域とフィールドの語から離れているか（`missesGlobs`、`missesFields`）、フィールドとスロットの値が等しいか（`fieldsLent`、`stackFieldsLent`）を見ない。候補の数は上限である。
- 番地を持ち続ける callee の模型は、`Fn::keeps_borrow` と同じく推移的で、`xTaskRemoveFromEventList` を通してキューの関数に広く伝わる（35 関数）。検査器の発見法は型のある語だけを見るので、模型と違うことがある。照合していない。
- `JOIN:kept` は発見的で、callee が読まない引数レジスタでも数える。検査器で確かめたのは `mulShiftAll64` だけである。

## U22 のまとめ

2026-12-09。U22（callee に能力を渡す）は U22a〜d で完了した。人間の決定（`AGENTS.md` の「U22 の方式」）のとおり、(L1)、(L2)、(L3) を入れ、(L4)、`--assume` の callee への借用、所有の移転は入れていない。

- 信頼の根拠（`Spec`、`Step`、`Sem`、`Isa`、`Machine`、`Adequacy`、`Stop`）と共有の `Typed` は変えていない。変えたのは RV32 の検査器（`RV32/Check.lean`、`rv32/check.rs`）、信頼の根拠の外にある健全性の証明（`Sound/Call.lean`、`Sound/Tail.lean`、`Sound/Main.lean`、新しい `Sound/Nest.lean`）、CLI（`--function rom:NAME`、`--assume rom:NAME=FILE`）、発見法（`Fn::keeps_borrow`）、文書（`trust.md` の LEND-1、`cli.md`）、模型である。
- U18 の質問 4 の決定（フィールドを持つ関数は呼び出しをしない）は U22b で覆した。`rw` で貸す範囲は呼び出し元のフィールドの語から離れていなければならない。
- `sorry|admit|axiom|native_decide` の件数は 4 のまま。定理の公理は標準の 3 つだけ。

`proved` にした関数（手元、`--rom`）：

| 単位 | ファームウェアの関数 | 一緒に `proved` にした ROM の関数（表の項 `__call_*` も） |
| --- | --- | --- |
| U22a | `systimer_hal_init` | `rom:systimer_hal_init` |
| U22b | `esp_task_wdt_impl_timer_feed`、`esp_task_wdt_impl_timer_restart`、`esp_task_wdt_impl_timeout_triggered`、`modem_clock_modem_adc_common_fe_configure`、`modem_clock_modem_private_fe_configure` | `wdt_hal_write_protect_disable`、`wdt_hal_feed`、`wdt_hal_write_protect_enable`、`wdt_hal_enable`、`wdt_hal_handle_intr`（TIMG0 に固定した `.ann`） |
| U22c | `esp_panic_handler_disable_timg_wdts` | `wdt_hal_write_protect_disable`、`wdt_hal_disable`、`wdt_hal_write_protect_enable`（TIMG0 と TIMG1 の `.timg` の `.ann`） |

ファームウェアの関数は 7 で、設計の見込み（+7）と同じである。模型の候補は `--rom` で 277 から 288、`--rom` なしで 267 から 273 になった（U22d）。差の 4（`--rom`）は、`checked` になった PMU の 2 関数と、検査器が拒否する模型だけの候補 3 つから、外れた `__dtox_engine` を引いたものである。

確かめたこと：U22c の後（`20e89a9e`）の CI run `48075592196` は全ジョブ成功（`core` の `safe prove` を含む。`gh run view` で確かめた）。U22d は `scripts/` と `docs/` だけを変え、CI は走らせていない。

残ること：

- TIMG1 のタスクウォッチドッグ：U22b の `.ann` は TIMG0 に固定している。`.timg` の形で覆えるかは試していない。U22b で見た、パラメータの番地を含む集合で Lean の検査が線形より速く遅くなる件は、原因を調べていない。
- 大域を貸すこと（L4、`CALLEE:cap-global`、114 関数）と大域のフィールド (d) は、一緒に決める（質問 3 の (a)）。模型では、貪欲な順序で 2 番目（+16）である。
- 合流点の保存レジスタ（`JOIN:kept`、8 関数）は、`LOOP:kept`（55 関数）と同じ族として後で決める（質問 9 の (a)）。
- 停止の経路（n4）は U22 では届かない（[`coverage.md`](coverage.md) の「U22 の後」）。
- 既知の規則をすべて足しても候補は 482（`--rom`）で、369 関数は貪欲な順序の族の外の阻害要因で止まる（模型はすべてに理由を名指せる）。そのうち 323 は callee の連鎖で止まり、着く先は `LOOP:list`（`heap_caps_aligned_alloc_base`、`vListInsert` など）、`vPortYield` の `LOOP:poll`、ROM の `RULE:jal-link`、`ets_delay_us` に集まる（[`coverage.md`](coverage.md) の「既知の規則の族の外で止まる関数」）。

## 出典

- `AGENTS.md`（判断ポイントの記録：U9、U15、U18、U20、2026-12-08 の「U21 の後に広げる規則」）
- `lean/NoCompiler/RV32/Check.lean`（`calleeSigOk`、`coverOk`、`callInst`、`fieldless`、`callAfter`、`tailOk`、`stopOk`、`afterCall`）
- `lean/NoCompiler/RV32/Sem.lean`（`Sig.Pre`、`Sig.spec`、`Cap.constRange`）、`Spec.lean`、`Step.lean`（`Perm`、`Perm.Havoc`、`ioDeny`）
- `lean/NoCompiler/RV32/Call.lean`（`Perm.Nest`、`VerifiedImg.call`、`call_widen`）、`Frame.lean`（`VerifiedImg.frame`）、`Sound/Call.lean`、`Sound/Prog.lean`（`Prog.soundASStop`）
- `lean/NoCompiler/Typed/Check.lean`（`lends`、`lendFrom`、`fieldsLent`、`lendsApart`、`clearLent`、`afterBorrow`、`framePushNew`、`framePopCaps`）、`Typed/CheckBase.lean`（`Frame`）、`Typed/Lang.lean`（`Sig`、`Borrow`）、`A64/Check.lean`
- `crates/nocompiler-typed/src/rv32/check.rs`（`fieldless`）、`rv32/ann.rs`
- `scripts/rv32/coverage.py`、[`coverage.md`](coverage.md) の「U21 の後」
- `docs/isa/trust.md`（RV32 の節、環境の仮定、FIELD-1）、`docs/typed/cli.md`
- [`phase5-widening-design.md`](phase5-widening-design.md)（P1〜P5）、[`u15-globals-design.md`](u15-globals-design.md)、[`u18-loaded-ptr-design.md`](u18-loaded-ptr-design.md)、[`u20-noreturn-design.md`](u20-noreturn-design.md)（(n4)）
- `tests/rv32/fixtures/esp32c61.elf`、`esp32c61.txt`、`esp32c61_rev100_rom.elf`、フィクスチャの `.ann`（`__atomic_fetch_or_8`、`modem_clock_hal_enable_modem_*_fe_clock`、`__shiftright128`、`__ashldi3`、`__lshrdi3`、`xPortSetInterruptMaskFromISR`、`vPortClearInterruptMaskFromISR`）
