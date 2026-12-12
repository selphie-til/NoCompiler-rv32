# U20 の設計案：生きた経路にある終わらない callee

2026-12-07 時点。対象はブランチ `feat/rv32-esp32c61` の `c1f372b0`。これは設計案で、コードは変更していない。推奨案は RV32 の信頼の根拠（`RV32/Spec.lean` と `RV32/Sem.lean` の結果の定義、`docs/isa/trust.md` の環境の仮定）に定義と仮定を足す。定理が何を述べるかが変わるので、実装は人間の決定の後に始める（`AGENTS.md` の「解釈、範囲の拡大、破壊的変更は、選択肢と推奨案を示して人間の決定を待つ」）。推奨の答えでは、共有の `Typed`、`.ann` の構文、`Step`、`Machine` は変えない。今の `proved` の定理の文面と意味も変えない。

関数の数は `scripts/rv32/coverage.py`（`c1f372b0`、`--rom tests/rv32/fixtures/esp32c61_rev100_rom.elf --no-build`、既定の `--rules strict` と `--n1-branches all`）の模型と、それをモジュールとして読み込む作業用のスクリプトで数えた。スクリプトは、阻害要因 `CALL:noreturn` の呼び出しごとに行き先の番地を引き、選択肢ごとに「停止の表に入った番地への呼び出しは阻害要因でない」として閉包を取り直す。スクリプトはコミットしていない。書き方は U19 までと同じで、模型の数は上限なので「模型」と書く。逆アセンブル（`llvm-objdump -d --mattr=+c,+m,+a,+zicsr`、LLVM 23.1.7）とソースから読んだが検査器を走らせていないことは「推定」、ELF とシンボル表から読んだことは「測定」と書く。`safe check` と `safe prove` は走らせていない。

## 目的

人間は、U19 の次に広げる規則として「生きた経路にある終わらない callee への呼び出し」を選んだ（`AGENTS.md` の 2026-12-07「U19 の後に広げる規則」）。[`coverage.md`](coverage.md) の「U19 の後」では、受理されうる関数は模型で 243 から 274 に増える（+31）。そのうち 16 は `vPortExitCritical` とその呼び出し元である。

今の `Meets` は total で、関数は必ず戻らなければならない。戻らない関数（`__assert_func`、`abort`）を到達しうる経路で呼ぶと、定理はモデルの中で偽になる。U11 は、型の事実でその点に到達しないと示せる場合だけ呼び出しを受理した（U9 の設計の (n1)）。この文書は、残りの呼び出しを定理にどう入れるかの選択肢を比べ、推奨案、作業単位、人間が決めることを示す。

## 要点

調べて分かったことのうち、設計の前提を変えるものを先に書く。

1. **+31 は再現した。ただし、実際に意味のある増分は +27、そのうち戻りうる関数は 22 である（模型）。** 模型の +31 は、名前で終わらないと分かる関数（`NORETURN_NAMES`）と、構造で終わらないと分かる関数をすべて停止として扱う。その 31 のうち `_vector_table`（トラップのベクタ。`j _panic_handler` の 1 命令で、ABI の関数ではない）と `esp_system_abort`（それ自体が停止の候補）は対象にならない。`panic_restart` と `__esp_sys_init_fn_init_efuse_check` は `esp_restart_noos` か `esp_restart` を停止に入れたときだけ増える。停止の表を ELF の `abort`（`0x40803fc0`）と `__assert_func`（`0x40804036`）の 2 つにすると +27 で、`--rom` の有無とも同じである。27 のうち 5 つ（`prvDeleteTCB.part.0`、`intr_get_item.part.0`、`memspi_host_erase_block.part.0`、`regdma_find_module_link_head.part.0`、`spi_timing_get_flash_timing_param`）は、どの経路でも停止に着く関数である。
2. **`vPortExitCritical` の 16 は再現した（模型）。** `vPortExitCritical` は大域 `port_uxCriticalNesting` を `lw 0x50(a5)` で読み、0 なら `__assert_func` を呼ぶ。U15 の (h1) で大域の値は各ステップの後に任意なので、入口の事実ではこの経路を除けない。16 関数の一覧は「増える関数」にある。
3. **ほかの 6 つの assert は、周辺レジスタか大域の値で決まる（逆アセンブル）。** `rtc_clk_xtal_freq_get` は `0x600960e8` のビット 24..30 が 40 でなければ `__assert_func` を呼ぶ。`mmu_hal_pages_to_bytes` は `0x60002384` のページの大きさの欄が 3 なら `abort` を呼ぶ。`pcTaskGetName` と `xTaskGetIdleTaskHandleForCore` は大域（`pxCurrentTCBs`、`xIdleTaskHandle`）が 0 なら呼ぶ。`trust.md` の周辺レジスタの節は、窓から読んだ値が終わらない関数への経路を決める場合を「覆わない」と記録している。(n2) はこれを閉じる。
4. **ROM の `abort` はバイトの上では戻る（逆アセンブル）。** ROM の `abort`（`0x40025e38`）は、システムコールの表のポインタ（`0x4084ffd4` の語の `+0x14`）を読んで `jalr` し、`__riscv_restore_3` で戻る。ROM の `__assert_func` は表の `+0x90` が 0 でなければそれを呼び、その後 `ets_printf` を呼んで `j .` で止まる。名前で停止の表を引くと ROM の同じ名前の関数も入り、模型では ROM の 12 関数（`__addvsi3` などの溢れを検査する算術）が候補になった。表は名前ではなく番地で持ち、ファームウェアの 2 つに限る。番地で引いた模型でも、ファームウェアの増分は +27 のままで、ROM の候補は増えない（模型）。
5. **ファームウェアの `abort` と `__assert_func` は、呼び出し元に戻らない（逆アセンブルとソース）。** どちらもメッセージを自分のフレームに作り、`esp_system_abort(msg)` を呼ぶ。`esp_system_abort` は `panic_abort` を呼ぶ。`panic_abort` は `g_panic_abort` に 1、`g_panic_abort_details` にメッセージの番地を書き、`unimp`（不正命令の例外）を実行し、その後は `j .` である。例外は `_panic_handler` から `esp_panic_handler` に進み、表示した後 `panic_restart` から `esp_restart_noos` を経て ROM の `software_reset_cpu` でチップをリセットする（ESP-IDF v6.1.1 の `panic.c`、`system_internal.c`、既定の `ESP_SYSTEM_PANIC_PRINT_REBOOT`）。デバッガが付いていると `esp_panic_handler` は `unimp` の番地にブレークポイントを置いて戻る（`CONFIG_ESP_DEBUG_OCDAWARE`。`esp_cpu_set_breakpoint` がフィクスチャにある）が、そのときも次の命令は `j .` で、呼び出し元には戻らない。
6. **停止の経路は、関数の権限の外のメモリに書く（ソース）。** 現在の sp より下のフレーム（`abort` は 0x70 バイト）、`panic.c` の大域、UART と WDT のレジスタ、LP_AON のリセット理由（`esp_reset_reason_set_hint`）である。コアダンプ（`esp_core_dump_write`）と gdbstub（`esp_gdbstub_panic_handler`）はフィクスチャにリンクされていない（測定）。定理は停止の入口で終わり、停止の経路が何をするかは述べない。
7. **停止の経路そのものを証明する案（n4）は、今は 0 増える（模型）。** `abort` と `__assert_func` は、スタックの番地を `memset`、`itoa`、`strcat`、`memcpy` に渡す（`FRAME:addr-escape`、`CALLEE:cap`）。`unimp` を停止として扱っても、増えるのは `esp_system_abort` と `panic_abort` の 2 つだけで、どちらも戻らない。
8. **部分的な意味（n3）だけでは解けない。** `abort` の入口に着いた実行は関数の領域 `D` を出るので、部分的な `ExecP` もそこで `Done` を求める。`abort` のコードを `D` に入れて検査する（n4 と同じ）か、停止の番地で自分に戻る遷移を `Step` に足す（信頼の根拠の機械の変更で、終了の主張を失う）しかない。
9. **今の `proved` の定理（フィクスチャの `.ann` は 158）を弱めない形がある。** `Spec.Done` に停止の選言を足すと、すべての定理の意味が弱くなる。停止の番地の列を引数に持つ別の定義（`VerifiedImgStop`、`MeetsStop`）を足し、停止を使うモジュールだけがそれを述べれば、今のモジュールの文面と意味は変わらない（「選択肢」の (n2)）。

## 現状

### 終わらない callee の今の扱い

| 層 | 今の扱い | 場所 |
| --- | --- | --- |
| 結果の定義（信頼の根拠） | `Spec.Done` は「入口の `ra` に、保持レジスタと事後条件つきで着く」だけ。`Exec` は `D` を出た最初の状態で `Done` を求め、`Reach` は停止を含む。「a run either returns or never leaves `D`; the latter is excluded by `Reach`」 | `RV32/Spec.lean` |
| 意味 | `Meets c D entry T σ := VerifiedImg c D entry (Sig.spec σ T)` | `RV32/Sem.lean` |
| 呼び出しの合成 | `VerifiedImg.call`、`call_widen`：callee の `Done` から呼び出し元を続ける | `RV32/Call.lean` |
| 検査器 | 呼び出しの行き先は表 `Fn.callees` の関数だけ。表にない番地は `callAfter` が `none`。死んだ点（U11）は規則を問わない | `RV32/Check.lean`、`crates/nocompiler-typed/src/rv32/check.rs` |
| `ensures false` の callee | Lean は受理する（callee の `Meets` は `Done` に着かない）。Rust は呼び出しも末尾呼び出しも拒否する（「the callee ... never returns (its exit constraint is false)」） | `check.rs` の `no_return`、`trust.md` の U12 の節 |
| ROM のリセット | `software_reset`、`software_reset_cpu` と表の項は名前（番地）で拒否 | `rv32/mod.rs`、`rv32/rom.rs`、`trust.md` の「The ROM」 |
| `--assume` の発見法 | 呼び出しをすべて拒否し、`ret` のない callee と、`ret` に着けない点のある callee を拒否する | `rv32::assume::screen` |
| 模型 | `NORETURN_NAMES` と構造（入口から戻れない）で終わらない関数を決め、生きた経路でそれを呼ぶ関数に `CALL:noreturn` を付ける | `scripts/rv32/coverage.py` |

### RV64 の前例

RV64 の状態は終了の状態（`exit`）を持ち、`Spec.Done` は「戻る」か「終了して `onExit`」の選言である（`lean/NoCompiler/Spec.lean`）。`ecall` の `exit` で終わる関数は、後者で定理を満たす。RV32 には `ecall` がなく、状態に終了がない（`RV32/Spec.lean` の冒頭）。

## 実際の呼び出し

### 生きた経路で呼ばれる終わらない関数

`CALL:noreturn` を持つファームウェアの関数は 119 である。行き先（模型の名前）ごとに数える。

| 行き先 | 関数 | 何か |
| --- | --- | --- |
| `__assert_func` | 70 | ファームウェアの関数（`0x40804036`、56 バイト）。`CONFIG_COMPILER_OPTIMIZATION_ASSERTIONS_SILENT` の版 |
| `abort` | 34 | ファームウェアの関数（`0x40803fc0`、118 バイト） |
| `__call_software_reset`、`__call_software_reset_cpu` | 3、1 | ROM の表の項（U17a で名前で拒否） |
| `esp_system_abort` | 3 | ファームウェア（`0x40804456`、6 バイト） |
| `xt_unhandled_exception`、`panic_handler`、`task_wdt_timeout_abort`、`esp_restart_noos`、`panic_restart` | 2 ずつ | パニックとリセットの経路 |
| `_panic_handler`、`panicHandler`、`panic_abort`、`esp_restart_noos_inner`、`vApplicationStackOverflowHook`、`esp_restart`、`esp_panic_handler`、構造で終わらない 3 関数 | 1 ずつ | 同上 |

### 停止の経路が実際にすること

逆アセンブルとソース（ESP-IDF v6.1.1）から読んだ。

- `abort`（`0x40803fc0`）：`addi sp, sp, -0x70`。フレームに 50 バイトのメッセージを `memset` で作り、`itoa` で呼び出し番地と CPU 番号を文字列にし、`strcat` で 4 つをつなぐ。最後に `jal esp_system_abort`。ソースは `components/esp_libc/src/abort.c`。
- `__assert_func`（`0x40804036`）：`addi sp, sp, -0x30`。`gp + 0x40` の 16 バイト（`"assert failed: "`）を `memcpy` でフレームに写し、`itoa(ra − 4)` を足し、`jal esp_system_abort`。引数（ファイル名、行、式）は読まない。ソースは `components/esp_libc/src/assert.c` の `CONFIG_COMPILER_OPTIMIZATION_ASSERTIONS_SILENT` の枝で、フィクスチャの `sdkconfig.defaults` がこれを選ぶ。
- `esp_system_abort`（`0x40804456`）：`addi sp, sp, -0x10; sw ra, 12(sp); jal panic_abort`。
- `panic_abort`（`0x40804486`）：`sb 1, g_panic_abort`（`0x40808f94`）、`sw a0, g_panic_abort_details`（`0x40808f90`）、`unimp`、`j .`。
- その後（推定。シンボル名と `panic.c`、`panic_handler.c` のソースから。逆アセンブルでは追っていない）：不正命令の例外で `_panic_handler`（`0x40800100`）に入り、`panicHandler`、`panic_handler`、`esp_panic_handler` と進む。`esp_panic_handler` は WDT に餌をやり、UART などに表示し、`esp_reset_reason_set_hint(ESP_RST_PANIC)` を書き、`panic_restart` を呼ぶ。`panic_restart` は `esp_restart_noos`、`esp_restart_noos_inner` を経て ROM の `software_reset_cpu` を呼び、その後は `j .` である（`esp_restart_noos_inner` の逆アセンブル）。パニックの中で例外がもう一度起きると、`esp_panic_handler_increment_entry_count` が `panic_restart` を呼ぶ。
- 設定（測定。`llvm-nm`）：`esp_core_dump_write`、`esp_gdbstub_panic_handler`、`esp_panic_handler_reset_modules_on_exit_and_halt` はない。`panic_restart`、`esp_cpu_set_breakpoint`、`semihosting_call_noerrno` はある。既定の `ESP_SYSTEM_PANIC_PRINT_REBOOT`（`components/esp_system/Kconfig`）と、OCDAWARE が有効であることに合う。
- デバッガが付いているとき：`esp_panic_handler` は `esp_cpu_set_breakpoint(0, info->addr)` で例外の番地にブレークポイントを置いて戻る（`panic.c`）。`mret` は `unimp` に戻り、デバッガが止める。デバッガが pc を変えなければ、呼び出し元には戻らない。
- 停止の入口から `unimp` までは、呼び出し元が閾値を上げていなければ割り込みが許されている。この間に割り込みのハンドラが走り、FreeRTOS がほかのタスクに切り替えることもありうる。呼び出し元のタスクが先へ進むことはない。

`esp_restart` は違う。登録された終了ハンドラを `jalr a5` で順に呼んでから `esp_restart_noos` に進む（逆アセンブル）。ハンドラは任意のコードで、フラッシュに書くこともありうる。

### 増える関数（模型、停止の表がファームウェアの `abort` と `__assert_func`）

+27（`--rom` で 243 から 270、なしで 233 から 260）。

| 群 | 関数 | 停止を決める値 |
| --- | --- | --- |
| `vPortExitCritical` の 16 | `vPortExitCritical`、`periph_rcc_exit`、`periph_rcc_acquire_exit`、`periph_rcc_release_exit`、`esp_cache_sync_ops_exit_critical_section`、`_multi_heap_unlock`、`modem_clock_i2c_master_configure`、`enable_timer_group0_for_calibration`、`esp_rtc_get_time_us`、`esp_clk_slowclk_cal_set`、`esp_register_freertos_idle_hook_for_cpu`、`esp_register_freertos_idle_hook_for_cpu.part.0`、`esp_register_freertos_tick_hook_for_cpu`、`esp_register_freertos_tick_hook_for_cpu.part.0`、`prvIsQueueEmpty`、`xQueueGetMutexHolder` | 大域 `port_uxCriticalNesting`（`0x40809050`） |
| 窓の値 | `rtc_clk_xtal_freq_get`（`__assert_func`）、その呼び出し元 `esp_clk_xtal_freq` と `rtc_clk_cpu_freq_mhz_to_config`、`mmu_hal_pages_to_bytes`（`abort`） | `0x600960e8`、`0x60002384` |
| 大域の値 | `pcTaskGetName`、`xTaskGetIdleTaskHandleForCore` | `pxCurrentTCBs`（`0x40809038`）、`xIdleTaskHandle`（`0x40809004`） |
| 必ず停止する | `prvDeleteTCB.part.0`、`intr_get_item.part.0`、`memspi_host_erase_block.part.0`、`regdma_find_module_link_head.part.0`（`__assert_func`）、`spi_timing_get_flash_timing_param`（`abort`） | なし（入口から停止まで一本道） |

ほかの表で数えた（模型）。

| 停止の表 | 増分 | 必ず停止する関数 |
| --- | --- | --- |
| `__assert_func` だけ | +25（`mmu_hal_pages_to_bytes`、`spi_timing_get_flash_timing_param` が増えない） | 4 |
| `abort`、`__assert_func`（推奨） | +27 | 5 |
| 上に `esp_system_abort` | +27（増えない） | 5 |
| 上に `esp_restart`、`esp_restart_noos` | +29（`__esp_sys_init_fn_init_efuse_check`、`panic_restart`） | 6 |
| 上に ROM の `software_reset`、`software_reset_cpu` と表の項 | +27（呼ぶ 4 関数は、別の阻害要因か止まる callee がある） | 5 |
| 名前と構造で終わらないすべて（今の模型） | +31（`_vector_table`、`esp_system_abort` を含む） | 8 |
| (n4) 停止の表の関数も証明する | 0 | |
| (n4) で `unimp` も停止にする | +2（`esp_system_abort`、`panic_abort`） | 2 |
| `ensures false` の callee を呼べるようにする | +0（必ず停止する 5 関数を呼ぶ関数は、ほかの阻害要因で止まる） | |

`--assume` の callee を許した閉包も 243 から 270 である。ただし、この数は発見法を今のまま（停止の呼び出しを持つ callee は仮定できない）にした下限で、発見法を広げた場合は数えていない。

### 対象の関数（逆アセンブルを読んだ）

- `vPortExitCritical`（`0x408047cc`、60 バイト）：`lw a4, port_uxCriticalNesting`。0 なら `addi sp, sp, -16; sw ra, 12(sp); jal __assert_func`。そうでなければもう一度読み、0 なら戻り、1 を引いて書き、もう一度読んで 0 なら `port_uxOldInterruptState` を `a0` に読み、`vPortClearInterruptMaskFromISR` へ末尾呼び出し。`.ann` は `global port_uxCriticalNesting rw`、`global port_uxOldInterruptState ro`、`stack 16`（推定）。
- `rtc_clk_xtal_freq_get`（`0x40800d6a`、44 バイト）：`lw a0, 0xe8(0x60096000)`（周辺レジスタの窓の語）、`srli 24`、`andi 0x7f`、`beq a0, 40` なら `ret`、そうでなければ `__assert_func`。戻る経路では `a0 = 40` が事実になる（`brFacts` の `beq`）ので、`out a0: int(r) where r = 40` が書ける（推定）。
- `esp_clk_xtal_freq`（24 バイト）：`rtc_clk_xtal_freq_get` を呼び、`a0 × 1000000` を返す。`out a0: int(r) where r = 40000000` が書ける見込み（定数どうしの `mul` は線形式、推定）。
- `mmu_hal_pages_to_bytes`（48 バイト）：`lw 0x384(0x60002000)` のビット 3..4 で 16、15、14 を選び、3 なら `abort`。`a1 << k` を返す。
- `pcTaskGetName`（38 バイト）：`a0 = 0` なら `pxCurrentTCBs` を読み、それも 0 なら `__assert_func`。`a0 + 0x34` を返す。`global pxCurrentTCBs ro`。
- `xTaskGetIdleTaskHandleForCore`（34 バイト）：`a0 ≠ 0` なら `__assert_func`。`xIdleTaskHandle` を読み、0 なら `__assert_func`。`global xIdleTaskHandle ro`。
- `_multi_heap_unlock`（20 バイト）：`a0 = 0` なら戻る。`xPortInIsrContext` を呼び、`vPortExitCritical` へ末尾呼び出し。
- `prvIsQueueEmpty`（38 バイト）：`vPortEnterCritical`、`lw s0, 0x38(a0)`、`vPortExitCritical`、`seqz`。`borrow q ↦ bytes[60] ro` 程度（推定）。
- `periph_rcc_exit`（4 バイト）：`j vPortExitCritical`。
- `prvDeleteTCB.part.0`（16 バイト）：`addi sp, sp, -16; sw ra, 12(sp); jal __assert_func`。GCC が `assert` の失敗側を切り出した関数である。

## 停止は実機で何を意味するか

定理に停止を入れるとき、分けて考えることが 3 つある。

1. 停止の入口に着くまでの関数の振る舞い。これは定理が述べる（権限の中だけを触る、詰まらない、停止の入口に着くか戻るまでに終わる）。
2. 停止の入口から先で、呼び出し元に戻らないこと。定理の外で、名前のある仮定にする（ABORT-1）。
3. 停止の経路そのものの振る舞い（何を書くか）。定理は何も述べない。

3 について。停止の経路は、関数がどの能力も持たないメモリに書く（要点 6）。それでも結果の読み方は変わらない。停止の経路が書くのは、現在の sp より下のスタック（割り込みと同じ扱いのバイト）、パニックのモジュールの大域、周辺レジスタ、LP_AON のリセット理由である。チップはその後リセットされ、SRAM は初期化し直される。リセットをまたいで残るもの（LP_AON のリセット理由、RTC メモリ、フラッシュ）のうち、このフィクスチャの停止の経路が書くのはリセット理由だけと読んだ（コアダンプと gdbstub はリンクされていない）。これは `panic.c` を読んだ結果で、`esp_panic_handler` が呼ぶすべての関数は追っていない（「分からないこと」）。

停止の経路も証明する (n4) なら 3 も定理に入るが、今は 0 増える（要点 7）。

## 選択肢

### (n2) 停止の番地を `Done` のもう一つの出口にする（推奨）

関数の実行は「入口の `ra` に正しく戻る」か「停止の番地の列 `stops` のどれかに着く」で終わる、と定理が述べる。RV64 の `Done` の終了の分岐と同じ考え方で、機械の状態と `Step` は変えない。

#### 定義の入れ方

2 つの入れ方がある（質問 2）。

(a) 別の定義を足す（推奨）。

```lean
-- RV32/Spec.lean
/-- (unit U20) How a run of the function ends when it may also stop: as `Done`, or at the entry of one
    of `stops` (functions that never return to their caller, ABORT-1 in docs/isa/trust.md). Nothing is
    said of the state at a stop. -/
def Spec.DoneOrStop (sp : Spec α) (stops : List Word) (a : α) (s s' : State) : Prop :=
  sp.Done a s s' ∨ s'.pc ∈ stops

def VerifiedImgStop {α : Type} (c : Code) (D : Dom) (entry : Word) (sp : Spec α)
    (stops : List Word) : Prop :=
  ∀ a s, Entry D entry s → sp.pre a s → Exec c (sp.perm a s) D (sp.DoneOrStop stops a s) s

-- RV32/Sem.lean
def MeetsStop (c : Code) (D : Dom) (entry : Word) (T : TokEnv) (σ : Typed.Sig)
    (stops : List Word) : Prop :=
  VerifiedImgStop c D entry (Sig.spec σ T) stops
```

（形は案で、名前は実装時に決める。）

- `Spec.Done`、`VerifiedImg`、`Meets` は変えない。停止を呼ばない関数のモジュールは今と同じ文面の `Meets` を述べ、`lean::audit` が固定する文面も同じである。
- 停止の列は関数ごとに持つ（次の「停止の列の決め方」）。停止に着きうる関数は、自分の列を `def stops_i : List Word := [0x40804036#32]` と書き、`MeetsStop code fn_i.fullDom fn_i.entry T fn_i.sig stops_i` を述べる。列が空の関数は、同じモジュールの中でも今と同じ `Meets` を述べる。監査は `def assumed` と同じく各 `def stops_i` を書いたとおりに固定する。出力と台帳は、各番地をシンボル名と並べる。
- 証明する補題（信頼の根拠ではない）：`MeetsStop c D e T σ [] ↔ Meets c D e T σ`（`s'.pc ∈ []` は偽）、`S ⊆ S'` なら `MeetsStop … S → MeetsStop … S'`（`Meets → MeetsStop` はその `S = []` の場合）、`VerifiedImgStop.frame`、`VerifiedImgStop.hw`、`hwio`、`hwenv`（適合性の 3 族は `Exec` の `Q` について一般なので、`Q` を `DoneOrStop` にした版を述べる）。

(b) `Spec.Done` そのものに選言を足し、`Spec` に `stops : List Word := []` の欄を足す。今のモジュールの文面は変わらないが、`Done` の定義が変わるので、今の `proved` の定理はすべて「`s'.pc ∈ []` の選言を持つ定理」になる。意味は同じ（`[]` の要素はない）だが、信頼の根拠の定義を読む人には、すべての結果の定義が変わったように見える。既存の証明は `Or.inl` を足す分だけ直す。

(c) 停止の列を共有の `Typed.Sig` に入れる。RV64 と AArch64 に及ぶ。U15 で大域を `Typed` に入れなかったのと同じ理由で、退ける。

#### 停止の列の決め方

- 表は Rust の定数（U17a の `rom::NORETURN` と同じ形）で、名前を持つ。推奨は `abort` と `__assert_func`（質問 3）。
- 名前はファームウェアの ELF の `STT_FUNC` の、節の中にある 1 つのシンボルに引く。ないか 2 つ以上なら `REJECTED [set]`。ROM の同じ名前の関数は表に入れない（要点 4、質問 4）。
- 停止の番地は、その列を持つ関数の領域（`fullDom`）と交わらない。`--function` や `--assume` に停止の名前を書くと `REJECTED [set]`。
- 関数 `f` の列は、`f` の記録が生きた点で呼ぶ停止の番地と、`f` の callee（集合の関数と仮定した callee）の列の和にする（質問 9）。callee の列は呼び出し元の列に含まれる。停止の呼び出しがすべて死んだ点（U11）にあり、停止しうる callee もない関数の列は空で、今と同じ `Meets` と `proved` になる。`vPortExitCritical` と `vPortClearInterruptMaskFromISR` の集合では、前者だけが `[__assert_func]` を持ち、後者は今と同じ `proved` である（U19c で単独で `proved`）。`check_lock_nonzero` は今の `.ann`（`where 0 < p ∧ p < 2^32`）のまま `proved` で、`where p ≠ 0` に弱めると停止つきの結果になる。
- 停止の番地に ELF のバイトは要らない（行き先は取得されない）。だから表を番地の定数で持つと、ROM の番地も `--rom` なしで紛れ込める。名前をファームウェアの関数に限るのはこのためでもある。

#### 検査器の規則

- `Fn` に `stops : List Word := []`。`Prog.ok` は、各関数について、列のどの番地も自分の `fullDom` に入らないことと、表の各 callee（後ろの関数）の列が自分の列に含まれることを確かめる。`Prog.okA` は仮定した callee の列（`assumed` の項に足す）についても同じことを確かめる。
- 停止の呼び出し：`jal`、`jalr`（`callTarget` が定数を返すもの、`rd` は `ra` でも `x0` でもよい）で、行き先が `f.stops` にあるもの。後続の辺を持たない。引数、スタック、保持レジスタには何も求めない。`Effect` の分類は、今の呼び出しと末尾呼び出しの前に置く。
- 停止の前の命令は今までどおり検査する。`vPortExitCritical` の `addi sp, sp, -16; sw ra, 12(sp)` には `stack 16` が要る。
- 健全性：停止の呼び出しの 1 歩は pc を `t ∈ stops` にする。`t` は `D` にないので、`Exec` はその状態で終わり、`DoneOrStop` の右の選言で閉じる。`Fn.check_sound` の不変条件に新しい場合が 1 つ増える。
- 合成：callee の `VerifiedImgStop` から呼び出し元を続ける補題（`VerifiedImgStop.call`、`call_widen`）。callee が戻れば今の継続、停止に着けば、その番地は呼び出し元の列にあり（包含）、呼び出し元の `D` にない（`Prog.ok` の検査）ので、呼び出し元の `Exec` もそこで終わる。包含の検査で「停止しうる」は推移的に伝わる。停止しない callee（`Meets`）は単調性の補題で同じ形にする。末尾呼び出しも同じである。
- Rust の写し（`check.rs`、`infer.rs`）：停止の呼び出しの後続に `bottom` を渡す（U11 の死んだ点と同じ）。生きた点で呼んだ停止の番地を記録に残し、callee の列と合わせて関数の列を作り、出力に使う。
- `--assume`：仮定した callee の列は、発見法がその逆アセンブルに見つけた停止の番地への `jal`、`auipc` + `jalr`、末尾の `jal x0` の行き先で、`assumed` の項に入る。発見法はそれらを経路の終わりとして通す（質問 8）。`hA` は各項について `MeetsStop code dom entry T sig stops`（列が空の項は今の `Meets`）を述べ、呼び出し元の列は仮定した callee の列を含む。仮定は弱くなるので、偽になりにくい。

#### 定理の意味

`MeetsStop` は次を述べる。前提を満たす入口から、どの実行も

- 権限の中だけを触り、詰まらず、終わる。
- 入口の `ra` に、保持レジスタと事後条件つきで戻るか、`stops` のどれかの番地に着く。着いたときの状態については何も述べない。

`Done` の左の選言に着いた実行は、今の `Meets` と同じことを満たす。停止の番地に着いた後のことは ABORT-1 による。

#### 仮定

- ABORT-1（新規）：ハートが `stops` の番地から命令を取得した後、チップがリセットされるか止まるまで、検証した関数の領域の命令は実行されない。デバッガが pc を変える場合を除く。根拠は要点 5 の経路で、フィクスチャの設定（`ESP_SYSTEM_PANIC_PRINT_REBOOT`、gdbstub なし）での読みである。gdbstub を有効にしたビルド、パニックの後に戻るよう ESP-IDF を変えたビルドでは確かめていない。
- 停止の経路がスタックを使うこと：`abort` だけで 0x70 バイト、さらに例外のフレームとパニックのハンドラが現在の sp より下を使う。タスクのスタックに余裕がなければ、ハードウェアのスタックガードか別の例外でパニックがもう一度起き、`esp_panic_handler_increment_entry_count` が `panic_restart` を呼ぶ（ソースの読み）。ABORT-1 はこの場合も成り立つと読んだ。
- 停止の経路が書くもの（要点 6）は、仮定ではなく「定理が覆わないもの」として `trust.md` に書く。

#### 空虚にならないか

- `pre_sat` は変わらない。前提を満たす入口状態がないことは、今までどおり `REJECTED [sig]` になる。
- 必ず停止する関数では、定理は「権限の中だけを触って停止に着く」だけで、戻ることは何も述べない。偽ではないが弱い。報告でそれを示す（質問 6、7）。
- `ensures false` の callee（Rust は今拒否する）は、`MeetsStop` の下では空虚でない。戻る選言は事後条件が偽なので成り立たず、実行は必ず停止に着く。呼び出し元では、呼び出しの後の型が `ff` の事実を持ち、U11 の死んだ点になる。模型の増分は 0 なので、U20 では Rust の拒否を続ける（質問 7）。

#### 受理できるもの

+27（模型）。戻りうる関数は 22。対象の関数は「作業単位」に並べる。

### (n3) 部分的な意味にする

`ExecP`（`Core.ReachP`、RV64 の `MeetsP`）で、終了を主張しない定理にする。

- それだけでは解けない（要点 8）。停止の入口は `D` の外なので、`ExecP` もそこで `Done` を求める。
- 解くには、(i) 停止の経路のコードを `D` に入れて検査するか（`unimp` で `Step` が詰まるので、さらに `unimp` を例外として扱う遷移が要る）、(ii) 停止の番地で自分に戻る遷移を `Step` に足す。(ii) は信頼の根拠の機械の変更で、定理は「戻るか、停止の番地で止まり続ける」と読める。(n2) と同じ情報を、終了の主張を失って述べることになる。
- 停止しない関数の定理まで弱くなる（どの実行も終わる、を失う）。
- 退ける。

### (n4) 停止の経路も閉じた集合で証明する

`abort` と `__assert_func` を集合に入れ、`esp_system_abort` か `panic_abort` の `unimp` までを証明する。停止の表は小さくなり（`unimp`、つまり不正命令の例外だけ）、ABORT-1 は「不正命令の例外のハンドラは戻らない」に縮む。

- 今は 0 増える（模型）。`abort` と `__assert_func` がスタックの番地を callee に渡すので、`FRAME:addr-escape` と `CALLEE:cap` の規則が先に要る（[`coverage.md`](coverage.md) の貪欲な順序で +49 の群）。
- `panic_abort` は 2 つの大域に書くので、停止の経路を呼ぶすべての関数の `.ann` に `global g_panic_abort rw` などが要る。停止の番地を `panic_abort` の入口に置けば避けられる。
- (n2) の後に段階的に移れる。`stops = [abort, __assert_func]` で証明した関数は、`abort` と `__assert_func` を `stops = [panic_abort]` で証明すれば、合成の補題で `stops = [panic_abort]` の結果に移せる（推定。補題は書いていない）。U20 では行わない。

### (g) 大域と窓の値についての仮定で、停止の経路を死なせる

`vPortExitCritical` の入口で `port_uxCriticalNesting ≥ 1` を前提にし、assert の経路を U11 の死んだ点にする。結果は停止なしの `proved` で、(n2) より強い。

- U15 の (h1) で大域の値は各ステップの後に任意なので、入口の前提は 1 歩目の後に効かない。`vPortExitCritical` は `lw` でもう一度読む。必要なのは、(i) その大域について「ほかの主体はこの関数の間に値を変えない（または不変条件を保つ）」という頼りの条件（`Perm.Havoc` の変更、信頼の根拠）、(ii) 署名が大域の値を述べる構文（共有の `Typed` か Rust の展開）、(iii) 呼び出し元がそれを示すこと（`vPortEnterCritical` の事後条件 `nesting' = nesting + 1` と、溢れないこと）である。
- 窓の値（`rtc_clk_xtal_freq_get` の 40 MHz、`mmu_hal_pages_to_bytes` のページの大きさ）には、周辺レジスタの値についての仮定が要る。U14 の質問 7（窓から読んだ値で決まる経路）で記録だけにした問題である。
- 仮定はどれも「assert は失敗しない」を述べるので、(n2) の ABORT-1 より強く、外れたときの害も大きい。[`coverage.md`](coverage.md) の「大域の値の不変条件」の行と合わせて、後で設計する。U20 では行わない。

### (d) 拒否を続ける

今のまま。増分は 0。

### 比較

| | (n2) 停止の出口 | (n3) 部分的な意味 | (n4) 停止の経路も証明 | (g) 値の仮定 | (d) 拒否 |
| --- | --- | --- | --- | --- | --- |
| `Spec.lean`、`Sem.lean` | `DoneOrStop`、`VerifiedImgStop`、`MeetsStop`（今の定義は変えない） | `MeetsP` と、停止の番地の自己遷移（`Step`） | 変えない（`unimp` を停止にするなら (n2) と同じ形） | `Perm.Havoc` に頼りの条件 | 変えない |
| 新しい仮定 | ABORT-1 | ABORT-1 と同じもの | 不正命令の例外は戻らない | 大域と窓の値 | なし |
| 今の `proved` の定理 | 文面も意味も同じ | 停止を呼ぶ関数の定理が終了を失う | 同じ | 同じ | 同じ |
| 増分（模型） | +27（戻りうる 22） | (n2) と同じ以下 | 0（`unimp` を停止にして +2） | 個別の仮定しだいで最大 22 | 0 |
| 見積もり | Lean 300〜550 行、Rust 400〜700 行 | 大 | 先に `FRAME:addr-escape` | 大 | 0 |

見積もりは U9b、U9c、U12 の行数からの推定である。

## 推奨

(n2) の (a) を推す。停止の表はファームウェアの `abort` と `__assert_func` の 2 つにする。

- +27 のすべてを受理し、今の `proved` の定理の文面と意味を変えない。停止に着きうる関数の結果だけが、別の定義 `MeetsStop` と自分の停止の列を述べる。
- 定理は C の `assert` の意味そのもの（正しく戻るか、中断する）を述べる。中断までの振る舞いは今と同じ強さで定理に入る。
- 新しい仮定は ABORT-1 の 1 つで、その根拠はフィクスチャのバイトとソースで読める（要点 5）。
- (n3) は (n2) を弱めたものにしかならず、(n4) と (g) は今の増分が 0 か、より強い仮定が要る。(n4) は `FRAME:addr-escape` の後に (n2) の上で段階的に入れられる。
- `esp_restart` は終了ハンドラ（任意のコード）を走らせてからリセットするので、ABORT-1 の根拠（停止の経路が決まったコードである）が成り立たない。表に入れない。ROM の `abort` と `__assert_func` は、ESP-IDF がシステムコールの表に入れる関数についての仮定が要るので、入れない。

## 作業単位

各単位はコミットを小さく分け、CI を通してから次へ進む。

### U20a：信頼の根拠（検査器は変えない）

- `RV32/Spec.lean`：`Spec.DoneOrStop`、`VerifiedImgStop`。冒頭の注釈の「a run either returns or never leaves `D`」に停止の出口を足す。
- `RV32/Sem.lean`：`MeetsStop`。
- 補題（`RV32/Frame.lean`、`Call.lean`、`Adequacy.lean` か新しいファイル）：`MeetsStop` の `[]` と `Meets` の同値、`Meets → MeetsStop`、`frame`、`hw`、`hwio`、`hwenv`。
- `docs/isa/trust.md`：RV32 の表の「Result definitions」の行と、新しい節「Stops (unit U20a)」に定義、ABORT-1、停止の経路が書くもの（覆わないもの）、停止の表の出典。
- 終わりの確認：`lake build` が通る。`grep -rnwE "sorry|admit|axiom|native_decide" lean --include='*.lean' --exclude-dir=.lake` が 4 件のまま。`NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32` で今の `proved` がすべて `proved` のまま、生成するモジュールの文面が同じ。

### U20b：停止の呼び出しの規則（葉と、停止しない callee の集合）

- `RV32/Check.lean`、`rv32/check.rs`、`infer.rs`：`Fn.stops`、停止の呼び出し（後続なし）、`Prog.ok` の検査。`Fn.check_sound` の停止の場合と、`MeetsStop` を述べる版。停止しない callee は `Meets → MeetsStop` で合成する。
- `rv32/lean.rs`：関数ごとの `def stops_i`、`MeetsStop` の定理、監査の固定。列が空の関数は今と同じ文面。
- CLI（`rv32/mod.rs`、`crates/nocompiler-rel/src/kernel/rv32.rs`）：停止の表の名前を番地に引く、出力と台帳の `stops`、質問 6 の答えの状態。
- `TypedTests/RV32Stop.lean`（名前は案）：手書きの parcel 列で、停止を呼ぶ関数が `MeetsStop` を満たすこと。負例：停止の番地が `D` の中、表にない番地への呼び出し、停止の前に権限の外へ書く関数、停止の前に `stack` を超える関数が `check = false`。`MeetsStop` の `[]` と `Meets` の同値の例。
- 対象：
  - `rtc_clk_xtal_freq_get`（窓の `lw`、`beq a0, 40`、`__assert_func`。`out a0: int(r) where r = 40`）。
  - `mmu_hal_pages_to_bytes`（窓の `lw`、`abort`）。
  - `pcTaskGetName`（`global pxCurrentTCBs ro`）、`xTaskGetIdleTaskHandleForCore`（`global xIdleTaskHandle ro`）。
  - `vPortExitCritical` と `vPortClearInterruptMaskFromISR` の閉じた集合（大域 2 つ、`stack 16`、停止しない callee への末尾呼び出し）。
- 終わりの確認：5 関数が `safe prove` で停止つきの結果になり、各関数の列が実際に呼ぶ番地だけを持つ。`vPortClearInterruptMaskFromISR` は同じ集合の中で `proved` のまま。`check_lock_nonzero` が今の `.ann` で `proved` のまま、`where p ≠ 0` で停止つきの結果になる（CLI のテストの期待を直す）。

### U20c：停止しうる callee の合成と `--assume`

- `VerifiedImgStop.call`、`call_widen`、末尾呼び出しの版、`Prog.sound` と `Prog.soundA` の `MeetsStop` 版。callee の列の包含の検査。
- `rv32::assume::screen`：停止の番地への呼び出しと末尾の `jal x0` を経路の終わりとして通す。
- 対象：`esp_clk_xtal_freq`（`out a0: int(r) where r = 40000000` の見込み）、`rtc_clk_cpu_freq_mhz_to_config`、`periph_rcc_exit`、`periph_rcc_acquire_exit`、`periph_rcc_release_exit`、`esp_cache_sync_ops_exit_critical_section`、`_multi_heap_unlock`（`xPortInIsrContext` と）、`prvIsQueueEmpty`、`xQueueGetMutexHolder`（`vPortEnterCritical` と）、`esp_register_freertos_{idle,tick}_hook_for_cpu` と `.part.0`、`esp_rtc_get_time_us`、`esp_clk_slowclk_cal_set`（`rtc_time_get` と）、`modem_clock_i2c_master_configure`、`enable_timer_group0_for_calibration`（`periph_rcc_*_enter` と）。`_multi_heap_unlock` を `--assume vPortExitCritical=...` で仮定した結果。
- 終わりの確認：上の関数が停止つきの結果になる。`vPortExitCritical` を仮定した `_multi_heap_unlock` の `hA` が `MeetsStop` を述べる。

### U20d：模型と文書

- `coverage.py`：停止の表（番地）への呼び出しを `CALL:stop` とし、阻害要因に数えない。ほかの終わらない callee は `CALL:noreturn` のまま。発見法の模型も停止の呼び出しを通す。自己検査に U20b と U20c の結果を足す。
- [`coverage.md`](coverage.md) に「U20 の後」、この文書に各単位の完了と「U20 のまとめ」、[`docs/typed/cli.md`](../typed/cli.md) の拒否の文面と新しい状態。
- 終わりの確認：`coverage.py` の自己検査が `--rom` の有無とも通り、候補が 243 から 270 になる（模型）。

## 人間が決めること

1. 方式
   - (n2) 戻るか、停止の番地に着くかを `Done` の出口にする（推奨。+27）
   - (n3) 部分的な意味にする（停止の番地の自己遷移が要り、終了の主張を失う）
   - (n4) 停止の経路も閉じた集合で証明する（今は +0）
   - (g) 大域と窓の値についての仮定で、assert の経路を死なせる（後で設計）
   - (d) 拒否を続ける
2. 定理の形
   - (a) `DoneOrStop`、`VerifiedImgStop`、`MeetsStop` を別に足し、停止に着きうる関数だけが述べる。今の定理は文面も定義も変わらない（推奨）
   - (b) `Spec.Done` に選言を足し、`Spec` に `stops := []` の欄を足す。文面は同じだが、すべての定理の定義が変わる
   - (c) 停止の列を共有の `Typed.Sig` に入れる
3. 停止の表
   - (a) ファームウェアの `abort` と `__assert_func`（推奨。+27）
   - (b) `__assert_func` だけ（+25）
   - (c) (a) に `esp_system_abort`（+0。害はない）
   - (d) (a) に `esp_restart` と `esp_restart_noos`（+2。`esp_restart` は終了ハンドラを走らせるので、ABORT-1 の根拠が弱い）
   - (e) 利用者が `--stop SYM` で足せる（表の外の名前は仮定として扱う）
4. ROM の終わらない関数
   - (a) U20 では停止に入れない。ROM の `abort` と `__assert_func` は呼び出しを拒否のまま、`software_reset*` は名前で拒否のまま（推奨。今の増分 0）
   - (b) ROM の `abort` を、ESP-IDF がシステムコールの表に入れる関数についての仮定とともに停止にする
   - (c) `software_reset*` を拒否から停止に変える（+0）
5. 仮定の書き方
   - (a) `trust.md` に ABORT-1（停止の番地から命令を取得した後、リセットか停止まで検証した関数の領域の命令は実行されない。デバッガが pc を変える場合を除く）を書き、停止の経路が書くもの（現在の sp より下、`panic.c` の大域、周辺レジスタ、LP_AON のリセット理由）を「覆わないもの」として書く（推奨）
   - (b) さらに、Rust がフィクスチャの ELF に `esp_gdbstub_panic_handler` と `esp_core_dump_write` がないことを確かめ、あれば停止を使う結果を拒否する
6. 報告
   - (a) 列が空でない関数の結果を新しい状態 `proved_may_stop`（終了コード 0）にし、行と台帳に `stops`（名前と番地）を並べる。状態は関数ごとで、同じ集合の中でも列が空の関数は `proved` のまま。仮定もあるときは `proved_assuming` に `stops` を並べる。`proved` は今までどおり「必ず戻る」を意味する（推奨）
   - (b) 状態は `proved` のままにし、`stops` の欄だけを足す
   - (c) `--allow-stop` のような明示の指定がなければ今までどおり拒否し、指定があれば (a)
   - `proved_assuming` の終了コードを 0 にした理由（2026-12-04）は、`--assume` を書くことが仮定を受け入れる意思表示になる、だった。停止の表は道具が決め、利用者が書くものがない。同じ理由を停止に当てはめるなら (c) になる。(a) を推すのは、別の状態の名前で弱い定理を見分けられ、今の `proved` の期待（CI のテストなど）が黙って弱くならないからである
7. 必ず停止する関数（5 つ）と `ensures false` の callee
   - (a) 記録に生きた戻り（`ret` と末尾呼び出し）がない関数は、署名の事後条件が偽のときだけ受理する（`ensures false`。構文解析器 `crates/nocompiler-typed/src/syntax.rs` は `ensures φ` を事後条件として読む。`docs/typed/syntax.md` の予約語の一覧にはない。`out` のない署名で `where false` と書くと入口の制約になる）。定理が「戻らない」を述べる。`ensures false` の callee の呼び出しは、Rust が今までどおり拒否する（推奨。増分 0）
   - (b) どの署名でも受理し、Rust の報告に「戻らない」と書く
   - (c) 拒否する
8. `--assume`
   - (a) 仮定した callee の列を発見法が見つけた停止の番地とし、`hA` はその列の `MeetsStop` を述べる。発見法は停止の番地への呼び出しを経路の終わりとして通す（推奨）
   - (b) 仮定した callee は停止を呼ばないこと（発見法は今のまま）
9. 停止の列の持ち方
   - (a) 関数ごと。自分の記録が生きた点で呼ぶ番地と callee の列の和。死んだ点だけで呼び、停止しうる callee もない関数は今と同じ `Meets` と `proved`（推奨）
   - (b) 集合で 1 つ（集合の記録が呼ぶ番地の和）。停止しない関数も、停止しうる関数と同じ集合にあると `MeetsStop` を述べる
   - (c) 表の全部をいつも入れる
10. 模型
    - (a) U20d で `CALL:stop` を `CALL:noreturn` から分け、発見法の模型も合わせる（推奨）
    - (b) 模型は今のままにし、この文書の表を正とする

## 分からないこと

- `esp_panic_handler` が呼ぶすべての関数が何を書くか。`panic.c` を読み、コアダンプと gdbstub がリンクされていないことはシンボル表で確かめたが、表示の関数、`panic_arch.c`、`_panic_handler`（`vectors.S`）の逆アセンブルは追っていない。
- デバッガも gdbstub もないとき、パニックの経路がどこかで戻る経路を持たないこと。ESP-IDF のソースの読みで、逆アセンブルで全経路は確かめていない。
- 停止の経路が使うスタックの深さと、タスクのスタックに余裕がないときの振る舞い（ハードウェアのスタックガードの設定はフィクスチャで確かめていない）。
- ROM の `abort` が呼ぶシステムコールの表の項に、ESP-IDF が何を入れるか（ファームウェアの `abort` だと推定するが、`esp_rom` のソースは読んでいない）。
- `MeetsStop` を述べるモジュールで、`decide +kernel` の時間が変わるか。停止の呼び出しは後続を持たないので、検査は今より軽くなると推定する。
- 対象の関数が実際に停止つきの結果になるか。逆アセンブルを読んだだけで、`.ann` は書いていない。`prvIsQueueEmpty` の借用の大きさ、`rtc_clk_cpu_freq_mhz_to_config` の書き込み先、`esp_clk_xtal_freq` の事後条件は推定である。
- `--assume` で発見法を広げたときの増分は数えていない（発見法を今のままにした下限は 243 から 270）。
- (n4) へ移る合成の補題（`stops` を `abort` から `panic_abort` に替える）は書いていない。

## 出典

- RV32：`lean/NoCompiler/RV32/{Spec,Sem,Call,Check,Step}.lean`、`lean/NoCompiler/Core/Reach.lean`、`lean/NoCompiler/Spec.lean`（RV64 の `Done`）、`crates/nocompiler-typed/src/rv32/{check,mod,assume,lean}.rs`、`crates/nocompiler-typed/src/sig.rs`（`no_return`）、`crates/nocompiler-rel/src/kernel/rv32.rs`、`scripts/rv32/coverage.py`、`docs/isa/trust.md`（RV32 の節、「A closed set of functions」、「Dead points」、「Tail calls」、「An assumed callee」、「The ROM」、「The peripheral window」）、[`phase5-widening-design.md`](phase5-widening-design.md)（P4、(n1)〜(n3)）、[`u11-noreturn.md`](u11-noreturn.md)、[`u12-tail.md`](u12-tail.md)、[`u15-globals-design.md`](u15-globals-design.md)、[`u17-rom-design.md`](u17-rom-design.md)、[`u19-zicsr-design.md`](u19-zicsr-design.md)、[`coverage.md`](coverage.md)（「U19 の後」）
- ESP-IDF v6.1.1（2026-12-07 に `https://raw.githubusercontent.com/espressif/esp-idf/v6.1.1/` から取得）：`components/esp_libc/src/abort.c`、`components/esp_libc/src/assert.c`、`components/esp_system/panic.c`、`components/esp_system/esp_system.c`、`components/esp_system/port/esp_system_chip.c`、`components/esp_system/port/panic_handler.c`、`components/esp_system/port/soc/esp32c61/system_internal.c`、`components/esp_system/Kconfig`
- ファームウェア：`tests/rv32/fixtures/esp32c61.elf`、`tests/rv32/fixtures/esp32c61_rev100_rom.elf`、`examples/rv32/esp-idf/sdkconfig.defaults`、`llvm-objdump`、`llvm-nm`（`/opt/homebrew/opt/llvm/bin`、LLVM 23.1.7）

## U20a の完了

2026-12-07。人間の決定（`AGENTS.md` の 2026-12-07「U20 の方式」の行。質問 1〜10 はすべて推奨の答え）に従い、U20a（信頼の根拠に定義と補題を足す。検査器は変えない）を実装した。コミットは `lean(rv32/U20a)` が 2 つ（定義と補題、`TypedTests`）と `docs(rv32/U20a)`（`trust.md` とこの記録）。設計案は U20a で Rust に何も置かないので、`rust(rv32/U20a)` のコミットはない。RV64、AArch64、共有の `lean/NoCompiler/Typed/`、`Step`、`Machine` は変えていない。`Spec.Done`、`VerifiedImg`、`Meets` の定義と、生成するモジュールの文面、`lean::audit` が固定する文面も変えていない。CI は走らせていない（push していない）。

### 信頼の根拠に足したもの

`lean/NoCompiler/RV32/Spec.lean`：

- `Spec.DoneOrStop (sp : Spec α) (stops : List Word) (a : α) (s s' : State) : Prop := sp.Done a s s' ∨ s'.pc ∈ stops`（143 行目、`namespace Spec` の中の `Done` の後）。
- `VerifiedImgStop (c : Code) (D : Dom) (entry : Word) (sp : Spec α) (stops : List Word) : Prop := ∀ a s, Entry D entry s → sp.pre a s → Exec c (sp.perm a s) D (sp.DoneOrStop stops a s) s`（165 行目、`VerifiedImg` の後）。
- 冒頭の注釈に、`VerifiedImgStop` の停止の出口を 1 段落足した。「a run either returns or never leaves `D`」は `VerifiedImg` について今も正しいので残した。

`lean/NoCompiler/RV32/Sem.lean`：

- `MeetsStop (c : Code) (D : Dom) (entry : Word) (T : TokEnv) (σ : Typed.Sig) (stops : List Word) : Prop := VerifiedImgStop c D entry (Sig.spec σ T) stops`（192 行目、`Meets` の後）。

形は設計案のとおりである。

### 補題（信頼の根拠ではない）

新しいファイル `lean/NoCompiler/RV32/Stop.lean`（`Frame` と `Sem` を import する。`Frame` と `Adequacy` は `Sem` を import しないので、`MeetsStop` の補題はそこに置けない）。`lean/NoCompiler.lean` に `import NoCompiler.RV32.Stop` を足した（`NoCompiler` のライブラリは glob を持たないので、import しないファイルは `lake build` で検査されない）。

- `Spec.doneOrStop_nil : sp.DoneOrStop [] a s s' ↔ sp.Done a s s'`
- `Spec.DoneOrStop.mono : S ⊆ S' → sp.DoneOrStop S a s s' → sp.DoneOrStop S' a s s'`
- `VerifiedImgStop.mono : S ⊆ S' → VerifiedImgStop c D entry sp S → VerifiedImgStop c D entry sp S'`
- `VerifiedImg.toStop : VerifiedImg c D entry sp → ∀ stops, VerifiedImgStop c D entry sp stops`
- `VerifiedImgStop.nil_iff : VerifiedImgStop c D entry sp [] ↔ VerifiedImg c D entry sp`
- `MeetsStop.mono`、`Meets.toStop`、`MeetsStop.nil_iff : MeetsStop c D entry T σ [] ↔ Meets c D entry T σ`（上の 3 つの `Sig.spec` の場合）
- `VerifiedImgStop.frame`：`VerifiedImg.frame` の `Done` を `DoneOrStop stops` にしたもの。
- `VerifiedImgStop.hw`、`hwio`、`hwenv`：`VerifiedImg.hw`、`hwio`、`hwenv` の 2 つ目の連言（`D` を出たときの状態）を `sp.DoneOrStop stops a s t` にしたもの。`Exec.hw*` は事後条件について一般なので、証明は同じ形である。

設計案の `Meets → MeetsStop` は `Meets.toStop`（任意の列）として述べた。`S = []` の場合は `nil_iff` である。

### TypedTests

`lean/TypedTests/RV32Stop.lean`。手書きの 2 バイトの関数 `c.jal stop`（parcel `0x2201`、`jal ra, 0x100`。llvm-mc 23.1.7 の符号化を `fetch` の `example` で固定）で、入口の 1 歩目（生きた点）で停止 `stop = 0x42000100`（コードの外）を呼ぶ。

- `meetsStop`：空の署名について `MeetsStop code D entry T sig [stop]`。
- `not_meets`：`¬ Meets code D entry T sig`。`ra = 0x100`（`stop` ではない）の入口状態から、実行は `stop` でコードを出るので `Done` の `pc = ra` が成り立たない。
- `meetsStop_more`：`[0x40803fc0, stop]` でも成り立つ（`MeetsStop.mono`）。
- `not_meetsStop_nil`：`¬ MeetsStop code D entry T sig []`（`nil_iff` と `not_meets`）。`ret_meetsStop_nil`：`TypedTests/RV32Spec.lean` の `c.jr ra` は `MeetsStop … []` を満たす（`nil_iff` と `RV32Spec.meets`）。逆向き、`Meets.toStop`、`VerifiedImgStop.hw` を使う `example` も置いた。
- 5 つの定理の公理は `#guard_msgs` で固定した。`meetsStop`、`not_meets`、`meetsStop_more`、`not_meetsStop_nil` は `[propext, Quot.sound]`（`Classical.choice` も使わない）、`ret_meetsStop_nil` は `RV32Spec.meets` から受け継ぐ `[propext, Classical.choice, Quot.sound]` である。

### 確かめたこと

macOS arm64（Lean 4.35.0、Rust 1.100.1）で、1 つずつ順に走らせた。

- `(cd lean && lake build)`：682 jobs で成功。`lake env lean` で `RV32/Stop.lean` と `TypedTests/RV32Stop.lean` に警告がないことも見た。
- `grep -rnwE "sorry|admit|axiom|native_decide" lean scripts/rv32 --include='*.lean' --exclude-dir=.lake | wc -l`：4 のまま。
- `cargo build --locked --release -p nocompiler-cli`：成功（Rust は変えていない。`git diff 42430d75 -- crates scripts` は空）。
- `cargo test --locked --release -p nocompiler-typed -p nocompiler-rel`（CI と同じ 4 つの環境変数）：16 スイートで 177 件成功、1 件 ignored、失敗 0。成功のうち一部は、オラクル（`ld.lld`、`qemu-riscv64`、Sail）が手元にないため何も測らずに通った（未実行）。RV32 の照合は次の `NOCOMPILER_REQUIRE_RV32_ORACLES=1` の実行が測った。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32`：39 件成功（1078 秒）。今の `proved` と `proved_assuming` はすべてそのままである。
- 生成するモジュールの文面：変更の前（`42430d75` のバイナリと Lean のビルド）と後で、`safe prove --log-dir` が書く `.lean` を `cmp` で比べ、同じだった。`nc_sum`（単独）、`realtime_getres` と `esp_system_get_time_resolution` の閉じた集合、`realtime_getres` の `--assume esp_system_get_time_resolution`（`proved_assuming`）の 3 つ。どれも `proved` か `proved_assuming` のまま。
- フィクスチャの全 `.ann`（158）の `safe prove --rom`（U17c の作業用スクリプト）：155 が `proved` か `proved_assuming`。残りは U17c のときと同じ 3 つで、`__udivdi3` と `__umoddi3`（単独では拒否され、呼び出し元が仮定する。期待どおり）と、`nc_sum_contradiction`（ELF に同じ名前のシンボルがない `.ann` で、スクリプトの数え方の問題。`REJECTED [sig]` は CLI のテストが確かめる）。
- `cargo fmt --all --check` と `cargo clippy --release --workspace --all-targets -- -D warnings`：成功。

### 設計案からの違い

- `Meets → MeetsStop` は、任意の列への `Meets.toStop`（と `VerifiedImg.toStop`）として述べた。設計案の「`S = []` の場合」より一般で、U20b の合成で停止しない callee を呼び出し元の列に合わせるのにそのまま使える。
- 補題は新しいファイル `RV32/Stop.lean` に置いた（設計案が挙げた選択肢の 1 つ）。`Spec.doneOrStop_nil` と `Spec.DoneOrStop.mono` を足した。
- `trust.md` の新しい節「Stops (unit U20a, decided 2026-12-07)」は CSR の節の後、環境の仮定の一覧の前に置き、一覧に ABORT-1 を指す 1 行を足した。節には、停止の選言が pc だけを見ること（入口の `ra` が停止の番地と同じなら、その戻りも停止として数えられる。ABORT-1 がこの読みを支える）を書いた。設計案には書いていなかった点である。U20b で決まること（停止の表、関数ごとの列、`Prog.ok` の検査、`def stops_i` の監査、`proved_may_stop`）は、「まだどの結果も `MeetsStop` を述べない」と並べて予定として書いた。

## U20b の完了

2026-12-07。U20a と同じ人間の決定（質問 1〜10 はすべて推奨の答え）に従い、U20b（停止の呼び出しの規則。葉と、停止しない callee の集合）を実装した。コミットは `lean(rv32/U20b)` が 2 つ（検査器と健全性、`TypedTests`）、`rust(rv32/U20b)`、`docs(rv32/U20b)`。信頼の根拠（`Spec`、`Step`、`Sem`、`Isa`、`Machine`、`Adequacy`、共有の `Typed`）は U20a から変えていない。U20c（停止しうる callee の合成と `--assume`）と U20d（模型）には手をつけていない。CI は走らせていない（push していない）。

### Lean の検査器と健全性

`lean/NoCompiler/RV32/Check.lean`：

- `Fn` に欄 `stops : List Word := []` を足した（`tails` の後）。既定が空なので、停止のない関数の `def fn` は今と同じ文面になる。
- `Fn.stopOk k S i`：`jal` か `jalr` で `rd` が `x0` か `ra`、呼び出しと同じ `callTarget` の行き先が `stops` にあり、偶数で、`fullDom` の外。`Fn.instr` は `ruleAt || tailOk || stopOk` になった。`stopOk` の点には後続も、sp も、レジスタも、引数も求めない（経路はそこで終わり、定理は停止の点の状態について何も言わない）。停止の点より前の命令は各規則で検査されるので、停止への経路が作るフレームは `[sp]` の規則で `stack` に収まる。
- `Prog.ok` と `Prog.okA` は callee の `stops` が空であることを求める（`&& f'.stops.isEmpty`）。設計案の「callee の列が呼び出し元の列に含まれる」は、U20b では callee の列が空なので常に成り立つ。包含の検査は U20c で callee が停止しうるようになるときに足す。
- `fullDom` の定義を `dom` の直後に移した（`stopOk` が使う）。

`lean/NoCompiler/RV32/Sound/`：

- 新しいファイル `Stop.lean`：`stop_shape`、`stop_spec`、`stop_sound`。`stop_sound` は、生きた点で `stopOk` が真なら、その点から 1 歩で停止の番地に着き（`call_exec` か `tail_exec`）、そこで `D` を出て `DoneOrStop f.stops` が成り立つことを示す。`Dom.mem_append` と `Fn.dom_sub_fullDom` を `Prog.lean` からここへ移した（`Main.lean` が使い、`Prog.lean` は `Main.lean` を import するため）。
- `Main.lean`：`point_sound` の事後条件を `DoneOrStop f.stops` にし、`stopOk` の場合を足した。新しい定理 `Fn.check_sound_stop_in`、`Fn.check_sound_stop`（`MeetsStop ... f.stops`）。`Fn.check_sound_in` と `Fn.check_sound` は `Meets` を述べ、引数 `(hns : f.stops = [] := by rfl)` を最後に足した。自動の引数なので、生成するモジュールの `fn.check_sound code T chk rfl` はそのまま通る。
- `Prog.lean`：`Prog.soundAStop` と `Prog.soundStop`（各関数の `MeetsStop ... f.stops`）。callee は `stops` が空なので `MeetsStop.nil_iff` で `Meets` に戻して呼び出しの補題に渡す。`Prog.soundA` と `Prog.sound` は同じく `hns` を自動の引数で足し、`Meets` を述べる。

### TypedTests

`lean/TypedTests/RV32StopCheck.lean`。フィクスチャの `check_lock_nonzero`（0x408015c0、18 バイト）の実際のバイト列で、入口の制約がない（a0 が 0 になりうる）ときに `jal ra, __assert_func` が生きた点になる記録を書いた。

- `chk`、`lock_meetsStop`：`stops := [0x40804036]` で `check = true`、`Fn.check_sound_stop` で `MeetsStop`。
- 負例：`stops := []` と `stops := [abort]` で `instr` と `check` が偽。停止の番地が callee の領域の中なら `stopOk` が偽。`rd = x5` の `jal` は偽、`jal x0` は真、`ra` を定数にした `jalr` は真で、型のない `ra` の `jalr` は偽。`stack 0` で `check` が偽。
- `dead_meets`：`where 0 < p ∧ p < 2^32` で呼び出しが死んだ点にある記録（`stops` は空）は、今までどおり `Fn.check_sound ... rfl` で `Meets` を述べる。
- `Prog.ok`：`TypedTests/RV32Tail.lean` の集合で callee に `stops` を持たせると偽。`prog_meetsStop`：1 関数の集合の `Prog.soundStop`。
- 公理は `propext`、`Classical.choice`、`Quot.sound` だけ。

### Rust

- `rv32/mod.rs`：`STOPS = ["abort", "__assert_func"]` と `stop_table(elf)`。ELF の `STT_FUNC` のシンボル（`function_symbols`）から名前ごとに番地を引く。シンボルがない名前は停止にならず、2 つ以上ある名前は `[set]` で拒否する。`--function` か `--assume` で停止の番地を名指すと `[set]` で拒否する。集合の callee の表に `stops` を入れ、仮定した callee は空にする。`call_sites(code)` は `call_targets` の各呼び出しの parcel の番号を返す版。
- `rv32/infer.rs`：`build_as` が停止の表を受け取る（`build_in` は空の表）。U16 の `tails` はまず今までどおり（呼び出しの次の命令を後続にして）求め、その記録に停止がなければそれを返す。停止があるか記録が作れないときだけ、停止の番地への呼び出しの次の命令を後続にしない `tails` で作り直す（`xTaskGetIdleTaskHandleForCore` の後ろ向きの `beqz` が停止の塊に入るのを末尾として扱うため）。最初は常に作り直す形にしたが、`s_update_cache_state`（`abort` の呼び出しが死んだ点にある）の `tails` が `[[3, 4, 5], [17, 19]]` に変わってモジュールの文面が変わり、CLI のテスト `safe_prove_proves_backward_edges_into_a_tail` が落ちたので、この 2 段にした。各回の推論で、生きた点（死んだ型でない）の命令が `stopOk` と同じ条件を満たせば、その停止を記録の `stops` に入れ、次の命令には死んだ辺と同じく `Ty::bottom` を送る。`stops` は番地の昇順。
- `rv32/check.rs`：`Callee.stops`、`Fn.stops`、`Fn::stop_at`（`stopOk` の写し）、`dom_mem`。`rule_at` は最初に `stop_at` を見る。停止しうる callee への呼び出しと末尾呼び出しは `[call]` で拒否する（「the callee `NAME` may stop ... (unit U20c)」）。質問 7 (a)：停止があり、生きた `ret` も停止でない末尾呼び出しもない関数は、`ensures false` がなければ `[ret]` で拒否する（`First::NoReturn`）。Lean の検査器はこの記録を受理するので、拒否したモジュールは `theorem chk : fn.check code = true` だけを述べる（偽の主張を書かないため）。
- `rv32/lean.rs`：列が空でない関数は `def stops`（集合では `def stops_i`）を定義し、`def fn` に `, stops := stops` を足し、`meets` と `proved` が `MeetsStop ... stops` を述べる（集合は `Prog.soundStop`、仮定ありは `Prog.soundAStop`）。`lean::audit(text, stops)` と `lean::audit_set(text, stops, assumed)` は、各 `def stops` が記録の列と文字どおり同じで、ほかに `def stops` がないことを確かめる。列が空の関数のモジュールは今と同じ文面である。
- `crates/nocompiler-rel/src/kernel/rv32.rs`：列が空でない関数は `proved_may_stop (stops NAME@ADDR, ...; ...)`、終了コード 0。行の `result` と台帳の `status` が `proved_may_stop`、どちらも `stops`（`name`、`address`）を持つ。仮定があるときは `proved_assuming` のまま `stops` を並べる。台帳の `meaning` に `proved_may_stop` を足した。
- `rv32/cli.rs`：`safe check` の `checked` の行に `; stops NAME@ADDR, ...`。

### 対象の関数

`tests/rv32/fixtures/` に 6 つの `.ann` を足した。7 関数を 1 つの閉じた集合として `safe prove` した（Lean 1 回、7.1 秒（最初の実行は 9.9 秒））：

| 関数 | 結果 | 停止 |
| --- | --- | --- |
| `rtc_clk_xtal_freq_get` | `proved_may_stop`（`out a0: int(r) where r = 40`） | `__assert_func` |
| `mmu_hal_pages_to_bytes` | `proved_may_stop`（`join a0: int` を 1 つ） | `abort` |
| `pcTaskGetName` | `proved_may_stop`（`global pxCurrentTCBs ro`、`join a5: int`） | `__assert_func` |
| `xTaskGetIdleTaskHandleForCore` | `proved_may_stop`（`global xIdleTaskHandle ro`、オフセット 2 の `join`） | `__assert_func` |
| `vPortExitCritical` | `proved_may_stop`（大域 2 つ、`stack 16`、末尾呼び出し） | `__assert_func` |
| `vPortClearInterruptMaskFromISR` | `proved` | なし |
| `prvDeleteTCB.part.0` | `proved_may_stop`（`ensures false`） | `__assert_func` |

`rtc_clk_xtal_freq_get` 単独では 2.5 秒（最初の実行はキャッシュがなく 41.2 秒）。`vPortExitCritical` を `--assume vPortClearInterruptMaskFromISR=...` で証明すると `proved_assuming`（`stops __assert_func@0x40804036` を並べる。モジュールは `Prog.soundAStop`、2.8 秒）。`prvDeleteTCB.part.0` は `ensures false` を外すと `[ret]` で拒否され、Lean は走らない。

`check_lock_nonzero` は今の `.ann` で `proved` のまま（列は空）。`where p ≠ 0` にすると、停止の経路が生きるので `stack 0` では `[sp]`（オフセット 2）で拒否され、`stack 16` にすると停止つきで受理される。設計案の「`where p ≠ 0` で停止つきの結果になる」は `stack 16` を足したときの話である。`esp_mspi_get_io` と `esp_reset_reason_set_hint` の範囲を広げた変種も同じく `[sp]` になる。CLI と Rust のテストの期待（`[call] the call goes to __assert_func`）をこれに直した。

### テスト

- Rust（`crates/nocompiler-typed/tests/rv32_check.rs`）：停止の表、4 つの葉の `stops`、集合の各関数の列、`ensures false` のない常に停止する関数の拒否（`First::NoReturn`、モジュールに `meets` がない）、停止を `--function` と `--assume` で名指したときの拒否、停止しうる callee への呼び出しの拒否。既存の 2 つのテストの期待を直した。
- Rust と Lean の一致（`rv32_lean.rs`）：`lean_decides_what_rust_decides` に、5 つの対象と `check_lock_nonzero` の `where p ≠ 0`、`stack 16` を受理の例として、`rtc_clk_xtal_freq_get` の `stack 0` と `prvDeleteTCB.part.0` の `ensures false` なしを拒否の例として足した（同じ Lean の実行の中）。`lean_decides_a_closed_set` に `vPortExitCritical` の集合（`MeetsStop` と `Meets`、公理が 3 つ）と、`stops_0` を `abort` に書き換えたモジュール（`Prog.ok` が偽）を足し、監査が記録と違う列を拒否することも見た。
- CLI（`crates/nocompiler-cli/tests/rv32.rs`）：`safe_prove_proves_functions_that_may_stop`。7 関数の集合を 1 回の Lean で証明し、出力の行、`--out` の行、台帳の `status` と `stops` を確かめる。`ensures false` のない `prvDeleteTCB.part.0` は `check` と `prove` で Lean の前に拒否される。

### 確かめたこと

macOS arm64（Lean 4.35.0、Rust 1.100.1）で、1 つずつ順に走らせた。

- `(cd lean && lake build)`：686 jobs で成功。
- `grep -rnwE "sorry|admit|axiom|native_decide" lean scripts/rv32 --include='*.lean' --exclude-dir=.lake | wc -l`：4 のまま。
- `cargo build --locked --release -p nocompiler-cli`：成功。
- `cargo test --locked --release -p nocompiler-typed -p nocompiler-rel`（CI と同じ 4 つの環境変数）：16 スイートで 183 件成功、1 件 ignored、失敗 0。一部は手元にないオラクル（`ld.lld`、`qemu-riscv64`、Sail）のため何も測らずに通った（未実行）。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32`：40 件成功（530 秒）。新しいテストは Lean を 1 回走らせる。
- 生成するモジュールの文面：U20b の前の Rust（`71d64257` と同じ `crates/`）と後のバイナリで、フィクスチャの集合ごとに `safe check --rom --export-lean` の `.lean` と出力（時間を除く）を比べた。前のバイナリが受理していた 155 のモジュールは `cmp` で同じ、出力は 164 のうち 158 が同じで、違う 6 つは新しい対象（前は `[call]` で拒否）。`safe prove --log-dir` でも `nc_sum`、`realtime_getres` と `esp_system_get_time_resolution` の集合、`realtime_getres` の `--assume` の 3 つが U20a の記録と `cmp` で同じだった。
- フィクスチャの全 `.ann`（164）の `safe prove --rom`（U17c の作業用スクリプトに `proved_may_stop` を足したもの）：161 が `proved`、`proved_assuming`、`proved_may_stop` のどれか（`proved_may_stop` は新しい 6 つだけ）。残りは U20a のときと同じ 3 つ（`__udivdi3`、`__umoddi3`、`nc_sum_contradiction`）。
- `cargo fmt --all --check` と `cargo clippy --release --workspace --all-targets -- -D warnings`：成功。

### 設計案からの違い

- `Prog.ok` が確かめるのは「callee の列が空」で、設計案の「callee の列が呼び出し元の列に含まれる」ではない。U20b では停止しうる callee を受理しないので同じことで、包含は U20c で足す。
- 常に停止する関数を `ensures false` なしで拒否する規則（質問 7 (a)）は Rust だけにある。Lean の `Fn.check` はその記録を受理し、そのとき定理は `MeetsStop`（戻るなら事後条件、または停止）で正しい。拒否したモジュールは `fn.check code = true` だけを述べる。
- `check_lock_nonzero` の `where p ≠ 0` は `stack 16` を足して受理される（上記）。
- 設計案の負例「停止の前に権限の外へ書く関数」は、停止に固有の規則ではない（停止の点より前の命令は今までどおり各規則で検査される）ので、専用の例は足していない。「停止の前に `stack` を超える関数」は `TypedTests` の `stack 0` と、Rust と Lean の一致の `rtc_clk_xtal_freq_get` の `stack 0` で確かめた。どちらも停止の命令ではなく、その前の `addi sp, sp, -16` で拒否される（`stopOk` は sp を見ない）。

## U20c の完了

2026-12-08。U20a と同じ人間の決定（質問 8 は (a)）に従い、U20c（停止しうる callee の合成と `--assume`）を実装した。コミットは `lean(rv32/U20c)` が 2 つ（検査器と健全性、`TypedTests`）、`rust(rv32/U20c)`、`docs(rv32/U20c)`。信頼の根拠（`Spec`、`Step`、`Sem`、`Isa`、`Machine`、`Adequacy`、U20a の `Stop` の定義、共有の `Typed`）は変えていない。U20d（模型）には手をつけていない。CI は走らせていない（push していない）。

### Lean の検査器と健全性

`lean/NoCompiler/RV32/Check.lean`：

- `Prog.okAS c A fs`：仮定した callee を 4 つ組 `(番地, 署名, 領域, 停止の列)` で受け取る検査。各関数について、`Fn.check`、停止の列が `fullDom` の外にあること、各 callee（後ろの関数か仮定）の列が呼び出し元の列に含まれることを確かめる。`Prog.ok c fs` は `Prog.okAS c [] fs`、`Prog.okA c A fs` は `A` の各項に空の列を足した `Prog.okAS` として定義し直した。停止のない集合では検査の値が前と同じなので、生成済みのモジュールの `decide +kernel` はそのまま通る。U20b の「callee の列が空」の検査は包含の検査に置き換わった。

`lean/NoCompiler/RV32/Stop.lean` と `Sound/`：

- `VerifiedImgStop.call_widen`：`VerifiedImg.call_widen` の停止つきの版。callee の実行が戻るなら今までどおり続き、停止の番地に着くならそこで終わる（続きの関数 `k` は `DoneOrStop` の状態を受け取る）。`Stop.lean` は `Call.lean` を import するようになった。
- `Call.lean` の `call_sound` と `Tail.lean` の `tail_sound`：callee についての仮定を「ある列 `Sg` で `MeetsStop`、`Sg` の各番地は呼び出し元の `stops` にあり `D` の外」にした。呼び出しの事後条件は「戻りの点に着く」か「`D` の外で `f.stops` の番地にいる」。
- `Main.lean`：`point_sound` と `Fn.check_sound_stop_in` が新しい callee の仮定を取る。`Fn.check_sound_in`（`Meets` の版）は callee の `Meets` を `MeetsStop.nil_iff` で空の列の `MeetsStop` に直して渡す。
- `Prog.lean`：`Prog.soundASStop`（各関数の `MeetsStop ... f.stops`。仮定 `hA` は各項の `MeetsStop code p.2.2.1 p.1 T p.2.1 p.2.2.2`）、`Prog.soundAS`（停止のない関数は `Meets`、引数 `hns` は `rfl`）、`Prog.checkAS_of_mem`。`Prog.soundAStop`、`Prog.soundA`、`Prog.soundStop`、`Prog.sound` は同じ形のまま、`Prog.soundASStop` から導く。

### TypedTests

`lean/TypedTests/RV32StopCall.lean`（新規）。`TypedTests/RV32Tail.lean` の 3 関数の集合（`flash_init_state`、末尾呼び出しの callee `mspi_timing_flash_tuning`、呼び出しの callee `chip`）の実際のバイト列に、停止の列を持たせた。

- `chk`、`fs_meetsStop`、`tun_meetsStop`：callee の列が `[assert]` と `[abort]`、呼び出し元の列が両方の和のとき `Prog.ok` が真で、各関数が自分の列で `MeetsStop` を述べる。公理は `propext`、`Classical.choice`、`Quot.sound` だけ。
- 負例：呼び出し元の列が末尾呼び出しの callee の停止を欠く、呼び出しの callee の停止を欠く、停止の番地が呼び出し元の `fullDom` の中（callee の入口）にある、のいずれも `Prog.ok` が偽。
- 停止のない callee なら、呼び出し元は余分な停止を持っていてもよい。
- 仮定：`mspi_timing_flash_tuning` を列 `[assert]` つきで仮定した `Prog.okAS` が真で、`fsA_meetsStop` が `hA`（`MeetsStop`）から呼び出し元の `MeetsStop` を述べる。呼び出し元の列が仮定の列を欠くと偽。列が空の仮定では `Prog.okAS` と `Prog.okA` が同じ値になる。

`RV32StopCheck.lean` はコメントだけ直した。

### Rust

- `rv32/infer.rs`：記録の `stops` を、生きた点で呼ぶ停止と、表のすべての callee（集合の関数と仮定）の列の和にする（`with_callee_stops`）。callee の列がみな空なら記録は前と同じ。集合の関数は callee を先に推論する（`callee_first_order`）ので、多段の呼び出しでも下の列が上に伝わる。
- `rv32/check.rs`：停止しうる callee への呼び出しと末尾呼び出しの拒否（U20b）を、包含の検査 `callee_stops_ok` に置き換えた（欠けていれば `[call]`、「the callee `X` may stop at `n` (a), which is not one of this function's stops outside its region; a caller's stops hold its callees'」）。記録の作り方から `safe check` と `safe prove` ではこの文面に出会わない。
- `rv32/mod.rs`：記録の停止が自分の `full_dom` の中にあれば `[set]`。仮定した callee の列は `assume::screen` が見つけたもので、callee の表と `Assumed.stops` に入れる。出力では仮定の署名の後に `(stops NAME@ADDR, ...)`。
- `rv32/assume.rs`：`screen` が停止の表を受け取る。`jal ra`／`jal x0` で停止へ行く命令と、直前の `auipc` が設定したレジスタを通る `jalr ra`／`jalr x0`（その `jalr` に来る辺が `auipc` からの 1 本だけのとき）を経路の終わりとし、後続を持たない。項 4（到達できる各命令から `ret` に行ける）は停止も出口に数える。項 2（入口から `ret` に行ける）はそのまま。入口から届く停止を番地の昇順で返す。
- `rv32/lean.rs`：仮定した callee のどれかが列を持つときだけ、`def assumed` を 4 つ組で書き、`Prog.okAS`、`hA : ∀ p ∈ assumed, NoCompiler.RV32.MeetsStop code p.2.2.1 p.1 T p.2.1 p.2.2.2`、`Prog.soundAS`／`Prog.soundASStop`、`Prog.checkAS_of_mem` を使う。監査は `def assumed` の列を記録の列と文字どおり比べる（`def assumed` 全体を照合するので列も固定される）。列を持つ仮定がなければ前と同じ文面である。
- `crates/nocompiler-rel/src/kernel/rv32.rs`：行の `assumes` と台帳の `callees_assumed` の各項に、列が空でなければ `stops`（`name`、`address`）。台帳の定理の文面は、列を持つ仮定があれば `MeetsStop` の `hA` を述べる。`meaning` に U20c の 1 文を足した。

### 対象の関数

`tests/rv32/fixtures/` に 17 の `.ann` を足した。各対象を、拒否の文面が名指す callee を足した閉じた集合として `safe prove --rom` した（Lean 1 回ずつ、順に。時間は Lean を含む 1 回の実行）。

| 関数 | 集合の大きさ | 注釈の要点 | 時間（秒） |
| --- | --- | --- | --- |
| `esp_clk_xtal_freq` | 2（`rtc_clk_xtal_freq_get`） | `out a0: int(r) where r = 40000000`、`stack 32` | 44.5（最初の実行） |
| `rtc_clk_cpu_freq_mhz_to_config` | 2（`rtc_clk_xtal_freq_get`） | `join a0: int` を 2 つ | 11.3 |
| `periph_rcc_exit` | 3（`vPortExitCritical`、`vPortClearInterruptMaskFromISR`） | 大域、`stack 16` | 13.0 |
| `periph_rcc_acquire_exit` | 3（同上） | `[i, n]`、`gp`、`global ref_counts rw` | 9.4 |
| `periph_rcc_release_exit` | 3（同上） | 同上 | 7.2 |
| `esp_cache_sync_ops_exit_critical_section` | 3（同上） | 大域、`stack 16` | 7.5 |
| `_multi_heap_unlock` | 4（`xPortInIsrContext` と同上） | | 5.7 |
| `prvIsQueueEmpty` | 4（`vPortEnterCritical` と同上） | `bytes[60] ro`、`stack 32` | 10.9 |
| `xQueueGetMutexHolder` | 4（同上） | `bytes[12] ro`、`stack 48`、`join` 1 つ | 14.3 |
| `esp_register_freertos_idle_hook_for_cpu` と `.part.0` | 5 | `.part.0` は `inv` 1 つ、`join` 1 つ、`stack 48` | 17.8 |
| `esp_register_freertos_tick_hook_for_cpu` と `.part.0` | 5 | 同上 | 12.6 |
| `esp_rtc_get_time_us` | 5（`rtc_time_get`、`vPortEnterCritical` ほか） | | 44.7 |
| `esp_clk_slowclk_cal_set` | 5（同上） | `join` 1 つ | 1166.5 |
| `modem_clock_i2c_master_configure` | 8（`periph_rcc_*_{enter,exit}` ほか） | `join` 2 つ | 21.4 |
| `enable_timer_group0_for_calibration` | 6（`periph_rcc_acquire_{enter,exit}` ほか） | `join` 1 つ | 17.6 |

15 の対象と 2 つの `.part.0` はすべて `proved_may_stop`（`stops __assert_func@0x40804036`）で、公理は 3 つだけ。停止を呼ばない callee（`vPortClearInterruptMaskFromISR`、`vPortEnterCritical`、`xPortInIsrContext`、`rtc_time_get`、`periph_rcc_*_enter`）は同じ集合の中で `proved` のまま。`vPortExitCritical` を呼ぶ関数は、自分では停止を呼ばなくても列を受け継ぐ。`esp_clk_slowclk_cal_set` の時間は測るたびに大きく違った（上の表は 1166.5 秒、後の掃引では 201.8 秒）。同じ callee を持つ `esp_rtc_get_time_us` は 44.7 秒と 24.2 秒。違いの原因は調べていない。

`--assume` の例：`esp_clk_xtal_freq --assume rtc_clk_xtal_freq_get=...` が `proved_assuming` になり、仮定の行に `(stops __assert_func@0x40804036)`、呼び出し元の列も `__assert_func`、モジュールの `hA` が `MeetsStop` を述べる。

### テスト

- Rust（`crates/nocompiler-typed/src/rv32/assume.rs` の単体テストと `tests/rv32_check.rs`）：画面の判定で、停止への `jal`、`jal x0`、`auipc` と `jalr`（`ra` と `x0`）が経路の終わりになり、停止を外れる `jr` はレジスタを通るジャンプとして拒否されること、入口から届かない停止は列に入らないこと、すべての経路が停止で終わる callee は今までどおり拒否されること（「no `ret` is reachable」）。他の辺が来る `jalr` の場合はテストしていない。U20b の「停止しうる callee への呼び出しの拒否」のテストを、`a_caller_holds_the_stops_of_its_callees`（包含の検査の拒否と受理）、`callers_inherit_the_stops_of_a_closed_set`（多段の集合の列）、`an_assumed_callee_may_stop`（仮定の列、出力、モジュールの `hA`）に置き換えた。
- Rust と Lean の一致（`tests/rv32_lean.rs`）：`lean_decides_a_closed_set` に、列を受け継ぐ集合（真）、受け継ぐ列を書き換えて欠かせた集合（`Prog.ok` が偽）、停止しうる仮定（真）、仮定の列を欠かせた集合（`Prog.okAS` が偽）の 4 つを、同じ Lean の実行の中で足した。
- CLI（`crates/nocompiler-cli/tests/rv32.rs`）：`safe_prove_composes_callees_that_may_stop`。`_multi_heap_unlock`、`periph_rcc_exit` と 3 つの callee の閉じた集合（5 関数）を 1 回の Lean で証明し、出力の行、`--out` の行、台帳の `status` と `stops` を確かめる。`esp_clk_xtal_freq --assume rtc_clk_xtal_freq_get` を 1 回の Lean で証明し、仮定の `stops` を確かめる。既存の `safe_prove_refuses_an_assumed_callee_it_cannot_screen` は、呼び出しを含む callee の例に `check_lock_nonzero`（呼び出し先が `__assert_func`）を使っていたが、U20c で画面を通るようになった（拒否は「no function of the set calls it」になる）。例を `_multi_heap_unlock`（`xPortInIsrContext` を呼ぶ）に替え、`check_lock_nonzero` の新しい文面を確かめる行を足した。

### 確かめたこと

macOS arm64（Lean 4.35.0、Rust 1.100.1）で、1 つずつ順に走らせた。

- `(cd lean && lake build)`：687 jobs で成功。
- `grep -rnwE "sorry|admit|axiom|native_decide" lean scripts/rv32 --include='*.lean' --exclude-dir=.lake | wc -l`：4 のまま。
- `cargo build --locked --release -p nocompiler-cli`：成功。
- `cargo test --locked --release -p nocompiler-typed -p nocompiler-rel`（CI と同じ 4 つの環境変数）：16 スイートで 186 件成功、1 件 ignored、失敗 0。一部は手元にないオラクル（`ld.lld`、`qemu-riscv64`、Sail）のため何も測らずに通った（未実行）。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32`：41 件成功（727 秒）。新しいテストは Lean を 2 回（閉じた集合と `--assume`）走らせる。
- 生成するモジュールの文面：U20c の前の Rust（`28e6dbbd` の `crates/`）と後のバイナリで、U20b の掃引の集合ごとに `safe check --rom --export-lean` の `.lean` と出力（時間を除く）を比べた。161 のモジュールと 164 の出力がすべて `cmp` で同じだった（U20b の 6 つの停止つきの結果を含む）。`safe prove --log-dir` でも `nc_sum`、`realtime_getres` と `esp_system_get_time_resolution` の集合、`realtime_getres` の `--assume` の 3 つが U20b の記録と `cmp` で同じだった。
- フィクスチャの全 `.ann`（181）の `safe prove --rom`（U17c の作業用スクリプト）：178 が `proved`、`proved_assuming`、`proved_may_stop` のどれか（14 分 23 秒）。`proved_may_stop` は 23（U20b の 6 つと、新しい 17）。残りは U20b のときと同じ 3 つ（`__udivdi3`、`__umoddi3`、`nc_sum_contradiction`）。
- `cargo fmt --all --check` と `cargo clippy --release --workspace --all-targets -- -D warnings`：成功（clippy の指摘 2 つ、`match_single_binding` と `format_in_format_args` を直した後）。

### 設計案からの違い

- 設計案の `--assume` の例「`_multi_heap_unlock` を `--assume vPortExitCritical=...` で仮定」はできなかった。画面が `vPortExitCritical` の `vPortClearInterruptMaskFromISR` への末尾呼び出しを「the jump at 0x40804804 (+0x38) goes outside the symbol」で拒否する（末尾呼び出しの callee の仮定は U20c の範囲の外）。代わりに `esp_clk_xtal_freq --assume rtc_clk_xtal_freq_get` を例にした（`rtc_clk_xtal_freq_get` は停止を呼ぶ葉）。
- 呼び出し元の列は、生きた点で呼ぶ callee の列ではなく、表のすべての callee の列を含む。死んだ点の呼び出しの callee の停止も入るので列が大きくなりうるが、`MeetsStop.mono` のとおり主張は弱くなるだけで正しい。生きた呼び出しだけを数えるには推論の各回で callee の列を追う必要があり、今の対象では差が出ない。
- 列を持つ仮定があるモジュールでは、列のない仮定の項も `hA` の中で `MeetsStop ... []` として述べる（`Meets` ではなく）。`MeetsStop.nil_iff` で同じ意味である。
- `Prog.ok` と `Prog.okA` は名前と値を残し、`Prog.okAS` の特別な場合として定義し直した（新しい定理を別に立てる代わり）。前のモジュールが同じ文面で通るため。

## U20d の完了

2026-12-08。U20a と同じ人間の決定（質問 10 は (a)）に従い、U20d（模型と文書）を行った。コミットは `scripts(rv32/U20d)`（`coverage.py`）と `docs(rv32/U20d)`（[`coverage.md`](coverage.md) の「U20 の後」とこの記録）。Lean、検査器、CLI は変えていない。[`docs/typed/cli.md`](../typed/cli.md) は、停止の呼び出しの規則、拒否の文面、`proved_may_stop` を U20b と U20c の `docs` のコミットで書いてあったので、変えていない。CI は走らせていない（push していない）。

### 模型

`scripts/rv32/coverage.py`（詳細は [`coverage.md`](coverage.md) の「U20 の後」）：

- 停止の表を番地で持つ（`STOP_NAMES`）。ファームウェアの `abort`（`0x40803fc0`）と `__assert_func`（`0x40804036`）で、ROM の同じ名前の関数は入れない（質問 3、4）。
- 生きた点で停止へ行く呼び出しと末尾の `jal x0` を `CALL:stop` とし、阻害要因とは別に持つ。停止は値の流れの上では終わらない関数のままなので、U11 の死んだ点と、構造から終わらないと判定する関数の集合は変わらない。
- 関数の停止の列は、自分の `CALL:stop` とすべての直接の callee の列の和（質問 9）。
- すべての経路が停止で終わる関数は候補として数え、`ensures false` が要るものとして別に数える。その呼び出し元は `CALL:noreturn` のまま（質問 7）。
- 発見法の模型は `rv32::assume::screen` の U20c の規則に合わせた（質問 8）。
- 自己検査に、停止の表、`proved_may_stop` の 23 関数とその停止の列、今の `proved` の関数の列が空であること、必ず停止する残りの 4 関数、`CALL:noreturn` のまま残る関数（`esp_system_abort`、`panic_restart`、`_vector_table`、`prvDeleteTCB`、`--rom` の `__addvsi3`）を足した。

### 結果（模型）

| 項目 | U20 の前 | U20 の後 |
| --- | --- | --- |
| 受理されうる関数（`--rom` なし、`--rom`） | 233、243 | 260、270 |
| `--assume` の callee も許したとき | 233、243 | 260、270 |
| `CALL:noreturn` を持つ関数（U20 の前は停止の呼び出しも含む） | 119 | 26 |

設計の推定（243 から 270、233 から 260）と同じで、増えた 27 関数は「増える関数」の表と同じである（`--json` で比べた）。発見法を広げても `--assume` の閉包は閉じた集合と同じ数で、設計の「下限は 243 から 270」から増えなかった。発見法を通るようになった関数は 23 あり（`check_lock_nonzero` を含む。U20c の CLI のテストで測定した変化と同じ）、それらを callee に持つ関数は、ほかの阻害要因で止まるか、もう候補である。

### 確かめたこと

macOS arm64 で、1 つずつ順に走らせた。

- `python3 -I scripts/rv32/coverage.py --no-build` と `--rom tests/rv32/fixtures/esp32c61_rev100_rom.elf` を付けた実行：自己検査が通る（終了コード 0）。停止の表を `__assert_func` だけに書き換えた作業用の写しでは、233 から 258（設計の表の +25）になり、自己検査が 3 件食い違った（停止の表、`mmu_hal_pages_to_bytes`、`spi_timing_get_flash_timing_param`）。自己検査が停止の表の誤りを捉えることの確認である。
- 逆アセンブル（`llvm-objdump`、LLVM 23.1.7）と `safe check`：必ず停止する `intr_get_item.part.0`、`memspi_host_erase_block.part.0`、`regdma_find_module_link_head.part.0`、`spi_timing_get_flash_timing_param` は入口から停止まで一本道で、`ensures false` と `stack 16` の `.ann` で `checked`（`ensures false` を外すと `[ret]`）。ROM の `__addvsi3` は ROM の `abort` を呼び、`safe check --rom` が `[call]` で拒否した。`esp_system_abort` と `panic_restart` は `[call]`（`panic_abort`、`esp_restart_noos`）。
- `--rules lenient` は 227 から 251、自己検査の食い違いは 6 から 10（増えた 4 は新しく期待に入れた `esp_register_freertos_*` の 4 関数）。`--n1-branches eq` は 221 から 257、食い違いは 12 のまま同じ関数。
- `grep -rnwE "sorry|admit|axiom|native_decide" lean scripts/rv32 --include='*.lean' --exclude-dir=.lake | wc -l`：4 のまま。

### 設計案からの違い

- 模型の停止の列は、生きた点の呼び出しの callee だけから受け継ぐ。検査器は表のすべての callee（死んだ点の呼び出しの callee も）から受け継ぐ（U20c の「設計案からの違い」）。今の候補では差が出ない。
- 設計の「`panic_restart` と `__esp_sys_init_fn_init_efuse_check` は `esp_restart_noos` か `esp_restart` を停止に入れたときだけ増える」は、後者について当たらなかった。`__esp_sys_init_fn_init_efuse_check` は、callee の `esp_efuse_check_errors` と `esp_efuse_utility_check_errors`（`out a0: int(0)`）と閉じた集合にすると、`safe check` が `checked` にした（測定）。callee の事後条件で `esp_restart` の呼び出しが U11 の死んだ点になる。模型は callee の事後条件を知らないので数え落とす。U20 の前からの数え落としで、模型は直していない。
- 必ず停止する 4 関数（`prvDeleteTCB.part.0` のほか）は `safe check` だけで、`.ann` はコミットしておらず、`safe prove` は走らせていない。

## U20 のまとめ

U20a〜d（2026-12-07〜08）。人間の決定は `AGENTS.md` の 2026-12-07「U20 の方式」の行（質問 1〜10 はすべて推奨の答え）。

### 信頼の根拠に足したもの

- `lean/NoCompiler/RV32/Spec.lean`：`Spec.DoneOrStop`（`sp.Done a s s' ∨ s'.pc ∈ stops`）、`VerifiedImgStop`。
- `lean/NoCompiler/RV32/Sem.lean`：`MeetsStop c D entry T σ stops := VerifiedImgStop c D entry (Sig.spec σ T) stops`。
- `docs/isa/trust.md` の「Stops (units U20a, U20b and U20c, decided 2026-12-07)」：仮定 ABORT-1（ハートが停止の番地から命令を取得した後、リセットか停止まで、検証した関数の領域の命令は実行されない。デバッガが pc を変える場合を除く）と、停止の経路が書くもの（現在の sp より下、`panic.c` の大域、周辺レジスタ、LP_AON のリセット理由）を覆わないこと。
- `Spec.Done`、`VerifiedImg`、`Meets`、`Step`、`Machine`、共有の `Typed` は変えていない。停止の列が空の関数のモジュールは U20 の前と同じ文面である（U20a〜c で `cmp` した）。

検査器と健全性の証明（信頼の根拠ではない）には、`Fn.stops`、`Fn.stopOk`、`Prog.okAS`（callee の列の包含）、`Fn.check_sound_stop`、`VerifiedImgStop.call_widen`、`Prog.soundASStop` を足した。Rust は停止の表 `rv32::STOPS`、記録の停止の列、発見法の停止、状態 `proved_may_stop`（終了コード 0、行と台帳に停止の名前と番地）を持つ。

### `proved_may_stop` の関数（23）

すべて停止の列は `__assert_func` で、`mmu_hal_pages_to_bytes` だけが `abort` である。公理は `propext`、`Classical.choice`、`Quot.sound` だけ。

| 単位 | 関数 |
| --- | --- |
| U20b | `rtc_clk_xtal_freq_get`、`mmu_hal_pages_to_bytes`、`pcTaskGetName`、`xTaskGetIdleTaskHandleForCore`、`vPortExitCritical`、`prvDeleteTCB.part.0`（`ensures false`） |
| U20c | `esp_clk_xtal_freq`、`rtc_clk_cpu_freq_mhz_to_config`、`periph_rcc_exit`、`periph_rcc_acquire_exit`、`periph_rcc_release_exit`、`esp_cache_sync_ops_exit_critical_section`、`_multi_heap_unlock`、`prvIsQueueEmpty`、`xQueueGetMutexHolder`、`esp_register_freertos_idle_hook_for_cpu` と `.part.0`、`esp_register_freertos_tick_hook_for_cpu` と `.part.0`、`esp_rtc_get_time_us`、`esp_clk_slowclk_cal_set`、`modem_clock_i2c_master_configure`、`enable_timer_group0_for_calibration` |

同じ集合の中の停止しない callee（`vPortClearInterruptMaskFromISR`、`vPortEnterCritical`、`xPortInIsrContext`、`rtc_time_get`、`periph_rcc_*_enter`）は `proved` のままである。`--assume` の例は `esp_clk_xtal_freq --assume rtc_clk_xtal_freq_get`（`proved_assuming`、停止の列つき）。フィクスチャの全 `.ann`（181）の `safe prove --rom` で、178 が `proved`、`proved_assuming`、`proved_may_stop` のどれか（U20c の記録）。

模型の候補は 243 から 270（`--rom` なしで 233 から 260）。増えた 27 のうち 23 が `proved_may_stop`、残りの 4 は必ず停止する関数で `safe check` が `checked` にした。

### 残る問題

- **停止の経路そのもの（(n4)）。** 定理は停止の入口で終わり、`abort`、`__assert_func`、`esp_system_abort`、`panic_abort` から先は検証していない。ABORT-1 はソースと逆アセンブルの読みに頼る（「分からないこと」）。`abort` と `__assert_func` はスタックの番地を `memset`、`itoa`、`strcat`、`memcpy` に渡すので、(n4) には `FRAME:addr-escape` と `CALLEE:cap` の規則が先に要る。
- **assert を死なせる値の不変条件（(g)）。** `vPortExitCritical` の `port_uxCriticalNesting`、`pcTaskGetName` の `pxCurrentTCBs`、`xTaskGetIdleTaskHandleForCore` の `xIdleTaskHandle`、`rtc_clk_xtal_freq_get` と `mmu_hal_pages_to_bytes` の窓の値は、大域と周辺レジスタの値について仮定しなければ除けない。それまで、これらの関数とその呼び出し元は `proved` でなく `proved_may_stop` である。
- **`_vector_table`。** `j _panic_handler` の 1 命令のトラップのベクタで、ABI の関数ではない。`CALL:noreturn` のまま。
- **`esp_restart`。** 登録された終了ハンドラ（任意のコード）を呼んでからリセットするので、ABORT-1 の根拠が成り立たず、停止の表に入れていない。`esp_restart` を呼ぶ関数と `panic_restart` は拒否のまま。
- **ROM の `abort` と `__assert_func`。** ESP-IDF がシステムコールの表に入れる関数についての仮定が要るので、停止に入れていない。それを呼ぶ ROM の関数（`__addvsi3` などの算術、`tlsf_*`）は拒否のまま。ファームウェアの関数でそれらを直接呼ぶものはない（模型）。
- **`esp_clk_slowclk_cal_set` の時間のばらつき。** U20c の `safe prove --rom` で 1166.5 秒と 201.8 秒（同じ callee を持つ `esp_rtc_get_time_us` は 44.7 秒と 24.2 秒）。原因は調べていない。CLI のテストには入っていない。
- **CI の `core` の時間。** U20c の最後のコミット（`74a987c7`）の CI（run `47875756383`）は、この記録を書いた時点で `core` と `determinism` が走っていて（ほかのジョブは成功）、`core` の時間はまだ分からない。手元の `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32` は U20b で 530 秒（40 件）、U20c で 727 秒（41 件）だった。`core` の上限は 40 分。
- **模型の数え落とし。** `__esp_sys_init_fn_init_efuse_check` は、模型が callee の事後条件を知らないので `CALL:noreturn` と数えるが、`safe check` は `checked` にする（「U20d の完了」）。
- **`--assume` の末尾呼び出し。** 末尾呼び出しをする callee（`vPortExitCritical`）は、停止を持っていても発見法が拒否する（U20c の「設計案からの違い」）。
