# U15 の設計案：グローバル変数（SRAM の大域、`gp` 相対の大域、フラッシュの読み出し専用の表）

2026-12-05 時点。対象はブランチ `feat/rv32-esp32c61` の `87096376`。これは設計案で、コードは変更していない。選択肢によっては RV32 の信頼の根拠（`RV32/Step.lean`、`RV32/Spec.lean`、`RV32/Sem.lean`、`docs/isa/trust.md`）を変えるので、実装は人間の決定の後に始める（`AGENTS.md` の「解釈、範囲の拡大、破壊的変更は、選択肢と推奨案を示して人間の決定を待つ」）。共有の `Typed`（`lean/NoCompiler/Typed/`）は、どの推奨の答えでも変えない。

関数の数は `scripts/rv32/coverage.py`（`87096376`、`--no-build`、既定の `--rules strict` と `--n1-branches all`）の模型と、それをモジュールとして読み込む作業用のスクリプトで数えた。スクリプトはコミットしていない（方法は「計測の方法」）。模型の数は上限である。`safe prove` を実際に走らせた数は、それと分けて「測定」と書く。

## 目的

人間は、U14 の次に広げる規則としてグローバル変数を選んだ（`AGENTS.md` の 2026-12-05「U14 の後に広げる規則」）。`coverage.py` は「大域の能力」で受理されうる関数が 34 増えると見積もる（[`coverage.md`](coverage.md) の「U14 の後」）。この文書は、大域をモデルと検査器にどう入れるかの選択肢を比べ、推奨案、作業単位、人間が決めることを示す。

## 要点

調べて分かったことのうち、設計の前提を変えるものを先に書く。

1. **定数の番地の大域は、今のツールで証明できる（測定）。** `.ann` で借用の基底を数の定数にする（`borrow 1082167332 ↦ bytes[4] ro`）と、パラメータも規則の変更も要らない。34 のうち、呼び出し先に能力が要らず `gp` を使わない 24 関数から、17 関数を `safe prove` で `proved` にした（「今のツールで証明できるもの」）。U13 の記録の「フラッシュの表も同じ書き方で書ける見込み、試していない」は、フラッシュの表（`soc_get_available_memory_region_max_count`）と SRAM の大域の両方で確かめられた。
2. **今のツールで通らないものは 2 つの形に限られる（測定）。** 大域の能力を持つ関数を呼ぶ関数（`calleeSigOk` が拒否、5 関数）と、`gp` 相対で大域に触れる関数（`initTy` と `keptOk` の食い違いで拒否、6 関数。1 つは両方）。
3. **1 の `proved` が言うことは、実機の一部の大域について成り立たない仮定に頼る（測定と推定）。** 借用は今のモデルでは普通のメモリで、`trust.md` は「ほかのタスク、割り込みハンドラ、DMA は、関数の実行中にそのバッファに書かない」と仮定する。ところが `xTickCount` は tick の割り込みハンドラ（`xPortSysTickHandler` が呼ぶ `xTaskIncrementTick`）が書き、`port_uxInterruptNesting` は割り込みの入口（`rtos_int_enter`）が書く。U14 で周辺レジスタを借用として書いたときと同じ形の、ただしより弱い問題である。検査器はロードした値を使わない（借用にフィールドがなく、読んだ値は常に新しい未知の語）ので、安全性そのものは値の変化に依らない。それを定理の主張にするかが、この設計の中心の問い（質問 2）である。
4. **`gp` は ESP-IDF の中で定数として扱われる（測定とソース）。** `AGENTS.md` の「ESP-IDF が gp/tp を書き換えるかは未確認」に答えが出た（「`gp` と `tp`」）。

## 現状

### モデルは大域へのアクセスをどう扱うか

| 層 | 今の扱い | 場所 |
| --- | --- | --- |
| `Step` | ロードとストアは `InstrOk` が `P.canRead` / `P.canWrite` を要求する。大域の番地を特別に扱わない。借用の範囲（`rd`、`wr`）かスタック領域か周辺レジスタの窓になければ詰まる | `RV32/Step.lean` の `InstrOk` |
| `Perm.Havoc` | 各ステップの後に任意の値になってよいのは、sp をまたいだスタックのバイト（U8-5、U8-6）と窓のバイト（U14a）だけ。借用のバイトは、関数が書かない限り変わらない | `RV32/Step.lean` の `Perm.Havoc` |
| `Sig.Pre` | 借用の基底と長さは `IExpr` で、変数を含まなくてもよい。範囲がアドレス空間に入る、`rw` の範囲がほかの能力と交わらない（`Separated`）、スタック領域と交わらない、窓と交わらない | `RV32/Sem.lean` の `Sig.Pre` |
| 検査器 | `loadOk` / `storeOk` は、番地が借用の範囲に入ることを含意で示す。`lui` / `addi` が作る定数の番地も同じ規則で通る。読んだ値は新しい未知の語 | `RV32/Check.lean` の `loadOk`、`storeOk`、`loadTy` |
| 署名の形 | `borrowOk` は基底と長さの変数がパラメータであることだけを求めるので、数の定数を基底にした借用を受け付ける | `RV32/Check.lean` の `borrowOk` |
| 呼び出し | `calleeSigOk` は、callee の署名に借用があれば拒否する（末尾呼び出しの `tailOk` も同じ） | `RV32/Check.lean` の `calleeSigOk`、`callAfter`、`tailOk` |
| `Perm.Nest` | callee の `rd` と `wr` が呼び出し元のものに含まれることを、すでに欄として持つ（`rd`、`wr`）。今は `calleeSigOk` が callee の借用を空にするので、使われていない | `RV32/Call.lean` の `Perm.Nest` |
| `gp` | 保存するレジスタの 1 つ（`preservedRegs`）。入口の値を変数 `gp0` として持ち、戻るときに同じ値であることを `keptOk` が確かめる。値についての事実はない | `RV32/Spec.lean` の `Preserved`、`RV32/Check.lean` の `initTy`、`keptOk` |
| 計測 | `GLOBAL:*`：基底が定数番地か `gp` のロード・ストア。フラッシュ、SRAM、ROM、`gp` に分ける | `scripts/rv32/coverage.py` |

### 今のツールで証明できるもの：定数の番地を借用として書く

`xTaskGetTickCount`（`0x40804D86`、10 バイト：`lui a5, 0x40809` / `lw a0, 36(a5)` / `ret`）は、`xTickCount`（`0x40809024`、4 バイト、`.dram0.bss`）を読むだけである。次の `.ann` で `proved` になる。

```text
#: fn xTaskGetTickCount []
#:   borrow 1082167332 ↦ bytes[4] ro       -- 0x40809024、xTickCount
#:   out    a0: int
#:   stack  0
```

```sh
target/release/nocompiler safe prove tests/rv32/fixtures/esp32c61.elf \
  --function xTaskGetTickCount --ann xTaskGetTickCount.ann
# xTaskGetTickCount: proved (theorem RV32Prove.fn_xTaskGetTickCount.proved;
#   axioms propext, Classical.choice, Quot.sound; 12.2 s)
```

U13 の `esp_mspi_get_io` は、パラメータ `t` を番地に固定した（`where t = 1107369612`）。数の定数を基底に書けば、パラメータは要らない。この違いは呼び出しで効く。callee のパラメータは `in` のレジスタから値を決める（`callInst`）ので、固定したパラメータを持つ署名は、`calleeSigOk` を緩めても callee になれない。

2026-12-05 に手元（macOS arm64）で、34 のうち次の 17 関数を `proved` にした。`.ann` は作業用の一時ファイルで、コミットしていない。各関数の `.ann` は、触れるオブジェクトのシンボルの番地と大きさをそのまま借用にしたもので、書き込みがあれば `rw`、なければ `ro` にした。

| 関数 | 大域（区画） | 読み書き |
| --- | --- | --- |
| `xTaskGetTickCount`、`xTaskGetTickCountFromISR` | `xTickCount`（bss） | 読む |
| `rtos_current_tcb`、`xTaskGetCurrentTaskHandle` | `pxCurrentTCBs`（bss） | 読む |
| `xPortInIsrContext` | `port_uxInterruptNesting`（bss） | 読む |
| `uxTaskGetNumberOfTasks` | `uxCurrentNumberOfTasks`（bss） | 読む |
| `esp_reset_reason` | `s_reset_reason`（bss） | 読む |
| `soc_get_available_memory_region_max_count` | `soc_memory_region_count`（`.flash.rodata`） | 読む |
| `s_get_cache_state` | `ctx`（bss、8 バイト）。`where c = 1 ∧ 0 ≤ t ∧ t ≤ 2` で `abort` への経路が死ぬ（U11、U13） | 読む |
| `charge_pump_init` と callee の `efuse_hal_blk_version`（閉じた集合） | `pvt_pump_enable_flag`（bss、1 バイト）と PVT の周辺レジスタ | 読む |
| `vTaskSuspendAll` | `uxSchedulerSuspended`（bss） | 読んで書く |
| `vTaskMissedYield` | `xYieldPending`（bss） | 書く |
| `vPortYieldFromISR` | `port_xSchedulerRunning`、`xPortSwitchFlag`（bss） | 書く |
| `esp_log_util_set_cache_enabled_cb` | `esp_log_cache_enabled`（bss） | 書く |
| `spi_flash_set_erasing_flag` | `flash_erasing`（bss、1 バイト、`sb`） | 書く |
| `s_cache_hal_init_ctx` | `ctx`（bss）と CACHE の周辺レジスタの読み出し | 書く |
| `rtc_clk_bbpll_disable` | `s_cur_pll_freq`（bss）と PMU の周辺レジスタ | 書く |

公理はどれも `propext`、`Classical.choice`、`Quot.sound` だった。`pre_sat` の証拠（sp と ra）は Rust が自動で見つけた。

24 関数のうち残る 7 つ（`mmu_hal_ctx_init`、`vTaskInternalSetTimeOutState`、`s_update_cache_state`、`spi_flash_brownout_need_reset`、`xTaskGetCurrentTaskHandleForCore`、`xTaskGetSchedulerState`、`charge_pump_enable`）は、`safe check` が `join` の注釈、`abort` か `__assert_func` への経路を殺す入口の制約を求めたか、試していない。規則の不足を示す拒否はなかった。

### 今のツールで通らないもの

callee が大域の能力を持つと、呼び出しも末尾呼び出しも拒否される。`spi_flash_op_lock`（`0x420007C4`、4 バイト）は `jal zero, vTaskSuspendAll` だけの関数である。

```text
spi_flash_op_lock: REJECTED spi_flash_op_lock+0x0 (0x420007c4): [call] a tail call (a jump without link
  out of the function): the callee `vTaskSuspendAll` has a signature a call cannot use: it has a
  capability (borrow, take or give), which a call does not support
```

`--assume vTaskSuspendAll=...` でも同じ拒否になる（測定）。

`gp` 相対の大域は書けない。`modem_clock_device_context`（`0x40801510`、16 バイト：`addi a0, gp, -580` / `lhu a5, 14(a0)` / `andi a5, a5, -2` / `sh a5, 14(a0)` / `ret`）に `in gp: int(g)`、`where g = 1082161924 ∧ t = 1082161344`（`__global_pointer$` と `dev.1`）を書くと、入口で拒否される。

```text
modem_clock_device_context: REJECTED [edge] at the entry: edge to offset 0x0: gp is g here, the target needs gp0 (mod 2^32)
```

`initTy` は `in` のレジスタを `regVar` より前に置くので、`gp` の型は `g` になる。一方、各点の型と `keptOk` は `gp0` を求め、`g = gp0` という事実はない。`in gp: int(1082161924)` と数で書いても同じ拒否になる。

値に依る関数もある。`fix_cache_generation_overflow` は、`s_log_cache_entry_count` から読んだ数をループの上限にして、`gp` 相対の配列 `s_log_cache` を添字で書く。読んだ値は未知の語なので、添字が配列に収まることは示せない。この関数は、どの選択肢でも、大域の値についての不変条件なしには証明できない見込み（推定）。34 は上限である。

### この書き方の定理が言うこと

借用は、関数が呼ばれている間に関数だけが変えうるメモリとしてモデル化される。定理（`Meets`）は「読み出しの値は直前に書いた値か入口の値」というモデルの上の実行について述べ、`trust.md` の環境の仮定（「No other FreeRTOS task, no interrupt handler and no DMA transfer writes or, for buffers the function writes, reads the function's buffers or live stack while it runs.」）がモデルと実機をつなぐ。U7 の `rw` の借用は、呼び出し元がバッファを排他的に渡すという意味でこの仮定を受け入れた。大域には、排他性を約束する呼び出し元がいない。

ELF の中で、上の大域に書く関数を数えた（定数の番地のストアだけを数えたので下限）。

| 大域 | 書く関数（測定） | 割り込みの中で書かれるか |
| --- | --- | --- |
| `xTickCount` | `xTaskIncrementTick`、`vTaskStartScheduler` | 書かれる。`xPortSysTickHandler`（tick の割り込みハンドラ）が `0x4080487C` で `xTaskIncrementTick` を呼ぶ（測定） |
| `port_uxInterruptNesting` | `rtos_int_enter`、`xPortStartScheduler` | 書かれる。`rtos_int_enter` が `0x4080491A` から `auipc` / `addi` で `0x40809054` を作り、`lw`、`addi 1`、`sw` する（測定。上の数え方は `auipc` の番地を追えず漏らした） |
| `xPortSwitchFlag`、`port_xSchedulerRunning` | `vPortYieldFromISR`、`xPortStartScheduler` | 書かれる。`xPortSysTickHandler` が `0x40804886` で `vPortYieldFromISR` を呼ぶ（測定） |
| `pxCurrentTCBs` | `vTaskSwitchContext`、`prvAddNewTaskToReadyList` | `vTaskSwitchContext` が割り込みの出口から呼ばれるかは確かめていない（推定では呼ばれる） |
| `xYieldPending` | `vTaskSwitchContext`、`xTaskRemoveFromEventList`、`xTaskResumeAll`、`vTaskMissedYield` | 同上 |
| `uxSchedulerSuspended` | `vTaskSuspendAll`、`xTaskResumeAll` | 割り込みからの書き込みは見つからなかった |
| `flash_erasing`、`ctx`、`s_reset_reason` | それぞれの設定関数だけ | 見つからなかった |

`xTaskGetTickCount` の `proved` は、tick の割り込みが関数の実行中に来ない実行についての主張になる。3 命令の関数なので実害はないが、定理の前提の 1 つが実機で偽になる組み合わせを、ツールは何も言わずに `proved` と出す。

## `gp` と `tp`

| 事実 | 出典 | 確かめた範囲 |
| --- | --- | --- |
| `__global_pointer$` は `.dram0.data` の先頭から 0x800 バイト先に置かれ、その後に `.sdata` が続く | ESP-IDF v6.1.1 `components/esp_system/ld/ld.dram.sections` 53 行目（`__global_pointer$ = . + 0x800;`） | 2026-12-05 に `raw.githubusercontent.com` から取得して読んだ |
| フィクスチャの ELF では `__global_pointer$` = `0x40807B04`。`gp` ± 2 KiB は `0x40807304..0x40808303` で、`.dram0.data`（`0x40807300..0x4080809C`）のほぼ全体と `.dram0.bss` の先頭 `0x264` バイトを覆う | `llvm-nm`、`llvm-readelf -S` | 実行した |
| ELF の中で `gp` に書く命令は 4 つだけ。`call_start_cpu0` の `auipc gp, 0x7` / `addi gp, gp, 0x57a`（`0x4080058A`、結果は `0x40807B04`）、パニックからの復帰 `_return_from_exception` の `c.lwsp gp, 0xc(sp)`（`0x40800196`）、スリープの復帰 `rv_core_critical_regs_restore` の `lw gp, 0xc(t0)`（`0x408011EA`） | `llvm-objdump -d -M no-aliases` の全命令を検索 | 実行した。後の 2 つは、前に保存した `gp` を戻す |
| 起動時に `la gp, __global_pointer$` を最初に行う。「これより前のコードは、リンカの緩和で `__global_pointer$` 相対になりうる」とコメントがある | `components/esp_system/port/cpu_start.c` 409–413 行（`call_start_cpu0`）、228–235 行（`call_start_cpu1`） | 取得して読んだ |
| FreeRTOS のタスクの初期フレームは `gp` を `&__global_pointer$` にする | `components/freertos/FreeRTOS-Kernel/portable/riscv/port.c` 362、371 行 | 取得して読んだ |
| 割り込みの入口と出口は `gp` を戻さない（保存は GDB のためだけ）。`save_general_regs` と `restore_general_regs` は `gp` を除く | `components/riscv/vectors.S` 40、112、436–441 行 | 取得して読んだ |
| `tp` はタスクごとの値。起動時に `call_start_cpu0` が設定し（`0x408005EA` の `c.mv tp, a5`）、タスクの初期フレームが `threadptr_reg_init` を入れ、割り込みの入口と出口が保存して戻す | `port.c` 372 行、`vectors.S` 46、117 行、逆アセンブル | 取得して読み、逆アセンブルを検索した。`tp` を基底にする命令は `__errno` の `addi a0, tp, 0` だけ |

結論：ESP-IDF v6.1.1 のアプリケーションでは、`gp` は起動直後からずっと `__global_pointer$` で、タスクの切り替えと割り込みの前後で変わらない。`tp` はタスクごとに違うが、1 つのタスクの中では変わらず、割り込みが戻す。今の `Spec` が `gp` と `tp` を保存するレジスタとして扱い、入口と同じ値で戻ることを求めるのは、この使い方と合う。`gp` の値そのものは、どの定理にも出てこない。`tp` 相対の大域（スレッド局所の変数、`.flash.tdata` の 16 バイトが雛形）は、この設計では扱わない。

## ELF の大域

### 区画

| 区画 | 番地 | 大きさ | 書ける | 中身 |
| --- | --- | --- | --- | --- |
| `.dram0.data` | `0x40807300` | `0xD9C` | はい | 初期値のある変数と `.sdata` |
| `.dram0.bss` | `0x408080A0` | `0x1010` | はい | 0 で始まる変数 |
| `.flash.rodata` | `0x42010120` | `0x2D38` | いいえ | 読み出し専用の表、文字列 |
| `.flash.appdesc`、`.flash.init_array` | `0x42010020`、`0x42012E58` | `0x100`、`0xB4` | いいえ（`init_array` は W だがフラッシュ） | アプリケーションの記述子、初期化関数の表 |
| `.flash.tdata` | `0x42012F0C` | `0x10` | — | スレッド局所の変数の雛形（`tp` 相対） |
| `.iram0.data`、`.iram0.bss` | `0x40807300` | 0 | — | 空 |

`.dram0.data` と `.dram0.bss` のオブジェクトのシンボル（ダンプの `O` 行）は 193 個、合わせて 7,450 バイトで、大きさ 0 のものが 3 つある。読み出し専用の区画には 90 個ある。`DRAM_ATTR` を付けた `const` の変数は `.dram0.data` に入り、ELF の区画からは書ける変数と区別できない。

区画の外に、ROM が使う SRAM の語がある。`rom_spiflash_legacy_data`（`0x4084FFEC`）、`heap_tlsf_table_ptr`（`0x4084FFD8`）、`syscall_table_ptr`（`0x4084FFD4`）などは ROM のリンカスクリプトが定める絶対シンボル（`llvm-nm` の型 `A`）で、大きさがない。`ets_rom_layout_p`（`0x4003FFFC`）は ROM の中にある。`system_early_init.isra.0` は `0x42010000`（`.flash.appdesc` の手前）を 1 バイト読むが、そこに何があるかは分からない。

### 到達のしかたと読み書きの数

`GLOBAL:*` を持つ関数は 209 で、大域を読むだけの関数が 113、書く関数が 96 ある。模型が追えたアクセス（窓へのアクセスは除く）の数：

| 基底 | ロード | ストア |
| --- | --- | --- |
| 定数の番地（`lui` / `addi`、`auipc`） | 279 | 162 |
| 定数の番地と添字 | 20 | 1 |
| `gp` と定数（`addi rX, gp, off` の後のアクセスを含む） | 203 | 45 |
| `gp` と添字 | 9 | 6 |

`gp` を基底にする命令は、`addi rX, gp, off`（大域の番地を作る）が 175、`lw rd, off(gp)` が 140、`sw` が 2、`sb` が 1 である。`gp` 相対で番地を作られるオブジェクトは 55 個で、多い順に `esp_log_default_level`（60 箇所）、各ファイルの `TAG`（52）、`s_retention`（24）、`mbedtls_threading_psa_globaldata_mutex`（14）、`s_mmap_lock`（13）である。

番地が分かるアクセス（定数の番地と、`gp` を直接の基底にするもの）の区画別の数：

| 区画 | ロード | ストア |
| --- | --- | --- |
| `.dram0.bss` | 262 | 160 |
| `.dram0.data` | 142 | 4 |
| `.flash.rodata` | 20 | 0 |
| `.flash.init_array` | 5 | 0 |
| 区画の外（ROM が使う SRAM の語、ROM、`0x42010000`） | 10 | 2 |

### 34 の内訳

| 形 | 数 | 関数 |
| --- | --- | --- |
| 定数の番地だけ。callee がないか、能力の要らない callee だけ | 24 | 「今のツールで証明できるもの」の 17 と、残る 7 |
| `gp` 相対。能力の要る callee はない | 5 | `modem_clock_device_context`、`instance`、`esp_register_shutdown_handler`、`esp_flash_app_enable_os_functions`、`fix_cache_generation_overflow`（値に依る、上記） |
| 大域の能力を持つ callee を呼ぶ | 5 | `spi_flash_op_lock`（→ `vTaskSuspendAll`）、`main_flash_op_status`（→ `spi_flash_set_erasing_flag`）、`cache_hal_is_cache_enabled`（→ `s_get_cache_state`）、`spi_flash_cache_enabled`（→ `cache_hal_is_cache_enabled`）、`MODEM_CLOCK_instance`（`gp` 相対でもある。→ `modem_clock_device_context`） |

自分も callee も大域に書かない関数は 17 ある（`instance`、`cache_hal_is_cache_enabled`、`spi_flash_cache_enabled` を含む）。読み出しだけの区画（フラッシュ）の大域だけで増えるのは 1（`soc_get_available_memory_region_max_count`）である。

### 計測の方法

`coverage.py` をモジュールとして読み込み、`build` の後、`closure` を `GLOBAL:*` を外して計算し直した（34）。34 の各関数について `analyse` をやり直し、ロードとストアの基底の種類（定数、定数と添字、`gp`、`gp` と添字）、番地、番地を含むオブジェクトのシンボル（ダンプの `O` 行）、区画を取り出した。模型は `gp` からの距離を追わないので、`gp` 相対のオブジェクトは `addi rX, gp, off` と `lw rd, off(gp)` の即値から求めた。書く関数の表は、ELF の全関数の定数の番地のストアを、オブジェクトのシンボルで引いた。`.ann` は、オブジェクトの番地と大きさから作業用のスクリプトで作り、`safe check` の後に `safe prove` した。スクリプトも `.ann` も作業用のディレクトリにあり、コミットしていない。

## 並行する書き手を定理にどう入れるか

選択肢の比較の前に、この問いを置く。どの選択肢でも、大域のバイトは関数の外の誰かが同時に書きうる。

### (x) 排他性を仮定する（今の扱い）

借用は今のとおり普通のメモリで、`trust.md` の環境の仮定に「関数が名指す大域に、関数の実行中、ほかのタスク、割り込みハンドラ、DMA は書かない」を足す（仮定 G-1）。信頼の根拠は変わらない。定理は、仮定が破れる実行（tick の割り込みが `xTickCount` を書く実行）について何も言わない。上の表の割り込みが書く大域では、G-1 は実機で偽である。

### (h1) 定数の範囲の能力のバイトを、各ステップの後に任意にする（推奨）

U14 の窓と U8-5 のスタックと同じ形で、`Perm.Havoc` が、定数の範囲（基底と長さが変数を含まない）の借用のバイトを各ステップの後に任意の値にしてよいとする。

```lean
-- RV32/Step.lean
structure Perm where
  rd : List Region
  wr : List Region
  stk : Region
  sh : List Region := []     -- ほかの実行主体がいつでも書きうるバイト（U15）

def Perm.shMem (P : Perm) (x : Word) : Prop := ∃ r ∈ P.sh, r.mem x

structure Perm.Havoc (P : Perm) (s s₁ s' : State) : Prop where
  regs : s'.regs = s₁.regs
  pc : s'.pc = s₁.pc
  mem : ∀ x, ¬ P.lost (s.reg Reg.sp) (s₁.reg Reg.sp) x → ¬ P.gained (s.reg Reg.sp) (s₁.reg Reg.sp) x →
    ¬ ioMem x → ¬ P.shMem x → s'.mem x = s₁.mem x

def Perm.writable (P : Perm) (x : Word) : Prop :=
  (∃ r ∈ P.wr, r.mem x) ∨ P.stk.mem x ∨ ioMem x ∨ P.shMem x

-- RV32/Spec.lean：Spec に欄 `shared : α → State → List Region := fun _ _ => []`、Spec.perm が sh に入れる
-- RV32/Sem.lean：定数の範囲の能力（guard が tt、bytes で、基底と長さの vars が空）の領域を Sig.spec の shared にする
```

（形は案で、名前は実装時に決める。）

- アクセスの許可は変わらない。`InstrOk` は今のとおり `rd` と `wr` を見る。`sh` は `rd` と `wr` の部分集合で、値が変わりうることだけを足す。
- 読み出しは、直前のステップのハボックで任意の値になったバイトを読む。同じ大域を 2 回読めば、別々の任意の値になる。割り込みハンドラやほかのタスクがいつ書いても、その実行は `Step` の実行に含まれる。G-1 は要らない。
- 書き込みは `exec` が行い、次のハボックで消えうる。書いた値を読み返す主張は、もとからない（検査器はメモリの値を追わない）。
- フレームの定理（`Step.frame`、`VerifiedImg.frame`）は、定数の範囲の能力のバイトが変わりうると述べることになる。`ro` の大域も含む。実機に忠実である。
- 健全性：不変条件 `Holds` がメモリに触れるのはスタックのスロットだけで、`Sig.Pre` が能力をスタック領域から離すので、ハボックはスロットに届かない。今の `Holds.havoc` に、窓のときと同じ場合分けを 1 つ足す見込み（推定。証明は書いていない）。読んだ値は今も `.any` なので、検査器の規則は変わらない。
- `HwStep` と `RV32/Machine.lean` は変わらない。`HwStep.toStep`（ハボックしない選択）と `Step.toHw` の主張も変わらない。
- `Protected` と `pre_sat`：`Protected` は `Perm.writable` を読むので、`sh` を足すと、`ro` の定数の範囲の能力もコードの区画から離れている必要が出る。今の `Fn.satOk` は `rw` の範囲とスタック領域だけをコードと比べるので、`ro` の定数の範囲も比べるように変え、`RV32/Sound/Sat.lean` を追従させる。U14a で窓について行ったのと同じ変更である。この ELF では `.flash.rodata` と `.flash.text` は離れているので、失う関数はない（推定）。

(h1) の代償が 2 つある。

1. 呼び出しの合成に新しい補題が要る。これは定数の範囲の能力を持つ関数が何かを呼ぶときには必ず要り、callee が能力を持たなくても要る（`charge_pump_init` と `efuse_hal_blk_version` の閉じた集合がそれで、今は `proved` になる）。`Reach.bind` は、呼び出し元の 1 歩が callee の中では callee の 1 歩であることを使う（`Step.nest_down`）。窓とスタックのハボックは呼び出し元と callee で同じ集合なので、これが成り立つ。(h1) では呼び出し元の `sh` が callee の `sh` より大きいことがある。呼び出し元が `xTickCount` を持ち、callee が持たないとき、callee の中の呼び出し元の 1 歩は `xTickCount` を変えうるが、callee の 1 歩は変えない。そこで「`Meets` は、関数の許可が触れないバイト（コードのバイトでもない）を各ステップの後に任意にしても成り立つ」という補題（仮の名前 `VerifiedImg.havoc_widen`）を証明する。証明の筋：命令の取得はイメージ（`Code`）から行い、メモリを読まない。`exec` が読むのは `InstrOk` が許すバイトだけである。`Sig.Post` は、フィールドのない能力ではメモリを読まない。だから、2 つの実行を「レジスタと pc が等しく、増えたハボックの集合の外でメモリが等しい」関係で 1 歩ずつ対応させられる。停止も 1 歩ずつ移る。証明は書いていない。この補題は、`trust.md` の「割り込みハンドラは、関数が許可を持たないメモリにだけ書く」が無害であることを、その範囲で定理にする。
2. Q8（[`phase4-design.md`](phase4-design.md) の質問 8、語のフィールド）と衝突する。フィールドは借用のバイトの値について述べるので、ハボックするバイトにはフィールドを置けない。大域の構造体からポインタを読んでたどる関数（`MEM:loaded-ptr` の一部）には、ハボックしない排他的な大域か、すべての書き手が保つ不変条件（トークン、`TokDef`）が要る。どちらも今は設計していない。

### (h2) すべての借用のバイトを任意にする

(h1) の区別をやめ、フィールドのない借用をすべてハボックする。パラメータの借用（呼び出し元のバッファ）も、ほかの実行主体が書いてよいことになり、U7 の排他性の仮定のうち「書かない」の部分が要らなくなる。代わりに、呼び出し元の `ro` のバッファを callee が変えないというフレームの主張がなくなる（`writable` がすべての借用を含む）。パラメータを番地に固定した借用（`esp_mspi_get_io` の書き方）も自動でハボックされるので、(h1) で残る区別の問題（質問 5）が起きない。U7 の決定（「共有の Typed は変えない」）には触れないが、U7 で受け入れた排他性の意味を変える。

### (r) 書き手の知られていない大域に限る

信頼の根拠は (x) のままで、Rust が、割り込みの経路から書かれる大域を名指す `.ann` を拒否する（発見法）。定理の外で、漏れがありうる（上の表は `auipc` の番地を漏らした）。

| | (x) 排他性 | (h1) 定数の範囲をハボック | (h2) すべての借用をハボック | (r) 発見法で限る |
| --- | --- | --- | --- | --- |
| 信頼の根拠 | 変えない。`trust.md` に G-1 | `Perm`、`Havoc`、`writable`、`Spec`、`Sig.spec` | (h1) と同じ範囲で、すべての借用 | 変えない |
| 割り込みが書く大域の定理 | 仮定が偽 | 成り立つ | 成り立つ | 対象から外す |
| 呼び出しの合成 | `Perm.Nest` の `rd`/`wr` で足りる | 大域の能力を持つ関数のどの呼び出しにも補題 `havoc_widen` が要る | 同じ | `Perm.Nest` で足りる |
| `pre_sat`（`Fn.satOk`） | 変わらない | `ro` の定数の範囲もコードと比べる | `ro` のすべての借用をコードと比べる | 変わらない |
| フィールド（Q8）との関係 | 衝突しない | 大域にフィールドを置けない | どの借用にも置けない | 衝突しない |
| 今の 17 関数 | そのまま | 呼び出しのない 16 関数は同じ `.ann` で通る見込み（検査器は変わらない）。`charge_pump_init` の閉じた集合は補題 `havoc_widen` の後 | 同じ | `xTickCount`、`port_uxInterruptNesting`、`xPortSwitchFlag`、`pxCurrentTCBs`、`xYieldPending` を名指す 7 関数が外れうる（どれを割り込みが書くと判定するかによる。推定） |

## 選択肢

以下、「定数の範囲の能力」は、基底と長さが数の定数の `bytes` の借用（ガードなし、フィールドなし）を指す。

### (0) 今のまま：定数の範囲の借用を手で書く

「今のツールで証明できるもの」のとおり、24 関数の形は今のツールで書ける（17 を測定）。信頼の根拠も `Typed` も変えない。callee と `gp` は書けない。意味は (x) で、割り込みが書く大域では仮定が偽になる。何もしなければ、この状態が続く。

### (a) 名前で書く大域の能力（推奨の土台）

| 項目 | 内容 |
| --- | --- |
| `.ann` | `#:   global xTickCount ro`、`#:   global uxSchedulerSuspended rw` のような行を足す。Rust がシンボル表から番地と大きさを引き、署名の定数の範囲の借用 `borrow 1082167332 ↦ bytes[4] ro` に置き換える。生成するモジュールの `fn.sig` には数が出る（定理の文面は名前でなく範囲を述べる）。`rw` は、シンボルの区画が書けない（`SHF_WRITE` がない）とき拒否する。大きさのない絶対シンボル（ROM が使う SRAM の語）は、大きさを明示する形（`global 0x4084FFEC 4 ro`）を許すかを質問 6 で決める |
| 共有の `Typed` | 変えない。定数の範囲の借用は、今の構文と `borrowOk` で書ける |
| `Perm` / `Step` / `Sig.Pre` | 質問 2 で (x) なら変えない。(h1) なら上のとおり |
| `gp` | 署名に `in gp: int(1082161924)`（`__global_pointer$`）と書く。`Sig.Pre` の `RegsHave` がすでに「入口の `gp` はこの値」を述べるので、信頼の根拠は変わらない。検査器の `initTy` を、保存するレジスタの `in` については型を `gp0` のまま残し、事実 `gp0 ≡ 1082161924 (mod 2^32)` を足す形にする（`RV32/Check.lean`、`RV32/Sound/Entry.lean` の `init_holds`）。`init_holds` は今も各 `in` の `HasInt` を `RegsHave` から示しているので、同じ材料で事実を示せる見込み（推定）。Rust は、関数のコードが `gp` を読むとき、`in gp` を自動で足す |
| 検査器の規則 | ロードとストアの規則は変わらない。`gp` 相対の番地は、上の事実から定数として扱える（`addi a0, gp, -580` の型は `gp0 - 580`、事実から `0x408078C0`） |
| 呼び出し | `calleeSigOk` を、定数の範囲の能力だけを持つ署名に広げる。呼び出しの時点で、callee の各能力について、呼び出し元が同じかそれより強いモード（`ro` には `ro` か `rw`、`rw` には `rw`）の定数の範囲の能力でそれを覆うことを求める（範囲は数なので `decide` で決まる）。`tailOk` も同じ。callee が `in gp` を持てば、呼び出し元の `gp` の型が `entEq` で同じ値であることを、`callAfter` が今の `in` の規則で確かめる。だから `gp` を使う callee を呼ぶ関数も `in gp` を持つ（Rust が足す） |
| 呼び出しの健全性 | `Perm.Nest` の `rd`、`wr` は覆うことから出る。callee の `Sig.Pre` のうち、範囲がアドレス空間に入ることと窓から離れることは呼び出し元の能力から、スタック領域から離れることは「callee のスタック領域は呼び出し元のスタック領域の中」と「呼び出し元の能力はそれから離れている」から、`Separated` は定数の範囲どうしなので `decide` で出る。呼び出しの後、スロットは今と同じく残る（callee が書けるのは覆われた範囲で、呼び出し元のスタック領域から離れている）。(h1) なら `Perm.Nest` に `sh` の包含を足し、補題 `havoc_widen` を使う |
| `--assume` | 仮定する callee の署名も定数の範囲の能力を持てる。`hA` はその callee が自分のバイトの上で能力どおりに振る舞うという仮定になる。発見法（`rv32::assume::screen`）に、「番地が定数と分かるロードとストアは、署名の定数の範囲に入る」を足す（定理の外） |
| `pre_sat` | 質問 2 が (x) なら変わらない。今の `Fn.satOk` が、範囲がアドレス空間に入る、`rw` がほかの能力と交わらない、スタック領域と窓から離れる、`rw` の範囲がコードから離れることを確かめる。今の 17 関数で、Rust は証拠を自動で見つけた（測定）。(h1) なら `ro` の定数の範囲もコードと比べる（上の (h1) の節） |
| 報告 | `safe check` と `safe prove` が、関数の名指す大域をシンボル名で出力と台帳に出す（`; globals reads xTickCount; writes xYieldPending`）。U14d のブロックの報告と同じく、何も決めない |
| 増分（上限） | 34。定数の番地の 24（測定 17）、`gp` 相対の +5、能力のある callee の +5。`fix_cache_generation_overflow` は値に依るので、実際は 33 以下 |

### (b) プログラム全体の大域の領域（U14 の窓と同じ形）

`Perm` に、どの関数にも同じ「大域の領域」を与える。たとえば `[_data_start, _bss_end)` 全体を読み書きでき、各ステップの後に任意の値になるとする。

| 項目 | 内容 |
| --- | --- |
| `Perm` / `Step` | 窓と同じく欄と `Havoc` の場合を足す。ただし領域はイメージごとに違う（窓は TRM の定数だった）。`Meets` かイメージ（`Code`）に、領域を引数として足す必要がある |
| 定理が言うこと | 「`.data` と `.bss` のどこを読み書きしてもよい」。関数がどの大域に触れるかを言わない。窓では書き込みを拒むブロックの表で主張を強めたが、大域では、別の部品の状態を壊す書き込みも許してしまう |
| `.ann` | 変わらない |
| 呼び出し | 領域が全関数で同じなので、callee は今の規則で合成できる。`havoc_widen` も要らない |
| 引数のバッファ | ハボックするので、`Sig.Pre` が借用を領域から離す必要がある。`vListInitialise(&xPendingReadyList)` のように大域のバッファを渡す呼び出しは、前提を満たさなくなる |
| `gp` | (a) と同じ扱いが要る |
| 費用 | `Meets` の文面と、`lean::audit` が固定する文面がすべて変わる |
| 増分（上限） | 34 |

### (c) 読み出しだけ

(a) の上で、大域の能力を `ro` に限る。

| 案 | 増分（上限） | 効果 |
| --- | --- | --- |
| (c1) フラッシュの読み出し専用の区画だけ | 1 | 書き手がいない（フラッシュへの書き込み中を除く）ので、(x) の仮定が実機でほぼ成り立つ |
| (c2) SRAM も含め、読み出しだけ | 17 | 書き込みの主張がなくなるが、割り込みが書く大域を読む問題（`xTickCount`）は残る |

(c2) は質問 2 を解かない。読み出しに限っても、並行する書き手の問いは同じである。

### (d) モデル化しない

検査器と信頼の根拠を変えない。ただし (0) の書き方は今も使えるので、何もしないことは「大域を (x) の意味で証明できる」状態を続けることである。止めるなら、Rust が定数の範囲の借用を拒否する必要がある（パラメータを番地に固定した `esp_mspi_get_io` の借用も含めて扱いを決める）。

### 共通の論点

- 能力どうしの重なり：`Sig.Pre` の `Separated` により、`rw` の大域の能力は、引数のバッファの能力と交わってはならない。大域を指すポインタを引数で受け取り、同じ大域を `global` でも名指す関数は、前提が満たせず `REJECTED [sig]` になる。安全側の制限で、この ELF の 34 関数にはこの形がない（推定。34 の中で引数のポインタを使うのは `esp_flash_app_enable_os_functions` だけで、そこに書くのは `gp` 相対の番地の値である）。
- スタックとの重なり：`Sig.Pre` は能力とスタック領域（入口の sp から `stack` バイト下まで）を離す。タスクのスタックが `.bss` に静的に置かれていても、離すのは関数の `stack` の範囲だけなので、名指す大域と重ならない限り前提は満たせる。
- コードとの重なり：`Protected` が、書ける範囲とコードの区画を離す。IRAM のコード（`0x40800000..0x4080729C`）と `.dram0.data`（`0x40807300..`）は離れている。
- 書けない区画への `rw`：定理は、フラッシュや ROM の番地への `rw` の能力を拒否しない（今も、パラメータを固定した `rw` の借用で書ける）。実機でそこへのストアが何をするかはモデルにない。`global` の行は Rust が区画の印で拒否する。定理の側で ROM の範囲（`0x40000000..0x407FFFFF`）の `rw` を `Sig.Pre` で除くこともできるが、外部メモリの写像（`0x42000000..`）は PSRAM も含みうるので、定数では除けない。
- `tp` 相対のスレッド局所の変数と、ROM が使う SRAM の語は、この設計の対象外にする（質問 6）。
- U14 の窓との関係：大域の能力は窓と交わらない（`Sig.Pre`）。窓のハボックとは独立である。

## 推奨

(a) の名前で書く大域の能力を、(h1) のハボックで入れる。次を組み合わせる。

1. 大域の能力は、今の構文の定数の範囲の借用で表す。`.ann` の `global SYM ro|rw` は Rust の書き換えで、生成するモジュールには数が出る。共有の `Typed` は変えない。
2. 定数の範囲の能力のバイトは、各ステップの後に任意の値になる（`Perm.sh`、`Perm.Havoc`、`Perm.writable`、`Spec.shared`、`Sig.spec`）。割り込みとほかのタスクが大域に書くことは、仮定でなく定理の実行に含まれる。
3. `gp` は署名の `in gp: int(__global_pointer$)` で述べ、検査器が事実にする。信頼の根拠は変えない。
4. 合成のための補題 `havoc_widen` を、信頼の根拠の変更と同じ単位で証明する（大域の能力を持つ関数のどの呼び出しにも要る）。そのうえで callee の署名に定数の範囲の能力を許し、呼び出し元がそれを覆うことを呼び出しの規則で確かめる。
5. Rust は、関数の名指す大域を出力と台帳に出す（信頼の外）。

理由：

- (0) の 17 関数の測定から、規則の追加なしに大域の能力が書けることが分かった。大域に新しい種類の許可（(b)）は要らない。足りないのは名前での書き方、`gp`、呼び出しの 3 つである。
- (a) は定理が関数ごとに大域の範囲を述べる。(b) は「`.data` と `.bss` のどこでも」になり、メモリ安全性の主張として弱い。(b) は `Meets` の文面も変える。
- (h1) は、割り込みが書く大域（`xTickCount`、`port_uxInterruptNesting`、`xPortSwitchFlag`）について、(x) の仮定が実機で偽であることを測定で確かめたうえでの選択である。検査器はロードした値を使わないので、ハボックで失う関数はない。U8-5、U8-6、U14a で、人間は環境の効果を検査器の規則や仮定でなく定理の主張に入れる案を選んできた。
- (h2) より (h1) を推す理由：(h2) は、U7 で決めた引数のバッファの意味（排他的に貸す、`ro` のバッファは callee が変えない）を同時に変える。大域だけを変える (h1) のほうが変更が狭い。(h2) は、パラメータを固定した借用の扱い（質問 5）が要らない利点がある。
- `gp` を署名の `in` で述べれば、`Entry` も `Meets` も変えずに済む。`gp` の値は前提として定理に出るので、ESP-IDF がそれを満たすこと（「`gp` と `tp`」）は、仮定でなく前提の読み方になる。

(h1) の代償は、補題 `havoc_widen` の証明と、大域へのフィールド（Q8）を将来 (x) か不変条件で別に設計する必要があることである。

## 作業単位

各単位の終わりに検査がある。CI は PR で走らせる（`AGENTS.md` の CI の節）。以下は、質問 1〜7 に推奨の答えを選んだときの単位である。質問 2 が (x) なら U15a の信頼の根拠の変更と補題がなく、U15a は Rust の書き換えとフィクスチャだけになる。

### U15a：信頼の根拠、合成の補題、`global` の行（大域の能力を持つ callee と `gp` はまだ）

- `RV32/Step.lean`：`Perm.sh`、`Perm.shMem`、`Perm.Havoc`、`Perm.writable`。`RV32/Spec.lean`：`Spec.shared`、`Spec.perm`。`RV32/Sem.lean`：`Sig.spec` の `shared`。`RV32/Sound/`（`Holds.havoc`）、`RV32/Frame.lean`、`RV32/Adequacy.lean`、`RV32/Call.lean` の追従。
- `Fn.satOk` が `ro` の定数の範囲もコードの区画と比べ、`RV32/Sound/Sat.lean` を追従させる（`Protected` が `sh` を読むため）。Rust の `witness.rs` の写しも。
- 補題 `havoc_widen`（`RV32/Image.lean` か新しいファイル）と、それを使う `Reach.bind` の形。これがないと、大域の能力を持つ関数が能力のない callee を呼ぶ閉じた集合（`charge_pump_init` と `efuse_hal_blk_version`、今は `proved`）が証明できなくなる。
- Rust：`.ann` の `global SYM ro|rw`（`crates/nocompiler-typed/src/rv32/ann.rs`）。書けない区画への `rw`、見つからないシンボル、大きさ 0 のシンボルを拒否する。
- `docs/isa/trust.md`：大域の節。G-1 を仮定にしないこと、フレームが大域の変化を述べること。
- 対象の関数（`.ann` を `tests/rv32/fixtures/` に置き、`safe prove` で `proved`）：
  - `xTaskGetTickCount`（`0x40804D86`、10 バイト）：`lui a5, 0x40809` / `lw a0, 36(a5)` / `ret`。tick の割り込みが書く `xTickCount` を読む。
  - `vTaskSuspendAll`（`0x4200C09C`、16 バイト）：`lui a4, 0x40809` / `lw a5, 0(a4)` / `addi a5, a5, 1` / `sw a5, 0(a4)` / `ret`。`uxSchedulerSuspended` を読んで書く。
  - `vPortYieldFromISR`（`0x40804844`、20 バイト）：`li a5, 1`、`sw a5, 88(a4)`（`port_xSchedulerRunning`）、`sw a5, 72(a4)`（`xPortSwitchFlag`）、`ret`。2 つの `rw` の大域。
  - `charge_pump_init`（`0x40803362`、72 バイト）と `efuse_hal_blk_version` の閉じた集合：フレームを作り、callee の結果が 2 以上で `pvt_pump_enable_flag` が 0 なら PVT の周辺レジスタを読み書きする（`join` が 1 つ要る）。
- 検査：
  - `lake build`、既存の `safe prove` の関数がすべて `proved` のまま（`crates/nocompiler-cli/tests/rv32.rs`）。
  - 「今のツールで証明できるもの」の 17 関数が同じ `.ann` を `global` の行に書き換えて `proved`。
  - `lean/TypedTests/` に、定数の範囲の大域を 2 回読み、値が違えば範囲外を読む手書きの関数が `Meets` を満たさないことの証明（`RV32Io.lean` の `Twice.twice_not_meets` と同じ作り）。

### U15b：大域の能力を持つ callee

- `RV32/Check.lean` の `calleeSigOk`、`callAfter`、`tailOk`（覆うことの検査）。`RV32/Sound/Call.lean`、`RV32/Sound/Tail.lean`（`Perm.Nest` の `rd`、`wr` と `sh` の包含、callee の `Sig.Pre`）。補題 `havoc_widen` は U15a のものを使う。Rust の写し。
- 対象の関数：
  - `spi_flash_op_lock`（`0x420007C4`、4 バイト）：`jal zero, vTaskSuspendAll` だけ。末尾呼び出しの先が `rw` の大域を持つ。
  - `main_flash_op_status`（`0x408071AE`、6 バイト）：`andi a0, a0, 1` / `jal zero, spi_flash_set_erasing_flag`。callee は `flash_erasing` に `sb a0`。
  - `spi_flash_cache_enabled`（`0x408003EC`、8 バイト）→ `cache_hal_is_cache_enabled`（2 バイト、`jal zero, s_get_cache_state`）→ `s_get_cache_state`：`li a1, 2`、`li a0, 1` で呼ぶ 3 段の末尾呼び出し。`ctx` の 2 バイトを読む。
- 検査：上の 3 つの閉じた集合が `proved`。呼び出し元が callee の大域を覆わない `.ann` が `[call]` で拒否される。`--assume vTaskSuspendAll=...` の `proved_assuming`。

### U15c：`gp`

- `RV32/Check.lean` の `initTy`（保存するレジスタの `in` を事実にする）、`RV32/Sound/Entry.lean` の `init_holds`。Rust：`gp` を読む関数に `in gp: int(__global_pointer$)` を足す、`witness.rs` が `gp` を `__global_pointer$` に選ぶこと（今の `in` の扱いで足りるかは確かめていない）。
- 対象の関数：
  - `modem_clock_device_context`（`0x40801510`、16 バイト）：`addi a0, gp, -580`（`dev.1`、`0x408078C0`、60 バイト、`.dram0.data`）/ `lhu a5, 14(a0)` / `andi a5, a5, -2` / `sh a5, 14(a0)` / `ret`。2 バイトのアクセス。
  - `instance`（`0x420038C6`、26 バイト）：`a0` が 31 を超えれば 0 を返す。そうでなければ `addi a5, gp, -520`（`s_retention`、`0x408078FC`、536 バイト）に `(a0 + 100) * 4` を足して `lw a0, 8(a5)`。添字の範囲は U13 の比較の事実から出る（最大で `s_retention + 532` の語）。
  - `esp_register_shutdown_handler`（`0x42000C72`、48 バイト）：`addi a4, gp, 1484`（`shutdown_handlers`、`0x408080D0`、20 バイト、`.dram0.bss`）、5 要素を `lw` で調べ、空きに `sw a0`。ループの不変条件が要る。
  - `MODEM_CLOCK_instance`（`0x40801204`、68 バイト）と `modem_clock_device_context`、`modem_clock_domain_icg_config` の閉じた集合（U15b と U15c の両方を使う）。
- 検査：上の 4 件が `proved`。`in gp` のない呼び出し元から `gp` を使う callee を呼ぶと `[call]` で拒否される。

### U15d：発見法、計測、報告

- 大域の報告（出力と台帳）。`--assume` の発見法に、定数の番地のアクセスが署名の大域に入ることを足す。`coverage.py` に、定数の範囲の能力、`gp` の事実、能力のある callee の模型を入れ、`GLOBAL:*` を「覆える」「区画の外」「値に依る」に分ける。
- 検査：`coverage.py` の自己検査が通る。[`coverage.md`](coverage.md) に「U15 の後」の数を足す。

規模は見積もらない。補題 `havoc_widen` には前例がない（`Meets.congr_fetch` が近い形）。

## 人間が決めること

1. 方式
   - (a) 名前で書く大域の能力。中身は今の構文の定数の範囲の借用で、`.ann` に `global` の行を足す（推奨）
   - (b) プログラム全体の大域の領域。`Meets` に引数が増える
   - (c1) フラッシュの読み出し専用の区画だけ / (c2) 読み出しだけ（(a) の上で）
   - (d) モデル化しない（(0) の書き方を残すか塞ぐかも決める）
2. 並行する書き手（推奨を決める前提になる）
   - (x) 排他性を仮定する（G-1）。信頼の根拠は変えない。割り込みが書く大域では仮定が偽
   - (h1) 定数の範囲の能力のバイトを各ステップの後に任意にする。大域の能力を持つ関数のどの呼び出しにも補題 `havoc_widen` が要り、`pre_sat` は `ro` の定数の範囲もコードと比べる。大域にフィールドを置けなくなる（推奨）
   - (h2) フィールドのない借用をすべて任意にする。U7 の引数のバッファの意味も変わる
   - (r) 信頼の根拠は (x) のままで、割り込みが書く大域を発見法で拒否する
3. `gp`
   - (a) 署名に `in gp: int(__global_pointer$)` と書き、検査器が事実にする。信頼の根拠は変えない。`gp` を使う関数の呼び出し元も `in gp` を持つ（推奨）
   - (b) `Entry` に「`gp` はイメージの `__global_pointer$`」を足す。すべての関数の前提が変わり、`Meets` にイメージの定数が要る
   - (c) `gp` 相対の大域は扱わない（増分 −6）
4. 大域の能力を持つ callee
   - (a) 定数の範囲の能力だけを持つ署名を callee に許し、呼び出し元が同じかより強いモードの定数の範囲の能力で覆うことを求める。`--assume` の callee も同じ（推奨）
   - (b) 今のまま拒否する（増分 −5）
5. パラメータを番地に固定した借用（`esp_mspi_get_io` の書き方。既存のフィクスチャではこの 1 つだけ。`pmu_*_param_default` は番地を計算して返すだけで、借用を持たない）。質問 2 が (h1) のとき
   - (a) Rust が、`where` で定数に固定したパラメータを借用の基底にする `.ann` を拒否し、`esp_mspi_get_io` を `global` の行か定数の範囲に書き換える（推奨。固定した借用は (x) の意味のまま残り、(h1) を迂回できるため。U14 の質問 4 では Rust だけで塞ぐ案を退けたが、あちらの抜け道は実機で偽の主張を出した。固定した借用の定理は、U7 で受け入れた排他性の仮定の下で真なので、ここでの Rust の拒否は使い方の誤りを防ぐもので、健全性の修正ではない。定理の側で区別をなくすのは質問 2 の (h2) である）
   - (b) 今のまま残し、`trust.md` に「固定した借用は排他的な借用として読む」と書く
6. 対象の範囲
   - (a) ELF の区画の中で大きさのあるオブジェクトのシンボルだけを `global` で名指せる。ROM が使う SRAM の語（`0x4084FFxx`）、ROM の中の語、`tp` 相対の変数は対象外にする（推奨）
   - (b) 大きさを明示する形（`global 0x4084FFEC 4 ro`）も許す
7. 機械の上での主張（質問 2 が (h1) のとき）
   - (a) `HwStep` の後に共有の範囲のバイトを任意に変える遷移を定義し、`Exec.hw_safe` などを証明する（U14 の `HwIoStep` と同じ。推奨）
   - (b) `trust.md` の文章で、命令の間に大域が変わる実機の実行が `Step` の実行であることを述べる

## 分からないこと

- 補題 `havoc_widen` の証明の量。筋（取得はイメージから、`exec` は許されたバイトだけを読む、`Sig.Post` はフィールドのない能力ではメモリを読まない）は定義を読んだうえでの推定で、証明は書いていない。
- `initTy` の変更で `init_holds` が今の材料で示せることは推定である。`witness.rs` が `in gp` の数の値を証拠に入れるかは確かめていない。
- `vTaskSwitchContext` と `xTaskRemoveFromEventList` が割り込みの中で呼ばれるか。FreeRTOS の RISC-V の移植層の割り込みの出口を読んでいない。書く関数の表は定数の番地のストアだけを数えた下限で、`auipc` で番地を作る `rtos_int_enter` を漏らした。
- 34 は模型の上限である。`.ann` を書いて `proved` にしたのは 24 のうち 17。`gp` 相対と能力のある callee の 10 関数は、規則がないので試せない。値に依る関数は `fix_cache_generation_overflow` のほかにもありうる。
- `DRAM_ATTR` の `const` の変数がどれか（ELF の区画からは区別できない）。
- `0x42010000` に何があるか。
- フラッシュの番地へのストアが実機で何をするか（例外か、無視か）。
- ESP-IDF のアプリケーションが `.sdata` の外の大域にも `gp` 相対で触れるか（リンカの緩和は ±2 KiB の中なら区画を問わない。測定では `.dram0.bss` の先頭のオブジェクトも `gp` 相対で番地を作られている）。

## 出典

- RV32：`lean/NoCompiler/RV32/{Step,Spec,Sem,Check,Call}.lean`、`lean/NoCompiler/RV32/Sound/{Basic,Entry,Call,Sat}.lean`、`docs/isa/trust.md`、[`phase5-widening-design.md`](phase5-widening-design.md)（U7、P1〜P5）、[`u13-branch-facts.md`](u13-branch-facts.md)（`esp_mspi_get_io`）、[`u14-periph-design.md`](u14-periph-design.md)、[`coverage.md`](coverage.md)
- ESP-IDF v6.1.1（2026-12-05 に `https://raw.githubusercontent.com/espressif/esp-idf/v6.1.1/` から取得）：`components/esp_system/ld/ld.dram.sections`、`components/esp_system/port/cpu_start.c`、`components/freertos/FreeRTOS-Kernel/portable/riscv/port.c`、`components/riscv/vectors.S`
- ファームウェア：`tests/rv32/fixtures/esp32c61.elf`（ESP-IDF v6.1.1、GCC 15.2.0、`-Os`）、`llvm-nm`、`llvm-readelf`、`llvm-objdump`（`/opt/homebrew/opt/llvm/bin`）、`nocompiler safe disasm`、`scripts/rv32/coverage.py`
- 実行（2026-12-05、手元、macOS arm64）：作業用の `.ann` で、`safe prove` を 17 関数に（すべて `proved`）、`safe check` を `spi_flash_op_lock`（`[call]`）と `modem_clock_device_context`（`[edge]`）に

## U15a の完了

2026-12-05。人間の決定（`AGENTS.md` の「U15 の方式」の行。質問 1〜7 はすべて推奨の答え）に従い、U15a を実装した。コミットは `lean(rv32/U15a)`、`rust(rv32/U15a)` の 2 つ、`docs(rv32/U15a)`（この記録を含む）。RV64、AArch64、共有の `lean/NoCompiler/Typed/`、`RV32/Machine.lean` は変えていない。`HwStep` は決定的なまま。CI は走らせていない（push していない）。

### 信頼の根拠の変更

`lean/NoCompiler/RV32/Step.lean`：

- `Perm` に欄 `sh : List Region := []`（共有の領域、119 行目）。既定値があるので、`{ rd, wr, stk }` と書いた既存の字面は `sh = []` のまま通る。
- `Perm.shMem`（126 行目）：`∃ r ∈ P.sh, r.mem x`。
- `Perm.writable`（159 行目）に `∨ P.shMem x`。`ro` の定数の範囲も、フレームと `Protected` にとって書かれうるバイトになる。
- `Perm.Havoc` の `mem`（245 行目）に `¬ P.shMem x →`。各ステップの後、共有の領域のバイトはすべて任意の値になりうる。
- `HwEnvStep sh`（264 行目。質問 7 (a)）：`HwStep s s₁` の後、レジスタと pc は `s₁` のまま、窓と `sh` の外のメモリも `s₁` のまま、窓と `sh` のバイトは任意。`HwIoStep` は残した。

`lean/NoCompiler/RV32/Spec.lean`：`Spec.shared`（95 行目、既定は空）と、`Spec.perm` の `sh := sp.shared a s`（103 行目）。

`lean/NoCompiler/RV32/Sem.lean`：`Cap.constRange`（81 行目。ガードが `.tt` で、基底と長さの `terms` が空のバイトの能力）、`Sig.sharedRegions`（145 行目。入口の能力のうち `constRange` のものの領域）、`Sig.spec` の `shared a _ := sharedRegions σ a.1 a.2`（180 行目）。

`Sig.Pre` は変えていない。共有の領域が窓とスタック領域から離れていることは、能力についての既存の連言から出る。

### 新しい定理

- `Reach.widen`（`RV32/Call.lean` 374 行目。設計の仮の名前 `havoc_widen`）：許可 `P` の下の実行は、共有の領域を `hs` だけ増やした許可 `P.widen hs` の下の実行でもある。条件は、増えたバイト（`hs` にあって `P.sh` にないもの、`Perm.New`）が `P` の範囲、スタック領域、窓に入らないこと。2 つの実行を `Perm.Agree`（レジスタと pc が等しく、増えたバイトの外でメモリが等しい）で 1 歩ずつ対応させる。命令の取得はイメージから行い、`exec` は `InstrOk` が許すバイトだけを読む（`exec_agree`、`loadVal_congr`、`writeLE_congr`）。停止も 1 歩ずつ移る。証明は設計の筋のとおりで、`Sig.Post` を読む部分は要らなかった（`Reach` の結論を `∃ u, Agree u t ∧ Q u` にした）。
- `VerifiedImg.call_widen`（同 445 行目）：callee の許可より共有の領域が多い呼び出し元からの呼び出し。`Reach.widen` と `Reach.bind` を合わせる。
- `Perm.Nest` に欄 `sh`（呼び出し元の共有の領域は callee のものを含む、83 行目）。`Step.nest_down` と `Reach.bind` は「callee の共有の領域は呼び出し元のものに入る」を仮定に取る。`VerifiedImg.call` も同じ仮定を取る（共有の領域が同じ場合）。
- `HwEnvStep.toStep`、`HwStep.toEnv`、`Exec.hwenv_safe`、`Exec.hwenv_final`、`Exec.hwenv_terminates`、`VerifiedImg.hwenv`（`RV32/Adequacy.lean` 442〜537 行目）。
- `stk_clear`、`sh_clear_io`（`RV32/Sound/Stack.lean` 173、186 行目）：`Sig.Pre` から、スタック領域は窓にも共有の領域にもないこと、共有の領域は窓にないこと。

### 既存の証明の保ち方

- 不変条件 `Holds` がメモリを見るのはスタックのスロットだけで、能力にはフィールドがない。`Holds.havoc` と `Holds.havoc_io` の仮定に「スロットのバイトは共有の領域にない」を足し、`stk_clear` から出す。`lands_havoc_of_sp` と `succs_sound` の `hstkio` は「窓でも共有の領域でもない」の連言になった（`Sound/Rules.lean`、`Sound/Main.lean`）。
- 呼び出しと末尾呼び出し（`Sound/Call.lean`、`Sound/Tail.lean`）は `VerifiedImg.call_widen` を使う。U15a では callee の能力は空（`calleeSigOk`）なので、callee の許可の `rd`、`wr`、`sh` は空で、増えたバイトは呼び出し元の共有の領域のバイトである。それが callee のスタック領域にないことは、callee のスタック領域が呼び出し元のものに入ることと `stk_clear` から、窓にないことは `sh_clear_io` から出る。呼び出しの後のスロットは、`Agree`（スロットは共有の領域にない）と callee のフレームから保たれる。
- `Fn.satOkIn`（`Sound/Sat.lean` 125 行目）は、コードの区画と比べる能力を `exclusive` から `exclusive || Cap.constRange` に広げた（`Protected` が `sh` を読むため）。`pre_sat_in` は `Protected` の 4 つ目の場合（共有の領域）を示す。
- `readLE_congr` を `Sound/Stack.lean` から `Adequacy.lean` に移した（`Call.lean` の `exec_agree` が使う）。
- TypedTests：`RV32Adequacy`、`RV32Image` の `Protected` に共有の領域の場合を足し、`RV32Io`、`RV32Frame` の手書きの `Havoc` に引数を 1 つ足し、`RV32Call` の `leaf5_call` は「呼び出し元に共有の領域がない」を仮定に取る。

### 生成するモジュールと監査

`meets`、`pre_sat`、`proved` の文面は変わらない。`Meets`、`Sig.spec`、`Protected` が指す定義が変わっただけなので、`lean::audit` が固定する文面は直していない。

### Rust

- `witness.rs`：`check_in`（`Fn.satOkIn` の写し）と `apart_facts` は、`ro` の定数の範囲（`const_range`）もコードの区画から離す。
- `nocompiler_rv::rv32_elf::object`：`ET_EXEC` の像の、その名前のただ 1 つの `STT_OBJECT` のシンボル。大きさ 0、区画にないもの、割り当てられない区画のもの、区画からはみ出すものは拒否する。`writable` は区画の `SHF_WRITE`。
- `ann::expand_globals`：ヘッダの `global SYM ro|rw` を `borrow ADDR ↦ bytes[SIZE] ro|rw` に置き換える。ヘッダの外の `global`、モードのない行、同じシンボルの 2 回目、`object` が拒否するもの、`SHF_WRITE` のない区画への `rw` を注釈の誤り（終了コード 3）にする。`check_code`（ELF のない入口）は `global` の行を拒否する。
- `infer::fixed_borrows`（質問 5 (a)）：入口の制約が基底を 1 つの番地に固定する借用と、数の基底に数でない長さの借用を、注釈の誤りとして拒否する。固定の判定は、制約を変数の 2 つの写しに課して 2 つの基底が等しいことが Presburger で出るかで行う。制約が充足不能なら判定しない（`safe prove` は証拠がないので拒否する）。
- `esp_mspi_get_io.ann` を `global s_mspi_io_num_default ro` に書き換えた（パラメータ `t` はなくなった）。

### 設計案からの違い

- 補題の名前：`havoc_widen` ではなく `Reach.widen`（実行についての主張）と `VerifiedImg.call_widen`（呼び出しの合成）。置き場所は `RV32/Call.lean`（`Reach.bind` と同じファイル）。
- 固定した借用の拒否（質問 5 (a)）を、`where` で定数に固定したパラメータに限らず、基底が 1 つの番地に決まる借用全般と、数の基底で長さが数でない借用に広げた。後者は定数の範囲にならず共有されないので、同じ迂回になる。基底が少数の値に絞られるだけの借用は拒否しない（設計の対象外）。
- 固定した借用を使っていた既存のテスト 4 つ（ウィンドウの抜け道、コードの上の書き込み範囲、証拠の探索の 2 つ）は、数の基底か狭い区間に書き換えた。主張は変わらない。
- 文書の言語：`trust.md` と `cli.md` は英語の文書なので英語で書いた。この記録は日本語。

### 新しい TypedTests（`lean/TypedTests/RV32Global.lean`）

- `Twice.twice_not_meets`：`lui a5, 0x40809`、`c.lw a0, 36(a5)`、`c.lw a1, 36(a5)`、`beq a0, a1, 8`、`lw a2, 0(zero)`、`ret` は、`xTickCount` の 4 バイト（`borrow 1082167332 ↦ bytes[4] ro`、`global xTickCount ro` の展開）を借りる署名を満たさない。1 回目の読み出しの後のハボックで `0x40809024` のバイトを 1 にすると、2 回目の値が違い、番地 0 のロードで実行が詰まる。U15a の前は 2 つの読み出しが一致し、ロードに着かなかった。公理は `propext`、`Quot.sound`。

### 実際の関数（手元、macOS arm64、`safe prove`）

フィクスチャに置いてテストに入れたもの（`safe_prove_proves_functions_that_name_globals`）：

| 関数 | `global` の行 | 時間 |
| --- | --- | --- |
| `xTaskGetTickCount` | `xTickCount ro` | 1.6 秒 |
| `vTaskSuspendAll` | `uxSchedulerSuspended rw` | 1.7 秒 |
| `vPortYieldFromISR` | `port_xSchedulerRunning rw`、`xPortSwitchFlag rw` | 1.7 秒 |
| `charge_pump_init` と `efuse_hal_blk_version`（閉じた集合、`join` 1 つ） | `pvt_pump_enable_flag ro` | 5.6 秒 |
| `esp_mspi_get_io`（書き換え） | `s_mspi_io_num_default ro` | 12.3 秒（初回） |

「今のツールで証明できるもの」の 17 関数は、上の 4 つ（5 関数）と、作業用の `.ann`（コミットしていない）の 13 関数ですべて `proved` になった：`xTaskGetTickCountFromISR`（10.2 秒、最初の 1 件で Lean の読み込みを含む）、`rtos_current_tcb`（1.6）、`xTaskGetCurrentTaskHandle`（1.5）、`xPortInIsrContext`（1.5）、`uxTaskGetNumberOfTasks`（1.6）、`esp_reset_reason`（1.6）、`soc_get_available_memory_region_max_count`（1.9）、`s_get_cache_state`（3.4、`where c = 1 ∧ 0 ≤ t ∧ t ≤ 2`）、`vTaskMissedYield`（1.7）、`esp_log_util_set_cache_enabled_cb`（1.6）、`spi_flash_set_erasing_flag`（1.6）、`s_cache_hal_init_ctx`（2.9）、`rtc_clk_bbpll_disable`（2.3）。各 `.ann` は、設計の測定の数の借用を `global` の行に書き換えたものである。

### 検査（手元、macOS arm64）

- `cargo build --locked --release -p nocompiler-cli`：成功。
- `(cd lean && lake build)`：672 ジョブで成功。`grep -rnwE "sorry|admit|axiom|native_decide" lean scripts/rv32 --include='*.lean' --exclude-dir=.lake | wc -l` は 4 のまま。
- `cargo test --locked --release -p nocompiler-typed -p nocompiler-rel --no-fail-fast`：144 件成功、失敗 0、ignored 1。`rv32_check` と `rv32_lean`（Lean を走らせる）は実行された。AArch64 の 12 件（`a64_decoders_agree_on_the_corpus`、`a64_decoders_agree_on_field_variants`、`a64_dotprod_semantics_match_qemu`、`a64_dotprod_decoder_matches_llvm`、`a64_dotprod_mutants_are_caught`、`a64_tester_catches_broken_rules`、`a64_accepted_functions_do_not_get_stuck`、`a64_extern_bodies_meet_their_declarations`、`a64_tester_finds_the_known_holes`、`a64_corpus_proves`、`a64_corpus_certs`、`a64_generated_agree`）は、`ld.lld` と `qemu-aarch64-static` が手元にないので `SKIPPED` を出して通った（未実行。U15a はそれらに触れない）。
- `lake build` の既定の対象の外で RV32 を import する `scripts/rv32/{Dump,Sim,DumpTerm}.lean` も、`lake env lean` で通ることを確かめた。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32`：27 件成功（追加 2 件）。Lean を使う `safe prove` のテストはすべて `proved` のまま。
- `tests/rv32/fixtures/` のすべての `.ann` を `safe prove` で確かめた：単独で 53 関数、呼び出しを持つ 14 の関数は閉じた集合で `proved`（`nc_sum_contradiction` は期待どおり `[sig]`、CLI のテストが確かめる）。
- `cargo fmt --all --check`、`cargo clippy --release --workspace --all-targets -- -D warnings`：問題なし。

### 残ること

- U15b（定数の範囲の能力を持つ callee）、U15c（`gp`）、U15d（発見法、計測、報告）。callee に能力があれば、今も `[call]` で拒否する（`spi_flash_op_lock` → `vTaskSuspendAll`）。
- `Reach.widen` は、callee の許可に範囲がある場合（U15b）にも、増えたバイトが callee の範囲に入らないことを示せば使える。U15b の呼び出しの規則はそれを確かめる必要がある。

## U15b の完了

2026-12-05。U15b（大域の能力を持つ callee）を実装した。コミットは `lean(rv32/U15b)` が 1 つ、`rust(rv32/U15b)` が 3 つ、`docs(rv32/U15b)`（この記録を含む）。信頼の根拠（`RV32/{Step,Spec,Isa,Compressed,Machine,Adequacy,Sem}.lean`）、共有の `lean/NoCompiler/Typed/`、RV64、AArch64 は変えていない。生成するモジュールの文面と `lean::audit` が固定する文面も変わらない。CI は走らせていない（push していない）。

### 規則（`RV32/Check.lean`）

- `globCap b`：callee が持てる借用の形。`Cap.constRange`（ガードなし、基底と長さが数）で、フィールドが入口にも出口にもなく、ヒープでなく、長さが 1 以上で、範囲がアドレス空間に入る（`0 ≤ base`、`base + len ≤ 2^32`）。範囲の `BytesCap` を返す。
- `globApart`、`globSep`：callee の大域の 2 つずつが、両方 `ro` か、数の上で離れている。callee の `Sig.Pre` の `Separated` を数で決める。呼び出し元からは導けない（呼び出し元の 1 つの `rw` の範囲の中に callee の 2 つの範囲が重なって入りうる）。
- `calleeSigOk`：`g.borrow.isEmpty` を「すべての借用が `globCap`、かつ `globSep`」に置き換えた。`take` と `give` は今も空。
- `coversCap b' b`：呼び出し元の `b'` と callee の `b` がどちらも `globCap` で、`b` が `rw` なら `b'` も `rw`、`b` の範囲が `b'` の範囲に入る（数の不等式）。
- `Fn.coverOk g`：callee の各借用を、呼び出し元の借用の 1 つが覆う。`callAfter` と `tailOk` の両方が求める。1 つの範囲が 2 つの大域にまたがる場合も、部分的に覆う場合も拒否する。呼び出し元の引数のバッファ（基底がパラメータ）とスタックは `globCap` にならないので、覆うことはない。

閉路は今までどおり `Prog.ok` の順序で拒否される。`--assume` の callee も同じ `callAfter` と `tailOk` を通るので、同じ規則で確かめられる。

### 健全性（`RV32/Sound/Call.lean`、`Sound/Tail.lean`、`Sound/Main.lean`）

- `CalleeSpec` の `borrow` を「各借用が `globCap`」、`sep` を `globSep` の `Pairwise` にした。`spec_perm_eq`（callee の許可は空）を削り、次で置き換えた。
- `globCap_spec`、`region_const`、`globCap_mem`、`globCap_regions`：大域の領域は評価に依らない数の区間。
- `coversCap_spec`：覆われる領域は覆う領域に入る（`Region.within`）。
- `callee_fp_sh`、`callee_range_sh`：callee の能力のバイトと範囲は、すべて callee の共有の領域にある。これが証明を短くした要の補題で、`VerifiedImg.call_widen` の `hX`（増えたバイトは callee の範囲にない）は `Perm.New` の「callee の共有の領域にない」からすぐ出る。
- `callee_sep`：`globSep` から callee の `Separated`。
- `perm_globs`：呼び出し元の許可は、自分の大域の領域を範囲（`rw` なら書ける範囲）と共有の領域に持つ。
- `callee_cover`、`nest_glob`：`Perm.Nest` の `rd`、`wr`、`sh` を覆うことから作る。スタックの欄は今までの `nest_call`。
- `callee_pre`：callee の `Sig.Pre`。能力の妥当性は数から、`Separated` は `callee_sep` から、能力がスタック領域と窓から離れることは「callee の共有のバイトは呼び出し元の共有のバイト（`Nest.sh`）で、それは呼び出し元のスタック領域（callee のものを含む）と窓から離れている」から出る。
- 呼び出しの後のスロット：callee が書けるバイトのうちスタック以外は callee の共有の領域にあり、`Nest.sh` で呼び出し元の共有の領域にあるので、スロットに届かない。今までの議論がそのまま通る。
- `call_sound` は仮定 `hglob`（`perm_globs` の形）を 1 つ取り、`point_sound` が渡す。`tail_sound` は `perm_globs` を直接使う。

### Rust

- `check.rs`：`glob_cap`、`glob_apart`、`Glob`（`globCap`、`globApart`、`coversCap` の写し）、`callee_sig_ok` の変更、`cover_ok`（`coverOk`）。拒否の文は 3 通りに分けた：保持していない（`this function borrows no global variable that holds it`）、`ro` しか持たない（`borrows it read-only only`）、一部だけ覆う（`covers it only in part`）。callee の大域が重なるときは `overlap and one of them is read-write`。
- `assume.rs` は変えていない（設計の測定どおり、`vTaskSuspendAll` は今の発見法を通る）。発見法に大域を足すのは U15d。
- `scripts/rv32/coverage.py` の模型は、引数のポインタを使う callee だけを `CALLEE:cap` にする。大域の callee についての自己検査はないので、U15b で食い違いは起きない。模型の更新は U15d。

### 実際の関数（手元、macOS arm64、`safe prove`）

フィクスチャに `.ann` を 6 つ足した（`spi_flash_op_lock`、`main_flash_op_status`、`spi_flash_set_erasing_flag`、`spi_flash_cache_enabled`、`cache_hal_is_cache_enabled`、`s_get_cache_state`）。

| 閉じた集合 | `global` の行 | 時間 |
| --- | --- | --- |
| `spi_flash_op_lock` → `vTaskSuspendAll`（末尾呼び出し） | どちらも `uxSchedulerSuspended rw` | 12.7 秒（この日の最初の `safe prove` の実行。Lean の読み込みの時間を含むと推定。CLI のテストでの再実行は短い） |
| `main_flash_op_status` → `spi_flash_set_erasing_flag`（末尾呼び出し） | どちらも `flash_erasing rw` | 1.6 秒 |
| `spi_flash_cache_enabled` → `cache_hal_is_cache_enabled` → `s_get_cache_state`（3 段の末尾呼び出し） | すべて `ctx ro`。下の 2 つは `where c = 1 ∧ 0 ≤ t ∧ t ≤ 2` | 3.4 秒 |
| `spi_flash_op_lock`、`--assume vTaskSuspendAll=vTaskSuspendAll.ann` | | `proved_assuming`、1.6 秒 |

公理はすべて `propext`、`Classical.choice`、`Quot.sound`。設計の 5 関数のうち `MODEM_CLOCK_instance` は `gp` 相対の大域にも触れるので U15c に残した。`cache_hal_is_cache_enabled` は設計の数では 5 の 1 つで、ここでは `spi_flash_cache_enabled` の閉じた集合の中で証明した。

### テスト

- `crates/nocompiler-cli/tests/rv32.rs`：`safe_prove_proves_callers_of_callees_that_name_globals`（上の 3 つの閉じた集合と `proved_assuming`）、`safe_check_refuses_uncovered_callee_globals`（末尾呼び出しで、呼び出し元が callee の大域を持たない、`ro` しか持たない、一部だけ持つ、同じものを `--assume` で、`--assume` の callee の大域が重なる。普通の呼び出し（`jal ra`）で、`charge_pump_init` が `pvt_pump_enable_flag` を `ro` で持ち、callee の `efuse_hal_blk_version` にテストの中で `global pvt_pump_enable_flag rw` か `global xTickCount ro` を足したもの。すべて `[call]`、終了コード 1）。
- `crates/nocompiler-typed/tests/rv32_lean.rs`：`lean_decides_callee_globals`。Rust が受理する 4 つの集合（上の 3 つと、`efuse_hal_blk_version` に `global pvt_pump_enable_flag ro` を足した `charge_pump_init` の閉じた集合。フレームのスロットに ra を置いたまま、大域を持つ callee を普通に呼ぶ経路）を Lean が証明し、Rust が拒否する 7 つ（末尾呼び出しで持たない、`ro`、一部、普通の呼び出しで `ro`、持たない、`--assume` で持たない、`--assume` の callee の大域が重なる）を Lean の `Prog.ok` / `Prog.okA` も拒否する。
- `crates/nocompiler-typed/tests/rv32_check.rs`：`a_call_the_rule_refuses_names_why` の引数のバッファを持つ callee の拒否の文を、新しい文（`not a global variable`）に合わせた。拒否すること自体は変わらない。

### 検査（手元、macOS arm64）

- `cargo build --locked --release -p nocompiler-cli`：成功。
- `(cd lean && lake build)`：672 ジョブで成功。`grep -rnwE "sorry|admit|axiom|native_decide" lean scripts/rv32 --include='*.lean' --exclude-dir=.lake | wc -l` は 4 のまま。`scripts/rv32/{Dump,Sim,DumpTerm}.lean` も `lake env lean` で通る。
- `cargo test --locked --release -p nocompiler-typed -p nocompiler-rel --no-fail-fast`：145 件成功、失敗 0、ignored 1（`rv32_check` の文の修正の後）。`rv32_check` と `rv32_lean`（Lean を走らせる）は実行された。U15a と同じ AArch64 の 12 件は、`ld.lld` と `qemu-aarch64-static` が手元にないので `SKIPPED` を出して通った（未実行）。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32`：29 件成功（追加 2 件）。
- `tests/rv32/fixtures/` のすべての `.ann` を `safe prove` で確かめた（作業用のスクリプトで、`not in the closed set` の文が名指す関数を足して繰り返す）：単独で 55 関数、閉じた集合で 20 関数が `proved`。`nc_sum_contradiction` は期待どおり `[sig]`。
- `cargo fmt --all --check`、`cargo clippy --release --workspace --all-targets -- -D warnings`：問題なし。

### 設計案からの違い

- 設計は「範囲は数なので `decide` で決まる」とだけ書いた。実装では callee の大域に長さ 1 以上を求めた（`globCap`）。`Region.within` の証明で区間の端が 2^32 に届く場合を避けるためで、Rust の `global` の行は大きさ 0 のシンボルをもともと拒否する。
- callee の `Separated` は呼び出し元から導けないので、`calleeSigOk` に `globSep` を足した（設計には書いていなかった）。
- callee が大域しか持たないので、callee の範囲はすべて callee の共有の領域になる。そのため `Reach.widen` と `call_widen` は U15a のまま使えた。

### 残ること

- U15c（`gp`、`MODEM_CLOCK_instance` を含む）と U15d（発見法、計測、報告）。
- 引数のバッファを callee に貸す呼び出し（`coverage.md` の `CALLEE:cap`）は、今も拒否する。

## U15c の完了

2026-12-05。U15c（`gp` 相対の大域、質問 3 の (a)）を実装した。コミットは `lean(rv32/U15c)` が 1 つ、`rust(rv32/U15c)` が 3 つ（3 つ目はドキュメントコメントの位置の修正）、`docs(rv32/U15c)`（この記録を含む）。信頼の根拠（`RV32/{Step,Spec,Isa,Compressed,Machine,Adequacy,Sem}.lean`）、共有の `lean/NoCompiler/Typed/`、RV64、AArch64 は変えていない。生成するモジュールの文面と `lean::audit` が固定する文面も変わらない。CI は走らせていない（push していない）。

### 規則（`RV32/Check.lean`）

- `Fn.keptInFacts`：保存するレジスタ（`ra`、`sp`、`gp`、`tp`、`s0`〜`s11`）の `in` の句 `(r, e)` ごとに、`r` の入口の値の変数 `x`（`regVar`）について `eqMod32 (.var x) e` と `wordFacts x`（`0 ≤ x < 2^32`）。
- `globFacts` を `pre :: (capFactsOf ... ++ keptInFacts)` にした。どの点でも成り立つ事実なので、`join` や `inv` が運ぶ必要はない。
- `initTy` は、保存するレジスタの `in` の句をレジスタの型にせず、入口の値の変数だけを与える。`gp` の型は今までどおり `gp0` で、`keptOk` は戻るときと末尾呼び出しのときに `gp0` を求める。関数は `gp` を変えてもよいが、戻す必要がある。（2026-12-05 に覆した。`gp` を書く命令はすべて拒否する。下の「`gp` を書く命令の拒否」）
- `0 ≤ gp0 < 2^32` と `gp0 ≡ 1082161924 (mod 2^32)` から整数の `gp0 = 1082161924` が出るので、`addi a0, gp, -580` の番地は数になり、`loadOk` と `storeOk` は `global` の範囲と数で比べる。`eqMod32` だけでは `gp0` が `2^32` ずれた値を除けず、範囲の検査（整数の `≤`）が通らない。
- 呼び出しの規則は変えていない。callee の `in gp` は他の `in` のレジスタと同じく `callAfter` と `tailOk` が確かめる（`--assume` の callee も同じ）。呼び出し元の `gp` の型は `gp0` なので、呼び出し元の `in gp` が `gp0` の値を事実にしない限り拒否される。

### 健全性（`RV32/Sound/Entry.lean`、`Sound/Load.lean`、`Sound/Store.lean`）

- `keptInFacts_spec`：`keptInFacts` の事実は、`in` の句 `q` と `regVar` の変数 `x` について `eqMod32 (.var x) q.2` か `wordFacts x` のどれか。
- `globFacts_vars`：新しい事実の変数は `x`（保護される変数）と `q.2` の変数（`sigOk` でパラメータ）だけ。
- `init_holds`：`Sig.Pre` の `RegsHave` が `(s0.reg q.1).toNat ≡ q.2 (mod 2^32)` を与え、入口の評価は `x` に `(s0.reg q.1).toNat` を与える（`entryVal_reg`）ので、新しい事実は `omega` で出る。`initTy` のレジスタの場合は `List.mem_filter` を足しただけ。
- `Sound/Load.lean` と `Sound/Store.lean` の `hmem`（`capFactsOf` が `globFacts` に入ること）に `List.mem_append_left` を足した。
- 呼び出し、末尾呼び出し、`Prog` の証明は変えていない。callee の `Sig.Pre` の `RegsHave` は U9b からの `in` のレジスタの議論で出る。

### Rust

- `check.rs`：`Fn::kept_in_facts`（`keptInFacts` の写し）、`Fn::sig_facts`（入口の制約と借用の範囲）、`glob_facts` はその 2 つの和。`init_ty` も Lean と同じ。callee の `in` のレジスタが保存するレジスタで拒否されたとき、文に「入口の値を保つので、値はこの関数の `in` の句だけが言う（`gp` なら `in gp: int(__global_pointer$)`）」を足した。
- `witness.rs`：評価の探索は `sig_facts` だけを使う。`keptInFacts` の変数（`gp0`）はパラメータでなく、証拠の状態（`Wit.state`）は `in` のレジスタに式の値を入れるので、`gp` は句の値になる。
- `ann::expand_gp`：ヘッダの `__global_pointer$` を、`nocompiler_rv::rv32_elf::symbol_addr`（`ET_EXEC` の像の、その名前の定義されたただ 1 つのシンボルの値。型と大きさは問わない）の値の数に置き換える。`__global_pointer$` は `NOTYPE` で大きさ 0 なので、`object` は使えない。ヘッダの外の `__global_pointer$` と、ELF のない `check_code` は注釈の誤り（終了コード 3）。`--assume` の callee の `.ann` も同じ `parse_ann` を通る。

### 実際の関数（手元、macOS arm64、`safe prove`）

フィクスチャに `.ann` を 6 つ足した。

| 関数 | `gp` 相対の大域 | 時間 |
| --- | --- | --- |
| `modem_clock_device_context` | `dev.1 rw`（2 バイトの読み書き） | 12.0 秒（この日の最初の `safe prove`。Lean の読み込みを含むと推定）、全数の確認では 2.1 秒 |
| `instance` | `s_retention ro`。添字は `where 0 ≤ n ∧ n < 2^32` の下の `bltu` の事実（U13）で 31 以下 | 8.4 秒、2.3 秒 |
| `esp_register_shutdown_handler` | `shutdown_handlers rw`。`inv [i] a5: int(i), a4: int(1082163408 + 4i)` のループ | 2.7 秒、3.0 秒 |
| `esp_flash_app_enable_os_functions` | `main_flash_arg rw`。ほかに引数のバッファ（`borrow p ↦ bytes[16] rw`）とフラッシュの `g_spi_lock_main_flash_dev ro` | 3.2 秒、3.4 秒 |
| `MODEM_CLOCK_instance` → `modem_clock_device_context`、`modem_clock_domain_icg_config`（閉じた集合、`join` 4 つ） | `modem_clock_context.0 rw`、`modem_clock_hal.1 rw`、callee を覆う `dev.1 rw` | 6.0 秒、10.8 秒 |
| `MODEM_CLOCK_instance`、`--assume modem_clock_device_context=...` | | `proved_assuming`、5.6 秒 |

公理はすべて `propext`、`Classical.choice`、`Quot.sound`。`modem_clock_domain_icg_config` は `gp - 592` を返すだけでメモリに触れないので、`in gp` を持たない。設計の 5 関数のうち `fix_cache_generation_overflow` は、予想どおり証明できない。`s_log_cache_entry_count` から読んだ値がループの上限なので、`inv [i] a4: int(i) where 0 ≤ i` では `[load]` と `[store]`（`gp0 + 8i + 1508` が `s_log_cache` の 248 バイトに収まると示せない）と `[rank]`（測度が負でないと示せない）で拒否される。大域の値についての不変条件が要る。

### テスト

- `crates/nocompiler-cli/tests/rv32.rs`：`safe_prove_proves_functions_with_gp_relative_globals`（上の 5 つの集合と `proved_assuming`）、`safe_check_refuses_a_call_without_the_callees_gp`。後者は、`in gp` を足した `vTaskSuspendAll` への末尾呼び出しで、呼び出し元に `in gp` がない、`--assume` で同じ、別の値（`1082161928`）を `[call]` で拒否し、同じ句を持つ呼び出し元を `checked` にする。普通の呼び出し（`jal ra`）では、`in gp` を足した `efuse_hal_blk_version` を呼ぶ `charge_pump_init` を `[call]` で拒否する。自分の句の値が違う `instance` は、最後の語が `s_retention` の外になり `[load]`。
- `crates/nocompiler-typed/tests/rv32_lean.rs`：`lean_decides_callee_globals` に、Rust が受理する 2 つ（`MODEM_CLOCK_instance` の閉じた集合、どちらも `in gp` を持つ末尾呼び出し）を Lean が証明し、Rust が拒否する 5 つ（末尾呼び出しで `in gp` がない、別の値、普通の呼び出しで `in gp` がない、句の値が違う葉、`--assume` で `in gp` がない）を Lean の `Prog.ok` / `Prog.okA` も拒否することを足した。`lean_decides_what_rust_decides` に、手書きの命令列 `gp_restore`（`addi gp, gp, 4`、`addi gp, gp, -4`、`ret`、受理）と `gp_write`（`addi gp, gp, 4`、`ret`、拒否）を足した（`tests/frames/mod.rs`）。（2026-12-05 に `gp_restore` は拒否に変えた。下の「`gp` を書く命令の拒否」）
- `crates/nocompiler-typed/tests/rv32_check.rs`：`gp_with_an_in_clause_is_still_kept`（`gp_restore` が `checked`）。`gp_write` は `frames::REFUSED` に入り、`the_frame_refusals` が `[ret] gp is gp0 + 4 at the return, not its entry value` を確かめる。（2026-12-05 に変えた。下の「`gp` を書く命令の拒否」）
- `ann.rs` の単体テスト `the_global_pointer_expands_in_the_header`。

### 検査（手元、macOS arm64）

- `cargo build --locked --release -p nocompiler-cli`：成功。
- `(cd lean && lake build)`：672 ジョブで成功。`grep -rnwE "sorry|admit|axiom|native_decide" lean scripts/rv32 --include='*.lean' --exclude-dir=.lake | wc -l` は 4 のまま。`scripts/rv32/{Dump,Sim,DumpTerm}.lean` も `lake env lean` で通る。
- `cargo test --locked --release -p nocompiler-typed -p nocompiler-rel --no-fail-fast`：147 件成功、失敗 0、ignored 1。`rv32_check` と `rv32_lean`（Lean を走らせる）は実行された。U15a と同じ AArch64 の 12 件は、`ld.lld` と `qemu-aarch64-static` が手元にないので `SKIPPED` を出して通った（未実行）。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32`：31 件成功（追加 2 件）。
- `tests/rv32/fixtures/` のすべての `.ann` を `safe prove` で確かめた（作業用のスクリプトで、`not in the closed set` の文が名指す関数を足して繰り返す）：単独で 60 関数、閉じた集合で 21 が `proved`。`nc_sum_contradiction`（関数は `nc_sum`）は期待どおり `[sig]`。
- `cargo fmt --all --check`、`cargo clippy --release --workspace --all-targets -- -D warnings`：問題なし。

### 設計案からの違い

- 設計は「`initTy`（保存するレジスタの `in` を事実にする）」と書いた。事実は `initTy` の `facts` でなく `globFacts` に置いた。`initTy` の事実は入口の点にしかなく、後の点の型、`join`、`inv` がすべて運ぶ必要があるため。`initTy` は保存するレジスタの `in` の句を除くだけにした。
- `eqMod32` に加えて `wordFacts` を置いた（「規則」の 4 つ目）。
- `gp` だけでなく、保存するレジスタのどれの `in` の句も同じ規則で事実にする。`gp` を特別に扱うより短い。
- `__global_pointer$` だけを置き換える。ほかのシンボルを `int(..)` に書く形は作っていない。
- 設計の U15c の対象の 4 件（`modem_clock_device_context`、`instance`、`esp_register_shutdown_handler`、`MODEM_CLOCK_instance`）に加え、設計の 5 関数の 1 つ `esp_flash_app_enable_os_functions` も証明した。
- `gp` を書く関数の拒否は、`gp` を書くこと自体ではなく、戻すときに入口の値でないこと（`keptOk`）で行う。書いて戻す関数は受理する（今までの保存するレジスタと同じ）。（2026-12-05 に覆した。下の「`gp` を書く命令の拒否」）

### `gp` を書く命令の拒否（2026-12-05、人間の決定）

最初のコミット群は、`gp` を書いて戻す関数を受理し、`trust.md` の環境の仮定に「`gp` を変えている間に割り込みは起きない」に当たる項目を足していた。人間は、この仮定を置かず、`gp` を書く命令をすべて拒否すると決めた。理由は、ESP-IDF の割り込みの入口が `gp` を設定し直さず、ハンドラが `gp` から大域の番地を作るため。関数が `gp` を一時的に変えている間に割り込みが入ると、ハンドラは違う番地に書く。

- 規則（`RV32/Check.lean`）：`Effect.writesGp`（`write`、`load`、`auipc` で `rd = gp`）が真の命令は、`Fn.succs` が `none` を返す。圧縮形も同じ `Instr` になるので含まれる。`jal`/`jalr` で `rd = gp` は以前から `reject`（`[profile]`）。`keptOk` と、保存するレジスタの表は変えていない（`gp` については自明に成り立つ）。死んだ点（U11）の命令は今までどおり検査しない。
- 健全性：拒否を増やすだけ。`succs_sound`（`Sound/Rules.lean`）は `split at hs` の 1 段、`succs_call`（`Sound/Main.lean`）は `Effect.writesGp` を簡約する 1 行を足した。
- Rust（`check.rs`）：`Effect::writes_gp`、`Rule::Gp`（タグ `gp`）、`succs` の最初の検査。文は `` `addi gp, gp, 4` writes gp; gp is never written (interrupt handlers address global variables from it) ``。記録を作る側（`side` が偽）は検査せず記録を作り、Lean がそれを拒否する。
- 信頼の根拠（`RV32/{Step,Spec,Isa,Compressed,Machine,Adequacy,Sem}.lean`）、共有の `Typed/`、生成するモジュールの文面は変えていない。
- `trust.md` の環境の仮定から U15c の項目を除き、「What this says」の U15c の項目に拒否を書いた。`--assume` の callee は検査しないので、それが `gp` を書かないことは示されない（`Meets` は戻るときの `gp` だけを言い、バイト列の検査も `gp` への書き込みを探さない）。これも `trust.md` に書いた。`gp` が書かれないことは検査器の性質で、`Effect.writesGp` と `Fn.succs` を読むことと、カーネルが `Fn.check` の受理を確かめることに依る。定理は述べない（`Meets` が `gp` について言うのは戻るときだけ）。このことも `trust.md` に書いた。
- テスト：`tests/frames/mod.rs` の `gp_write`、`gp_restore` に、`gp_load`（`c.lwsp gp, 0(sp)`）と `gp_auipc`（`auipc gp, 0`）を足した（符号は `llvm-mc` で確かめた）。4 つとも `frames::REFUSED` に入り、`the_frame_refusals` が命令 0 の `[gp]` を確かめる。`rv32_lean.rs` の `lean_decides_what_rust_decides` は 4 つとも Lean も拒否することを確かめる（`gp_restore` は受理から拒否に変わった）。`rv32_check.rs` の `gp_with_an_in_clause_is_still_kept` は削除した。
- 検査（手元、macOS arm64）：`lake build` は 672 ジョブで成功し、禁止語の数は 4 のまま。`scripts/rv32/{Dump,Sim,DumpTerm}.lean` も通る。`cargo test --locked --release -p nocompiler-typed -p nocompiler-rel --no-fail-fast` は 146 件成功（削除した 1 件の分だけ減った）、ignored 1。AArch64 の 12 件は今までどおり未実行。`NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32` は 31 件成功。フィクスチャの `.ann` を `safe prove` で確かめた結果は前と同じ（単独で 60 関数、閉じた集合で 21 が `proved`、`nc_sum_contradiction` は `[sig]`）。どのフィクスチャも `gp` を書かない。`cargo fmt --all --check` と `cargo clippy --release --workspace --all-targets -- -D warnings` は問題なし。
- 残ること：`--assume` の callee のバイト列の検査（`rv32/assume.rs`）に「`gp` を書く命令がない」を足すかどうか。今の決定は検査器の規則についてで、仮定する callee には及んでいない。（U15d で足した。下の「U15d の完了」）

### 残ること

- U15d（発見法、計測、報告）。`coverage.py` の模型は `gp` を追わないので、`gp` 相対の大域を持つ関数の数え方は U15d で変える。（完了。下の「U15d の完了」）
- 大域の値に依る関数（`fix_cache_generation_overflow`）。
- `tp` 相対のスレッド局所の変数（質問 6 の (a) で対象外）。

## U15d の完了

2026-12-05。U15d（発見法、計測、報告）を実装した。コミットは `rust(rv32/U15d)` が 4 つ（`--assume` の発見法、大域の報告、`rv32_dump` の書き込み可能の印、フィクスチャ）、`scripts(rv32/U15d)` が 1 つ（`coverage.py`）、`docs(rv32/U15d)`（この記録を含む）。Lean は変えていない。信頼の根拠、共有の `Typed/`、RV64、AArch64、生成するモジュールの文面、`lean::audit` が固定する文面も変わらない。CI は走らせていない（push していない）。

### `--assume` の発見法（`rv32/assume.rs`）

仮定する callee のバイト列に、拒否を 3 つ足した。

1. 窓の外の定数の番地へのロードとストアは、バイトごとに署名の定数の範囲の借用（`global` の行、または基底と長さが数の `borrow`）に入り、ストアは `rw` の借用に入り、幅にそろっていなければならない。文は `the 4-byte load at 0x4200c0a0 (+0x4) reads 0x40809000, but the byte at 0x40809000 is in no global variable of the signature ...` など。定数の追跡は U14d と同じ（`lui`、`auipc`、既知の定数の `addi`/`add`、合流では一致する定数だけを残す）。`gp` は、署名に `in gp: int(N)` があれば定数 `N` から始める。句がなければ `gp` からのオフセットとして追い、それを番地にするアクセスを拒否する。
2. ループの中の定数の番地のロード（後ろ向きの分岐かジャンプとその行き先の間）を、窓に加えて大域についても拒否する。U14d のこの検査は、実装は窓に限らず定数の番地のロードすべてを見ていたが、文書は窓だけを書いていた。大域の読み出しも各ステップの後に任意の語になる（U15a）ので、大域を待つループはモデルで終わらないことがある。
3. 到達できる命令が `gp` を書けば拒否する（`Effect::writes_gp`、検査器の `[gp]` と同じ判定）。文は `the instruction at ... writes gp; gp is never written (interrupt handlers address global variables from it), in an assumed callee as in a checked function`。

健全性：発見法は拒否を増やすだけで、`proved_assuming` の定理（仮定 `hA` と結論）は変わらない。発見法は定理の一部ではなく、通った callee の契約が偽のこともある。1 と 2 が拒否する callee は、契約が偽になる形である。署名にないバイトに触れれば `Meets` は偽で（触れてよいのは借用の範囲、スタック、窓だけ）、`ro` の範囲へのストアも偽になる。大域を待つループは、モデルで終わらない実行があれば偽になる。偽の契約の下の `proved_assuming` は、真だが空虚である。3 は方針による拒否で、`gp` を書いても `Meets` は偽にならない（`Meets` が `gp` について言うのは戻るときだけ）。U15c の人間の決定（`gp` を書く命令はすべて拒否する）を、仮定する callee に広げた。

前と後（手元、`safe prove`）：

| 呼び出し | U15d の前 | U15d の後 |
| --- | --- | --- |
| `spi_flash_op_lock`、`--assume vTaskSuspendAll=`（`global uxSchedulerSuspended rw` を除いた `.ann`） | `proved_assuming`（12.5 秒）。callee は契約にない大域を書くので、結果は空虚 | `REJECTED [assume]`、終了コード 1。Lean は走らない |
| `spi_flash_op_lock`、`--assume vTaskSuspendAll=`（フィクスチャの `.ann`） | `proved_assuming` | `proved_assuming` |
| `MODEM_CLOCK_instance`、`--assume modem_clock_device_context=`（`in gp` と `global dev.1 rw`） | `proved_assuming` | `proved_assuming`（6.4 秒）。`gp` からの番地が数として署名の大域に入る |

### 大域の報告

`safe check` と `safe prove` の行、`--out` の行、台帳に、関数が読み書きする大域を出す。U14d の周辺レジスタのブロックの報告と同じ形で、何も判定せず、定理も述べない。

- `check.rs` の `Fn::globals`：署名の定数の範囲の借用を順に見て、生きた点のロードとストアごとに、事実からそのバイトが入ると言える借用を数える（ストアは `rw` の借用だけ）。名前は `global` の行のシンボル、数で書いた借用は範囲（`[0x40809024, 0x40809028)`）。問い合わせの数（`queries`）には数えない。callee のアクセスは callee の行に出て、呼び出し元の行には出ない。
- 出力の例：

  ```
  vTaskSuspendAll: checked (19 queries, 39393 µs; global reads uxSchedulerSuspended; global writes uxSchedulerSuspended)
  esp_app_format_init_elf_sha256.part.0: proved (global reads esp_app_desc; global writes app_elf_sha256_str; theorem RV32Prove.fn_esp_app_format_init_elf_sha256_part_0.proved; axioms propext, Classical.choice, Quot.sound; 3.1 s)
  rtc_clk_bbpll_disable: proved (global writes s_cur_pll_freq; peripheral reads PMU; peripheral writes PMU; theorem ...)
  psa_free_key_slot: checked (223 queries, 12486 µs; global reads [0x40808eb0, 0x40808f68); global writes [0x40808eb0, 0x40808f68))
  ```

- `--out` の行と台帳の項目に `"globals": {"reads": [...], "writes": [...]}`（`peripherals` の前）。台帳の `meaning` に、`globals` の意味と、`proved_assuming` の仮定が偽になる例「署名が名指さないメモリ（`global` の行のない大域など）に触れる」を足した。
- `Fn::instr` のドキュメントコメントが U14d で `io_blocks` の上に移っていたのを戻した。

### 計測（[`coverage.md`](coverage.md) の「U15 の後」）

`coverage.py` の模型を U15a〜c と U15d の発見法に合わせた。受理されうる関数は 146 から 181 になった（35 増。比べるため、U15 の前の模型にも下の `CTRL:back-tail` を足して数えた。足さなければ 158 から 195）。`GLOBAL` の阻害要因を持つ関数は 209 から 22（`GLOBAL:outside` 17、`GLOBAL:value` 5）、`GP:write` は 2。増えた 35 関数すべてに `.ann` を書き、34 を `proved` にした。残る `psa_free_key_slot` は `checked` で、Lean のカーネルの検査が 1200 秒で終わらなかった（下の表）。U15d で 8 関数をフィクスチャに置き、U15a の作業用の 11 を HEAD のチェッカーで証明し直した。

| 関数（`psa_free_key_slot` のほかは U15d でフィクスチャに置いたもの） | `.ann` | 時間 |
| --- | --- | --- |
| `mmu_hal_ctx_init` | `global s_ctx rw`、引数の 1 バイトの `borrow` | 12.1 秒（初回） |
| `spi_flash_brownout_need_reset` | 2 つの `global ... ro`、`join a0: int` | 1.8 秒 |
| `vTaskInternalSetTimeOutState` | 2 つの `global ... ro`、引数の 8 バイトの `borrow rw` | 1.8 秒 |
| `xTaskGetCurrentTaskHandleForCore` | `global pxCurrentTCBs ro`、`where n = 0`（`__assert_func` の呼び出しは死んだ点） | 1.8 秒 |
| `xTaskGetSchedulerState` | 2 つの `global ... ro`、`join a0: int` | 2.0 秒 |
| `intr_handler_get`、`intr_handler_set` | `global s_intr_handlers ro`／`rw`、`where 0 ≤ n ∧ n ≤ 31` | 2.0 秒、2.0 秒 |
| `esp_app_format_init_elf_sha256.part.0` | `in gp`、`global esp_app_desc ro`、`global app_elf_sha256_str rw`、ループの `inv` と `join` 2 つ | 3.1 秒 |
| `psa_free_key_slot` | 数の借用 `borrow 1082166960 ↦ bytes[184] rw`（`global_data` は同名のオブジェクトが 2 つ）、引数の 36 バイトの `borrow rw`、`join` 4 つ | `checked`（223 の問い合わせ）。`safe prove` は `NOT PROVED (timeout)`：1 回目は 3600 秒（Lean はほとんど入出力待ちの状態で、Time Machine のバックアップが動いていた。入出力が詰まっていたのは推定）、2 回目は 1200 秒（Lean が CPU を使い切っていた）。フィクスチャには置いていない |

公理はすべて `propext`、`Classical.choice`、`Quot.sound`。

### テスト

- `crates/nocompiler-typed/src/rv32/assume.rs` の単体テスト：`an_access_at_a_constant_address_needs_a_global_of_the_signature`、`a_loop_that_reads_a_global_is_refused`、`gp_is_the_constant_of_the_in_clause`、`a_write_to_gp_is_refused`（命令の符号は `llvm-mc` で確かめた）。
- `crates/nocompiler-typed/src/rv32/ann.rs`：`global` の行の展開が名前、番地、大きさを残すこと。
- `crates/nocompiler-typed/tests/rv32_check.rs`：`the_globals_a_function_reads_and_writes_are_reported`（`xTaskGetTickCount`、`vTaskSuspendAll`、`vPortYieldFromISR`、`modem_clock_device_context`、`instance`、`esp_flash_app_enable_os_functions`、数の借用、`spi_flash_op_lock` の集合の呼び出し元は何も出さないこと、`nc_sum` と拒否された関数も何も出さないこと）。
- `crates/nocompiler-cli/tests/rv32.rs`：`safe_prove_refuses_an_assumed_callee_it_cannot_screen` に、`global` の行を除いた `vTaskSuspendAll` を仮定する `spi_flash_op_lock` の `[assume]`（`check` と `prove`）を足した。`safe_prove_proves_functions_that_name_globals` は、関数ごとの報告、`--out` の `globals`、台帳の `globals` と `meaning` を確かめる。
- U15d で置いた 8 つのフィクスチャは CLI のテストに結びつけていない（CI の時間を増やさないため）。下のフィクスチャの全数の確認が通す。

### 検査（手元、macOS arm64）

- `cargo build --locked --release -p nocompiler-cli`：成功。
- Lean は変えていないので `lake build` は走らせていない。`grep -rnwE "sorry|admit|axiom|native_decide" lean scripts/rv32 --include='*.lean' --exclude-dir=.lake | wc -l` は 4 のまま。
- `cargo test --locked --release -p nocompiler-typed -p nocompiler-rel --no-fail-fast`：151 件成功、失敗 0、ignored 1。AArch64 の 12 件は、`ld.lld` と `qemu-aarch64-static` が手元にないので U15a からと同じく未実行と見なす。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32`：31 件成功。
- `tests/rv32/fixtures/` のすべての `.ann` を `safe prove` で確かめた：単独で 68 関数（U15d で 8 増）、閉じた集合で 21 が `proved`。`nc_sum_contradiction`（関数は `nc_sum`）は期待どおり `[sig]`。
- `python3 -I scripts/rv32/coverage.py`：自己検査が通る。
- `cargo fmt --all --check`、`cargo clippy --release --workspace --all-targets -- -D warnings`：問題なし。

### 設計案からの違い

- `GLOBAL:*` を「覆える」「区画の外」「値に依る」の 3 つに分けるとした。覆えるものは阻害要因にせず、残りを `GLOBAL:outside`、`GLOBAL:value` と、この ELF では 0 の `GLOBAL:ro-store`、`GLOBAL:misaligned` に分けた。`GLOBAL:value` は発見的な判定（添字付きの大域のアクセスが、メモリから読んだ値か呼び出しの戻り値を、添字か添字に使う引数と比べる分岐を含むループの中にある）で、5 関数を拾う。`esp_register_shutdown_handler`（読んだ値を引数 `h` と比べるが、`h` は添字ではなく、ループは定数 5 で抜ける）は拾わない。
- `coverage.py` の 2 つの修正は U15 の設計にない。(1) 番地の定数に数を足した値を添字付きの大域（`CONSTX`）にした。前は出所不明のポインタに落ち、4 関数を取りこぼしていた。(2) `CTRL:back-tail`（下の「残ること」）。
- 発見法の 2（ループ）は、実装を変えず文書を実装に合わせた。
- `gp` からの番地は、署名に `in gp` がなければ拒否する。検査器も同じアクセスを拒否する（`gp` の型は `gp0` で、番地が数にならない）。
- `psa_free_key_slot` は、同名の 2 つのオブジェクトのため `global` の行で書けず、数の借用で書いた。`global` の行は同名のシンボルを拒否する（U15a）。カーネルの検査が終わらなかったので、フィクスチャにしていない。

### 残ること

- `CTRL:back-tail`：前に置かれた共有の末尾へ後ろ向きに飛び込む関数（`-Os` が戻りの命令列を共有するとき）は、チェッカーが後ろ向きの辺をすべてループの辺と見なすので、どの `.ann` でも `[rank]` で拒否される。U15 で候補になると予測した `charge_pump_enable` と `s_update_cache_state` がこれで拒否された（`backward edge to offset 0x2e, which is not the head of a loop`。`s_update_cache_state` の行き先に `inv [k] ... decreases k + 1` と `join` を書くと `the measure k + 1 ... is not known to be non-negative` と、もう 1 つの後ろ向きの辺の `[rank]`）。どの `.ann` でも通らないことは、試した形と次の推論による：行き先から戻れない辺の元では、ループの `inv` の変数が束縛されておらず、パラメータは束縛し直せない（保護される変数）ので、測度が負でないことも下がることも示せない。180 関数が持ち、1 つ足すと 14 増える。規則（`Fn.edgeOk`）の変更で、信頼の根拠には触れない見込み。設計していない。
- `psa_free_key_slot` の `safe prove` が 1200 秒で終わらない。Rust は 12 ミリ秒で `checked` にする。どこが重いかは調べていない。推定：`mul a5, a5, a3` の `a3 = 0xba2e8ba3` は 44 での正確な割り算の逆数で、チェッカーがこれを線形式にすると、Presburger の証明書に 31 億ほどの係数が入り、`decide +kernel` で重くなる。
- 大域の値に依る関数（`GLOBAL:value` の 5、`fix_cache_generation_overflow` など）。
- 区画の外の番地（`GLOBAL:outside` の 17）。数の借用なら書けるが、名前のない番地を `.ann` にどう書くかは決めていない。
- 同名のオブジェクト（`global_data`、`TAG` など）を `global` の行で書く方法。今は数の借用で書く。

## U15 のまとめ

U15a〜d で、ESP-IDF のファームウェアの関数が大域変数に触れる形を、信頼の根拠を一度だけ変えて扱えるようにした。

### 証明されること

- `global SYM ro|rw` の行は、ELF のその名前のオブジェクトの番地と大きさの、定数の範囲の借用になる。定理（`Meets`）は、その範囲のバイトを共有の領域とし、各ステップの後に任意の値になりうるとする（`Perm.sh`、`Perm.Havoc`、U15a）。だから、ほかのタスク、割り込みハンドラ、DMA が大域にいつ書いても、関数は詰まらず、署名の範囲の外に触れず、終わる。読み出した値は何も制御できない値で、2 回の読み出しは違いうる（`Twice.twice_not_meets` が、この違いを使って一致を仮定した関数が署名を満たさないことを示す）。
- 大域を持つ callee は、呼び出し元がその大域を同じかより強いモードで持つとき呼べる（`Perm.Nest` の `sh`、`Reach.widen`、`VerifiedImg.call_widen`、U15b）。`--assume` の callee も同じ規則に従う。
- `gp` 相対の大域は、署名の `in gp: int(__global_pointer$)` が `gp` の値を前提にし、`gp` を書く命令をすべて拒否することで、番地が数になる（U15c）。
- 実機に合わせた機械の定理（`HwEnvStep`、`Exec.hwenv_*`、`VerifiedImg.hwenv`）が、周辺レジスタとほかの書き手のある機械について、`Meets` から安全、終了、戻りの状態を導く。

### 仮定

- 大域でない借用（引数で渡されたバッファなど）とスタックは、関数の実行中にほかの書き手が書かない（排他性。U15 の前と同じ）。
- `gp` が `__global_pointer$` であることは前提（`Sig.Pre`）で、ESP-IDF がそれを満たすことはソースと ELF を読んで確かめたことで、証明ではない（`call_start_cpu0`、`port.c`、`vectors.S`）。
- `global` の行の番地と大きさは Rust が ELF のシンボル表から読む。生成するモジュールの署名には数として出るので、読む人はその数を確かめる。
- `--assume` の callee の契約は確かめない。U15d の発見法は、見える形の偽の契約（署名にない大域、大域を待つループ、`gp` への書き込み）を拒否するだけである。
- 大域の報告（`global reads`、`global writes`）は Rust の報告で、定理ではない。定理が言うのは署名の範囲までである。

### 数

受理されうる関数は 146 から 181（`CTRL:back-tail` を数えない模型では 158 から 195）。増えた 35 のうち 34 が `proved`、1 つ（`psa_free_key_slot`）は `checked` でカーネルの検査が時間切れ。フィクスチャの全数の確認では、U15a の後に単独で 53 関数と閉じた集合 14、U15c の後に 60 と 21、U15d の後に 68 と 21。

### 開いている問い

- 大域の値についての不変条件（`fix_cache_generation_overflow` など 5 関数）。今の定理は大域の値を毎ステップ任意にするので、値で抜けるループの停止や、値で決まる添字の範囲は示せない。不変条件を入れるには、ほかの書き手がその不変条件を保つことの仮定が要る。
- 大域のフィールド（質問 8）。読み出したポインタ（+33）の前提で、大域のフィールドは各ステップで任意になるので、フィールドとして運べるのは排他性を仮定した大域だけになる。どの大域を排他的とみなすか（ロックで守られる、割り込みが書かない）の書き方が要る。
- 決定 6 (a) は `global` の行だけを制限する。数の借用は今も受け付けるので、区画の外の番地（ROM が使う SRAM の語など）は書けるが、それを許す方針かは決めていない。
- `tp` 相対のスレッド局所の変数（質問 6 の (a) で対象外）。
- 同名のオブジェクトを `global` の行で名指す方法（`TAG` など）。
