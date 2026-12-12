# U21 の設計案：周辺レジスタの残り

2026-12-08 時点。対象はブランチ `feat/rv32-esp32c61` の `6c4475f7`。これは設計案で、コードは変更していない。推奨案は RV32 の信頼の根拠（`RV32/Step.lean` の `ioDeny`）を変え、`docs/isa/trust.md` に仮定を 1 つ足す。定理が何を許すかが変わるので、実装は人間の決定の後に始める（`AGENTS.md` の「解釈、範囲の拡大、破壊的変更は、選択肢と推奨案を示して人間の決定を待つ」）。推奨の答えでは、窓（`ioWindow`）、`InstrOk` の形、共有の `Typed`、`.ann` の構文、`Machine` は変えない。

関数の数は `scripts/rv32/coverage.py`（`6c4475f7`、`--rom tests/rv32/fixtures/esp32c61_rev100_rom.elf --no-build`、既定の `--rules strict` と `--n1-branches all`）の模型と、それをモジュールとして読み込む作業用のスクリプト 2 つで数えた。1 つは阻害要因の理由（番地）をすべて残し、もう 1 つは模型の `IO_DENY` から語単位の穴を切り抜いて閉包を取り直す。スクリプトはコミットしていない。書き方は U20 までと同じで、模型の数は上限なので「模型」と書く。`target/release/nocompiler safe check` を作業用の `.ann` で走らせた結果は「測定（検査器）」、逆アセンブル（`llvm-objdump -d --mattr=+c,+m,+a,+zicsr`、LLVM 23.1.7）とソースから読んだことは「推定」、ELF とシンボル表から読んだことは「測定」と書く。`safe prove` は走らせていない。作業用の `.ann` はコミットしていない。

## 目的

人間は、U20 の次に広げる規則として「周辺レジスタの残り」を選んだ（`AGENTS.md` の 2026-12-08「U20 の後に広げる規則」）。[`coverage.md`](coverage.md) の「U20 の後」では、規則群「周辺レジスタ（全部）」と「`ioDeny` へのストア」の増分がどちらも 16 である（270 から 286、`--rom`）。U19 の後は 10 だったが、U20 で停止の呼び出しが阻害要因でなくなり、6 関数が加わった。

この文書は、模型の +16 が何から成るかを番地とレジスタの単位で調べ、拒否表（`ioDeny`）の基準（命令の取得、DMA、権限、割り込み、ウォッチドッグ、バスとメモリの監視。U18c からリセット）がレジスタの単位で当たるかを確かめ、選択肢、推奨案、作業単位、人間が決めることを示す。窓の外のアクセス（CLIC など）と、語でないアクセスも調べる。

## 要点

調べて分かったことのうち、設計の前提を変えるものを先に書く。

1. **+16 は模型で再現した。16 はすべて `ioDeny` へのストアで止まっている（模型）。** `PERIPH:store-deny` を外すと +15、`PERIPH:store-deny-modem` を外すと +1 で、`PERIPH:store-deny-gap` と、添字のあるロードとストア（`PERIPH:load`、`PERIPH:store`）は 0 である。U14 で拒否した「語でないアクセス」は、定数の番地では窓に 1 つもない（ファームウェアでも ROM でも。模型）。
2. **16 のうち 3 は、U21 と関係のない理由で検査器が拒否する（測定、検査器）。** 実際に届く上限は 13 である。
   - `spi_flash_encryption_hal_done` は `XTS_AES_STATE` を待つループを 2 つ持ち、検査器は `[rank]` で拒否する（`+0xe` と `+0x30`）。模型の `LOOP:poll` はこのループを見落とす。比べる定数 1 をループの頭より前の `li a3, 1` で置くので、模型の `polled()` はループの中に `a3` の定義を見つけられず、ポーリングと判定しない。模型の欠陥で、ほかの候補の数も同じ理由で多めに出ているかもしれない。この文書ではコードを直さない。
   - `mmu_hal_paddr_to_vaddr` はループの添字を `s0` に置く。`inv` と `join` は保存レジスタの型を書かせない（[`docs/typed/cli.md`](../typed/cli.md)、[`u17-rom-design.md`](u17-rom-design.md) の `__ultoa_invert` と同じ制約）ので、ループの頭で添字が任意の語になり、`[edge] ... i >= 0 does not follow` と `[rank]` で拒否される。
   - `mmu_hal_vaddr_to_paddr` は、`s0` を書き換えた後に `abort` の呼び出しへ後ろ向きに分岐する（`0x40805768` から `+0x24`）。検査器は `[edge] the edge to offset 0x24 would rebind s00, a parameter or an entry value` で拒否する。
3. **16 は 8 つのレジスタの群に分かれる（模型と逆アセンブル）。** 下の「拒否表に当たったレジスタ」の表のとおりである。基準に当たらないか、当たっても語単位で説明できるのは、CACHE の割り込みを消すレジスタ、XTS_AES の手動暗号化の 3 つのレジスタ、MMU の項の番号のレジスタである。INTPRI の CPU 間割り込みは割り込みの基準そのものに当たる。MSPI1 のサスペンドの設定、MMU の項の中身、APM の有効化は基準に当たり、I2C_ANA_MST の `ANA_CONF1` は U18c の方針（名前より詳しい説明のないレジスタは禁止のまま）で禁止のままになる。
4. **INTPRI `CPU_INTR_FROM_CPU_0` への書き込みは、戻らないことのあるハンドラを起こす（ソース）。** 1 を書くと単一のコアにソフトウェア割り込みが起こり、`esp_crosscore_isr` が走る。その中の `REASON_TWDT_ABORT` の経路は `task_wdt_timeout_abort` を呼び、戻らない。模型でも `esp_crosscore_isr` は `CALL:noreturn` を持つ。理由のビットは大域 `reason` にあり、各ステップの後に任意なので、署名でビット 4 を除けない。このファームウェアで `esp_crosscore_int_send` を呼ぶのは `esp_crosscore_int_send_yield`（`REASON_YIELD`）だけで、その呼び出し元は `vPortYield` だけである（測定、逆アセンブル）。許すには CSR-3 と同じ形の名前付きの仮定が要る。
5. **窓の外の周辺レジスタは CLIC だけで、増えるのは 1（模型）。** ファームウェアで窓の外の周辺の番地を基底にするのは、CLIC（`0x2080xxxx`）を読む `esp_intr_noniram_disable`、`clicintattr` を書き換える `esprv_int_set_vectored`、`clicintip` の語のビット 0 を立てる `esp_intr_alloc_info` の 3 つである（逆アセンブルで `lui` の即値が `0x208xx` のものと、2 ビット左に送る前の `0x820x` のものを探した。他の作り方の番地は見ていない）。ROM では `esprv_intc_int_{enable,disable,set_type,set_priority}` が CLIC に `sb` と `lbu` でアクセスする。模型では、どれも番地を値の流れで追えず `MEM:unknown-base` になる。CLIC へのアクセスを許すと増えるのは `esprv_int_set_vectored` だけである（`esp_intr_alloc_info` は `LOOP:list`、`CALLEE:cap` などでも止まる）。LP メモリと RTC メモリへのアクセスは見つからなかった（`GLOBAL:outside` は SRAM とフラッシュだけ）。
6. **今の TypedTests が、拒否の例に `0x600C816C`（CACHE の割り込みを消すレジスタ）を使っている（測定）。** `lean/TypedTests/RV32IoStore.lean` は、`esp_cache_err_clear_active_err` のストアが拒否されることを確かめる。この語を許すなら、拒否の例を別の語に替える。
7. **残りの周辺レジスタは別の規則の後ろにある（模型）。** 周辺レジスタ（全部）と `LOOP:poll` を一緒に外すと +25（キャッシュの凍結と解除、`rtc_clk_cpu_freq_*`）、`MEM:unknown-base` と一緒に外すと +30（I2C_ANA_MST の `I2C0/1_CTRL` を添字で書く `regi2c_ctrl_*` など）である。U21 の拒否表の変更だけでは届かない。

## 現状

| 層 | 今の扱い | 場所 |
| --- | --- | --- |
| 窓 | `ioWindow := ⟨0x60000000, 0xD0000⟩`（TRM v1.0 表 5.3-1） | `RV32/Step.lean` |
| 拒否表 | `ioDeny`、24 項。ブロックの基底から次の基底まで（`reg_base.h`）。U18c で MODEM_SYSCON と MODEM_LPCON を語単位にし、クロックのレジスタの 24 バイトだけを書けるようにした | `RV32/Step.lean`、`trust.md` の「The peripheral window」 |
| 命令の条件 | `InstrOk`：窓へのロードは幅 4 の `lw` だけ、ストアは幅 4 の `sw` で `ioWritable`（窓の中で `ioDeny` のどの項にも入らない）なバイトだけ | `RV32/Step.lean` |
| 値の変化 | 窓のバイトは各ステップの後に任意（`Perm.Havoc`）。`HwIoStep` | `RV32/Step.lean` |
| 検査器 | `Fn.ioLoadOk`（U14b）、`Fn.ioStoreOk`（U14c、`ioDeny.all` で項ごとに離れていることを示す） | `RV32/Check.lean` |
| Rust | `check::IO_BLOCKS`（66 ブロック、`denied` の旗）と `io_deny`。`rv32_lean.rs` が Lean の `ioDeny` と照合する。`rv32_check.rs` がブロックの数を数える | `crates/nocompiler-typed/src/rv32/check.rs` |
| 模型 | `read_io_deny()` が `Step.lean` から表を読み、項の数が 24 であることを `assert` する。`deny_of` がストアの阻害要因を決める | `scripts/rv32/coverage.py` |
| 仮定 | IO-1（窓へのアクセスは呼び出しの間に窓の外のメモリを変えない。DMA を始めず、命令の取り方を変えない）、IO-2（例外を起こさない）、IO-3（リセット、CPU の停止、スリープを起こさない）。書き込みが起こす割り込みは割り込みの仮定（ハンドラは sp より下と権限の外だけに書き、レジスタを戻す）が覆う | `trust.md` |

拒否表の基準は、U14 の質問 3 の (iii)（命令の取得と DMA のブロック、権限、割り込み、ウォッチドッグ、監視のブロック）と、U18c で足したリセットである。U18c は MODEM_SYSCON と MODEM_LPCON を、ESP-IDF のヘッダと `modem_clock` の使い方を根拠に、語単位で開けた前例である。

## 阻害要因の内訳

### `PERIPH:*` の内訳（ファームウェア、関数の数）

| 阻害要因 | いずれか | 中身（模型の理由と逆アセンブル） |
| --- | --- | --- |
| `PERIPH:store-deny` | 25 | `ioDeny` のブロックへの `sw`。MSPI0、MSPI1、CACHE、INTPRI、HP_APM、LP_APM、CPU_APM、BUS_MONITOR |
| `PERIPH:store-deny-modem` | 3 | I2C_ANA_MST（`regi2c_enable_block` の `+0x1C`、`rtc_clk_cpu_freq_set_config` の `+0x18`）、MODEM_SYSCON `+0x10` と MODEM_LPCON `+0x24`（`esp_system_reset_modules_on_exit`、モデムのリセット） |
| `PERIPH:store-deny-gap` | 0 | ファームウェアにはない。ROM の Wi-Fi の PHY の関数 120 個がここに書く |
| `PERIPH:load` | 8 | 添字のある `lw`：IO_MUX（`0x60090000` + 添字、`gpio_sleep_*` の 7 関数）と INTMTX（`system_early_init.isra.0`） |
| `PERIPH:store` | 8 | 同じ 8 関数の添字のある `sw` |

語でないアクセス（`sb`、`sh`、`lb[u]`、`lh[u]`）で定数の番地が窓に入るものは、ファームウェアにも ROM にもない（模型。ファームウェアの 10 と 9、ROM の 48 と 40 の `PERIPH:load`/`PERIPH:store` の理由はすべて「4-byte ... + index」）。

### 増える 16 関数（模型）

| 関数 | 書くレジスタ（`ioDeny` の中） | 検査器 | 他に要るもの |
| --- | --- | --- | --- |
| `esp_crosscore_int_send` | INTPRI `+0x90` `CPU_INTR_FROM_CPU_0` | 測定：`vPortEnterCritical`、`vPortExitCritical`、`vPortClearInterruptMaskFromISR` のフィクスチャの `.ann` と閉じた集合にし、`global reason rw` と `where c = 0`、`stack 48` の `.ann` で、拒否はこのストアだけ | 停止 `__assert_func` |
| `esp_crosscore_int_send_yield` | （上を末尾呼び出し） | 推定（`li a1, 1; j esp_crosscore_int_send` の 2 命令） | |
| `esp_cache_err_clear_active_err` | CACHE `+0x16C` `L1_CACHE_ACS_FAIL_INT_CLR` | 測定：拒否はこのストアだけ | |
| `panic_clear_active_interrupts` | （上を末尾呼び出し） | 推定（引数のフレームの `+0x88` を読み、25 なら末尾呼び出し） | 借用 |
| `spi_flash_encryption_hal_enable` | MSPI0 `+0x344` `XTS_DESTINATION`（HP_SYSTEM `0x60095000` は禁止でない） | 測定：拒否はこのストアだけ | |
| `spi_flash_encryption_hal_destroy` | MSPI0 `+0x354` `XTS_DESTROY` | 測定：拒否はこのストアだけ | |
| `spi_flash_encryption_hal_enable_pseudo_rounds` | MSPI0 `+0x38C` `XTS_PSEUDO_ROUND_CONF`（5 回） | 測定：拒否はこのストアだけ | |
| `spi_flash_encryption_hal_done` | MSPI0 `+0x350` `XTS_RELEASE` | 測定：`[rank]` が 2 つ（ポーリング）。**増えない** | ポーリングのループ |
| `mmu_hal_paddr_to_vaddr` | MSPI0 `+0x380` `MMU_ITEM_INDEX` | 測定：`s0` の添字のループで `[edge]` と `[rank]`。**増えない** | 保存レジスタのループ変数 |
| `mmu_hal_vaddr_to_paddr` | MSPI0 `+0x380` `MMU_ITEM_INDEX` | 測定：`abort` への後ろ向きの辺で `[edge] ... rebind s00`。**増えない** | 停止への後ろ向きの辺 |
| `mmu_hal_unmap_region` | MSPI0 `+0x380` と `+0x37C` `MMU_ITEM_CONTENT`（0 を書く） | 模型だけ | |
| `spi_flash_hal_setup_read_suspend` | MSPI1 `+0x9C` `FLASH_SUS_CTRL`、`+0xA0` `FLASH_SUS_CMD`、`+0xA4` `SUS_STATUS` | 模型だけ（引数の 2 つのポインタに借用が要る。借用なしの `.ann` では `[load]` と `[store]`） | 借用 |
| `spi_flash_hal_setup_auto_suspend_mode` | MSPI1 `+0x98`、`+0x9C`、`+0xA4`、`+0x0C` `CTRL1`、MSPI0 `+0x10` `CTRL2`、`+0x54` `FSM` | 模型だけ | 借用 |
| `spi_flash_hal_disable_auto_suspend_mode` | MSPI1 `+0x98` `FLASH_WAITI_CTRL`、`+0x9C` | 模型だけ | 借用 |
| `regi2c_enable_block` | I2C_ANA_MST `+0x1C` `ANA_CONF1` | 測定：`join` を 3 つ書いた `.ann` で、拒否はこのストアだけ | 停止 `abort` |
| `apm_hal_enable_ctrl_filter_all` | HP_APM、LP_APM、CPU_APM の `+0xC4` `FUNC_CTRL` | 測定：拒否はこの 3 つのストアだけ | |

レジスタの名前は ESP-IDF v6.1.1 の `spi_mem_c_reg.h`（MSPI0）、`spi1_mem_reg.h`（MSPI1）、`cache_reg.h`、`intpri_reg.h`、`hp_apm_reg.h`、`lp_apm_reg.h`、`cpu_apm_reg.h`、`modem/i2c_ana_mst_reg.h` から引いた。「拒否はこのストアだけ」は、`safe check` の出力の `REJECTED` の行が、すべて表のレジスタへの `[store]` だったことをいう。

### 残る 20 関数（`PERIPH:*` を持ち、外しても増えない。模型）

| 関数 | 止めるもの |
| --- | --- |
| `bootloader_flash_reset_chip`、`bootloader_flash_execute_command_common`、`s_do_mapping`、`spi_flash_encryption_hal_prepare`、`spi_flash_hal_device_config` | MSPI1 のコマンド（フラッシュのリセット、読み書き）、MMU の写像。ほかに `CALLEE:cap`、`FRAME:addr-escape`、`LOOP:poll`、`MEM:loaded-ptr-*` |
| `cache_hal_init` | CACHE `+0x4` `L1_CACHE_CTRL`。ROM の `Cache_Enable_Cache`（`PERIPH:store-deny` と `RULE:jal-link`） |
| `mmu_hal_map_region` | `MMU_ITEM_CONTENT`。ほかに `CALL:noreturn` と `PROFILE:illegal` |
| `esp_cache_err_int_init`、`__esp_sys_init_fn_esp_hw_debug_assist_init` | CACHE の割り込みの許可と追跡（`+0x168`、`+0x3D0`）、BUS_MONITOR `+0x8` `CORE_0_INTR_ENA`。callee の `esp_intr_{enable,disable}_source`（`CSR:mstatus`）、ROM の `esprv_intc_int_set_{type,priority}`（CLIC、`MEM:unknown-base`） |
| `esp_mspi_register_isr`、`mspi_isr_handler` | MSPI0 `+0xC0` `INT_ENA`、`+0xC4` `INT_CLR`。`esp_intr_alloc`、`esp_log`、ROM の `ets_printf`（`CALL:reg`） |
| `esp_crosscore_isr` | INTPRI `+0x90`（0 を書いて消す）。`CALL:noreturn` と `esp_backtrace_print` |
| `rtc_clk_cpu_freq_set_config` | I2C_ANA_MST `+0x18` `ANA_CONF0`（`BBPLL_STOP_FORCE_*`）。`LOOP:poll`、ROM の `ets_delay_us` |
| `esp_system_reset_modules_on_exit` | MODEM のリセット。ROM の `uart_tx_wait_idle` |
| `gpio_sleep_*`（7）、`system_early_init.isra.0` | 添字のある IO_MUX と INTMTX。`esp_log`（`CALL:reg`）など |

## 拒否表に当たったレジスタ

| レジスタ | 何をするか（出典） | 基準 | 許したときの危険 | 判断 |
| --- | --- | --- | --- | --- |
| INTPRI `+0x90` `CPU_INTR_FROM_CPU_0` | 1 で割り込みを起こし、0 で止める（TRM v1.0 レジスタ 10.63、`intpri_reg.h`）。ESP-IDF は `esp_crosscore_int_init` でこの源に `esp_crosscore_isr` を登録する（`crosscore_int.c`） | 割り込み | ハンドラは `REASON_YIELD` でタスクを切り替え、`REASON_TWDT_ABORT` で戻らない。理由は大域にある（要点 4） | 名前付きの仮定（IO-4）を足すなら許せる。別の質問にする |
| CACHE `+0x16C` `L1_CACHE_ACS_FAIL_INT_CLR` | ビット 4 に 1 を書くと `L1_CACHE_FAIL_INT` を消す（WT、`cache_reg.h`）。ヘッダが定めるのはビット 4 だけで、ESP-IDF は `0x1F` を書く（`esp_cache_err_clear_active_err` の `li a4, 0x1f`、`cache_ll_l1_clear_access_error_intr`） | 割り込み、命令の取得（ブロック） | 保留中の割り込みが消えるだけで、割り込みは起こらない。キャッシュの動作は変えない（ヘッダの説明から推定）。定めのないビット 0〜3 に 1 を書いても何も起こらないと推定した（WT の消去のレジスタで、唯一の欄が消去のビットだから） | 許す |
| MSPI0 `+0x344` `XTS_DESTINATION` | 手動暗号化の対象のメモリの種類。0 がフラッシュ（TRM レジスタ 24.3） | 命令の取得（ブロック） | 手動暗号化だけの設定。自動復号（命令の取得）には関わらない（TRM 24.3） | 許す |
| MSPI0 `+0x354` `XTS_DESTROY` | 1 で暗号化の結果を破棄する（TRM レジスタ 24.9、手順の 8） | 同上 | 内部の結果を消すだけ。メモリには書かない（TRM の手順） | 許す |
| MSPI0 `+0x38C` `XTS_PSEUDO_ROUND_CONF` | 偽の演算ラウンドの設定（TRM レジスタ 24.6）。TRM 24.6.2 は「The operations in the pseudo-round do not affect the original XTS-AES operation results」と書く | 同上 | 自動復号の結果も変わらない（TRM の文）。時間だけが変わる | 許す |
| MSPI0 `+0x350` `XTS_RELEASE` | 1 で暗号文を SPI1 に渡す（TRM 手順の 6） | 同上 | 次の SPI1 の書き込みで、暗号文がフラッシュに書かれる。SPI1 のコマンドは禁止のまま | 増える関数がない（`hal_done` はポーリング）ので開けない |
| MSPI0 `+0x380` `MMU_ITEM_INDEX` | 次に読み書きする MMU の項の番号（`spi_mem_c_reg.h`「MSPI-MMU item index」）。TRM に記述は見つからなかった | 命令の取得 | 番号だけでは写像は変わらない。別の文脈が「番号、中身」の順に書く途中に割り込むと、その中身の書き込みが別の項に行く（ESP-IDF のロックの外の話） | 増える関数がない（要点 2）ので今は開けない |
| MSPI0 `+0x37C` `MMU_ITEM_CONTENT` | MMU の項の中身（ヘッダ） | 命令の取得 | 写像を変える。フラッシュと外部 RAM の番地で読めるものが変わり、IO-1 が偽になる | 禁止のまま |
| MSPI1 `+0x98`〜`+0xA4`、`+0x0C`、MSPI0 `+0x10`、`+0x54` | フラッシュの消去と書き込みの自動サスペンド、待ちの設定（ヘッダの名前）。TRM に MSPI のレジスタの章はない | 命令の取得 | 設定を誤ると、消去中のフラッシュから命令を取りうる（推定）。IO-1 の根拠がない | 禁止のまま |
| HP_APM、LP_APM、CPU_APM `+0xC4` `FUNC_CTRL` | 経路ごとの権限検査の有効化（TRM 17.5、レジスタ 17.5、17.29、17.41） | 権限 | 有効にすると後のアクセスが例外になりうる。IO-2 が偽になる | 禁止のまま |
| I2C_ANA_MST `+0x1C` `ANA_CONF1` | ビット 23..0 が R/W、既定 `0x2D`、説明は「.」（`i2c_ana_mst_reg.h`）。ESP-IDF はアナログ I2C の子のブロックを選ぶ読み出しマスクとして、ビット 6〜10 のうち 1 つを 0、残りを 1 にして書く（`regi2c_impl.c`） | （モデムの範囲、U18c） | 子のブロックには BBPLL（CPU のクロック）がある。ヘッダはビット 6〜10 の使い方しか示さない。I2C_ANA_MST はモデムの電源の範囲で、IO-2 の根拠もヘッダだけ | U18c の方針で禁止のまま |

## ハードウェアの事実

| 事実 | 出典 | 確かめた範囲 |
| --- | --- | --- |
| `INTPRI_CPU_INTR_FROM_CPU_n_REG`（`+0x90 + 4n`）は 1 で割り込みを起こし、0 で止める | TRM v1.0 レジスタ 10.63（sha256 `98bea704...`）、`intpri_reg.h` | 読んだ。INTPRI の他のレジスタは `DATE`、`CLOCK_GATE`、`RND_ECO*` だけ（ヘッダ） |
| ESP-IDF の CPU 間割り込みは `FROM_CPU_0` を使い、ハンドラは `esp_crosscore_isr` | `crosscore_int_ll.h`、`crosscore_int.c`（v6.1.1） | 読んだ。`esp_intr_alloc` が許可する順は読んでいない |
| `esp_crosscore_isr` は割り込みを消し、理由を読んで 0 にし、`REASON_YIELD` で `portYIELD_FROM_ISR`、`REASON_PRINT_BACKTRACE` で `esp_backtrace_print`、`REASON_TWDT_ABORT` で `task_wdt_timeout_abort` を呼ぶ | `crosscore_int.c` | 読んだ |
| このファームウェアで `esp_crosscore_int_send` を呼ぶのは `esp_crosscore_int_send_yield` だけで、それを呼ぶのは `vPortYield` だけ | 逆アセンブル（`jal`、`j` の行き先） | 測定。レジスタ越しの呼び出しで届く経路は見ていない（`esp_crosscore_int_send` は `static` で、番地を取る命令は見つけていない） |
| XTS_AES のレジスタは MSPI0 の番地 `0x60002000〜0x60002FFF` を共有する | TRM 表 5.3-2 の注 1 | 読んだ |
| 手動暗号化の手順（宛先、物理番地、長さ、平文、開始、待ち、SPI1 への引き渡し、破棄） | TRM 24.4.5 | 読んだ |
| 偽のラウンドは XTS-AES の演算の結果を変えない | TRM 24.6.2 | 読んだ。自動復号にも偽のラウンドが入るかは書かれていない |
| MSPI の MMU のレジスタ（`MMU_ITEM_CONTENT`、`MMU_ITEM_INDEX`、`MMU_POWER_CTRL`） | `spi_mem_c_reg.h` | ヘッダだけ。TRM v1.0 の本文に `ITEM_INDEX` は見つからなかった |
| CACHE の `L1_CACHE_ACS_FAIL_INT_CLR` はビット 4 の WT | `cache_reg.h` | ヘッダだけ |
| APM の `FUNC_CTRL` は経路ごとの権限検査を有効にする（既定で有効） | TRM 17.5 | 読んだ |
| CLIC は `0x20800000〜0x2080FFFF`。`clicintip/ie/attr/ctl[i]` は 1 バイトのレジスタで、語と半語の境界のアクセスも不可分に行われる | TRM 2.8.2.6、表 2.7-2 | 読んだ |
| 窓の周辺レジスタが 1 バイトや 2 バイトのアクセスを受け付けるか | — | 分からない。TRM の本文に窓についての記述は見つからなかった（CLIC の記述だけ） |
| `I2C_ANA_MST_ANA_CONF0` のビット 2、3 は `BBPLL_STOP_FORCE_HIGH/LOW` | `i2c_ana_mst_reg.h` | ヘッダだけ |

ESP-IDF v6.1.1 のファイルは 2026-12-08 に `raw.githubusercontent.com/espressif/esp-idf/v6.1.1/` から `curl` で取得した（作業用のディレクトリ、コミットしていない）。

## 選択肢

### (a) 拒否表を語単位で開ける（U18c と同じ形、推奨の土台）

`ioDeny` の項を分け、対象が書く語だけを窓の書ける語にする。窓、`InstrOk`、`Fn.ioStoreOk`、`Perm.Havoc` の形は変わらない。定理が述べるのは今と同じ「`ioWritable` な語にだけ書く」で、その集合が広がる。開ける語の候補を群に分ける。

| 群 | 開ける語 | 増える（模型） | 増える（検査器で拒否がこの語だけ） | 基準 | 新しい仮定 |
| --- | --- | --- | --- | --- | --- |
| (a1) CACHE の割り込みを消す | `0x600C816C` | 2 | 1（＋末尾呼び出しの 1） | 割り込み（消すだけ） | なし（IO-1〜IO-3 の範囲） |
| (a2) XTS_AES の 3 語 | `0x60002344`、`0x60002354`、`0x6000238C` | 3 | 3 | 命令の取得（ブロック） | なし。IO-1 の根拠に TRM 24.6.2 を書く |
| (a3) CPU 間割り込み | `0x600C5090` | 2 | 1（＋末尾呼び出しの 1） | 割り込み | IO-4（下記） |
| (a4) MMU の項の番号 | `0x60002380` | 2 | 0 | 命令の取得 | 「番号と中身の組を書く文脈はロックを持つ」 |
| (a5) `XTS_RELEASE` | `0x60002350` | 1 | 0 | 命令の取得 | なし |
| (a6) `ANA_CONF1` | `0x600AF81C` | 1 | 1 | U18c の方針 | IO-2 の根拠はヘッダだけ |
| (a7) 基準に当たるもの | `MMU_ITEM_CONTENT`、MSPI1 のサスペンド、APM の `FUNC_CTRL` | 5 | 1（APM） | 命令の取得、権限 | IO-1、IO-2 が偽になりうる |

推奨の (a1)＋(a2)＋(a3) で `ioDeny` は次のようになる（24 項から 29 項。MSPI0 が 4 項、INTPRI と CACHE が 2 項ずつになる）。名前は U18c と同じく、各範囲の最初のレジスタで付ける。

```lean
  [ ⟨0x60002000, 0x344⟩     -- MSPI0
  , ⟨0x60002348, 0xC⟩       -- MSPI0_XTS_PHYSICAL_ADDRESS   (+0x348..+0x353: PHYSICAL_ADDRESS, TRIGGER, RELEASE)
  , ⟨0x60002358, 0x34⟩      -- MSPI0_XTS_STATE              (+0x358..+0x38B: STATE, DATE, MMU_ITEM_CONTENT, MMU_ITEM_INDEX, MMU_POWER_CTRL, DPA_CTRL)
  , ⟨0x60002390, 0xC70⟩     -- MSPI0_REGISTERRND_ECO_HIGH   (+0x390..+0xFFF; +0x3F0 is the first named register)
  , ⟨0x60003000, 0x1000⟩    -- MSPI1
  ...
  , ⟨0x600C5000, 0x90⟩      -- INTPRI
  , ⟨0x600C5094, 0x2F6C⟩    -- INTPRI_CPU_INTR_FROM_CPU_1
  , ⟨0x600C8000, 0x16C⟩     -- CACHE
  , ⟨0x600C8170, 0x7E90⟩ ]  -- CACHE_L1_CACHE_ACS_FAIL_INT_RAW
```

`+0x390` から `+0x3EF` には名前のあるレジスタがない（`spi_mem_c_reg.h`）。その範囲を名指す名前は実装のときに決める。(a3) を採らないなら INTPRI の項は 1 つのまま（28 項）である。

変えるもの：`RV32/Step.lean` の `ioDeny` とその説明、Rust の `IO_BLOCKS`（`denied` が `false` の語を足す。`rv32_lean.rs` の照合と `rv32_check.rs` のブロックの数）、`coverage.py` の `assert len(blocks) == 24`、`trust.md` の表、`TypedTests/RV32IoStore.lean` の拒否の例（`0x600C816C` を禁止のままの語、たとえば `0x600C8004` `L1_CACHE_CTRL` に替える）。共有の `Typed`、`Check.lean` の規則、健全性の証明の形は変えない（`ioStoreOk` は `ioDeny.all` で項ごとに調べ、健全性の証明は表の中身に依らないと推定した。証明は読み直していない）。

定理の意味：`proved` の関数は、開けた語に任意の値を書くことがある。窓は各ステップの後に任意なので、書いた値は読み返されない。定理は、その書き込みがメモリ、命令の取り方、権限、実行の流れに何をするかを述べない。それは IO-1〜IO-3（と (a3) の IO-4）の仮定である。

**IO-4（(a3) で足す仮定）。** 関数が `CPU_INTR_FROM_CPU_0` に 1 を書いて起こす割り込みのハンドラは戻る。ESP-IDF の `esp_crosscore_isr` は、大域 `reason` に `REASON_TWDT_ABORT` があるとき戻らない。このファームウェアでそのビットを立てる経路は見つかっていない（要点 4。`REASON_PRINT_BACKTRACE` も同じ）。`REASON_YIELD` のハンドラはタスクを切り替え、他のタスクが走った後に戻る。そのとき他のタスクと割り込みハンドラがするのは、今の割り込みの仮定（sp より下と権限の外への書き込み、大域は任意、レジスタは戻る）と、借用の排他性の仮定（「No other FreeRTOS task ... writes ... the function's buffers」）が覆う範囲である。CSR-3（閾値を下げても、ハンドラを登録して許可した線だけが入る）と同じ形の、プログラム全体についての仮定で、定理の外にある。

空虚にならないか：`ioDeny` の項を分けても `Sig.Pre` と `pre_sat` は変わらない（`Sig.Pre` は借用とスタックが窓と交わらないことだけを求める）。開けた語は窓の中にあり、借用にはならない。

### (b) 窓への語でないアクセスを許す

`InstrOk` のロードとストアの `op.width = 4` を外すか、幅 1 と 2 を足す。

- 増える関数：0（模型）。定数の番地で窓に語でないアクセスをする関数は、ファームウェアにも ROM にもない。
- ハードウェア：窓の周辺レジスタが 1 バイトや 2 バイトのアクセスを受け付けるか、受け付けるときに隣のバイトを読み書きし直すか（読んで変えて書く）は、TRM v1.0 の本文に見つからなかった（分からない）。CLIC は 1 バイトのレジスタで、語と半語のアクセスも不可分だと TRM が書くが、CLIC は窓の外である。
- 信頼の根拠：`InstrOk` と `Fn.ioLoadOk`/`ioStoreOk` の変更、IO-2 に幅の仮定を足す。
- 増える関数がないので、採る理由がない。

### (c) 窓の外に新しい窓を足す（CLIC）

`ioWindow` の横に CLIC の窓 `⟨0x20800000, 0x10000⟩` と専用の拒否表を足し、1 バイトのアクセスも許す。

- 増える関数：1（模型、`esprv_int_set_vectored`）。他の CLIC の利用者は、`CSR:mstatus` への書き込み（`esp_intr_noniram_disable`）、`RULE:jal-link`（ROM の `esprv_intc_int_{enable,disable}` は `__riscv_save_3` を `jal t0` で呼ぶ）、callee の連鎖（`esp_cache_err_int_init`）で止まり、CLIC だけを開けても増えない。
- 危険：`esprv_int_set_vectored` は `0x20801040 + 4n` の語を読んで、ビット 16（`clicintattr` の `shv`、ベクタ割り込みかどうか）を変えて書き戻す。割り込みが起きたときに CPU がどこへ飛ぶかを変える。同じ書き戻しで `clicintip`（保留のビット）も書き戻すので、読んでから書くまでに来た割り込みを消しうる。番号は引数で、添字のあるアクセスの規則も要る。`clicintie` の書き込み（ROM の `enable`）は割り込みの線を許可し、CSR-3 の「許可した線だけ」を変える。
- 信頼の根拠：窓の定義、拒否表、`InstrOk`、`Perm.Havoc`、`Sig.Pre`（借用とスタックが CLIC と交わらない）、`HwIoStep` のすべてに CLIC を足す。U14a と同じ量の変更になる。
- 1 関数のために、割り込みの経路を変える書き込みを許すことになる。採らない。

### (d) 拒否を続ける

信頼の根拠は変わらず、増えるのは 0。開けない群について、拒否の理由（上の表）を `trust.md` と `coverage.md` に記録する。

### 比較

| 選択肢 | 信頼の根拠の変更 | 新しい仮定 | 増える（模型） | 増える（検査器で確かめた上限） |
| --- | --- | --- | --- | --- |
| (a1)＋(a2) | `ioDeny` を 24 項から 28 項に | なし | 5 | 4（＋末尾呼び出しの 1） |
| (a1)＋(a2)＋(a3)（推奨） | 29 項に | IO-4 | 7 | 5（＋末尾呼び出しの 2） |
| (a) のすべて | 項を大きく分ける | IO-1、IO-2 が偽になりうる | 16 | 13 以下（16 から、検査器が別の理由で拒否すると測った 3 を引いた数） |
| (b) | `InstrOk` の幅 | IO-2 に幅 | 0 | 0 |
| (c) | 新しい窓一式 | CLIC の拒否表 | 1 | 未確認 |
| (d) | なし | なし | 0 | 0 |

## 推奨

(a1)、(a2)、(a3) を採る。(a4)〜(a7)、(b)、(c) は採らない。

- (a1) と (a2) は、割り込みを消すレジスタと、TRM が手順と効果を書く手動暗号化のレジスタで、メモリ、命令の取り方、権限を変えない。(a1) も ESP-IDF がヘッダに定めのないビット（0〜3）に 1 を書く点で (a6) と似るが、(a1) は唯一の欄が消去のビットである WT のレジスタで、(a6) は BBPLL を子に持つマスタの 24 ビットの R/W の設定の欄である。U18c の方針（名前より詳しい説明のないレジスタは禁止）を (a1) に当てはめないのはこの違いによる。XTS の 3 語のうち `XTS_PSEUDO_ROUND_CONF` は、自動復号の経路と演算器を共有する可能性があるが、TRM 24.6.2 が結果を変えないと書く。新しい仮定は要らない。
- (a3) は割り込みの基準そのものに当たるが、起こす割り込みは ESP-IDF が登録したハンドラのもので、このファームウェアで渡る理由は `REASON_YIELD` だけである。CSR-3 と同じ形の仮定 IO-4 を書けば許せる。ただし仮定はプログラム全体についてで、定理の外にある。人間が別に決められるよう、質問を分ける（質問 2）。
- (a4) と (a5) は、今は増える関数がない（検査器で測定）。基準に当たる可能性の残るブロックを、利益なしに開けない。保存レジスタのループ変数と停止への後ろ向きの辺が解けたら、もう一度判断する。
- (a6) は U18c の方針（名前より詳しい説明のないレジスタは禁止のまま）に従って開けない。ビット 6〜10 以外の意味が分からず、子のブロックに BBPLL がある。
- (a7) は基準に当たる。`MMU_ITEM_CONTENT` は写像を変え（IO-1）、APM の有効化は後のアクセスを例外にしうる（IO-2）。MSPI1 のサスペンドの設定はフラッシュから命令を取る経路に関わる。
- `coverage.py` の 2 つの欠陥（ループの外で置いた定数との比較を `LOOP:poll` と判定しない、保存レジスタのループ変数を阻害要因にしない）は、U21 の計測の単位で直す（質問 6）。直すと、ほかの規則の増分も変わりうる。

## 作業単位

各単位は CI を通してから次へ進む。

### U21a：信頼の根拠（`ioDeny` の分割）

- `RV32/Step.lean` の `ioDeny` を上の 29 項にし（(a3) を採らなければ 28 項）、説明に開けた語と根拠を書く。
- Rust の `IO_BLOCKS` に、開けた語を `denied = false` のブロックとして足し、照合（`rv32_lean.rs`）とブロックの数（`rv32_check.rs`）を合わせる。
- `TypedTests/RV32IoStore.lean` の拒否の例を、禁止のままの語（`0x600C8004` など）の実際のバイトか手書きのストアに替える。「各項の最初と最後の語は拒否される」の `example` は、項が増えても同じ形で通るはずである。
- `coverage.py` の `assert len(blocks) == 24` を新しい数にする。
- `trust.md` の「The peripheral window」の表に、開けた語、出典、基準に当たらない理由を足す。(a3) を採るなら IO-4 を足す。
- 確かめること：`lake build`、`grep` による `sorry` などの混入の確認、`cargo test` の `rv32_lean` と `rv32_check`、既存のフィクスチャの `safe prove` がすべて今と同じ結果になること。

### U21b：CACHE と XTS_AES の関数

- 対象（検査器で拒否がこの語だけと測定）：`esp_cache_err_clear_active_err`、`spi_flash_encryption_hal_enable`、`spi_flash_encryption_hal_destroy`、`spi_flash_encryption_hal_enable_pseudo_rounds`。推定で届くもの：`panic_clear_active_interrupts`（引数のフレームの借用、`esp_cache_err_clear_active_err` への末尾呼び出し）。
- `.ann` をフィクスチャに足し、`safe_prove_proves_firmware_functions` に入れる。
- 確かめること：5 関数が `proved`（`safe prove`、公理の監査）。`spi_flash_encryption_hal_done` が `[rank]` のままであること（ポーリング）。

### U21c：CPU 間割り込み（(a3) を採ったとき）

- 対象：`esp_crosscore_int_send`（`vPortEnterCritical`、`vPortExitCritical`、`vPortClearInterruptMaskFromISR` と閉じた集合、`global reason rw`、停止 `__assert_func`）、`esp_crosscore_int_send_yield`（末尾呼び出し）。結果は `proved_may_stop` の見込み。
- 確かめること：2 関数が `proved_may_stop`。`esp_crosscore_isr` が `[store]` でなく `[call]`（`CALL:noreturn`）で拒否されたままであること。

### U21d：模型と文書

- `coverage.py` に、開けた語を反映した「U21 の後」の数を出させ、`coverage.md` に「U21 の後」の節を足す。
- 質問 6 で (a) を採ったら、模型の 2 つの欠陥を直し、直す前後の差を記録する。
- 確かめること：自己検査が通る（`--rom` の有無とも）。増えた関数が U21b、U21c で `proved` にした集合と一致する。

## 人間が決めること

1. 開ける語（CACHE と XTS_AES）
   - (a) CACHE `+0x16C` と、MSPI0 の `XTS_DESTINATION`（`+0x344`）、`XTS_DESTROY`（`+0x354`）、`XTS_PSEUDO_ROUND_CONF`（`+0x38C`）を開ける（推奨。新しい仮定なし。検査器で確かめた増分 4、末尾呼び出しを含めて 5）。CACHE の語には、ESP-IDF がヘッダに定めのないビット 0〜3 も 1 にして書く。WT の消去のレジスタなので何も起こらないと推定したうえでの推奨である
   - (b) CACHE だけ（XTS_AES は暗号の鍵を扱うブロックなので開けない）
   - (c) 開けない
2. CPU 間割り込み（INTPRI `+0x90`）
   - (a) 開け、IO-4（関数が起こす CPU 間割り込みのハンドラは戻る）を `trust.md` に書く（推奨。増分 2、`proved_may_stop`）
   - (b) 開けない（割り込みの基準を例外なく守る）
3. 増える関数のない語（`MMU_ITEM_INDEX`、`XTS_RELEASE`）
   - (a) 今は開けない。保存レジスタのループ変数、停止への後ろ向きの辺、ポーリングが解けたときに改めて判断する（推奨）
   - (b) 今開ける（実装の手間は同じで、後で関数が増える）
4. I2C_ANA_MST `ANA_CONF1`（`+0x1C`）
   - (a) U18c の方針どおり禁止のまま（推奨）
   - (b) ESP-IDF の `regi2c_impl.c` の使い方を根拠に開ける（増分 1、`regi2c_enable_block`）。IO-2 の根拠がヘッダだけであることを書く
5. 窓の外（CLIC）と語でないアクセス
   - (a) どちらも採らない。CLIC は割り込みの経路を変える書き込みで、増分 1。語でないアクセスは増分 0（推奨）
   - (b) CLIC の窓を足す（U14a と同じ量の変更）
6. 模型の欠陥（`LOOP:poll` の見落とし、保存レジスタのループ変数）
   - (a) U21d で直し、直す前後の候補の数を `coverage.md` に記録する（推奨。検査器は変えない）
   - (b) 記録だけにする

## 分からないこと

- XTS_AES の偽のラウンドが自動復号（命令の取得）にも入るか。TRM 24.6.2 は結果を変えないと書くので、入っても命令は変わらないと読んだ。手動暗号化の演算が自動復号を待たせるかも分からない（待たせても時間だけである）。
- CACHE `+0x16C` の定めのないビット 0〜3 に 1 を書いたときに何が起こるか。ヘッダはビット 4 だけを定め、TRM にキャッシュのレジスタの記述は見つからなかった。
- `MMU_ITEM_INDEX` の書き込みに副作用があるか。TRM に記述がなく、ヘッダは「MSPI-MMU item index」とだけ書く。
- 窓の周辺レジスタへの 1 バイトと 2 バイトのアクセスの挙動。
- `esp_intr_alloc` が `FROM_CPU_0` の線を許可するのが、ハンドラを登録した後か。IO-4 は CSR-3 と同じく読んでいない。
- CLIC の番地をほかの作り方（`lui` の即値が `0x208xx` でも `0x820x` でもないもの）で作る関数があるか。
- `esp_crosscore_int_send` に別の経路（関数ポインタ）で届くか。`static` で、番地を取る命令は見つけていないが、すべての `auipc`/`addi` の組を調べたわけではない。
- `spi_flash_hal_*suspend*` の 3 関数が、借用を書いた `.ann` で検査を通るか。借用なしの `.ann` しか試していない。
- 模型の 2 つの欠陥で、ほかの規則の増分がどれだけ多めに出ているか。
- `lui 0x5c000`、`0x70000`、`0x20000` などの定数は、模型がこれらを基底にするアクセスを報告しないので、マスクの定数と推定した。逆アセンブルでは一部だけを見た。

## 出典

- ESP32-C61 TRM v1.0（PDF の sha256 `98bea704a3913c6bc47519a9fa5ad65ec6026fdccdd19943733bca761e96fec4`）：表 5.3-2 とその注、2.8.2.6 と表 2.7-2（CLIC）、レジスタ 10.63（INTPRI）、17.5 とレジスタ 17.5、17.29、17.41（APM）、24.3、24.4.5、24.6.2、レジスタ 24.2〜24.10（XTS_AES）。
- ESP-IDF v6.1.1：`components/soc/esp32c61/register/soc/{reg_base,spi_mem_c_reg,spi1_mem_reg,cache_reg,intpri_reg,hp_apm_reg,lp_apm_reg,cpu_apm_reg,clic_reg,bus_monitor_reg}.h`、`components/soc/esp32c61/include/modem/i2c_ana_mst_reg.h`、`components/hal/esp32c61/include/hal/{crosscore_int_ll,mmu_ll,cache_ll}.h`、`components/esp_hal_mspi/esp32c61/include/hal/{spi_flash_encrypted_ll,spimem_flash_ll}.h`、`components/esp_hal_mspi/spi_flash_encrypt_hal_iram.c`、`components/esp_hal_regi2c/esp32c61/{regi2c_impl.c,include/hal/regi2c_ctrl_ll.h}`、`components/esp_system/crosscore_int.c`、`components/esp_system/port/soc/esp32c61/cache_err_int.c`。
- フィクスチャ：`tests/rv32/fixtures/esp32c61.elf`、`esp32c61_rev100_rom.elf`、既存の `.ann`（`vPortEnterCritical`、`vPortExitCritical`、`vPortClearInterruptMaskFromISR`、`mmu_hal_pages_to_bytes`、`mmu_ll_check_valid_paddr_region.isra.0`）。
- [`u14-periph-design.md`](u14-periph-design.md)、[`u18-loaded-ptr-design.md`](u18-loaded-ptr-design.md) の U18c、[`u19-zicsr-design.md`](u19-zicsr-design.md) の CSR-3、[`coverage.md`](coverage.md) の「U20 の後」、`docs/isa/trust.md` の「The peripheral window」。

## U21a の完了

2026-12-08。人間の決定（`AGENTS.md` の「U21 の方式」）に従い、推奨案の (a1)、(a2)、(a3) を入れた。信頼の根拠で変えたのは `RV32/Step.lean` の `ioDeny` の表とそのコメント、`docs/isa/trust.md` の表と仮定 IO-4 だけである。補題（`ioDeny_fits`、`iostore_sound`）は表の要素ごとに働くので、証明は変えていない。CI は走らせていない（push していない）。

### `ioDeny`（24 から 29 の要素）

```diff
-  [ ⟨0x60002000, 0x1000⟩    -- MSPI0
+  [ ⟨0x60002000, 0x344⟩     -- MSPI0
+  , ⟨0x60002348, 0xC⟩       -- MSPI0_XTS_PHYSICAL_ADDRESS
+  , ⟨0x60002358, 0x34⟩      -- MSPI0_XTS_STATE
+  , ⟨0x60002390, 0xC70⟩     -- MSPI0_REGISTERRND_ECO_HIGH
   ...
-  , ⟨0x600C5000, 0x3000⟩    -- INTPRI
-  , ⟨0x600C8000, 0x8000⟩ ]  -- CACHE
+  , ⟨0x600C5000, 0x90⟩      -- INTPRI
+  , ⟨0x600C5094, 0x2F6C⟩    -- INTPRI_CPU_INTR_FROM_CPU_1
+  , ⟨0x600C8000, 0x16C⟩     -- CACHE
+  , ⟨0x600C8170, 0x7E90⟩ ]  -- CACHE_L1_CACHE_ACS_FAIL_INT_RAW
```

書けるようになったのは MSPI0 の +0x344（XTS_DESTINATION）、+0x354（XTS_DESTROY）、+0x38C（XTS_PSEUDO_ROUND_CONF）、INTPRI の +0x90（CPU_INTR_FROM_CPU_0）、CACHE の +0x16C（L1_CACHE_ACS_FAIL_INT_CLR）の 5 語、20 バイトである。範囲の名前は各範囲の最初のレジスタで付けた。設計案が「実装のときに決める」とした MSPI0 の +0x390〜+0x3EF にはレジスタがないので、最後の MSPI0 の範囲は設計案の下書きどおり、その後の最初のレジスタ REGISTERRND_ECO_HIGH（+0x3F0）で名付けた。

### Rust と道具

- `check::IO_BLOCKS`：66 から 76 の区画。開けた 5 語を `denied = false` の区画にし、前後を上の名前で切った。`io_deny()` は 29 の要素を返し、`lean_io_deny_is_the_rust_table` が Lean と `rfl` で一致を確かめる。単体テストは、MSPI0 で 12 バイト、INTPRI で 4 バイト、CACHE で 4 バイトが書けることを確かめる。
- 出力の名前：窓を読む関数の報告は区画の名前を使うので、CACHE の +0x170 以降を読む `esp_cache_err_has_active_err`、`esp_cache_err_get_panic_info`（と `panic_soc_check_pseudo_cause` の callee）は `peripheral reads CACHE_L1_CACHE_ACS_FAIL_INT_RAW`、MSPI0 の +0x358〜+0x38B を読む `mmu_hal_pages_to_bytes`、`mmu_ll_check_valid_paddr_region.isra.0` は `peripheral reads MSPI0_XTS_STATE` になった（U18c の MODEM と同じ扱い）。
- `coverage.py`：表の要素数の確認を 29 にし、自己検査の `PERIPH:store-deny` の例を `esp_cache_err_clear_active_err` から `apm_hal_enable_ctrl_filter_all`（HP_APM、LP_APM、CPU_APM の FUNC_CTRL）に替えた。候補（`candidate now`）は `--rom` なしで 260 から 267、`--rom` で 270 から 277（U20 の後の数は [`coverage.md`](coverage.md)）。増えた 7 は設計案の模型の数と同じ。自己検査は `--rom` の有無とも通った。模型の欠陥の修正（質問 6）は U21d に残した。

### テスト

- `lean/TypedTests/RV32IoStore.lean`：`esp_cache_err_clear_active_err` の実際のバイトが安全性のみの署名を満たすこと（`clear_meets`、公理は標準の 3 つ）。拒否の例は同じバイトの `sw a4, 364(a5)` を `sw a4, 4(a5)`（`0x600C8004`、L1_CACHE_CTRL）に替えたもの。禁止の範囲の並びのすぐ外の語に開けた 5 語を足し、その隣のレジスタ（XTS_LINESIZE、PHYSICAL_ADDRESS、TRIGGER、RELEASE、STATE、MMU_ITEM_CONTENT、MMU_ITEM_INDEX、DPA_CTRL、+0x390、INTPRI の +0x8C と FROM_CPU_1、L1_CACHE_CTRL、ACS_FAIL_INT_ENA と _RAW）が拒否されることを足した。
- `crates/nocompiler-typed/tests/io/mod.rs`：`ios_cache` は `0x600c8004` に書く（拒否）、元のバイトは `ios_cache_clr`（受理）。`ios_param` の範囲を開けた各語にした変種（受理、`STORE_OPENED`）と、XTS_PHYSICAL_ADDRESS〜RELEASE、FROM_CPU_1、ACS_FAIL_INT_ENA に届く変種（拒否）。`rv32_check.rs` と `rv32_lean.rs` の両方で走る。
- CACHE の語を拒否の例に使っていたテスト（`rv32_check.rs` のファームウェアの拒否、CLI の `safe_check_and_prove_refuse_a_store_to_a_denied_block`、`--assume` の発見法の CLI テストと単体テスト）は、`apm_hal_enable_ctrl_filter_all`（HP_APM +0xc4）か `0x600c8004` に替えた。

### 同じであることの確認

U20c の一括証明の 181 の集合について、`safe check --export-lean` の出力を U21a の前（`87416a45` のバイナリ）と後で比べた。Lean のモジュール 178 個はすべてバイト単位で同じ。`checked` の行で違うのは、窓に書く関数の問い合わせの数（ストア 1 つにつき、増えた 5 要素の 2 回ずつで 10 増える）と、上の 5 関数の報告の名前だけである。

## U21b の完了

2026-12-08。`.ann` を 5 つ `tests/rv32/fixtures/` に置いた。

| 関数 | 書く語 | `safe prove`（手元） |
| --- | --- | --- |
| `esp_cache_err_clear_active_err` | CACHE +0x16C | `proved`、11.9 秒 |
| `panic_clear_active_interrupts` | （上への末尾呼び出し。`borrow p ↦ bytes[140] ro`、`4 ∣ p`） | `proved`（上と閉じた集合）、4.3 秒 |
| `spi_flash_encryption_hal_enable` | HP_SYSTEM と MSPI0 +0x344 | `proved`、2.3 秒 |
| `spi_flash_encryption_hal_destroy` | MSPI0 +0x354 | `proved`、1.9 秒 |
| `spi_flash_encryption_hal_enable_pseudo_rounds` | MSPI0 +0x38C（5 回） | `proved`、5.7 秒 |

時間は `safe prove` が出力する Lean の検査の時間（測定、1 回ずつ）。5 関数を 1 回の実行にすると 18.4 秒だった。`esp_cache_err_clear_active_err` の 11.9 秒は単独の 1 回だけの値で、2 関数の集合では 4.3 秒なので、Lean のライブラリを読む時間の揺れと推定する。`panic_clear_active_interrupts` は単独では末尾呼び出しの `[call]` で拒否される（測定）。

`spi_flash_encryption_hal_done` は拒否のまま（測定）：ポーリングの 2 つのループで `[rank]`（+0xe と +0x30）、禁止のままの XTS_RELEASE（+0x350）へのストアで `[store]`（+0x22、`MSPI0_XTS_PHYSICAL_ADDRESS [0x60002348, 0x60002354)` を名指す）。

テスト：`safe_prove_proves_the_functions_of_the_opened_words` が 5 関数を 1 回の Lean の実行で `proved` にし、各行の報告の名前を確かめ、Lean を使わずに `spi_flash_encryption_hal_done` の拒否を確かめる。`coverage.py` の `FIXTURE_PROVED` に 5 関数を足した。

## U21c の完了

2026-12-08。`.ann` を 2 つ置いた。`esp_crosscore_int_send` は `in a0: int(c), a1: int(m)`、`where c = 0`、`global reason rw` と臨界区間の 2 つの大域、`stack 48`（自分の 32 と `vPortExitCritical` の 16）。`esp_crosscore_int_send_yield` は同じ署名から `m` を除いたもの（`li a1, 1` の後の末尾呼び出し）。フィクスチャの `vPortEnterCritical`、`vPortExitCritical`、`vPortClearInterruptMaskFromISR` と閉じた集合にし、`safe prove` で 2 関数とも `proved_may_stop`（`__assert_func`）になった（19.1 秒、測定）。自分の `__assert_func` の呼び出しは `c = 0` で到達不能で、停止は `vPortExitCritical` のもの（U20c）である。

`esp_crosscore_isr` は、臨界区間の 3 関数と閉じた集合にしても `vPortYieldFromISR` への `[call]` で拒否され、`[store]` は出ない（測定、検査器）。模型でも阻害要因は `CALL:noreturn`（`task_wdt_timeout_abort`）と `CALLEE:blocked` で、`PERIPH:store-deny` はなくなった。ただし U21a の前のバイナリも同じ `.ann` で `[call]` だけを出すので、検査器の出力でストアの扱いが変わったことは示せていない。

テスト：同じテストに 2 回目の Lean の実行として加えた。10 関数を 1 回の実行にすると 61.2 秒、2 つの集合では 18.4 秒と 19.1 秒だった（手元、各 1 回）ので、2 回に分けた。Lean を使わずに `esp_crosscore_isr` の拒否も確かめる。`coverage.py` の `FIXTURE_PROVED_STOP` に 2 関数を足した。

### 設計案と指示からの違い

- `coverage.py` を U21a〜U21c でも変えた（要素数の確認、自己検査の例、証明した関数の表）。自己検査が U21a の時点で通るようにするためで、模型の 2 つの欠陥と「U21 の後」の数は U21d に残した。
- U21c は U21b と同じ 1 回の Lean の実行にしなかった（上記の時間による）。
- IO-4 は、U19 の CSR-3 と同じく、`esp_intr_alloc` が線を許可する順を読んでいない。

### 手元の確認（2026-12-08、macOS arm64）

- `lake build`：687 ジョブで成功（`TypedTests.RV32IoStore` を含む）。禁止語の数は 4 のまま。`scripts/rv32/check-decode.py` は成功。
- `cargo build --locked --release -p nocompiler-cli`：成功。
- `cargo test --locked --release -p nocompiler-typed -p nocompiler-rel`：すべて成功（`rv32_check` 88 件、`rv32_lean` 6 件を含む。`lean_io_deny_is_the_rust_table` と `lean_decides_what_rust_decides` が Lean で走った）。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32 -- --test-threads=2`：42 件すべて成功（367 秒）。並列の既定で走らせた 1 回目は、ほかのアプリでスワップが 7.8 GB に達し、並んだ Lean のプロセスがそれぞれ CPU を 1% ほどしか使えず 30 分を過ぎても終わらなかったので止めた（失敗したテストはなかった）。
- `cargo fmt --all --check`、`cargo clippy --release --workspace --all-targets -- -D warnings`：通った。
- `coverage.py` の自己検査：`--rom` の有無とも通った。
- フィクスチャの一括証明（U17c と同じスクリプト、`--rom` 付き）：U20c の結果と 1 行ずつ同じで、違うのは時間、上の 5 関数の報告の名前、新しい 7 関数だけ。185 個が `proved` か `proved_may_stop`、`__udivdi3` と `__umoddi3` は単独では予期どおり拒否、`nc_sum_contradiction` はその名前の関数がない（前と同じ）。`esp_clk_slowclk_cal_set` の集合は 1586.8 秒（U20c では 201.8 秒）かかった。モジュールは前と同じバイト列なので、スワップによると推定する。

## U21d の完了

2026-12-08。質問 6 の (a) に従い、`coverage.py` の 2 つの欠陥を直し、直す前後の候補の数を [`coverage.md`](coverage.md) の「U21 の後」に記録した。コミットは `scripts(rv32/U21d)` の 2 つ（修正ごとに 1 つ）と、`docs(rv32/U21d)` の 2 つ（`coverage.md` とこの記録）。Lean、検査器、CLI、フィクスチャは変えていない。CI は走らせていない（push していない）。

### 模型の修正

- 修正 1（`LOOP:poll`）：分岐で比べる相手が分岐の点で定数なら、同じ周回での読み出しを求めない。`spi_flash_encryption_hal_done` の `li a3, 1` と `li a3, 3` のように、比べる定数をループの頭より前で置く待ちを数えるようになった。ROM の `phy_pwdet_wait_idle` が候補から外れた（ROM の候補は 314 から 313）。
- 修正 2（`LOOP:kept`）：ループが保存レジスタを進め（本体の中の書き込みがすべて自分に足すもの）、ループの頭での値を、ループを出る分岐で比べるか、ロードとストアの基底に使う関数を阻害要因にした。本体は `infer.rs` の `writes` と同じ自然なループである。ファームウェアの 55 関数と ROM の 100 関数に付き、どれもほかの阻害要因を持つ。
- 候補は `--rom` なしで 267、`--rom` で 277 のまま変わらない。規則の増分の水増しは規則ごとに 1 か 2 だった（周辺レジスタ 9 から 7 など、`coverage.md` の表）。

### 検査器での確かめ（`safe check`、作業用の `.ann`）

- `spi_flash_encryption_hal_done`：2 つの待ちの後ろ向きの辺（`+0xe`、`+0x30`）が `[rank]`。ROM の `phy_pwdet_wait_idle`（`--rom`）も `+0xe` が `[rank]`。
- `mmu_hal_paddr_to_vaddr`：添字 `s0` に型を書けず、`+0x64` の `inv` の事実 `i >= 0` が入口と後ろ向きの辺で `[edge]`。2 つのループ（`+0x64`、`+0x6e`）が入れ子でも離れてもいないので、両方に `inv` を書くと `[struct]`。
- `esp_mspi_pin_reserve`（模型だけで選んだ見本）：`for (s0 = 0; s0 != 6; s0++)` の `s0` に型を書けず `[edge]`、`esp_mspi_get_io` の入口の条件が `[call]`。
- `__ultoa_invert`：U17c の測定（`s3` の `[store]`）と一致する。
- `mmu_hal_vaddr_to_paddr`：設計案の要点 2 の「`abort` への後ろ向きの辺で `[edge] ... rebind s00`」は、`+0x24`（`abort` の呼び出し）に `join` を書くと消えた。残る拒否は MMU_ITEM_INDEX への 2 つの `[store]` だけである（`mmu_hal_check_valid_ext_vaddr_region` は `out a0: int` の契約を `--assume`）。この辺は模型の欠陥でなく、模型には規則を足していない。

### 設計案からの違い

- 要点 2 と「増える 16 関数」の表の `mmu_hal_vaddr_to_paddr` の行は、上のとおり当たらなかった。質問 3 の (a) で後回しにした MMU_ITEM_INDEX を開けると、`mmu_hal_vaddr_to_paddr` が増えうる（`mmu_hal_unmap_region` は MMU_ITEM_CONTENT にも書くので増えない）。推奨の (a4) の「増える関数 0」は 1 になる見込みである。`safe prove` と callee の証明はしていない。
- 欠陥 (2) は「停止への後ろ向きの辺」を含めて 1 つの規則で直す予定だったが、その辺は拒否の理由でないので、ループの規則だけにした。戻り処理への後ろ向きの辺を数える規則を一度入れたが、`__dtox_engine` の戻り処理への辺も `join` で通ったので外した。
- 模型が見ない拒否を 1 つ見つけた。`__dtox_engine`（`--rom` で候補）は 2 つのループが入れ子でも離れてもいないので、検査器が `[struct]` で拒否する。模型はループの入れ子を見ない。直していない。

### 確かめたこと

macOS arm64 で、1 つずつ順に走らせた。

- `python3 -I scripts/rv32/coverage.py --no-build`（`--rom tests/rv32/fixtures/esp32c61_rev100_rom.elf` の有無とも）：各修正の後で自己検査が通る（終了コード 0）。自己検査に `LOOP:poll` の 2 関数と `LOOP:kept` の 3 関数を足した。
- U21a の前の模型と U21c の後の模型の `--json` の比較：増えた 7 関数が U21b と U21c で証明した集合と同じ。修正の前後の比較：候補の増減なし（ROM の `phy_pwdet_wait_idle` だけが ROM の候補から外れた）。
- フィクスチャの `.ann` の関数は、ROM の関数、`--assume` だけで使う `__umoddi3`、`nc_sum_contradiction`、拒否を確かめる `rtc_time_us_to_slowclk` を除いて、すべて候補のまま。
- `--rules lenient`（256）と `--n1-branches eq`（264）：修正の前後で候補の数も自己検査の 12 の食い違いも同じ。
- `grep -rnwE "sorry|admit|axiom|native_decide" lean scripts/rv32 --include='*.lean' --exclude-dir=.lake | wc -l`：4 のまま。

## U21 のまとめ

U21a〜d（2026-12-08）。人間の決定は `AGENTS.md` の 2026-12-08「U21 の方式」の行（質問 1〜6 はすべて推奨の答え）。CI は U21a（`5687b2e2`、run `47997629650`）と U21c（`79f07bd5`、run `48000875493`、U21b を含む）で成功した。U21d は push していない。

### 信頼の根拠で変えたもの

- `lean/NoCompiler/RV32/Step.lean` の `ioDeny`：24 から 29 の要素。開けた語は MSPI0 の `+0x344` `XTS_DESTINATION`、`+0x354` `XTS_DESTROY`、`+0x38C` `XTS_PSEUDO_ROUND_CONF`、INTPRI の `+0x90` `CPU_INTR_FROM_CPU_0`、CACHE の `+0x16C` `L1_CACHE_ACS_FAIL_INT_CLR` の 5 語、20 バイト。補題（`ioDeny_fits`、`iostore_sound`）は表の要素ごとに働くので、証明は変えていない。
- `docs/isa/trust.md` の「The peripheral window」：開けた語、出典、基準に当たらない理由と、仮定 IO-4（関数が `CPU_INTR_FROM_CPU_0` に 1 を書いて起こす割り込みのハンドラは戻る。このファームウェアで `esp_crosscore_int_send` を呼ぶのは `REASON_YIELD` を渡す `esp_crosscore_int_send_yield` だけ）。
- 窓、`InstrOk` の形、共有の `Typed`、`.ann` の構文、`Machine` は変えていない。

### 証明した関数（7）

| 単位 | 関数 | 結果 |
| --- | --- | --- |
| U21b | `esp_cache_err_clear_active_err`、`panic_clear_active_interrupts`、`spi_flash_encryption_hal_enable`、`spi_flash_encryption_hal_destroy`、`spi_flash_encryption_hal_enable_pseudo_rounds` | `proved` |
| U21c | `esp_crosscore_int_send`、`esp_crosscore_int_send_yield` | `proved_may_stop`（`__assert_func`、`vPortExitCritical` の停止） |

模型の候補は 270 から 277（`--rom` なしで 260 から 267）で、増えた 7 は上の 7 関数と同じである。U21d の模型の修正で候補の数は変わらず、周辺レジスタの規則の残りの増分は 7（`coverage.md` の「U21 の後」）。

### 残る問題

- **XTS_RELEASE と MMU_ITEM_INDEX（質問 3 の (a)、後回し）。** XTS_RELEASE を書く `spi_flash_encryption_hal_done` はポーリングの `[rank]` で止まるので、開けても増えない。MMU_ITEM_INDEX は、U21d の測定で `mmu_hal_vaddr_to_paddr` を増やしうると分かった（上の「設計案からの違い」）。改めて判断する。
- **CACHE `+0x16C` のビット 0〜3。** ESP-IDF は `0x1F` を書くが、ヘッダが定めるのはビット 4 だけである。WT の消去のレジスタなので何も起こらないと推定したが、確かめていない。
- **偽のラウンドと自動復号。** `XTS_PSEUDO_ROUND_CONF` の偽のラウンドが命令の取得の自動復号にも入るかは TRM に書かれていない。TRM 24.6.2 の「結果を変えない」に頼っている。
- **`esp_intr_alloc` が許可する順（IO-4）。** CPU 間割り込みの線を、ハンドラを登録した後に許可するかは読んでいない（U19 の CSR-3 と同じ）。
- **`esp_crosscore_int_send` への関数ポインタの経路。** `static` で、番地を取る命令は見つけていないが、すべての `auipc`/`addi` の組は調べていない。IO-4 の「渡る理由は `REASON_YIELD` だけ」はこの読みに頼る。
- **模型が見ないループの構造。** 入れ子でも離れてもいない 2 つのループ（`__dtox_engine`、`mmu_hal_paddr_to_vaddr`）を検査器は `[struct]` で拒否するが、模型は数えない。`__dtox_engine` は `--rom` の候補に数えられたままである。
- **手元の検証の遅さ。** U21c の CLI のテストは、並列の既定ではスワップが 7.8 GB に達して 30 分を過ぎても終わらず、`--test-threads=2` で 367 秒だった。開発機の RAM 8GB では、Lean のプロセスを並べない。
- **`esp_clk_slowclk_cal_set` の時間。** U21c の一括証明で 1586.8 秒（U20c では 201.8 秒と 1166.5 秒）。モジュールは前と同じバイト列なのでスワップによると推定するが、確かめていない。CLI のテストには入っていない。
