# U17 の設計案：ROM の関数を呼ぶ関数（mask ROM の callee）

2026-12-06 時点。対象はブランチ `feat/rv32-esp32c61` の `0c0db60b`。これは設計案で、コードは変更していない。選択肢によっては RV32 の信頼の根拠（`RV32/Step.lean`、`RV32/Spec.lean`、`RV32/Adequacy.lean` の前提の読み方、`docs/isa/trust.md`）か `proved_assuming` の意味を変えるので、実装は人間の決定の後に始める（`AGENTS.md` の「解釈、範囲の拡大、破壊的変更は、選択肢と推奨案を示して人間の決定を待つ」）。共有の `Typed`（`lean/NoCompiler/Typed/`）は、どの推奨の答えでも変えない。

関数の数は `scripts/rv32/coverage.py`（`0c0db60b`、`--no-build`、既定の `--rules strict` と `--n1-branches all`）の模型と、それをモジュールとして読み込む作業用のスクリプトで数えた。スクリプトはコミットしていない（方法は「計測の方法」）。模型の数は上限で、「模型」と書く。`safe check` と `safe prove` を実際に走らせた結果は「測定」、ソースや逆アセンブルから読んだが走らせていないことは「推定」と書く。

## 目的

人間は、U16 の次に広げる規則として ROM の callee の契約を選んだ（`AGENTS.md` の 2026-12-06「U16 の後に広げる規則」）。`coverage.py` は、ROM への呼び出し（`CALL:rom`）と ROM への末尾呼び出し（`TAIL:rom`）を許せば受理されうる関数が 42 増えると見積もる。今は ROM への呼び出しを拒否する（U9 の決定）。ROM の関数にはイメージの中のバイトがなく、`--assume` が仮定する契約は「イメージの中の callee 自身のバイトの上の `Meets`」だからである。

この文書は、ROM の callee を定理にどう入れるかの選択肢を比べ、推奨案、作業単位、人間が決めることを示す。

## 要点

調べて分かったことのうち、設計の前提を変えるものを先に書く。

1. **42 のうち 23 は、今の決定の下ではどの選択肢でも受理できない（模型と逆アセンブル）。** `coverage.py` は ROM の callee を能力のない関数として数える（`build()` は ELF の中の callee の借用しか見ない）。42 を ROM の callee の種類で分けると、キャッシュの操作（`ioDeny` の CACHE ブロックに書く）が 15、ウォッチドッグの HAL（構造体の中のデバイスのポインタを読んで書く）が 5、呼び出し元のバッファを渡すもの（`memset`、`rom_systimer_hal_init`）が 2、ROM のヒープが 1 である。これらは今の決定（U14 の拒否表、Q8 の読み出したポインタ、借用を渡す callee の拒否）のどれかに当たり、ROM の扱いを決めても受理されない。残る 19 が U17 の対象で、選択肢ごとの増分は +6 から +19 である（「42 の内訳」）。
2. **ROM のバイト列は公開されていて、今のツールでそのまま証明できる（測定）。** Espressif は ROM の ELF を `esp-rom-elfs` のリリースで配る。ESP-IDF v6.1.1 の `tools/tools.json` は版 `20260528` を sha256 つきで固定している。その中の `esp32c61_rev100_rom.elf` に対して、`safe prove` は `__lshrdi3`、`rtc_get_reset_reason`、`ets_get_bootloader_offset`、`Cache_Get_Line_Size` を `proved` にした。コードの変更はしていない。U9 で ROM を拒否した理由（バイトがない）は、ROM の ELF を入力にすればなくなる。
3. **最も多く呼ばれる `ets_delay_us` は、バイトの上のどの選択肢でも空虚になる（逆アセンブル）。** 本体は `csrrs a4, mcycle` で始まり、`mcycle` の差が目標に届くまで回るループである。CSR の命令はモデルにないので `Step` が詰まる。CSR を任意の値の読み出しとして足しても、カウンタが進むことを言えないので停止を示せない。したがって、そのバイトの上の `Meets` は、証明できないだけでなく、仮定すればモデルの中で偽になる。`ets_delay_us` の 6 関数は、ROM の関数を走らせずに契約を 1 回の遷移として扱う (a) か、その特殊形の (c) でしか受理できない。
4. **チップをリセットする ROM の関数は、バイトを検査すると「戻る」と証明される（逆アセンブルと模型）。** `software_reset`（`esp_rom_software_reset_system`）は LP_AON の `0x600B1034` のビット 31 を立てて `ret` する 5 命令である。LP_AON は `ioDeny` にないので、今の検査器はこれを受理する。実機ではチップがリセットされ、関数は戻らない。これは U14 の仮定 IO-3（書き込みはチップをリセットしない）が偽になる具体例で、バイトを検査する選択肢では名前で拒否する必要がある（質問 6）。
5. **ROM の大域の一部は、起動の後にヒープへ渡される（ソースと ROM の ELF）。** ROM のデータは `0x4084E670..0x40850000` にある。ESP-IDF は ROM のレイアウト表の `dram0_rtos_reserved_start`（この ROM では `0x4084F5C8`）から上だけを予約し続け、その下は起動の後にヒープにする。`ets_delay_us` が読む `s_ticks_per_us`（`0x4084FB8C`）は予約側にあり、`ets_get_bootloader_offset` が読む `g_offset_of_active_bootloader`（`0x4084E67C`）はヒープ側にある。
6. **ROM の ELF はチップの版 v1.0 のものしかない（測定）。** `esp-rom-elfs` の `20260528` に入っている ESP32-C61 の ROM は `esp32c61_rev100_rom.elf` だけである。ESP-IDF は最小の版を v1.1 にしたビルドで `esp32c61.rom.eco4.ld` を使う。v1.1 の ROM のバイトが v1.0 と同じかは分からない。フィクスチャは既定の最小版 v1.0 でビルドしている（推定、`sdkconfig.defaults` に指定がない）。

## 現状

### ROM の呼び出しの今の扱い

| 層 | 今の扱い | 場所 |
| --- | --- | --- |
| Lean の検査器 | ROM という概念がない。呼び出しの行き先は callee の表（`Fn.callees`）にある関数でなければならず、表の項は `Prog.ok` か `Prog.okA` が閉じた集合か仮定の一覧と照合する | `RV32/Check.lean` の `Fn.callAfter`、`Fn.tailOk`、`Prog.okA` |
| Rust の検査器 | 行き先が `0x40000000..0x40800000` なら `[call]` で拒否する（「a ROM function has no bytes or size in the image」） | `crates/nocompiler-typed/src/rv32/check.rs` の `ROM`（756 行）と 1753 行 |
| `--assume` | callee のバイトを ELF のシンボルから読む。関数シンボルがないか大きさ 0 なら `[assume] its bytes cannot be read from the image` | `crates/nocompiler-typed/src/rv32/assume.rs`、`docs/isa/trust.md` の 159 行 |
| `Prog.soundA` | 仮定 `hA : ∀ p ∈ A, Meets c p.2.2 p.1 T p.2.1` は、`code` のセグメントにある callee のバイトについての命題 | `RV32/Sound/Prog.lean` |
| 計測 | 行き先が `0x40000000..0x40800000` の呼び出しを `CALL:rom`、末尾呼び出しを `TAIL:rom` にする。ROM の callee の借用は見ない | `scripts/rv32/coverage.py` の `ROM`、`build()` |

ROM の拒否は Rust だけにある（測定：`lean/NoCompiler/RV32/` に ROM の番地の定数はない）。Lean から見れば、ROM の関数は「表にない行き先」にすぎない。

### 契約を仮定する経路が ROM に使えない理由

U9 の設計（[`phase5-widening-design.md`](phase5-widening-design.md) の「U9：呼び出し」）は、callee の契約が空虚になる経路を P1〜P5 として挙げた。ROM に関係するのは次の 3 つである。

- P2（切り出したイメージ）：callee のバイトがイメージにないと、callee の番地で `Step` が命令を取れない。callee の `Meets` は偽になり、それを仮定した呼び出し元の定理は空虚になる。
- P3（ROM）：ROM の関数はアプリの ELF ではバイトがなく、シンボルの大きさが 0 で、スタックの使用量も分からない。
- P4（終わらない callee）、P5（周辺レジスタ）：callee が終わらないか、署名の外に触れれば、その `Meets` はモデルの中で偽になる。

`Prog.okA` の仮定 `hA` はモデルの命題である。callee のバイトがイメージにあり、そのバイトの実行が `Step` の上で契約を満たすときだけ真になりうる。

## ROM の事実

### 番地と区画

| 事実 | 出典 | 確かめた範囲 |
| --- | --- | --- |
| mask ROM は `0x40000000..0x40040000`（256 KiB、命令とデータで同じ番地） | ESP-IDF v6.1.1 `components/soc/esp32c61/include/soc/soc.h` の `SOC_IROM_MASK_LOW/HIGH`、`SOC_DROM_MASK_LOW/HIGH` | 取得して読んだ |
| ROM の ELF の `.fixed.text`（`0x40000000..0x40001610`）は飛び先の表で、`0x40000018` から先の 1363 語がすべて `jal zero, 実装`。アプリの ELF の ROM のシンボル（`esp_rom_delay_us = 0x4000003c` など）はこの表の番地を指す | `esp32c61_rev100_rom.elf` の逆アセンブル（`llvm-objdump`）、`components/esp_rom/esp32c61/ld/esp32c61.rom.ld` | 実行した。表の中の `jal` 以外は `0x4000080c` の 2 つの `c.unimp` だけ |
| 表の項のシンボル（`__call_ets_delay_us` など）は `NOTYPE`、大きさ 0 なので、今の `--function` は選べない（「not a function (symbol type 0, not 2)」） | `llvm-readelf -s`、`safe prove` | 実行した |
| 実装の本体は `.text`（`0x40001830..0x40038D78`）、定数の表は `.rodata`（`0x4003B000..`、`__clz_tab` など） | `llvm-readelf -S` | 実行した |
| ROM のデータは `0x4084E670..0x40850000`、ROM のスタックは `0x4084C670..0x4084E670`（`SOC_ROM_STACK_START = 0x4084e670`、`SOC_ROM_STACK_SIZE = 0x2000`） | `soc.h`、ROM の ELF の区画 | 取得して読み、区画と照合した |
| 起動の後、ESP-IDF は ROM のレイアウト表の `dram0_rtos_reserved_start` から `0x40850000` までを予約し、それより下の `0x4084C670..` をヒープにする。この ROM の表（`ets_rom_layout`、`0x4003C934`）では `dram0_rtos_reserved_start = 0x4084F5C8` | `components/heap/port/memory_layout_utils.c` の `s_prepare_reserved_regions`、`components/heap/port/esp32c61/memory_layout.c`、`heap_caps_init.c`、ROM の ELF の `.rodata` | 取得して読み、ROM の ELF の値を読んだ |
| アプリの ELF の `LOAD` は `0x408090B0` までで、ROM のデータと重ならない | `llvm-readelf -l` | 実行した |
| ROM の ELF の属性は `rv32i2p0_m2p0_a2p0_c2p0`。Zcmp はない。関数の退避と復帰に `-msave-restore` の補助関数（`jal t0, __riscv_save_3`、`jal zero, __riscv_restore_3`）を使う | `llvm-readelf -A`、逆アセンブル | 実行した |

### ESP-IDF が ROM の関数を差し替えるか

| 対象 | ESP-IDF v6.1.1 の扱い | 出典 |
| --- | --- | --- |
| `memcpy`、`memmove`、`memcmp`、`strcpy`、`strncpy`、`strcmp`、`strncmp` | ROM 版は使わない（`ESP_ROM_HAS_SUBOPTIMAL_NEWLIB_ON_MISALIGNED_MEMORY`）。フィクスチャの `memcpy`、`memcmp`、`strcmp` はアプリの関数 | `esp_rom_caps.h`、`esp32c61.rom.libc-suboptimal_for_misaligned_mem.ld`、フィクスチャの記号 |
| `memset`、`strlen`、`strcat`、`itoa` など | ROM 版を使う（`esp32c61.rom.libc.ld`） | 同上 |
| ウォッチドッグの HAL | 既定で ROM 版（`CONFIG_HAL_WDT_USE_ROM_IMPL`、既定 y）。`wdt_hal_init` と `wdt_hal_deinit` だけ、ROM 版を呼んでから設定を足す版に差し替える | `components/esp_hal_wdt/Kconfig.hal_wdt`、`rom_patch.c` |
| systimer の HAL、TLSF のヒープ | ROM 版がある（`ESP_ROM_HAS_HAL_SYSTIMER`、`ESP_ROM_HAS_HEAP_TLSF`）。ヒープは `multi_heap_in_rom_init` で ROM 版を初期化する | `esp_rom_caps.h`、`heap_caps_init.c` |
| `ets_delay_us` | TEE を使い最小版が v1.0 以下のときだけ差し替える（`ESP_ROM_DELAY_US_PATCH`）。フィクスチャでは `esp_rom_delay_us = 0x4000003c`（ROM） | `components/esp_rom/CMakeLists.txt` の 358 行、フィクスチャの記号 |
| 最小版 v1.1 のビルド | `esp32c61.rom.eco4.ld` を足す。その中に `ets_delay_us = 0x4000003c` がある | `CMakeLists.txt` の 302 行、`esp32c61.rom.eco4.ld` |
| libgcc の 64 ビット演算 | ROM 版を使う（`esp32c61.rom.libgcc.ld`、`__udivdi3 = 0x40000970` など） | `esp32c61.rom.libgcc.ld` |

### ROM のバイト列の入手

- `https://github.com/espressif/esp-rom-elfs/releases/download/20260528/esp-rom-elfs-20260528.tar.gz`。sha256 `caa463d3cbef2430a5a35847c1d9f2f152403b17a802050927ff60c8da54fe46` は ESP-IDF v6.1.1 の `tools/tools.json` の値と一致した（測定）。
- 中の `esp32c61_rev100_rom.elf` は 452,980 バイト、sha256 `c4ee94d3a8e335da4ef5f30a8a1ebb9691e639f1c773f484e9ba721aa1557c2e`、記号 3,879 個（関数シンボル 1,702）。
- リポジトリのライセンスは Apache-2.0（GitHub API の `license`）。ELF そのものに別の条項があるかは読んでいない。
- 他のチップには複数の版がある（`esp32c3_rev0`、`rev3`、`rev101` など）。ESP32-C61 は `rev100` だけである。

## 呼ばれている ROM の関数

アプリの ELF には ROM の番地の絶対記号が 867 個ある。呼び出しは 312 箇所、末尾呼び出しは 21 箇所、行き先は 72 個（模型）。ROM への呼び出しか末尾呼び出しを持つ関数は 163 で、それが唯一の自分の阻害要因である関数は 49、閉じた集合で新しく受理されうる関数は 42 である（模型、[`coverage.md`](coverage.md) の「U16 の後」と同じ実行）。

### 順位

「新」は、ROM の阻害要因を除いたとき新しく受理されうる 42 関数のうち、その行き先を直接呼ぶものの数。「実装の模型」は、ROM の ELF に `coverage.py` を走らせたときの実装の判定である。ROM の ELF の中の呼び出しはすべて ROM 番地なので、ROM の中で別の関数を呼ぶ実装はすべて `CALL:rom` か `TAIL:rom` になる。

| 行き先（アプリの記号） | 実装（ROM） | 箇所 | 関数 | 新 | 中身（逆アセンブル） | 実装の模型 |
| --- | --- | --- | --- | --- | --- | --- |
| `esp_rom_delay_us` | `ets_delay_us`（28 バイト） | 15 | 13 | 6 | `csrrs mcycle` の差が `us × s_ticks_per_us` に届くまで回る。読むのは `s_ticks_per_us` だけ | `PROFILE:Zicsr` |
| `wdt_hal_write_protect_disable` / `_enable` | 同名（22、18 バイト） | 19 / 19 | 13 / 13 | 4 / 4 | 構造体の `inst` と `mwdt_dev` か `rwdt_dev` を読み、そのデバイスの保護レジスタに書く | `MEM:loaded-ptr` |
| `wdt_hal_feed` | 同名（24 バイト） | 8 | 5 | 3 | 同上 | `MEM:loaded-ptr` |
| `__udivdi3` / `__umoddi3` | 同名（862、850 バイト） | 15 / 5 | 9 / 5 | 2 / 2 | 64 ビットの除算。`__clz_tab`（`.rodata`、256 バイト）を添字で読む | `MEM:unknown-base` |
| `__ashldi3` / `__lshrdi3` / `__ashrdi3` | 同名（42〜44 バイト） | 5 / 13 / 1 | 5 / 11 / 1 | 2 / 1 / 1 | レジスタだけの 64 ビットのシフト | 候補 |
| `ets_update_cpu_frequency` / `esp_rom_get_cpu_ticks_per_us` | `ets_update_cpu_frequency` / `ets_get_cpu_frequency`（10 バイト） | 3 / 2 | 3 / 2 | 2 / 1 | `s_ticks_per_us` に書く / 読む | 候補 |
| `memset` | 同名（168 バイト） | 52 | 50 | 1 | 展開したストアの途中へレジスタで跳ぶ | `CALL:reg`、`JUMP:reg`、`MEM:unknown-base` |
| `wdt_hal_config_stage`、`wdt_hal_enable`、`wdt_hal_handle_intr` | 同名 | 9、3、1 | 5、3、1 | 1、1、1 | ウォッチドッグ（上と同じ形） | `MEM:loaded-ptr` |
| `esp_rom_get_reset_reason` | `rtc_get_reset_reason`（12 バイト） | 3 | 3 | 1 | LP_CLKRST の `0x600B0410` を `lw` して `andi 0x1f` | 候補 |
| `ets_get_bootloader_offset` | 同名（10 バイト） | 1 | 1 | 1 | `g_offset_of_active_bootloader` を読む | 候補 |
| `Cache_Get_Line_Size` | 同名（6 バイト） | 1 | 1 | 1 | `li a0, 32; ret` | 候補 |
| `Cache_Suspend_Cache`、`Cache_Resume_Cache`、`Cache_Freeze_Enable`、`Cache_Freeze_Disable`、`Cache_Invalidate_Addr` | 同名 | 各 1 | 各 1 | 各 1 | CACHE ブロック（`0x600C8000..`、`ioDeny`）に書く。`Cache_Invalidate_Addr` は ROM の中の callee を経由するので推定 | `PERIPH:store-deny` ほか |
| `rom_systimer_hal_init` | `systimer_hal_init`（26 バイト） | 1 | 1 | 1 | 引数の構造体に `0x6000A000` を書き、SYSTIMER のレジスタに書く | 候補 |
| `multi_heap_os_funcs_init` | 同名（10 バイト） | 1 | 1 | 1 | 引数を ROM の大域 `0x4084FB44` に書く | 候補 |
| `multi_heap_aligned_alloc_impl_offs` | 同名（118 バイト） | 1 | 1 | 1 | ヒープの割り当て | `CALL:reg`、`MEM:loaded-ptr` ほか |
| `uart_tx_one_char`、`uart_tx_one_char3` | 同名（70、40 バイト） | 各 1 | 各 1 | 1 | `__riscv_save_3` を `jal t0` で呼び、USB シリアルの FIFO を待つ ROM の関数を呼ぶ | `RULE:jal-link`、`CALL:rom` |
| `ets_printf` | 同名（100 バイト） | 54 | 30 | 0 | 可変長引数。出力は `ets_install_putc1` でアプリが登録した関数を呼ぶ | `CALL:reg`、`FRAME:addr-escape` |
| `esp_rom_software_reset_system` | `software_reset`（16 バイト） | 9 | 3 | 0 | LP_AON の `0x600B1034` のビット 31 を立てて `ret` | 候補（実機では戻らない） |
| 他の 44 個 | | 70 | | 0 | `esprv_intc_*`、`systimer_hal_*`、`multi_heap_*`、`strlen`、`qsort`、`MD5*` など | |

### 42 の内訳

新しく受理されうる 42 関数を、推移的に呼ぶ ROM の関数の種類で分けた（模型）。合計は 42 である。

| 種類 | 関数 | 数 | 受理の見込み |
| --- | --- | --- | --- |
| libgcc（レジスタだけ） | `__shiftright128`、`__dtox_engine`（シフト）、`__ultoa_invert`、`rtc_time_us_to_slowclk`（除算） | 4 | (b)。シフトの 2 つは今のツールで ROM 側が `proved`、除算の 2 つは未確認 |
| `ets_delay_us` | `rtc_dig_clk8m_enable`、`rtc_dig_clk8m_disable`、`rtc_clk_8m_enable`、`rtc_clk_fast_src_set`、`pvt_func_enable`、`pvt_auto_dbias_init` | 6 | (a) か (c) だけ（要点 3） |
| ROM の大域 | `esp_clk_cpu_freq`、`rtc_clk_cpu_freq_to_xtal`、`rtc_clk_cpu_freq_to_rc_fast`（`s_ticks_per_us`）、`esp_rom_get_bootloader_offset`、`__esp_sys_init_fn_init_bootloader_offset`（`g_offset_of_active_bootloader`）、`multi_heap_in_rom_init`（`0x4084FB44`） | 6 | (b) と、ROM の ELF の大域を `global` で名指すこと（質問 7） |
| 周辺レジスタを読むか定数を返す | `esp_reset_reason_init`（`rtc_get_reset_reason`）、`cache_hal_get_cache_line_size`（`Cache_Get_Line_Size`） | 2 | (b)。ROM 側は今のツールで `proved` |
| UART | `esp_system_console_put_char` | 1 | (a) だけ。ROM 側は `jal t0` の補助関数と FIFO の待ちを持つ |
| キャッシュ（`ioDeny`） | `cache_hal_suspend`、`cache_hal_resume`、`cache_hal_freeze`、`cache_hal_unfreeze`、`cache_hal_invalidate_addr`、`esp_cache_suspend_ext_mem_cache`、`esp_cache_resume_ext_mem_cache`、`esp_cache_freeze_ext_mem_cache`、`esp_cache_unfreeze_ext_mem_cache`、`spi_flash_disable_cache`、`spi_flash_disable_cache.constprop.0`、`spi_flash_restore_cache`、`spi_flash_restore_cache.constprop.0`、`spi_flash_enable_cache`、`panic_enable_cache` | 15 | 受理しない。CACHE ブロックへの書き込みは U14 の拒否表が除いたもので、命令の取得（`Code.Loaded` の XIP の読み方）を変える |
| ウォッチドッグ | `reconfigure_ticks`、`tick_hook`、`esp_task_wdt_impl_timer_feed`、`esp_task_wdt_impl_timeout_triggered`、`esp_task_wdt_impl_timer_restart` | 5 | 受理しない（今は）。ROM は構造体から読んだポインタの先に書く。どのデバイスに書くかは構造体の中身で決まり、RWDT なら `ioDeny` の LP_WDT である。`esp_task_wdt_impl_*` は引数のポインタを渡す |
| 呼び出し元のバッファ | `strncpy`（`memset`）、`systimer_hal_init`（`rom_systimer_hal_init`） | 2 | 受理しない（今は）。借用を渡す callee の規則（`CALLEE:cap`）が要る |
| ROM のヒープ | `multi_heap_aligned_alloc_offs` | 1 | 受理しない |

### 今のツールで証明できた ROM の関数（測定）

2026-12-06 に手元（macOS arm64）で、ROM の ELF を `safe check` と `safe prove` の入力にした。`.ann` は作業用の一時ファイルで、コミットしていない。

| 関数 | `.ann` の要点 | `safe check` | `safe prove` |
| --- | --- | --- | --- |
| `__lshrdi3` | `[lo, hi, n]`、`in a0, a1, a2`、`out a0, a1`、`stack 0`、合流点 2 つに `join` | `checked` | `proved`（13.1 s、冷えた初回） |
| `__ashldi3`、`__ashrdi3` | 同上 | `checked` | 走らせていない |
| `rtc_get_reset_reason` | `[c]`、`in a0: int(c)`、`out a0: int` | `checked`（peripheral reads LP_CLKRST） | `proved`（1.6 s） |
| `ets_get_bootloader_offset` | `global g_offset_of_active_bootloader ro`、`out a0: int` | `checked` | `proved`（1.5 s） |
| `Cache_Get_Line_Size` | `[t]`、`in a0: int(t)`、`out a0: int(32)` | `checked` | `proved`（1.6 s） |
| `ets_get_cpu_frequency`、`ets_update_cpu_frequency` | `global s_ticks_per_us ro` / `rw` | 拒否：`object s_ticks_per_us is in section .data_ets_delay, which is not allocated` | |
| `__call_rtc_get_reset_reason`（表の項）と `rtc_get_reset_reason` の閉じた集合 | | | 拒否：`the symbol __call_rtc_get_reset_reason is not a function (symbol type 0, not 2)` |

公理はどれも `propext`、`Classical.choice`、`Quot.sound` だった。ROM の ELF の大域の区画のうち、`.bss_*`（`g_offset_of_active_bootloader` の `.bss_ets` など）は `WA` だが、`.data_*`（`s_ticks_per_us` の `.data_ets_delay` など）は `W` だけで `A` がない（ROM の起動処理が初期値を書くため、と推定）。

### 計測の方法

- `coverage.py` の実行：`python3 -I scripts/rv32/coverage.py --no-build --json OUT`（既定の ELF）。ROM の ELF にも同じ引数で走らせた。
- 作業用のスクリプト 3 つ（コミットしていない）。`romstat.py` は `coverage.py` をモジュールとして読み込み、`closure(world, ["CALL:rom", "TAIL:rom"])` で新しい 42 を求め、行き先ごとの箇所と関数の数を数える。`romsets.py` は、許す ROM の関数の集合を与えると、その集合の外の ROM を呼ぶ関数の `CALL:rom` と `TAIL:rom` を残したまま閉包を取る（選択肢ごとの増分）。`romimpl.py` は ROM の ELF の `.fixed.text` の逆アセンブルから表の項と実装の対応を作り、実装の模型の判定を引く。
- 逆アセンブル：`llvm-objdump -d -M no-aliases --mattr=+c,+m,+a,+zicsr`（`/opt/homebrew/opt/llvm/bin`）、`nocompiler safe disasm`。

選択肢ごとの増分（模型、閉じた集合、ROM の callee の借用は見ない）：

| 許す ROM の関数 | 増分 | 対応する選択肢 |
| --- | --- | --- |
| シフト 3 つ、`rtc_get_reset_reason`、`Cache_Get_Line_Size`、`ets_get_bootloader_offset`（今のツールで ROM 側が `checked`） | +6 | (b)、質問 7 の (a) |
| 上に `ets_get_cpu_frequency`、`ets_update_cpu_frequency`、`multi_heap_os_funcs_init` | +10 | (b)、質問 7 の (a) |
| 上に `__udivdi3`、`__umoddi3` | +12 | (b)、質問 8 |
| 上に `ets_delay_us` | +18 | (b) と (a) |
| 上に `uart_tx_one_char`、`uart_tx_one_char3` | +19 | (b) と (a) |
| libgcc の 5 つと `ets_delay_us`（組み込みの表） | +10 | (c) |

+6 のうち `esp_rom_get_bootloader_offset` と `__esp_sys_init_fn_init_bootloader_offset` は、呼び出し元の `.ann` が ROM の ELF の大域を名指す必要がある（U15b：大域の能力を持つ callee は呼び出し元が覆う）。それを除くと +4 である。

## 選択肢

### (a) 抽象的な契約：ROM の呼び出しを 1 回の遷移にする

U9 の設計の (iii) である。ROM の関数を走らせず、ROM の入口からの 1 ステップで、契約を満たす戻りの状態へ移る。

- `Code` に ROM の入口と契約の一覧を足す（`ext : List (Word × Contract)`）。`Contract` は署名の意味（`Sig.spec σ T` の前提、権限、`Done`）を持つ。
- `Step` に構成子を足す。`pc` が `ext` の入口で、ある論理引数 `a` について契約の前提が成り立ち、契約の権限が呼び出し元の権限に入れ子になり（`Perm.Nest`）、契約のスタックが呼び出し元のスタックの範囲に入るとき、次の状態は `Done a s s'`（`pc` は入口の `ra`、`Preserved`、事後条件）と枠（契約の権限が書けないバイトは変わらない。窓と共有の範囲は任意）を満たす任意の状態である。
- 契約の事後条件を満たす状態がないと、そのステップは存在せず、`Reach` が要る後続がない。生成するモジュールに、各契約について「前提を満たすどの状態にも戻りの状態がある」（`ext_sat`）を定理として入れる。事後条件が偽の契約（終わらない関数、P4）は `ext_sat` が通らないので使えない。
- 機械の側にも同じ遷移が要る。`HwStep` は ROM の命令（CSR を含む）を表せないので、`HwExtStep`（ROM の入口では契約の遷移、それ以外では `HwStep`）を定義し、`Exec.hwext_safe` などを証明する。実機との対応は名前つきの仮定にする。

  - ROM-C（契約ごと）：契約の前提を満たす状態で入口に入った実機の実行は、有限の時間で入口の `ra` に戻り、契約の権限、周辺レジスタの窓、そのときの sp より下のスタックにだけ触れ、戻った状態は契約の事後条件を満たす。窓への書き込みは IO-1〜IO-3 を満たし、`ioDeny` のブロックに書かない。

- `.ann` と CLI：`--assume-rom SYM=FILE.ann`。結果の語は `proved_assuming` に ROM の契約を並べるか、別の語にする（質問 4）。
- 信頼の根拠の変更：`Step`、`Code`、`Spec` の `Reach` の読み方、`Adequacy` の機械（`HwExtStep`）、`trust.md` の仮定 ROM-C。前例はない（RV64 と AArch64 は ROM を呼ばない）。
- 空虚にならないか：契約はモデルの中の命題ではないので、モデルの都合で偽になることはない。`ext_sat` が P4 を除く。契約が実機で偽なら（ROM の関数が契約の外に書く、戻らない）、定理はその実機について何も言わない。道具は ROM-C の真偽を確かめない。ROM の ELF があれば、発見法でバイトを読んで明らかな食い違い（呼び出し、署名の外の定数番地、`ioDeny` への書き込み）を拒否できる。
- 受理できるもの：`ets_delay_us`（契約は `in a0: int`、能力なし、`stack 0`、ROM の大域を読む）と UART の 2 つ。増分は (b) の上に +7（模型）。
- 見積もり：`Step` と `Adequacy` の変更、合成の補題（`VerifiedImg.call` に当たるもの）、`ext_sat` の生成と監査。U14a と U15a を合わせた程度（Lean 600〜1,000 行）と推定する。前例がないので幅は大きい。

#### (a′) 未知のセグメントとして `Prog.okA` の仮定を流用する

`Step` を変えず、ROM のバイトを未知のセグメントの列 `R` にして、「`R` の上で ROM の関数が `Meets` を満たすなら、呼び出し元は `code ++ R` の上で `Meets` を満たす」と述べる案である。`Prog.soundA` はイメージについて一般的なので、証明はほぼそのまま通る見込み（推定）。

この仮定はモデルの命題で、機械の定理（`Code.Loaded`）では `R` が実際の ROM のバイトになる。`ets_delay_us` の実際のバイトの上の `Meets` は偽である（CSR で詰まり、停止も言えない）。`uart_tx_one_char` は FIFO の状態を読むループを持ち、窓の値は任意なので停止を言えない。つまり (a′) は、受理を増やしたい関数で空虚になる。ROM の ELF のバイトが手に入る以上、`R` を未知にしておく利点もない。(b) の `--assume` が同じ仮定をバイトつきで述べ、発見法で確かめ、後で証明に置き換えられる。(a′) は採らない。

### (b) ROM の ELF のバイトをイメージのセグメントにする（推奨の土台）

ROM の ELF を 2 つ目の入力にし、ROM の関数をアプリの関数と同じく `--function`（証明する）か `--assume`（バイトの上で仮定する）で与える。

- CLI：`safe check|prove ELF --rom ROM.elf --function A --ann A.ann --function __lshrdi3 --ann __lshrdi3.ann ...`。名前はアプリの ELF で引き、なければ ROM の ELF で引く（Rust）。
- 表の項（`__call_X`）：アプリが呼ぶのは表の項の番地である。Rust は、ROM の ELF の `.fixed.text` にある表の項を 4 バイトの関数として切り出す。中身が `jal zero, 実装` の 1 命令であることを確かめ、署名は実装と同じ `.ann` を使う（質問 5）。表の項は実装への末尾呼び出し（U12、`Fn.tailOk`）なので、`{呼び出し元, 表の項, 実装}` が閉じた集合になる。表の項の大きさはシンボルにないが、定理は切り出した 4 バイトについてのもので、検査器はそれが 1 つの関数として閉じていることを確かめる。大きさを誤っても誤った定理にはならない。
- 結果：閉じた集合なら `proved`。`Prog.ok` と `Prog.sound` は変わらない。`--assume` の callee が ROM にあれば `proved_assuming` で、`hA` は ROM の ELF のバイトについての命題になる。発見法（`rv32::assume::screen`）は ROM のバイトにもそのまま走る。
- 信頼の根拠の変更：Lean は変えない（推定。Lean の検査器と定理はセグメントがどの ELF から来たかを見ない）。機械の定理の前提 `Code.Loaded` の読み方が 1 つ増える。名前つきの仮定にする。

  - ROM-1：チップの mask ROM の番地には、ROM のセグメントとして与えた `esp32c61_rev100_rom.elf`（sha256 `c4ee94d3…`）のバイトがある。フラッシュの XIP の「書き込んだイメージが ELF と同じ」と同じ種類の仮定で、ROM は書き換えられないので「実行中に変わらない」は物理的に成り立つ。チップの版が v1.0 でないときは確かめていない（要点 6）。

- `Protected`、`Code.Disjoint`、`pre_sat`：ROM のセグメントもイメージのセグメントなので、今の生成物の `disjoint`、`loaded`、`pre_sat` がそのまま覆う（呼び出し元のスタックと能力が ROM のバイトと交わらないことは証拠が示す）。
- 空虚にならないか：閉じた集合では仮定がない。ROM の関数の `stack`、触れる範囲、停止はすべて証明される。`--assume` の場合は今と同じで、P4 と P5 の callee では仮定が偽になりうる。発見法は CSR（`ets_delay_us`）、呼び出し（UART、`Cache_*` の多く）、窓の値を読むループを拒否する。
- 新しく分かった穴：`software_reset` と `software_reset_cpu` は検査を通り、「戻る」と証明される（要点 4）。IO-3 は今も人が判断する仮定だが、ROM を開くとこの関数が直接の対象になる。Rust で名前を拒否する（質問 6）。
- ROM の大域：`s_ticks_per_us` などは ROM の ELF の大きさのあるオブジェクトで、`global` で名指せる形にする（U15 の質問 6 の (a) の変更、質問 7）。ROM の ELF の `.data_*` の区画には `A` がないので、Rust の「allocated な区画」の条件を ROM の ELF のデータの範囲（`0x4084E670..0x40850000`）に限って緩める。呼び出し元の `.ann` も ROM の ELF の大域を名指せる必要がある（U15b）。
- 受理できるもの：+6〜+12（模型、「計測の方法」の表）。`ets_delay_us` と UART は受理できない。
- 見積もり：Rust の ELF の読み込み（2 つの ELF からセグメントを作る、表の項の切り出し）、`check.rs` の ROM の拒否の条件、`kernel/rv32.rs` の出力と台帳、`ann.rs` の大域の名前の解決、テスト。Rust 300〜600 行、Lean 0 行（`TypedTests` に ROM のバイトの例を足すなら 50 行程度）と推定する。

### (c) 組み込みの小さな表

ROM の入口と契約の表を Lean の定数として信頼の根拠に置き、その表の関数への呼び出しだけを (a) の遷移で扱う。表は人が読んで決める（libgcc の 5 つと `ets_delay_us` など）。`.ann` は要らない。

- 信頼の根拠の変更：(a) と同じ `Step` の構成子と `HwExtStep` に加え、表そのもの。仮定は表の行ごとの ROM-C。
- 受理できるもの：libgcc と `ets_delay_us` で +10（模型）。
- (b) と比べると、libgcc は (b) なら証明できるものを仮定に回すことになる。(a) と比べると、契約の書き方が表に固定される分だけ誤りの入る所が少ない。

### (d) 拒否を続ける

今のまま。増分は 0。U9 の決定の理由（バイトがない）は ROM の ELF で解消できるので、これを選ぶ理由は「ROM-1 を受け入れない」ことになる。

### 共通の論点

- **受理しない種類（4 つの選択肢に共通）。** キャッシュの操作（15）は U14 の拒否表の CACHE ブロックに書く。ROM の契約として許すと U14 の決定を迂回する。ウォッチドッグの HAL（5）は、構造体の中身で書き込み先が決まる（RWDT なら `ioDeny` の LP_WDT）。U15 の (h1) で大域のバイトは各ステップの後に任意なので、呼び出し元は構造体の中身を前提として示せない。`memset` と `rom_systimer_hal_init`（2）は借用を渡す callee の規則が要る。`memset` の ROM 版は展開したストアの途中へレジスタで跳ぶので、(b) で証明するには飛び先の表の規則も要る。`ets_printf` はアプリが登録した出力関数を呼ぶ。
- **ROM の関数のスタック。** (b) では `.ann` の `stack` が証明される。ROM の関数は `jal t0, __riscv_save_N` で退避するので、大きな ROM の関数を (b) で証明するには `jal t0` の呼び出し（`RULE:jal-link`）の規則が要る。(a) と (c) では `stack` は契約の一部で、仮定になる。
- **割り込み。** (b) では ROM の命令もアプリの命令と同じ環境の仮定（割り込みは sp より下にだけ書く）の下にある。(a) と (c) では、ROM の実行中の割り込みも ROM-C の中で述べる。
- **ROM の大域の持ち主。** 予約側（`0x4084F5C8..0x40850000`）は起動の後も ROM のもので、`s_ticks_per_us` は周波数を変える関数（どのタスクからも呼ばれる）が書く。U15 の (h1) の扱い（各ステップの後に任意）で安全性は保たれる。ヒープ側（`0x4084E670..0x4084F5C8`）は起動の後にヒープになるので、そこへの書き込みはヒープのデータを壊す。`ro` だけを許す（質問 7）。
- **出力。** (b) の閉じた集合の結果は `proved` のままにし、ROM の ELF の名前と sha256 を出力と台帳（`evidence`）に書く（質問 4）。ROM の関数は `proved set of N` に並ぶ。
- **計測の誤り。** `coverage.py` は ROM の callee を能力なしで数えるので、42 は 23 だけ多い。U17 の最後に、ROM の ELF を読んで実装の判定を使う形に直す（U17d）。

### 比較

| 選択肢 | 信頼の根拠の変更 | Lean の変更 | 結果の語 | 増分（模型） | 空虚の扱い |
| --- | --- | --- | --- | --- | --- |
| (a) 抽象的な契約 | `Step`、`Code`、`Adequacy`（`HwExtStep`）、仮定 ROM-C | 大（前例なし） | `proved_assuming` か新しい語 | (b) の上に +7 | `ext_sat` で P4 を除く。契約の真偽は確かめない |
| (a′) 未知のセグメント | なし（`hA` の流用） | 小 | `proved_assuming` | 名目 +19 | `ets_delay_us` と UART で空虚になる。採らない |
| (b) ROM の ELF | 仮定 ROM-1（`Code.Loaded` の読み方） | なし | `proved`（閉じた集合）、`proved_assuming`（`--assume`） | +6〜+12 | 閉じた集合では仮定なし。`--assume` は今と同じ発見法 |
| (c) 組み込みの表 | (a) と同じに表を加える | 大 | `proved_assuming` か新しい語 | +10 | 表の行を人が読む |
| (d) 拒否 | なし | なし | | 0 | |

## 推奨

(b) を先に入れ、(a) は U17 の結果を見てから別の設計案にする。

1. U17a：ROM の ELF を入力にし、表の項を切り出し、ROM の関数を閉じた集合で証明する。仮定は ROM-1 だけで、Lean は変えない。戻らない ROM の関数を名前で拒否する。
2. U17b：ROM の ELF の大域を `global` で名指せるようにする（予約側は `ro` と `rw`、ヒープ側と mask ROM の `.rodata` は `ro` だけ）。
3. U17c：`__udivdi3` と `__umoddi3`。U17b の名前の解決を使うので U17b の後に行う。まず `global __clz_tab ro` で証明を試し、通らなければ ROM のバイトの上の `--assume`（`proved_assuming`）にする。
4. U17d：`coverage.py` が ROM の ELF を読み、ROM の callee を実装の判定と借用で数える。文書と数を直す。
5. `ets_delay_us`（6 関数）と UART（1 関数）は、U17 の後に (a) の設計案を出すか決める（質問 9）。

理由：(b) は ROM の関数をアプリの関数と同じ規則で証明するので、新しい種類の仮定は「チップの ROM が公開された ELF と同じ」1 つだけである。Lean の定理の形も、`proved` の意味も変わらない。今のツールが ROM の 4 関数をすでに `proved` にしたので、実現性は測定で確かめてある。(a) は `ets_delay_us` を受理できる唯一の道だが、信頼の根拠に前例のない遷移と、真偽を確かめられない契約を入れる。(b) の後に残る増分は 7 関数で、その設計は (b) の結果（ROM-1 の扱い、表の項、ROM の大域）を前提にできる。(a′) は欲しい関数で空虚になる。(c) は (b) で証明できる libgcc を仮定に回す。

## 作業単位

### U17a：ROM の ELF、表の項、閉じた集合

- 内容：`--rom ROM.elf`（`safe check` と `safe prove`）。名前の解決（アプリ、次に ROM）。`.fixed.text` の表の項を 4 バイトの関数として切り出し、`jal zero, 実装` の 1 命令でなければ拒否する。`check.rs` の ROM の拒否を「ROM の ELF のどの関数でもない行き先」に狭める。ROM の ELF の sha256 を出力と台帳に書き、`--rom` の sha256 が既知の値と違えば終了コード 3（質問 2 の (a)）。`software_reset`、`software_reset_cpu`（と、その表の項の名前 `esp_rom_software_reset_system`、`esp_rom_software_reset_cpu`）を `[call]` で拒否する（質問 6）。`trust.md` に ROM-1、`cli.md` に `--rom`。ROM の ELF をテスト用ファイルとして置く（質問 3）。
- 実際の関数（`safe prove`、閉じた集合）：
  - `cache_hal_get_cache_line_size`（`0x408051DC`、30 バイト）：`a0` が 1 より大きい（符号なし）と `abort` を呼ぶ（U11 の型の事実か入口の制約 `a0 ≤ 1` で殺す）。`a0 = 1` なら `auipc t1` + `jalr zero` で `Cache_Get_Line_Size` の表の項へ末尾呼び出し、それ以外は `li a0, 0; ret`。集合は表の項と `Cache_Get_Line_Size`（`li a0, 32; ret`）。
  - `__shiftright128`（`0x4200A8C8`、76 バイト）：48 バイトのフレームに `ra`、`s0`〜`s3` と引数を退避し、`__lshrdi3` と `__ashldi3` の表の項を `auipc ra` + `jalr ra` で呼び、結果を `or` で合わせる。集合は表の項 2 つと実装 2 つ。
  - `esp_reset_reason_init`（`0x4200B194`、228 バイト）：`esp_reset_reason_get_hint`（既存のフィクスチャ）を `jal ra` で、`esp_rom_get_reset_reason`（`rtc_get_reset_reason`、LP_CLKRST の読み出し）の表の項を `auipc ra` + `jalr ra` で呼び、理由で分岐して `s_reset_reason`（`global`）に書き、LP_AON の `0x600B1018` に 0 を書く。`.ann` の `join` は試していない。
- 終わりの確認：上の 3 つが `proved`。負例：表の項の中身が `jal zero` でない番地、`--rom` の sha256 の違い、`esp_rom_software_reset_system` を呼ぶ関数、ROM の ELF にない ROM の番地。既存の RV32 のテストと CI の `proved` が変わらない。

### U17b：ROM の大域

- 内容：`global SYM` の名前を ROM の ELF でも引く。ROM の ELF のデータの範囲（`0x4084E670..0x40850000`）の区画の大きさのあるオブジェクトを許す。`A` のない `W` の区画（`.data_*`）も含める。`dram0_rtos_reserved_start`（`0x4084F5C8`）より下は `ro` だけ。`--assume` の発見法の大域の範囲も同じに。`trust.md` の「Global variables」に ROM の大域の節を足す。
- 実際の関数：
  - `esp_clk_cpu_freq`（`0x4080096E`、30 バイト）：`ra` を退避して `esp_rom_get_cpu_ticks_per_us`（`ets_get_cpu_frequency`、`s_ticks_per_us` を読む）を呼び、結果に 1,000,000 を掛ける。呼び出し元の `.ann` は `global s_ticks_per_us ro`。
  - `rtc_clk_cpu_freq_to_xtal`（`0x40800CFE`、108 バイト）：周辺レジスタを読み書きし、最後に `ets_update_cpu_frequency` へ末尾呼び出し（`s_ticks_per_us` に書く、`rw`）。
  - `multi_heap_in_rom_init`（`0x4080582A`、12 バイト）：`addi a0, gp, -2008` の後、`multi_heap_os_funcs_init` へ末尾呼び出し（ROM の大域 `0x4084FB44` に `a0` を書く、`rw`、予約側）。`in gp` が要る。
  - `esp_rom_get_bootloader_offset`（`0x40804432`、36 バイト）：`gp` 相対のキャッシュが `-1` なら `ets_get_bootloader_offset`（ヒープ側の `g_offset_of_active_bootloader` を読む、`ro`）を呼んでキャッシュに書く。
- 終わりの確認：上の 4 つが `proved`。負例：ヒープ側の ROM の大域に `rw`、ROM の ELF にない名前。

### U17c：64 ビットの除算

- 前提：U17b（ROM の ELF の名前を呼び出し元の `.ann` で引く）と質問 7 の (a′)。`__clz_tab` は mask ROM の中の語なので、U15 の質問 6 の (a) が対象外にした「ROM の中の語」に当たる。呼び出し元（`rtc_time_us_to_slowclk` など）も U15b により同じ `global` の行を持つ。
- 内容：`__udivdi3` と `__umoddi3` を `global __clz_tab ro`（`0x4003B140`、256 バイト、`.rodata`）で検査する。ROM の ELF の中では、今の Rust はこの行を受け付け、最初の拒否は合流点の `join` だった（測定：`REJECTED __udivdi3+0xd8 ... add a join`）。U15 の (h1) により、表の読み出しは任意の値になる。値はシフト量と比較にしか使われないので、安全性はそれに依らない見込み（推定）。通らなければ、通らない理由（添字の上限、`join`、ループ）を記録し、`--assume`（ROM のバイトの上、発見法つき）で `proved_assuming` にする。
- 実際の関数：`rtc_time_us_to_slowclk`（`0x40803EA2`、150 バイト。`__udivdi3` を 3 回呼ぶ）、`__ultoa_invert`（`0x42009254`、142 バイト。`__udivdi3` と `__umoddi3` をループの中で呼ぶ）。
- 終わりの確認：2 つが `proved` か `proved_assuming`。`proved_assuming` なら出力が仮定した ROM の関数と ROM の ELF の sha256 を並べる。

### U17d：計測と文書

- 内容：`coverage.py` に `--rom ROM.elf` を足し、ROM の行き先を実装の判定と借用で数える（`CALL:rom` を `CALL:rom-csr`、`CALL:rom-deny`、`CALL:rom-cap` などに分ける）。`coverage.md` に「U17 の後」。この文書に各単位の完了を記録する。
- 終わりの確認：`coverage.py` の自己検査が通り、42 の内訳の表が再現される。

## 人間が決めること

1. 方式
   - (a) 抽象的な契約（`Step` の新しい遷移、`HwExtStep`、仮定 ROM-C）
   - (b) ROM の ELF のバイトをセグメントにする。閉じた集合は `proved`、`--assume` は `proved_assuming`（推奨。先に入れる）
   - (c) 組み込みの表
   - (d) 拒否を続ける
2. ROM-1 とチップの版
   - (a) ROM-1 を受け入れ、`esp32c61_rev100_rom.elf` の sha256 を道具に固定する。v1.1 のチップについて ROM のバイトが同じかは分からないと `trust.md` に書く（推奨）
   - (b) (a) に加え、Phase 6 の後半で実機の ROM を読み出して（`esptool` の `dump_mem` などで）ELF と比べる。実機を使うので人間が行う
   - (c) v1.1 の ROM の ELF が公開されるまで待つ
3. ROM の ELF の置き方
   - (a) `tests/rv32/fixtures/` に `git add -f` で置く（452,980 バイト、Apache-2.0）。フィクスチャの ELF と同じ扱いで、CI はネットワークに依らない（推奨）
   - (b) CI が `tools.json` の URL から取り、sha256 を確かめる
4. 結果の語
   - (a) (b) の閉じた集合は `proved` のまま。出力と台帳に ROM の ELF の名前と sha256 を書く（推奨。フラッシュのバイトについての `Code.Loaded` と同じ種類の仮定のため）
   - (b) ROM を含む結果に新しい語（`proved_rom` など）を使う
5. 表の項（`__call_X`）
   - (a) Rust が 4 バイトの関数として切り出し、`jal zero` の 1 命令であることを確かめる。署名は実装の `.ann` をそのまま使う（推奨）
   - (b) 表の項にも `.ann` を書かせる
   - (c) 表の項と実装を 1 つの関数（2 つの範囲）にする。`Fn` の形が変わる
6. 戻らない ROM の関数（IO-3）
   - (a) `software_reset`、`software_reset_cpu` とその別名を Rust で拒否し、`coverage.py` の `NORETURN_NAMES` にも足す（推奨）
   - (b) LP_AON のリセットの語を拒否表に足す。拒否表はブロック単位なので語単位の項が要り、RV32 の信頼の根拠の変更になる。LP_AON の他の語に書く既存の `proved` の関数（`esp_reset_reason_set_hint` など）を壊さない形にする必要がある
   - (c) (a) と (b) の両方
7. ROM の大域（U15 の質問 6 の (a) を変える）
   - (a) ROM の ELF のデータの範囲（`0x4084E670..0x40850000`）の大きさのあるオブジェクトを `global` で名指せる。`0x4084F5C8` より下（起動の後にヒープになる）は `ro` だけ
   - (a′) (a) に加え、mask ROM の `.rodata` の大きさのあるオブジェクト（`__clz_tab` など）を `ro` だけで名指せる。U15 の (h1) により読み出しは任意の値になる（推奨。(a) を含み、質問 8 の (a) の前提）
   - (b) 予約側（`0x4084F5C8..0x40850000`）だけ。増分 −2（`ets_get_bootloader_offset` の 2 関数）
   - (c) U15 の決定のまま、ROM の大域は名指せない。増分 −6
8. 64 ビットの除算
   - (a) `global __clz_tab ro` で証明を試し、通らなければ `--assume` で `proved_assuming`。質問 7 の (a′) が前提（推奨）
   - (b) 証明できるまで扱わない。増分 −2
9. `ets_delay_us` と UART（(a) の時期）
   - (a) U17 の後に (a) の設計案を出して決める（推奨）
   - (b) U17 に含める
   - (c) 扱わない。`ets_delay_us` を呼ぶ 6 関数は拒否のまま
10. 受理しない種類の記録
    - (a) キャッシュ（`ioDeny`）、ウォッチドッグ（構造体のポインタ）、借用を渡すもの、ヒープ、`ets_printf` を拒否のままにし、`coverage.py` で別の阻害要因として数える（推奨）
    - (b) キャッシュの `Cache_*` を契約で許すかを別に議論する（U14 の拒否表の変更）

## 分からないこと

- v1.1 のチップの mask ROM が `esp32c61_rev100_rom.elf` と同じか。`eco4.ld` の「eco4 fixed」が ROM のバイトの違いを意味するのか、ROM の外の修正を意味するのかを読んでいない。M5Stack Core Matrix のチップの版も確かめていない。
- フィクスチャの最小版が v1.0 であること。`sdkconfig.defaults` に指定がないことと Kconfig の既定から推定した。
- ROM の ELF の `.data_*` の区画に `A` がない理由。ROM の起動処理が初期値を書くと推定したが、ROM のソースは読んでいない。
- 表の項の行き先がすべて `.text` の関数の先頭か。表の 1363 項がすべて `jal zero` であることは数えたが、行き先は数えていない。
- `__udivdi3` が今の規則で証明できるか。`global __clz_tab ro` の行は受け付けられ、最初の拒否は `+0xd8` の合流点だった（測定）。`join` を書き足した先（添字の上限、他の合流点）は試していない。
- (b) で Lean を変えなくてよいこと。Lean の検査器と定理がセグメントの出所を見ないことからの推定で、2 つの ELF のセグメントを持つモジュールは作っていない。
- (a) の Lean の量。前例がなく、設計の筋だけを書いた。
- 42 の内訳の「受理の見込み」は ROM の実装の逆アセンブルと模型の判定によるもので、呼び出し元の `.ann` は書いていない。+6〜+19 は模型の上限である。
- `wdt_hal_*` の呼び出し元のうち、どれが MWDT（TIMG、拒否表にない）でどれが RWDT（LP_WDT、拒否表にある）かは数えていない。
- `esp-rom-elfs` の ELF に、リポジトリの Apache-2.0 と別の条項があるか。

## U17a の完了

2026-12-06。人間は推奨の答えをすべて選んだ（`AGENTS.md` の「U17 の方式」）。その (b) のうち U17a（ROM の ELF、表の項、閉じた集合、リセットする関数の拒否）を入れた。U17b〜d はしていない。Lean は 1 行も変えていない（信頼の根拠の `RV32/{Step,Spec,Isa,Compressed,Machine,Adequacy,Sem}.lean`、共有の `lean/NoCompiler/Typed/`、`lean::audit` が固定する文面のどれも）。RV64 と AArch64 の経路も変えていない。CI は走らせていない（push していない）。

### ROM の ELF の確認

- `esp32c61_rev100_rom.elf` の sha256 は `c4ee94d3a8e335da4ef5f30a8a1ebb9691e639f1c773f484e9ba721aa1557c2e` で、この文書の値と一致した（測定）。
- アーカイブ `esp-rom-elfs-20260528.tar.gz` の sha256 は `caa463d3cbef2430a5a35847c1d9f2f152403b17a802050927ff60c8da54fe46`。ESP-IDF v6.1.1 の `tools/tools.json` を `raw.githubusercontent.com` から取り直し、`esp-rom-elfs` の版 `20260528` の値と一致することを確かめた。取り直した `tools.json` は、設計のときに取ったものとバイト単位で同じだった。アーカイブから ELF を取り出し直しても sha256 は同じだった。
- ELF は `tests/rv32/fixtures/esp32c61_rev100_rom.elf` に `git add -f` で置いた。URL、2 つの sha256、ライセンス（リポジトリの Apache-2.0）、日付は隣の `esp32c61_rev100_rom.txt` に書いた。
- ROM の ELF の実行可能な区画（`.fixed.text`、`.init.text`、`.text`）は、どれも mask ROM の `0x40000000..0x40040000` に入る。

### 入れたもの

- `--rom ROM.elf`（`safe check` と `safe prove`）。sha256 を `crates/nocompiler-typed/src/rv32/rom.rs` に固定し、違うファイルは終了コード 3 で拒否する。文面は `[rom] sha256 … is not that of esp32c61_rev100_rom.elf (c4ee…), the only ROM image accepted`。riscv32 でない入力に `--rom` を付けると終了コード 2。
- 名前の解決（`mod.rs` の `read_function`）。`--function` と `--assume` の名前について、アプリの ELF に区画の中の `STT_FUNC` がなければ ROM の ELF で引く。アプリの ELF が ROM の関数に付ける名前は表の項の番地の絶対記号で、`NOTYPE` のもの（`rtc_get_reset_reason`、`Cache_Get_Line_Size`）と、`FUNC` で大きさ 42 のもの（`__lshrdi3`、`__ashldi3`）がある。どちらもアプリのバイトを指さないので、ROM で引く。アプリの ELF が読めないときは ROM で引かない。`--rom` がなく、名前がアプリの ELF で ROM の番地を指すなら、文面は `--rom` を渡すよう書く。
- 表の項（`rv32_elf::stub`）。番地が ROM の `.fixed.text` にあり、4 バイトが 32 ビットの `jal zero, 実装` の 1 命令に解読でき、その番地の記号が 1 つ（`__call_X`）のときだけ表の項とする。集合の関数の呼び出し先（`call_targets`）が表の項で、`jal` の行き先が集合の関数か仮定の callee の入口なら、表の項を 4 バイトの関数として集合に足す。署名は実装の `.ann` のヘッダで、`[at ..]` のブロックは捨てる（表の項は 1 命令なので要らず、実装のオフセットは表の項にない）。記録の名前は `__call_X`、ヘッダの名前は実装の名前と照合する（`infer::build_as`）。表の項の `jal zero` は実装への末尾呼び出し（U12）として検査される。足した表の項は `SetChecked::stubs` にあり、出力では与えた関数の後に 1 行ずつ並び、集合の一覧（`set`）にも入る。
- チップをリセットする関数（質問 6 の (a)）。`software_reset`、`software_reset_cpu` と表の項 `__call_software_reset`、`__call_software_reset_cpu` の番地を ROM の ELF で引き、名指し（`--function`、`--assume`。`REJECTED [set] \`software_reset\` resets the chip …`）と呼び出し（`[call]`）を拒否する。アプリの名前 `esp_rom_software_reset_system` と `esp_rom_software_reset_cpu` は表の項と同じ番地なので、番地で判定すれば別名もすべて含む。
- 拒否の文面（`check::CallNames`）。ROM の番地への呼び出しが集合にないとき、`--rom` がなければ ROM の ELF を渡すよう書く。表の項の実装が集合にないときは、`--function X --ann FILE.ann` か `--assume X=FILE.ann` を書く。リセットする関数なら、名前で拒否したと書く。表の項でも ROM の関数でもない番地なら、その旨を書く。`check.rs` の ROM の拒否は、もともと Rust の文面だけにあった（判定は「表にない行き先」）。今回変えたのも文面だけである。
- ROM の関数の `.ann` は `global` と `__global_pointer$` を使えない。ROM の大域は U17b の範囲なので、U17b の規則（ヒープ側は `ro` だけ）を入れる前に名指せる道を作らないためである。
- 出力。像に ROM のバイトがある結果は、行に `rom esp32c61_rev100_rom.elf sha256 c4ee…` を書き、行（`--out`）と台帳の `evidence` に `rom`（`file`、`name`、`sha256`）を入れる。台帳の `meaning` に ROM-1 の 1 文を足した。`--rom` を渡しても像に ROM のバイトがなければ書かない（その結果は ROM-1 に依らない）。
- `docs/isa/trust.md` に「The ROM」の節と仮定 ROM-1 を足し、ROM の呼び出しを常に拒否すると書いていた 4 箇所を直した。`docs/typed/cli.md` に `--rom` の節を足した。
- `scripts/rv32/coverage.py` の `NORETURN_NAMES` に、リセットする関数とアプリの別名の 4 つを足した。

### 2 つの ELF のセグメント

Lean の検査器と定理は、セグメントがどのファイルから来たかを見ない。生成するモジュールの `code` は、アプリの関数、ROM の実装、表の項のセグメントを並べたもので、`theorem disjoint : code.Disjoint = true := by decide +kernel` と `theorem loaded : ∃ m, code.Loaded m` がそのまま通る。3 つの対象を 1 つの集合にした試し（12 セグメント）では、セグメントの基底は `0x4200b194`、`0x4200b174`、`0x40000018`、`0x4001da62`、`0x4200a8c8`、`0x40000910`、`0x4002f178`、`0x4000087c`、`0x4002f1a2`、`0x408051dc`、`0x40000614`、`0x4002ae14` だった（フラッシュ、IRAM、ROM の表、ROM の `.text`）。`pre_sat` の証拠（`witness::find_in`）も、ROM のセグメントを含む像について見つかり、Lean が受理した。`Protected` は、スタックと書き込める範囲が ROM のバイトとも交わらないことを、ほかのセグメントと同じく述べる。

### 証明した関数（測定）

2026-12-06、手元（macOS arm64）、`--mem 4G --timeout 600`。公理はどれも `propext`、`Classical.choice`、`Quot.sound`。

| 集合（与えた関数と、足された表の項） | 結果 | 時間 |
| --- | --- | --- |
| `cache_hal_get_cache_line_size`、`Cache_Get_Line_Size`、`__call_Cache_Get_Line_Size` | 3 つとも `proved` | 12.7 s |
| `__shiftright128`、`__lshrdi3`、`__ashldi3`、`__call___ashldi3`、`__call___lshrdi3` | 5 つとも `proved` | 17.4 s |
| `esp_reset_reason_init`、`esp_reset_reason_get_hint`、`rtc_get_reset_reason`、`__call_rtc_get_reset_reason` | 4 つとも `proved`（`global writes s_reset_reason`、`peripheral writes LP_AON`） | 17.1 s |
| `cache_hal_get_cache_line_size`、`__call_Cache_Get_Line_Size`、仮定 `Cache_Get_Line_Size` | 2 つとも `proved_assuming` | 14.5 s |
| 上の 3 つの集合を 1 つにしたもの（12 関数） | 12 とも `proved` | 53.2 s |

`.ann` は `tests/rv32/fixtures/` に置いた（呼び出し元 3 つと ROM の関数 4 つ。`esp_reset_reason_get_hint.ann` は既存）。

- `cache_hal_get_cache_line_size.ann`：`where 0 ≤ l ∧ l ≤ 1` で `abort` への経路を殺す（U11、U13）。
- `__shiftright128.ann`：`stack 48`。`n` を `sp + 12` に退避して読み戻す。
- `esp_reset_reason_init.ann`：`global s_reset_reason rw` と `stack 16`、合流点 7 つに `join`。`a3` は `s_reset_reason` へのストアの基底 `0x40809000` で、`join` に `a3: int(1082167296)` と書く。`s0`（ヒントの値）は保存レジスタなので `join` に書けず、書かなくても通った。分岐の木は表を使わない比較だけだった。
- ROM の 4 つは設計のときの一時ファイルと同じ署名にした（`__lshrdi3` と `__ashldi3` は合流点 2 つに `join`）。

### テスト

- `crates/nocompiler-rv/tests/rv32_elf.rs` の `a_jump_table_entry_is_one_jal_zero`：`__call_Cache_Get_Line_Size` を読み、`0x4000080c`（表の中の `c.unimp`）、`.text` の番地、アプリの ELF を拒否する。
- `crates/nocompiler-typed/tests/rv32_check.rs`（Lean なし）：固定した sha256 以外の拒否、表の項が実装の署名で集合に入ること（基底、callee、セグメントの重なりなし）、`--rom` なしの文面、ROM の関数を含まない集合に `rom` が付かないこと、実装を仮定した場合、実装が集合にない場合の文面、末尾呼び出しを `__call_software_reset` に向けたアプリの ELF（`0x408051f2` の `jalr` の即値を書き換えたもの）の `[call]`、`software_reset` と `software_reset_cpu` の名指しと仮定の拒否。末尾呼び出しを `0x4000080c`（表の中の `c.unimp`）に向けた ELF では、表の項でも ROM の関数でもない番地として `[call]` になる。リセットする関数を呼ぶ実際の関数（`rtc_brownout_isr_handler` など 3 つ）は、どれも先にレジスタを通した呼び出しで拒否されて `[call]` の位置に届かないので、書き換えた ELF で確かめた。
- `crates/nocompiler-cli/tests/rv32.rs`：`safe_check_and_prove_refuse_rom_misuse`（Lean なし。違う sha256 で 3、`--rom` なしの表の項への呼び出しで 1、`--rom` なしの ROM の関数の名前で 3、`software_reset` の名指しと仮定で 1、riscv32 でない入力に `--rom` で 2）と `safe_prove_proves_callers_of_rom_functions`（Lean が要る。上の 3 つの集合と仮定の場合。各行の `proved` と `rom` の文面、モジュールのセグメントの数と `0x4000` の基底、`disjoint` と `loaded`、台帳の `rom` と `set`）。手元で 32.8 s（CI の `core` に足される Lean の実行は 4 回）。既存の `safe_prove_refuses_an_assumed_callee_it_cannot_screen` の ROM の例の文面を新しいものに替えた。
- 手元の結果：`cargo test --locked --release -p nocompiler-typed -p nocompiler-rel -p nocompiler-rv --no-fail-fast` は 192 件成功、1 件失敗。失敗は既知の `decoder_agrees_with_llvm_mc`（手元の LLVM 23 の件、`AGENTS.md` のベースライン）。`NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --locked --release -p nocompiler-cli --test rv32` は 34 件すべて成功（2 分 34 秒）。`cargo fmt --all --check` と `cargo clippy --release --workspace --all-targets -- -D warnings` は通った。禁止語の数は 4 のまま。
- フィクスチャの一括証明：`tests/rv32/fixtures/` の 108 個の `.ann` を、`--rom` を付けた `safe prove` で 1 つずつ証明した（集合の外と言われた callee と、表の項の実装を足しながら）。107 個が `proved`。残る 1 個は `nc_sum_contradiction.ann` で、`nc_sum` の矛盾した署名の負例であり、その名前の関数がないので U17a の前の一括証明でも同じ結果だった。新しい 7 個の `.ann` は、ROM の 4 関数を単独で、呼び出し元 3 つを ROM の callee との集合で `proved` にした。

### 計測（`coverage.py`）

`NORETURN_NAMES` を足した前後で、ROM の callee の行の「新しく受理されうる」は 42 のまま、唯一の阻害要因が ROM である関数は 49 から 48、`CALL:noreturn` は 116 から 119 関数、ROM への呼び出し箇所は 312 から 310 になった。自己検査は通った。`coverage.md` は U17d で直す。

### 設計案からの違い

- リセットする関数は、呼び出しだけでなく名指し（`--function`、`--assume`）も拒否した。名指しを許すと、`safe prove --rom … --function software_reset` が「戻る」と `proved` を出す。
- 表の項は出力に 1 行ずつ並べ、集合の一覧に入れた。定理が表の項についても述べるためである。
- ROM の関数の `.ann` の `global` を禁じた（上記）。設計案は U17b で ROM の大域を入れるとしたが、U17a の間の扱いを書いていなかった。
- 表の項の実装が集合になければ、表の項は足さず、呼び出しを `[call]` で拒否する（文面は実装の名前を書く）。設計案はこの場合を書いていなかった。
- `check::ROM`（`0x40000000..0x40800000`）は文面の判定にだけ使い、変えていない。mask ROM の範囲（`0x40040000` まで）とは違うが、判定には使わない。

### 残ること

- CI。push していないので、`core` で新しいテストが走るかは未確認。
- ROM-1 の v1.1 のチップ（分からないことの 1 番目）は変わらない。
- U17b（ROM の大域）、U17c（64 ビットの除算）、U17d（計測と文書）。

## U17b の完了

2026-12-06。質問 7 の (a′) のとおり、ROM の ELF の大きさのあるオブジェクトを `global` の行で名指せるようにした。U17a で入れた「ROM の関数の `.ann` は `global` と `__global_pointer$` を使えない」という制限は外した。U17c と U17d はしていない。Lean は 1 行も変えていない（信頼の根拠、共有の `Typed`、`lean::audit` が固定する文面のどれも）。RV64 と AArch64 の経路も変えていない。CI は走らせていない（push していない）。

### 入れたもの

- `rom::Rom::global`（`crates/nocompiler-typed/src/rv32/rom.rs`）。ROM の ELF の、その名前のただ 1 つの `STT_OBJECT` で、大きさが 0 でなく区画からはみ出さないもの。バイトがすべて ROM のデータ（`rom::DATA`、`0x4084E670..0x40850000`）にあるか、すべて mask ROM（`rom::MASK`、`0x40000000..0x40040000`）の実行可能でない区画にあるときだけ受け付ける。ROM のデータでは、すべてのバイトが `rom::HEAP_END`（`0x4084F5C8`）以上なら `rw` も許し、1 バイトでもそれより下なら `ro` だけ。mask ROM は `ro` だけ。それ以外（`.bss_shared_bufs` の `g_shared_buffers`、`.stack_pro`、番地 0 の `.eh_frame`）は拒否する。
- 判定は番地だけで行い、ROM の ELF の区画の属性は見ない。設計のときに見つけた `.data_*`（`W` だけで `A` がない、`s_ticks_per_us` の `.data_ets_delay`）はこれで受け付ける。逆に、属性で判定すると誤る例が 2 つあった。mask ROM の中の `.rodata.interface`（`0x4003FD40..`）は `W` を持つので、`SHF_WRITE` で判定すると `global crc16_le_table_ptr rw` が通る。ヒープ側の `.bss_ets` は `WA` なので、`g_offset_of_active_bootloader rw` が通る。
- `rv32_elf::object_in_section`（`object` から「割り当てられる区画」の条件を外したもの）、`Object` の `allocated` と `executable`、`rv32_elf::defined_symbols`（その名前の定義された記号の一覧）。`object` の判定と文面は変えていない。
- `ann::GlobalObj` の `writable` と `section` を `ro_only: Option<String>`（`rw` を拒否する理由）に替えた。ファームウェアの区画に `SHF_WRITE` がないときの文面は前と同じ。
- 名前の解決（`mod.rs` の `parse_ann`、`rom::firmware_global`）。
  - ROM の関数の `.ann`：ROM の ELF だけで引く。ROM のコードはファームウェアの番地を知らない。
  - ファームウェアの関数の `.ann`：ファームウェアに区画の中の `STT_OBJECT` がその名前であれば、それを使う（`object` が拒否するものでも ROM には行かない）。`--function` の名前の解決（アプリ、次に ROM）と同じ。なければ ROM の ELF で引く。そのとき、ファームウェアにその名前の別の記号（ESP-IDF の ROM のリンカスクリプトが作る絶対記号など）があり、番地が ROM のオブジェクトと違えば、曖昧として拒否する。
  - `--rom` がなく、ファームウェアのその名前の絶対記号が ROM のデータか mask ROM を指すときは、ROM の ELF を渡すよう文面に書く。
  - `__global_pointer$` は、ROM の関数の `.ann` でもファームウェアの ELF で引く。実行時の gp はファームウェアが入れた値である。
- `--assume` の発見法は署名の定数の範囲を読むので、ROM の大域を名指した `.ann` の範囲もそのまま使う。コードの変更は要らなかった（テストで確かめた）。
- `docs/isa/trust.md`：「The ROM」の U17a の行を直し、「Global variables」に ROM の大域の節（2 つの範囲と表、番地で決めること、名前の解決、ヒープ側のオブジェクトと `Sig.Pre`）を足した。`docs/typed/cli.md` の `--rom` の節の行を直した。

### 設計案と指示からの違い

- mask ROM の側は、設計案の「`.rodata`」より広く、mask ROM の範囲の実行可能でない区画すべて（`.rodata.interface` を含む）を `ro` だけで受け付けた。どれも書き換えられず、(h1) により読み出しは任意の語なので、区画の名前で分ける理由がないためである。
- ROM の ELF のオブジェクトのうち、2 つの範囲の外にあるもの（`.bss_shared_bufs`、`.stack_pro`、`.eh_frame`）は拒否した。設計案はこの場合を書いていなかった。
- 対象の `rtc_clk_cpu_freq_to_xtal` は証明できなかった（下の「対象のうち証明できなかったもの」）。
- 名前の解決は、両方の ELF にある名前を拒否せず、ファームウェアを先に引いた（次の節）。

### 名前の解決についての判断（指示からの違い）

指示は「両方で引けたら曖昧として拒否する」だった。調べると、ファームウェアと ROM の ELF の両方に大きさのあるオブジェクトがある名前が 11 個あった（`s_intr_handlers`、`esp_flash_default_chip`、`__lock___*` の 9 個）。そのうち `s_intr_handlers` は既存のフィクスチャ `intr_handler_get.ann` と `intr_handler_set.ann` が名指している（ファームウェアの `0x40808d28`、ROM の `0x4084f4c8`）。両方で引けたら拒否すると、この 2 つは `--rom` を付けた一括証明で通らなくなり、ROM の関数と同じ集合にも入れられない。そこで上のとおり、関数の名前と同じ「ファームウェアに定義があればそれ」の規則にした。ファームウェアのコードからその名前が指すのはファームウェアのオブジェクトであり、定理は範囲を数で述べるので、どちらを選んでも誤った定理にはならない（意図と違えばアクセスが範囲の外に出て拒否されるか、U15b の覆いが通らない）。ROM の側を数で書くこともできる（`borrow 1082455240 ↦ bytes[256] ro`）。ファームウェアの絶対記号が ROM のオブジェクトと違う番地を指すものは、両方の ELF を比べて 0 個だった（同じ名前の絶対記号 152 個はすべて同じ番地）。この場合の拒否は単体テストで、ROM の ELF と作った記号の一覧で確かめた。

### 証明した関数（測定）

2026-12-06、手元（macOS arm64）、`--mem 4G --timeout 600`。公理はどれも `propext`、`Classical.choice`、`Quot.sound`。最初の行のほかは、Lean のキャッシュが温まった後の時間で、U17a の表（冷えた実行を含む）とそのまま比べられない。

| 集合（与えた関数と、足された表の項） | 結果 | 時間 |
| --- | --- | --- |
| `esp_clk_cpu_freq`、`ets_get_cpu_frequency`、`__call_ets_get_cpu_frequency` | 3 つとも `proved` | 12.8 s（Lean のキャッシュが冷えた最初の実行） |
| `multi_heap_in_rom_init`、`multi_heap_os_funcs_init`、`__call_multi_heap_os_funcs_init` | 3 つとも `proved` | 1.7 s |
| `esp_rom_get_bootloader_offset`、`ets_get_bootloader_offset`、`__call_ets_get_bootloader_offset` | 3 つとも `proved` | 2.9 s |
| `ets_update_cpu_frequency`（単独） | `proved` | 1.5 s |
| 上の 4 つを 1 つにしたもの（10 関数） | 10 とも `proved` | 6.5 s |
| `__esp_sys_init_fn_init_bootloader_offset`、`esp_rom_get_bootloader_offset`、`ets_get_bootloader_offset`、`__call_ets_get_bootloader_offset` | 4 つとも `proved` | 3.8 s |

生成したモジュールの `fn.sig` には、`s_ticks_per_us` が `base := 1082456972`（`0x4084FB8C`）、`len := 4`、`mode := .rw`（`ets_update_cpu_frequency`）か `.ro` で、`g_offset_of_active_bootloader` が `1082451580`（`0x4084E67C`）の `.ro` で出る。

`.ann` は `tests/rv32/fixtures/` に置いた（呼び出し元 4 つと ROM の関数 4 つ）。

- `esp_clk_cpu_freq.ann`：`global s_ticks_per_us ro`、`stack 16`。ファームウェアに `s_ticks_per_us` の記号はないので ROM の ELF で引く。
- `multi_heap_in_rom_init.ann`：`in gp: int(__global_pointer$)`、`global s_multi_heap_os_funcs rw`（`0x4084FB44`、予約側）。`a0 = gp - 2008` はファームウェアの `multi_heap_os_funcs` の番地だが、callee はそれを語として書くだけなので能力は要らない。
- `esp_rom_get_bootloader_offset.ann`：`in gp`、`global offset_of_active_bootloader.0 rw`（`gp - 2028`、ファームウェアのキャッシュ）、`global g_offset_of_active_bootloader ro`（ヒープ側）、`+0x1c` に `join a0: int`。
- `__esp_sys_init_fn_init_bootloader_offset.ann`：同じ 2 つの `global` と `stack 48`（自分の 32 と callee の 16）。「42 の内訳」の ROM の大域の 6 関数の 1 つだが、U17b の 4 つの対象には入っていなかった。ヒープ側の ROM の大域を孫の callee が読む例として足した。
- ROM の関数 4 つ（`ets_get_cpu_frequency`、`ets_update_cpu_frequency`、`multi_heap_os_funcs_init`、`ets_get_bootloader_offset`）は、どれも `lui a5` と `lw`/`sw` と `ret` の 3 命令で、`global` の行 1 つ。

### 対象のうち証明できなかったもの

- `rtc_clk_cpu_freq_to_xtal`：`ets_update_cpu_frequency` を集合に入れ、`global s_ticks_per_us rw` と `where 0 < d ∧ d < 2^32`（`abort` への経路を殺す）を書くと、残る拒否は `+0x5e` の `[rank]` だけになった（測定）。これは PCR の `0x60096120` のビット 0 が落ちるまで回る待ちのループで、窓の読み出しは毎回任意の語なので `decreases` が書けない。ROM の大域とは関係がなく、U17b では扱わない。`rtc_clk_cpu_freq_to_rc_fast` も同じ待ちのループを持つ。設計の「42 の内訳」はこの 2 つを受理されうると数えた。模型（`coverage.py`）がこの待ちのループをどう扱うかは確かめていない。U17d で計測を直すときに確かめる。
- その代わりに、`A` のない `.data_*` の区画のオブジェクトへの `rw` は、`ets_update_cpu_frequency` を単独で証明して確かめた。

### テスト

- `crates/nocompiler-typed/src/rv32/rom.rs` の単体テスト：`HEAP_END` が ROM の ELF の `_dram0_rtos_reserved_start` と等しいこと。名前の解決（ファームウェアのオブジェクトが優先、ROM の番地の絶対記号なら ROM、違う番地なら曖昧、`--rom` なしの文面）。番地による判定（`.data_*` の予約側は `rw` 可、`.bss_ets` のヒープ側、`__clz_tab`、`.rodata.interface` は `ro` だけ、`.bss_shared_bufs` と大きさのない記号の拒否）。
- `crates/nocompiler-typed/tests/rv32_check.rs`（Lean なし）：8 関数の閉じた集合がすべて受理され、`global_names` が ROM の番地を持つこと。同じ名前 `s_intr_handlers` がファームウェアの関数ではファームウェアの、ROM の関数では ROM のオブジェクトになり、後者の `rw` がヒープ側の理由で拒否されること。`rw` の拒否（ヒープ側、`.rodata`、`.rodata.interface`）と `ro` の受理、範囲の外、大きさのない名前、ない名前（ROM の関数とファームウェアの関数）、`--rom` なしの `s_ticks_per_us`。仮定した `ets_get_cpu_frequency` が `global` の行があれば発見法を通り、なければ `reads 0x4084fb8c ... in no global variable of the signature` で拒否されること。
- `crates/nocompiler-cli/tests/rv32.rs`：`safe_prove_proves_callers_of_rom_functions` に上の 10 関数の集合を 1 つ足した（Lean の実行は 1 回増える）。モジュールに ROM の大域の範囲が出ることも確かめる。`safe_check_and_prove_refuse_rom_misuse` にヒープ側の `rw`（終了コード 3）を足した。
- 手元の結果：`cargo test --locked --release -p nocompiler-typed -p nocompiler-rel --no-fail-fast` は 164 件成功、失敗 0、ignored 1。`NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32` は 34 件すべて成功（テストの実行は 126 s）。`cargo fmt --all --check` と `cargo clippy --release --workspace --all-targets -- -D warnings` は通った。禁止語の数は 4 のまま。
- フィクスチャの一括証明：`tests/rv32/fixtures/` の 116 個の `.ann` を、`--rom` を付けた `safe prove` で 1 つずつ証明した（集合の外と言われた callee と、表の項の実装を足しながら）。115 個が `proved`。残る 1 個は U17a と同じ `nc_sum_contradiction.ann`（その名前の関数がない負例）。新しい 8 個も、`s_intr_handlers` を名指す `intr_handler_get.ann` と `intr_handler_set.ann` も `proved`。

## U17c の完了

2026-12-06。質問 8 の (a) のとおり、まず `global __clz_tab ro` で `__udivdi3` と `__umoddi3` の証明を試した。今の規則では通らなかったので、ROM のバイトの上の契約を `--assume` で仮定し、`rtc_time_us_to_slowclk` を `proved_assuming` にした。もう 1 つの対象の `__ultoa_invert` は、2 つを仮定しても検査を通らない。Lean は 1 行も変えていない。検査器の規則も変えていない（`.ann` とテストだけ）。CI は走らせていない（push していない）。

### 除算が証明できない理由（測定）

- `__udivdi3`（862 バイト）と `__umoddi3`（850 バイト）は、ループも呼び出しも持たない。合流点はそれぞれ 18 と 21 あり、検査器はそのすべてに `join` を求める。すべてに `join a0: int, a1: int` を書くと、残る拒否は `__clz_tab` を読む `lbu` の 3 か所だけになる（`__udivdi3` の +0x2e、+0xee、+0x236、`__umoddi3` の +0x2e、+0xe2、+0x1fa）。文面は `[load] the 1-byte access at vN + 1073983808 is not known to end inside the range [1073983808, 1073983808 + 256)` である。
- 添字は `d >> k` である。`k` は 1 つの経路では `8 × (255 < d)`（`sltu` の後に `slli 3`）、残る 2 つの経路では 16 と 24 で、3 つの経路は `srl` の前で合流する。`Form::Srl` はシフト量が定数のときだけ結果に上限を与え、そうでなければ任意の語にする（`any_ty`）。`sltu` の結果は 0 か 1 で、オペランドとの関係を持たない（`Form::Bool`）。`srl` と `lbu` の間に注釈を置ける合流点はないので、どの `.ann` でも添字の上限を書けない。証明するには検査器の規則（シフト量が変数の `srl` の型か、比較の結果とオペランドの関係）を変える必要があり、U17c の範囲の外なので変えていない。
- 添字はどの経路でも 256 未満である。除数が 0 でも、`divu` が全ビット 1 を返して `k = 24` になり、添字は 255 になる。これは逆アセンブルを読んだ推定で、検査器も発見法も確かめていない（発見法は定数の番地のアクセスしか見ず、添字付きの `lbu` は見ない）。

### 入れたもの

- `tests/rv32/fixtures/__udivdi3.ann`、`__umoddi3.ann`：`--assume` 用の署名。`[lo, hi, dlo, dhi]`、`in a0..a3`、`global __clz_tab ro`、`out a0: int, a1: int`、`stack 0`。本体は検査できないので、合流点の `join` は書かず、拒否の理由をコメントに書いた。
- `tests/rv32/fixtures/rtc_time_us_to_slowclk.ann`：`where 1 ≤ p ∧ p < 2^32` で `__assert_func` への経路を殺し（U11）、`global __clz_tab ro`（U15b：callee の大域を呼び出し元も名指す）、合流点 1 つに `join a0: int, a1: int`、`stack 32`。`__clz_tab` はファームウェアに記号がないので ROM の ELF で引く（U17b）。この行がないと `[call] the callee \`__call___udivdi3\` touches a global variable this function does not lend` で拒否される。
- 発見法は 2 つの除算の ROM のバイトを通した。呼び出しもループも定数の番地のアクセスもないためである。
- コードの変更はない。`--rom` と `--assume` の組み合わせ（表の項を足し、実装を仮定する）は U17a のまま動いた。

### 証明した関数（測定）

2026-12-06、手元（macOS arm64）、`--mem 4G --timeout 600`。公理はどれも `propext`、`Classical.choice`、`Quot.sound`。

| 集合（与えた関数と、足された表の項） | 仮定 | 結果 | 時間 |
| --- | --- | --- | --- |
| `rtc_time_us_to_slowclk`、`__call___udivdi3`、`__call___umoddi3` | `__udivdi3`、`__umoddi3` | 3 つとも `proved_assuming` | 22.3 s |
| `cache_hal_get_cache_line_size`、`rtc_time_us_to_slowclk` と表の項 3 つ | `Cache_Get_Line_Size`、`__udivdi3`、`__umoddi3` | 5 つとも `proved_assuming` | 16.4 s |

出力の行は、仮定した ROM の関数を番地と署名つきで並べ（`assumes __udivdi3@0x40031036: fn __udivdi3 [lo, hi, dlo, dhi] ... borrow 1073983808 ↦ bytes[256] ro ...`）、`rom esp32c61_rev100_rom.elf sha256 c4ee…` を書く。台帳は `callees_assumed` に 2 つの関数（番地、大きさ、署名）を、`evidence.rom` に ROM の ELF の名前と sha256 を入れる。設計案の終わりの確認（「出力が仮定した ROM の関数と ROM の ELF の sha256 を並べる」）を満たす。

### `__ultoa_invert` が通らない理由

- 測定：数字を書くバッファの位置は `s3` にあり、ループの中で `addi s3, s3, 1` と `sb s2, -1(s3)` に使われる。`s3` は呼び出しをまたいで残る保存レジスタで、`inv` と `join` は保存レジスタの型を書かせない（`s3 cannot be annotated (x0 is 0; ra, sp, gp, tp and s0 to s11 keep their entry values)`）。そのため `s3` はループの頭で任意の語になり、ストアが `[store] the address v35 - 1 is not known to be at or above the range's start s` で拒否される。試した `inv` は 1 つの形（`inv [m] where 0 ≤ m ∧ m < 64 decreases 64 − m`）だけである。
- 推定：`s3` に型を書けても、ループは前の商が基数以上のあいだ回る。商は `__udivdi3` の出力で、安全性だけの契約では `int` である。基数は変数（`a3 & 31`）なので、商が値の半分以下であることは線形の式で書けず、桁の数（基数 2 以上で 64 以下）は対数なので測度にも添字の上限にもならない。基数が 0 か 1 なら実際に終わらないので、署名には `2 ≤ b` も要る。

### 設計案からの違い

- 設計案は `rtc_time_us_to_slowclk` が `__udivdi3` を 3 回呼ぶとした。呼び出し箇所は 3 つで合っているが、上位語が `0x2000` 以上の経路はその前に `__umoddi3` も 1 回呼ぶ（逆アセンブル）。そのため 2 つの関数を仮定した。
- `__ultoa_invert` は `proved` にも `proved_assuming` にもならなかった（上記）。
- CLI のテストは、U17a の `Cache_Get_Line_Size` を仮定する実行に `rtc_time_us_to_slowclk` を足して 1 回にまとめた。CI の `core` で Lean を走らせる回数は増えない。

### テスト

- `crates/nocompiler-typed/tests/rv32_check.rs` の `the_roms_division_is_assumed_for_its_caller`（Lean なし）：2 つを仮定した `rtc_time_us_to_slowclk` が受理され、表の項 `__call___udivdi3` と `__call___umoddi3` が集合に入り、仮定の基底が `0x40031036` と `0x40031394` であること。呼び出し元から `global __clz_tab ro` を除くと、`borrows bytes [0x4003b140, 0x4003b240) ro` の文面で拒否されること。
- `crates/nocompiler-cli/tests/rv32.rs` の `safe_prove_proves_callers_of_rom_functions`：U17a の `Cache_Get_Line_Size` を仮定する実行に `rtc_time_us_to_slowclk` と 2 つの除算の仮定を足した。5 行が `proved_assuming` で、仮定の並び（番地と署名）、`rom` の文面、台帳の `callees_assumed` の名前と `evidence.rom` の sha256 を確かめる。Lean の実行の回数は変わらない（このテストは手元で 45 s）。
- 手元の結果は「U17d の完了」にまとめた。

## U17d の完了

2026-12-06。`coverage.py` に `--rom ROM.elf` と `LOOP:poll` を足し、[`coverage.md`](coverage.md) に「U17 の後」を書いた。設計案の終わりの確認（「`coverage.py` の自己検査が通り、42 の内訳の表が再現される」）を満たす。検査器、Lean、`trust.md`、`cli.md` は変えていない。CI は走らせていない（push していない）。

### 入れたもの

- `crates/nocompiler-rv/examples/rv32_dump.rs`：ROM の ELF の表の項を `S name addr target` の行で出す。判定は `rv32_elf::stub`（`safe check --rom` が表の項を集合に足すときと同じ関数）。表の項の記号は `NOTYPE` で大きさ 0 なので、関数の `F` 行には出ない。`O` 行に区画が実行可能かどうか（`x`）を足した。ファームウェアの ELF の出力は、`O` 行の最後の列が増えたほかは変わらない。
- `scripts/rv32/coverage.py --rom ROM.elf`：設計案は `CALL:rom` を `CALL:rom-csr`、`CALL:rom-deny`、`CALL:rom-cap` などに分けるとした。そうせず、ROM の関数と表の項を世界に入れ、ファームウェアの関数と同じ規則で分類した。ROM の callee の阻害要因は `CALLEE:blocked` として、能力は `CALLEE:cap` として呼び出し元に伝わる。表の項は実装への末尾呼び出し（U12）、リセットする関数は名前で終わらない関数（U17a の `NORETURN_NAMES`）、ROM の大域は番地で決める（U17b、`rom::Rom::global` と同じ。区画の属性は見ない）。名前を付け直した阻害要因では、ROM の callee のさらに先（`ets_delay_us` の Zicsr、ROM の CACHE の関数の待ちのループ）を表せないためである。報告には ROM の節を足した。ファームウェアが呼ぶ ROM の実装ごとの呼び出し箇所、呼び出し元、模型の判定、能力の表と、「ROM の関数をすべて受理されるものとみなすと増える関数」を ROM の callee の最初の阻害要因で分けた表である。`--rom` を足しただけのコミットでは、`--rom` なしの出力は U17d の前と同じだった（比べた）。次の `LOOP:poll` は `--rom` なしでも順位の表を動かすが（ROM の callee の契約の増分が 42 から 40）、候補の集合は変えない。
- `LOOP:poll`（質問の外。U17b の残り）：呼び出しのないループで、すべての分岐が同じ周回で定数の番地（窓か大域）から読んだ語だけを、定数とのマスクとシフトを通して比べるもの。U17b で `rtc_clk_cpu_freq_to_xtal` が `[rank]` で拒否されたが、模型はループの測度を見ないので、`--rom` を付けると候補と数えた。足したことで `--rom` の候補は 205 から 203 になった。`--rom` なしの候補の集合（195）は変わらない。
- 自己検査：`--rom` を付けたときは、U17a と U17b で `proved` にした 16 関数（ファームウェア 7、ROM の実装 8、表の項 1）が候補であることと、`delay_us`（`CALLEE:blocked`）、`ets_delay_us`（`PROFILE:Zicsr`）、`__udivdi3`（`MEM:unknown-base`）、`rtc_time_us_to_slowclk`（`CALLEE:blocked`）、`rtc_clk_cpu_freq_to_xtal`（`LOOP:poll`）などが阻害要因を持つことを確かめる。`--rom` なしの `delay_us` の `CALL:rom` は `--rom` では `CALLEE:blocked` に置き換える。

### 計測（模型）

| 項目 | U17 の前（`--rom` なし） | U17 の後（`--rom`） |
| --- | --- | --- |
| 受理されうる関数 | 195 | 203 |
| ROM の行き先の呼び出し・末尾呼び出し（`CALL:rom`、`TAIL:rom`） | 310、21 | 0、0 |
| ROM の関数をすべて受理されるとみなしたとき | 235 | 235 |

増えた 8 は、U17a と U17b で `proved` にした 7 関数と、`.ann` を書いていない `__dtox_engine` である。設計の「42 の内訳」は、42 のうち 40 が ROM の callee の種類ごとに同じ数で再現された（キャッシュ 15、`ets_delay_us` 6、ウォッチドッグ 5、libgcc の除算 2、呼び出し元のバッファ 2、ヒープ 1、UART 1、受理 8）。残る 2（`rtc_clk_cpu_freq_to_xtal`、`rtc_clk_cpu_freq_to_rc_fast`）は `LOOP:poll` である。次に 1 つ足すと増える数は [`coverage.md`](coverage.md) の「U17 の後」にある（読み出したポインタ +38、Zicsr など +20、生きた経路の終わらない callee +15、レジスタ越しの呼び出し +15）。

### 模型の限界（分かったこと）

- `__udivdi3` の `__clz_tab` の添字付きの読み出しは、模型では出所不明のポインタ（`MEM:unknown-base`）になる。そのため模型は、この callee を仮定できるものとも数えず、`rtc_time_us_to_slowclk` は `--assume` を許した数にも入らない。実際の発見法は通し、`proved_assuming` になった（U17c）。
- `ets_delay_us` は `PROFILE:Zicsr` と数える。Zicsr の規則を足しても、`mcycle` を待つループは `LOOP:poll` の形（定数の番地の読み出し）ではないので模型は止めない。Zicsr の増分 20 は上限である。
- `LOOP:poll` はループの本体を番地の区間（後ろ向きの辺の行き先から辺まで）で取り、オペランドの出所を区間の中を後ろ向きにたどって決める。合流のある本体では別の経路の定義を拾いうる。拾った 8 関数は逆アセンブルで確かめたが（すべて状態の語か旗を待つループ）、取りこぼしは調べていない。

### テスト（U17c と U17d、手元、macOS arm64）

- `cargo build --locked --release -p nocompiler-cli`：成功。
- `cargo test --locked --release -p nocompiler-typed -p nocompiler-rel --no-fail-fast`（CI の環境変数つき）：165 件成功、失敗 0、ignored 1。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32`：34 件すべて成功（テストの実行 129 s）。
- `cargo fmt --all --check`、`cargo clippy --release --workspace --all-targets -- -D warnings`：通った。禁止語の数は 4 のまま。
- `python3 -I scripts/rv32/coverage.py --no-build` と `--rom tests/rv32/fixtures/esp32c61_rev100_rom.elf`：どちらも自己検査が通った。
- フィクスチャの一括証明：`tests/rv32/fixtures/` の 119 個の `.ann` を、`--rom` を付けた `safe prove` で 1 つずつ証明した（集合の外と言われた callee と表の項の実装を足し、`__udivdi3` と `__umoddi3` は `--assume` で渡す）。116 個が `proved` か `proved_assuming`（`rtc_time_us_to_slowclk` だけが `proved_assuming`）。残る 3 つは予期したもので、`--function` で渡した `__udivdi3` と `__umoddi3`（本体に `join` がなく `[annotation] 2 edges arrive here`）と、U17a からの `nc_sum_contradiction`（その名前の関数がない負例）である。

## U17 のまとめ

人間の決定（推奨の答えをすべて採用）のうち、(b)「ROM の ELF のバイトをセグメントにする」を U17a〜d で入れた。Lean は 1 行も変えていない。`proved` の意味も変わらない。新しい仮定は ROM-1（チップの mask ROM が `esp32c61_rev100_rom.elf` と同じバイトを持つ）だけで、ROM のバイトを含む結果は出力と台帳に ROM の ELF の名前と sha256 を書く。

### 証明した関数（測定）

| 単位 | `proved` | `proved_assuming` |
| --- | --- | --- |
| U17a | `cache_hal_get_cache_line_size`、`__shiftright128`、`esp_reset_reason_init`（と、ROM の `Cache_Get_Line_Size`、`__lshrdi3`、`__ashldi3`、`rtc_get_reset_reason`、表の項 4 つ） | `cache_hal_get_cache_line_size`（`Cache_Get_Line_Size` を仮定） |
| U17b | `esp_clk_cpu_freq`、`esp_rom_get_bootloader_offset`、`multi_heap_in_rom_init`、`__esp_sys_init_fn_init_bootloader_offset`（と、ROM の `ets_get_cpu_frequency`、`ets_update_cpu_frequency`、`multi_heap_os_funcs_init`、`ets_get_bootloader_offset`、表の項 3 つ） | |
| U17c | | `rtc_time_us_to_slowclk`（`__udivdi3`、`__umoddi3` を仮定） |

ファームウェアの関数は `proved` が 7、`proved_assuming` だけが 1。模型の候補は 195 から 203 になった（`__dtox_engine` は試していない）。

### 証明できなかったもの

- `rtc_clk_cpu_freq_to_xtal`（U17b）と `rtc_clk_cpu_freq_to_rc_fast`：PCR のビットを待つループで、測度がない（`[rank]`）。
- `__udivdi3`、`__umoddi3`（U17c）：添字が変数のシフト量の `srl` で、検査器が上限を知らない。規則を変えれば証明できる見込み（推定）。
- `__ultoa_invert`（U17c）：保存レジスタ `s3` にループの型を書けず、ループの測度も線形に書けない。

### 残ること

- `ets_delay_us`（6 関数）と UART（`esp_system_console_put_char`）：バイトの上の契約は空虚になるか証明できない。抽象的な契約（選択肢 (a)）の設計案を出すかを決める（質問 9 の (a)、U17 の後に決める）。
- キャッシュ（15 関数、`ioDeny` の CACHE への書き込み）、ウォッチドッグ（5 関数、構造体から読んだポインタと `ioDeny` の LP_WDT）、呼び出し元のバッファを渡すもの（2）、ROM のヒープ（1）、`ets_printf` は、質問 10 の (a) のとおり拒否のままで、`coverage.py --rom` が別の阻害要因として数える。
- ROM-1 と v1.1 のチップ：v1.1 の mask ROM が `esp32c61_rev100_rom.elf` と同じかは分からない（「分からないこと」の 1 番目）。実機の ROM との突き合わせ（質問 2 の (b)）はしていない。
- 除算の証明には検査器の規則の変更（変数のシフト量の `srl` の型）が要る。U17 の範囲の外で、提案もしていない。
- CI：U17b〜d は push しておらず、`core` で新しいテストが走るかは確かめていない。

## 出典

- RV32：`lean/NoCompiler/RV32/{Step,Spec,Sem,Call,Check,Adequacy}.lean`、`lean/NoCompiler/RV32/Sound/Prog.lean`、`crates/nocompiler-typed/src/rv32/{check,assume}.rs`、`docs/isa/trust.md`（RV32 の節、IO-1〜IO-3、`--assume`）、[`phase5-widening-design.md`](phase5-widening-design.md)（U9 の P1〜P5、(iii)、U9c）、[`u14-periph-design.md`](u14-periph-design.md)、[`u15-globals-design.md`](u15-globals-design.md)、[`coverage.md`](coverage.md)
- ESP-IDF v6.1.1（2026-12-06 に `https://raw.githubusercontent.com/espressif/esp-idf/v6.1.1/` から取得）：`components/esp_rom/esp32c61/ld/esp32c61.rom{,.api,.eco4,.libc,.libc-suboptimal_for_misaligned_mem,.libgcc,.newlib,.newlib-nano,.version}.ld`、`components/esp_rom/esp32c61/esp_rom_caps.h`、`components/esp_rom/CMakeLists.txt`、`components/esp_rom/include/esp_rom_sys.h`、`components/esp_rom/esp32c61/include/esp32c61/rom/rom_layout.h`、`components/esp_hal_wdt/{Kconfig.hal_wdt,rom_patch.c}`、`components/esp_hw_support/port/esp32c61/Kconfig.hw_support`、`components/soc/esp32c61/include/soc/soc.h`、`components/soc/esp32c61/register/soc/reg_base.h`、`components/heap/{heap_caps_init.c,port/memory_layout_utils.c,port/esp32c61/memory_layout.c}`、`tools/tools.json`。ディレクトリの一覧は GitHub API（`/repos/espressif/esp-idf/contents/...?ref=v6.1.1`）
- ROM：`https://github.com/espressif/esp-rom-elfs/releases/download/20260528/esp-rom-elfs-20260528.tar.gz`（sha256 は上記）の `esp32c61_rev100_rom.elf`。リリースの一覧とライセンスは GitHub API
- ファームウェア：`tests/rv32/fixtures/esp32c61.elf`（ESP-IDF v6.1.1、GCC 15.2.0、`-Os`）、`llvm-nm`、`llvm-readelf`、`llvm-objdump`（`/opt/homebrew/opt/llvm/bin`）、`nocompiler safe disasm`、`scripts/rv32/coverage.py`
- 実行（2026-12-06、手元、macOS arm64）：ROM の ELF に対して `safe check` を 9 関数に（6 つ `checked`、2 つ `global` で拒否、`__udivdi3` は `join` を求めて拒否）、`safe prove` を 4 関数に（すべて `proved`）、表の項の閉じた集合に（シンボルの型で拒否）

## U87 での再検査

U17c の仮定付き署名は比較用に残した。可変シフト後の添字を検査する
[U87 の本体用契約](u81-u89.md) は `.rom.ann` を使う。
