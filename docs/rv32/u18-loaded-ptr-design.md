# U18 の設計案：読み出したポインタ（語のフィールド、質問 8）

2026-12-06 時点。対象はブランチ `feat/rv32-esp32c61` の `342ea5f2`。これは設計案で、コードは変更していない。選択肢によっては共有の `Typed`（`lean/NoCompiler/Typed/Lang.lean` の `Field`）か RV32 の信頼の根拠（`RV32/Step.lean` の `ioDeny`、`RV32/Sem.lean` の読み方、生成するモジュールの `pre_sat` の主張、`docs/isa/trust.md`）を変えるので、実装は人間の決定の後に始める（`AGENTS.md` の「解釈、範囲の拡大、破壊的変更は、選択肢と推奨案を示して人間の決定を待つ」）。推奨の答えでは、共有の `Typed` と `RV32/Sem.lean` の定義は変えない。信頼の根拠のうち変わるのは、`ioDeny`（PAU を足し、CPU_APM から MODEM_SYSCON と MODEM_LPCON を除く。質問 7 と 8）と、`trust.md` の記述（フィールドの読み方を確定し、環境の仮定に名前を付ける。質問 2 と 6）である。

関数の数は `scripts/rv32/coverage.py`（`342ea5f2`、`--rom tests/rv32/fixtures/esp32c61_rev100_rom.elf --no-build`、既定の `--rules strict` と `--n1-branches all`）の模型と、それをモジュールとして読み込む作業用のスクリプトで数えた。スクリプトはコミットしていない（方法は「計測の方法」）。模型の数は上限で、「模型」と書く。逆アセンブルとソースから読んだが検査器を走らせていないことは「推定」、ELF やヘッダから値を読んだことは「測定」と書く。この設計のために `safe check` と `safe prove` は走らせていない（フィールドのある `.ann` は今の検査器が `[sig]` で拒否するので、走らせても何も測れない）。

## 目的

人間は、U17 の次に広げる規則として読み出したポインタを選んだ（`AGENTS.md` の 2026-12-06「U17 の後に広げる規則」）。メモリから読んだ語をアドレスとして使うロードとストア（`MEM:loaded-ptr`）を許せば、受理されうる関数は模型で 203 から 241 に増える（+38、[`coverage.md`](coverage.md) の「U17 の後」）。今は拒否する。借用の範囲にフィールドがないので、読んだ語は常に新しい未知の語になり、それを基底にしたアクセスの範囲を示せないからである。

フィールドの扱いは、[`phase4-design.md`](phase4-design.md) の質問 8（語のフィールドの幅）以来決めていない。U7 は「Q8 は保留、共有の Typed は変えない」とし（[`phase5-widening-design.md`](phase5-widening-design.md) の質問 2）、U15 は大域のバイトを各ステップの後に任意にした（(h1)）ので、大域にはフィールドを置けなくなった（[`u15-globals-design.md`](u15-globals-design.md) の 236 行）。

この文書は、読み出したポインタを定理にどう入れるかの選択肢を比べ、推奨案、作業単位、人間が決めることを示す。

## 要点

調べて分かったことのうち、設計の前提を変えるものを先に書く。

1. **+38 のうち、(a1)、(a2)、(c) のどの方式でも今の拒否表のままで受理できるのは 10 と推定する（逆アセンブルと `ioDeny`）。** 模型は読み出したポインタを基底にしたアクセスで追跡を止めるので、その先が `ioDeny` のブロックか、待ちのループか、リストをたどるループかを見ない。38 を 1 つずつ逆アセンブルで分けると、MODEM_SYSCON か MODEM_LPCON に書く 16、SPI2 に書く 1、窓の語を待つループ 2、FreeRTOS のリスト 2、大域から読んだポインタ 6（うち 3 つはリストをたどるループ）、数の規則で添字の上限が消える 1 が残る（「38 の分類」）。
2. **MODEM_SYSCON と MODEM_LPCON は CPU_APM の禁止範囲の中にある（測定）。** `MODEM_CLOCK_instance` は HAL のコンテキストに `0x600A9C00` と `0x600AF000` を書く。`ioDeny` の CPU_APM は `0x6009A000` から PMU の `0x600B0000` までで、この 2 つを含む（`RV32/Step.lean` の `ioDeny`、`trust.md` の 426 行）。U14c の「狭めても今は増えない」は、模型が定数の番地のストアだけを見た計測で、HAL のコンテキストを通したこの 16 関数は読み出したポインタの先なので入っていなかった。U18 の後は、狭めると 16 増える（推定、質問 8）。
3. **PAU は DMA を始めるブロックだが、`ioDeny` にない（測定）。** ESP-IDF v6.1.1 の `pau_reg.h` は `PAU_REGDMA_CONF_REG`（`0x60093000`）のビット 3 を `PAU_START`（「Write 1 to initiate the backup start signal」）とし、`PAU_REGDMA_LINK_n_ADDR_REG` に REGDMA の連結リストの番地を置く。U14 の拒否表の基準（「命令を取得するか DMA を始めるブロック」）に当たるのに、表にない。今の検査器は定数の番地で PAU に書く関数を受理する。ファームウェアと ROM のイメージの逆アセンブルで PAU の範囲（`0x60093000..0x60094FFF`）の定数を作る `lui` を探すと、`PAU_instance`（番地を値として大域に書くだけ）しかなく、PAU に書く関数は今はない（測定）。U18 の `pau_hal_*` の 2 つは、PAU に書く最初の対象になる（質問 7）。
4. **38 はすべて葉で、今の呼び出し元はどれも結果を使えない（模型とソース）。** 38 の関数は生きた経路で何も呼ばない。呼び出し元は、callee が引数の借用を持つので `CALLEE:cap` で止まる（`calleeSigOk` は callee の借用を大域の範囲 `globCap` に限る）。さらに、ファームウェアの HAL のコンテキストは大域で（`pmu_hal.2`、`modem_clock_hal.1`、`pau_hal.1`）、呼び出し元は大域から読んだポインタとして渡す（`pmu_sleep_enable_regdma_backup` は `PMU_instance()` の返す大域の `+0` を読んで渡す）。U15 の (h1) の下では、呼び出し元はその中身を前提として示せない。U18 の結果は単独の葉の定理として数える。
5. **フィールドの意味は、RV32 の信頼の根拠にすでに 32 ビットで書いてある（ソース）。** `RV32/Sem.lean` の `Cap.Field.holds` は語のフィールドを 4 バイト境界の 4 バイトの語（`read32`）として読み、`Sig.Pre` の `Cap.valid` に入っている。共有の `Typed.Field.width`（8 バイト）は RV32 のどの定義も使わない（`grep`）。したがって質問 8 は、共有の `Typed` を変えずに「今の読み方に確定する」で答えられる。変える必要があるのは Rust の `sig.rs` の `field_maps` で、語のフィールドを 8 バイトとして重なりを調べるので、オフセット 0 と 4 のフィールド（MODEM の HAL のコンテキスト）を「overlap」として拒否する。
6. **フィールドを入れると、前提が初めてメモリの中身を読む（定義）。** 今の `Sig.Pre` は、スタックのスロットを除けばメモリを読まない。フィールドを入れると、(i) `pre_sat` の証拠の状態（今はすべてのバイトが 0）がフィールドを満たすメモリを持つ必要があり、(ii) フィールドの範囲がコードのセグメントと重なると、証拠は作れても読み込んだイメージと両立する状態がなくなりうる。(iii) 引数の借用は大域の範囲（共有の範囲）と重なりうるので（`Separated` は排他的な能力だけを縛る）、フィールドのバイトがハボックされうる。(iv) 「ほかの実行主体は引数の借用に書かない」という環境の仮定が、安全性そのものを支えるようになる。今は読んだ語を使わないので、この仮定が偽でも安全性は崩れない。
7. **フラッシュの `.rodata` からポインタを読む関数は、146 の中に 1 つもない（模型）。** 不変の範囲に限る方式 (b) は、今のファームウェアでは 0 である。ROM の `.rodata` から読む関数が 2 つあるが、どちらも別の阻害要因を持つ。

## 現状

### 読み出したポインタの今の扱い

| 層 | 今の扱い | 場所 |
| --- | --- | --- |
| Lean の検査器 | 借用はガードなし、フィールドなし、ヒープでない、`outFields` なし（`borrowOk`）。ロードの結果は常に新しい未知の語（`loadTy`、スロットを除く）。`Ty` は能力を持たず、借用の範囲は全点で同じ事実（`globFacts`） | `RV32/Check.lean` の `borrowOk`（919 行）、`loadOk`（555 行）、`loadTy`（642 行）、冒頭の説明 |
| 署名の意味 | `Cap.valid` は語のフィールドを 4 バイト境界の `read32` で、バイトのフィールドを 1 バイトで読む。「暫定、最初の検査器はフィールドを拒否する」と書いてある | `RV32/Sem.lean` の `Cap.Field.holds`、`docs/isa/trust.md` の 88 行 |
| 呼び出し | callee の借用は大域の範囲だけ（`globCap`：定数の範囲で、フィールドなし） | `RV32/Check.lean` の `calleeSigOk`（698 行）、`globCap`（662 行） |
| 不変条件 | `Holds` がメモリを読むのはスタックのスロットだけ | `RV32/Sound/Basic.lean` の `Holds`（41 行） |
| `pre_sat` | 証拠の状態は、すべてのバイトが 0 | `RV32/Sound/Sat.lean` の `Wit.state` |
| Rust | 借用のフィールドと出口のフィールドを `[sig]` で拒否する。署名の構文解析は語のフィールドを 8 バイトとして重なりを調べる | `crates/nocompiler-typed/src/rv32/check.rs` の 2619〜2638 行、`src/sig.rs` の `field_maps`（150〜170 行） |
| 計測 | `lw` の結果を `LOADED` とし、それを基底にしたアクセスを `MEM:loaded-ptr` とする。その先は見ない | `scripts/rv32/coverage.py` の `analyse` と `classify` |

### RV64 と AArch64 のフィールド

共有の構文は `e ↦ bytes[n] ro|rw {k: int(e'), …} [-> {…}]` で、`{k: int(e')}` は「オフセット `k` の語が `e'`」を意味する（[`docs/typed/syntax.md`](../typed/syntax.md) の 86〜100 行）。`e'` はパラメータを含む線形の式なので、フィールドの値を別の借用の基底にできる（`borrow c ↦ bytes[4] ro {0: int(h)}`、`borrow h ↦ bytes[8] ro`）。ポインタをたどる関数はこの形で書く。

| | RV64（`Typed/Check.lean`） | AArch64（`A64/Check.lean`） |
| --- | --- | --- |
| フィールドの置き場所 | 点ごとの型 `STy.caps` の能力の中。点ごとに変わる | 署名だけ。借用は `outFields == fields`（1374 行）で、出口でも同じ |
| ロード | 定数のオフセットの 8 バイトのロードは、そこのフィールドの型を得る（`load` の `fieldTy`、154 行） | フィールドを読まない。結果は未知の語 |
| ストア | 重なるフィールドを捨て、定数のオフセットの 8 バイトのストアはフィールドを置き換える（`storeFields`、169 行） | 関数のどの能力にもフィールドがないときだけ（`fieldless`、622 行。634、741 行など） |
| 呼び出し | 呼び出し元のフィールドを callee の借用に合わせて貸し（`fieldsLent`、401 行）、callee が書く範囲と交わらないフィールドを残す | 関数にフィールドがあれば拒否（1155、1226、1264 行） |
| 健全性 | `Sound/MemLoad.lean`（210 行）、`Sound/MemStore.lean`（209 行） | フィールドを持つ関数はメモリを書かないので、`Cap.valid` は保たれる |

どちらの健全性も同じ筋である。フィールドは `Cap.valid` の一部で、不変条件が点ごとの能力の妥当性を運ぶ。メモリを変えるのは関数自身のストアだけで（ほかの実行主体は書かないという環境の仮定）、フィールドのバイトに触れうるストアは、フィールドを捨てるか置き換える（RV64）か、禁止される（AArch64）。

RV32 には違いが 2 つある。1 つ目に、`Ty` は能力を持たない。借用の範囲は全点で同じ事実として扱う。2 つ目に、メモリの一部は各ステップの後に任意になる。窓（U14a）、sp をまたいだスタックのバイト（U8-5、U8-6）、定数の範囲（大域、U15a の (h1)）である。

## 38 の分類

### 計測の方法

- `coverage.py --rom … --no-build` の模型で、`MEM:loaded-ptr` を取り除くと候補が 203 から 241 になることを確かめた（38、[`coverage.md`](coverage.md) と同じ）。`MEM:loaded-ptr` を持つファームウェアの関数は 146、それだけを持つ関数は 42。
- 作業用のスクリプトは `coverage.py` のソースを読み、4 か所を置き換えてから実行する。`lw` の結果の `LOADED` に、その語を読んだアドレスの基底の種類（引数 `argN`、定数の番地、読み出したポインタ、スタックのスロット、呼び出しの戻り値）を持たせ、合流で出所が違えば `mixed` にする。置き換えの前後で、146、42、38 の関数の集合が同じことを確かめた。
- 38 の逆アセンブルは `llvm-objdump -d --mattr=+c,+m,+a,+zicsr,+zifencei` で取った。HAL のコンテキストの初期値は ELF の区画から読み、ESP-IDF v6.1.1 の `reg_base.h`、`pau_reg.h`、`esp_hal_pmu/esp32c61/include/hal/pau_ll.h` を 2026-12-06 に `raw.githubusercontent.com` から取得して読んだ。

### 種類ごとの数

| 種類 | 関数 | 読み出したポインタの出所 | 先 | 今の拒否表のままで受理できるか（推定） |
| --- | --- | --- | --- | --- |
| H1：引数の構造体の中の周辺のポインタ（1 段） | 19 | `lw rX, k(a0)` | 窓のブロック | 10。下の表 |
| H2：2 段の周辺のポインタ | 11（`modem_clock_*_configure`） | `a0` → `hal` → `syscon_dev` か `lpcon_dev` | MODEM_SYSCON、MODEM_LPCON | 0（CPU_APM の禁止範囲）。狭めれば 11 |
| L：FreeRTOS のリスト | 2（`uxListRemove`、`vListInsertEnd`） | 引数のリストの項の `pxNext`、`pxPrevious`、`pvContainer`、`pxIndex` | 呼び出し元のメモリ | 0（「L のリスト」） |
| G：大域から読んだポインタ | 6 | 定数の番地の大域（`pxCurrentTCBs`、`pxDelayedTaskList`、`p_twdt_obj`、`vector_desc_head`、ROM の `rom_spiflash_legacy_data`） | ヒープ、TCB、ROM のデータ | 0（(h1) で読むたびに任意の語。うち 3 つはリストを NULL までたどるループ） |

H1 の 19 の内訳：

| 関数 | 数 | 先（フィールドの値） | 受理できるか（推定） | 理由 |
| --- | --- | --- | --- | --- |
| `pmu_hal_hp_set_{sleep_active,sleep_modem,modem_active}_backup_{enable,disable}` | 6 | PMU `0x600B0000`（`pmu_hal.2` の初期値、測定） | できる | `+0x84`、`+0x1c`、`+0x50` の語の読み書き。PMU は `ioDeny` にない |
| `spi_flash_hal_check_status` | 1 | `host->spi`（`+4`）、MSPI1 `0x60003000`（推定） | できる | 読むだけ（`+0`、`+0xa4`）。禁止のブロックも読める（U14b） |
| `spi_flash_hal_gpspi_check_status` | 1 | `host->spi`、GPSPI2 `0x60081000`（推定） | できる | 読むだけ |
| `pau_hal_set_regdma_entry_link_addr`、`pau_hal_set_regdma_wait_timeout` | 2 | PAU `0x60093000`（`PAU_instance` が `pau_hal.1` に書く、測定） | できる。質問 7 で PAU を禁止すればできない | 前者は引数の 12 バイトを読んで PAU の `+0xc`〜`+0x14`（REGDMA の連結リストの番地）に書く。後者は `a1` と `a2` が符号つきで正であることを `where` に書いて `abort` への経路を殺し（U11）、PAU の `+0x2c` を書く |
| `modem_clock_hal_enable_modem_{common,private}_fe_clock` | 2 | `hal->syscon_dev`、`0x600A9C00` | できない（狭めればできる） | MODEM_SYSCON の `+0x14` に書く |
| `modem_clock_hal_deselect_all_{ble_rtc_timer,coex,wifi}_lpclk_source` | 3 | `hal->lpcon_dev`、`0x600AF000` | できない（狭めればできる） | MODEM_LPCON の `+0x4`〜`+0xc` に書く |
| `spi_flash_hal_gpspi_device_config` | 1 | GPSPI2 | できない | SPI2 は禁止のブロック |
| `spi_flash_hal_gpspi_poll_cmd_done`、`spi_flash_hal_poll_cmd_done` | 2 | GPSPI2、MSPI1 | できない | 窓の語のビットが落ちるまで回るループ。読むたびに任意の語なので測度がない（U17b の `rtc_clk_cpu_freq_to_xtal` と同じ `[rank]`）。模型の `LOOP:poll` は定数の番地しか見ないので拾わない |
| `uart_hal_write_txfifo` | 1 | `hal->dev`、UART0 `0x60000000` | できない | 長さを `slli 16` と `srli 16` で 16 ビットにする経路で、`srli` の結果が長さとの関係を失い（`Form.tyx` は上限だけを与える）、`lbu` の添字の上限が出ない。フィールドとは別の、数の規則の限界 |

まとめると、今の `ioDeny` のままで 10（PMU 6、SPI の状態 2、PAU 2）。質問 7 で PAU を禁止すれば 8。質問 8 で CPU_APM を狭めれば、さらに H1 の 5 と H2 の 11 で +16。

### L のリスト

`uxListRemove` は、項（`a0`）の `pxNext`（`+4`）、`pxPrevious`（`+8`）、`pvContainer`（`+0x10`）を読み、`pxNext->pxPrevious`、`pxPrevious->pxNext`、`pvContainer->pxIndex`、`pvContainer->uxNumberOfItems` に書き、`sw zero, 0x10(a0)` で項自身の `pvContainer` を消す。`vListInsertEnd` は `pxList->pxIndex`（`+4`）とその `pxPrevious` をたどり、両方の項のポインタを書き換える。

- 項自身のフィールドに書くので、全点で同じフィールド（凍ったフィールド）では書けない。点ごとに変わるフィールド（選択肢 (a2)）が要る。
- それでも、書き込む項を別々の `rw` の借用にすると、`Separated` が重なりを禁じる。FreeRTOS のリストは輪で、終わりの印 `xListEnd` は `List_t` の中（`+8`）にある。項が 1 つのリストでは `pxNext` と `pxPrevious` が同じ `xListEnd` になり、`List_t` の範囲と重なる。前提を満たす状態は存在するので空虚にはならないが、実行時にふつうに現れる状態を前提が除く。

### G の大域

`pvTaskIncrementMutexHeldCount` は `pxCurrentTCBs` を 3 回読み、1 回目が 0 でなければ 2 回目の値の `+0x4c` に書く。(h1) では 2 回目の値は任意の語で、1 回目の検査は効かない。`find_desc_for_int.constprop.0`、`find_entry_and_check_all_reset`、`find_entry_from_task_handle_and_check_all_reset` は、大域から読んだ先頭から NULL まで連結リストをたどるループで、リストが有限であることを Presburger の測度で書けない。`prvResetNextTaskUnblockTime` は `pxDelayedTaskList` から 3 段たどる。`spi_flash_needs_reset_check` は ROM のデータの `rom_spiflash_legacy_data`（`0x4084FFEC`、U17b で `rw` にできる予約側）から読んだ構造体の `+2` を読む。どれも大域の値についての前提（選択肢 (d)）が要る。

### HAL のコンテキストの中身（測定）

| 大域 | 番地 | 中身 | 書く関数 |
| --- | --- | --- | --- |
| `pmu_hal.2` | `0x40807884`（`.dram0.data`） | 初期値 `0x600B0000` | 見つけていない（調べたのは初期値だけ） |
| `pmu_context.0` | `0x4080784C` | `{0x40807884, 0x40807854}` | `PMU_instance` が番地を返す |
| `modem_clock_hal.1` | `0x408078AC` | 初期値 0。`MODEM_CLOCK_instance` が 0 のときに `0x600A9C00` と `0x600AF000` を書く | `MODEM_CLOCK_instance` |
| `modem_clock_context.0` | `0x40807888` | 最初の語が `0x408078AC` | |
| `pau_hal.1` | `0x40808FFC`（`.dram0.bss`） | `PAU_instance` が 0 のときに `0x60093000` を書く | `PAU_instance` |

SPI の HAL のコンテキスト（`spi_flash_hal_context_t` の `spi`）の値は ELF で確かめていない。

### 146 全体の出所（模型）

| 読み出したポインタの出所（根） | 関数 | そのうち +38 |
| --- | --- | --- |
| 引数だけ（1 段か、引数から始まる多段） | 92 | 32 |
| 大域だけ | 21 | 3 |
| 引数と大域 | 5 | 0 |
| 合流で出所が混ざる（`mixed` を含む） | 20 | 3 |
| ROM の `.rodata`（`0x4003FFFC`、ROM のレイアウト表へのポインタ） | 2 | 0 |
| フラッシュの `.rodata` | 0 | 0 |
| その他（スタックのスロット、呼び出しの戻り値、不明） | 6 | 0 |

146 のうち別の阻害要因を持つ関数の数は、`CALL` 71、`FRAME` 53、`CALLEE` 43、`MEM`（ほかの出所）19、`JUMP` 18、`GLOBAL` 4、`PROFILE` 3、`PERIPH` 2、`GP` 1、`LOOP` 1（重複あり）。模型で、引数を根とする関数だけで `MEM:loaded-ptr` を取り除くと +32、大域を根とする関数も含めると +35、すべてで +38 になる。

## 選択肢

以下、「フィールドの範囲」はフィールドを持つ借用の範囲、「フィールドのバイト」はフィールドが述べる 4 バイトを指す。

### (a1) 凍ったフィールド：引数の借用に、全点で同じフィールドを置く（推奨の土台）

AArch64 の規律（フィールドは署名だけにあり、出口でも同じ）に、RV64 のロードの規則（フィールドの位置の語を読むと、その型を得る）を足す。フィールドは関数の実行中に変わらないので、`globFacts` と同じく全点の事実として扱え、`Ty` は変えない。

- 信頼の根拠：`RV32/Sem.lean`、`Step.lean`、`Spec.lean` の定義は変えない。`Sem.lean` と `trust.md` の「暫定」の記述を「確定」に直す（質問 2）。`pre_sat` の主張を強めるかは質問 3。
- 共有の `Typed`：変えない。`Typed.Field.width` は RV32 で使わない。
- `.ann`：今の構文のまま。`borrow h ↦ bytes[4] ro {0: int(0x600B0000)}`、2 段なら `borrow c ↦ bytes[36] ro {0: int(h)}` と `borrow h ↦ bytes[8] ro {0: int(0x600A9C00), 4: int(0x600AF000)}`。`h` は署名のパラメータで、`in` のレジスタに現れなくてよい。バイトのフィールド（`u8`）は U18 でも拒否する（対象が要らない）。
- Lean の検査器（`RV32/Check.lean`）：
  - `borrowOk`：定数の範囲でない借用に、語のフィールドを許す。`outFields` は空か `fields` と同じ。定数の範囲（`Cap.constRange`）のフィールドは拒否する（(h1) で任意になるバイトだから）。
  - `globFacts`：フィールドの位置の事実（`off + 4 ≤ len`、`4 ∣ base + off`。`Field.holds` の前半）を足す。
  - `loadTy`：`lw` のアドレスが、ある借用の語のフィールドの `base + off` と 2^32 を法として等しいと出るとき（`entEq`）、結果の型をそのフィールドの式にする。
  - `storeOk`：ストアが入る `rw` の借用について、その借用のどのフィールドのバイトとも交わらないことを求める。ほかの借用のフィールドは、`Separated`（`rw` の借用はほかと交わらない）により交わらない。
  - 大域との重なり：各フィールドのバイトが、署名のどの定数の範囲とも交わらないことを求める（含意で示す）。
  - 呼び出し：署名にフィールドがある関数の、生きた経路の呼び出しと末尾呼び出しを拒否する（`callAfter`、`tailOk`）。callee の署名のフィールドは今の `globCap` のとおり拒否する。死んだ経路の呼び出し（U11）は今のまま。
- 健全性：`Holds` に「署名のフィールドが今のメモリで成り立つ」を足す。保つ理由は、関数自身のストアは上の条件で、窓とスタックのストアは `Sig.Pre`（能力は窓とスタックの領域に交わらない）で、ハボックは窓、スタック、定数の範囲だけで、それぞれフィールドのバイトに交わらないことである。ロードの規則は `read32` と `HasInt` の合同で示す。出口のフィールドは同じ不変条件から出る。
- 定理の意味：`Meets` の定義は変わらない。前提がメモリの中身（借用の範囲の語）を述べられるようになる。`pmu_hal_hp_set_sleep_active_backup_enable` の結果は「`a0 = h` が 4 バイト境界で、`h` の 4 バイトが `0x600B0000` を持ち、その 4 バイトがスタックと窓に交わらない入口の状態から、実行は許されたメモリと `ioDeny` の外の窓の語だけに書き、終わる」になる。
- 空虚にならないか：`pre_sat` の証拠がフィールドを満たすメモリを持つ必要がある。フィールドの値はパラメータの線形の式なので、証拠の値から決まる。2 つのフィールドが同じバイトに違う値を求めれば `satOk` が落ち、`safe prove` は拒否する。コードとの重なりは質問 3。
- (h1) と割り込み：フィールドは引数の借用にだけ置くので、各ステップの後に任意になるバイトには置かれない（上の条件）。引数の借用に他の実行主体が書かないことは、今の環境の仮定の 2 番目（`trust.md` の 640 行）に入っている。この仮定が安全性を支えるようになるので、名前を付けて書き直す（質問 6）。
- 受理できるもの：今の `ioDeny` のままで 10、PAU を禁止すれば 8、CPU_APM を狭めればさらに +16（推定、「38 の分類」）。
- 見積もり：Lean 400〜700 行（`Check.lean` の規則、`Sound/Basic.lean`、`Load.lean`、`Store.lean`、`Rules.lean`、`Sat.lean`、`TypedTests` の例）、Rust 300〜500 行（`ann.rs` と `sig.rs` の幅、`check.rs`、`witness.rs` のメモリ、`lean.rs`、テスト）と推定する。

### (a2) 変わるフィールド：点ごとにフィールドを持つ（RV64 の `storeFields`）

`Ty` に借用ごとのフィールドの表を足し、ストアが重なるフィールドを捨て、定数のオフセットの 4 バイトのストアで置き換える。辺の検査はフィールドも比べ、`inv` と `join` にフィールドを書く構文が要る（RV32 の `.ann` にはない）。出口のフィールド（`->`）は戻りで確かめる。

- 信頼の根拠と共有の `Typed`：(a1) と同じく変えない。
- 健全性：RV64 の `MemStore.lean` に当たる補題を RV32 で書く。辺の部分型と、ループの頭でフィールドを落とす処理も要る。
- 受理できるもの：38 の中では 0（推定）。これを要るのは L のリストだけで、リストは上のとおり `Separated` が輪の状態を除く。146 の中で、フィールドのバイトに書いてから同じフィールドを読む関数の数は数えていない。
- 見積もり：(a1) に加えて Lean 600〜1000 行と推定する。(a1) の後に、対象が見つかってから決める。

### (b) 不変の範囲だけ：フラッシュと ROM の `.rodata` の語を、証明のときに読む

フィールドを書かず、書き換えられない範囲（フラッシュの `.rodata`、mask ROM の `.rodata`）から読んだ語を、イメージのバイトの値として扱う。データの区画をセグメントのようにイメージに入れ、`Code.Loaded` と同じ形の仮定（実行中にそのバイトが変わらない）を置く。

- 信頼の根拠：`RV32/Adequacy.lean` の `Code.Loaded` と `Protected` をデータの区画に広げる（信頼の根拠の変更）。
- 受理できるもの：0（模型）。フラッシュの `.rodata` から読む関数はなく、ROM の `.rodata` から読む 2 つ（`soc_get_available_memory_regions`、`esp_cpu_configure_region_protection`）は別の阻害要因を持つ。
- これを選ぶ理由は今はない。ドライバの表（関数ポインタの表）を `.rodata` に置くファームウェアでは、レジスタ越しの呼び出しと組で効くかもしれない。

### (c) 周辺のポインタだけ：フィールドの値を定数に限る

(a1) の部分集合である。フィールドの式を数に限ると、フィールドの値が別の借用の基底になる場合（H2）がなくなり、`pre_sat` のメモリはパラメータに依らない。

- 機構は (a1) と同じで、省けるものは小さい（証拠のメモリの値が数になるだけ）。
- 受理できるもの：今の `ioDeny` のままで 10、CPU_APM を狭めれば +5（H2 の 11 は 2 段なので入らない）。
- (a1) の最初の単位の対象を (c) の形の関数にすれば、同じ順序になる。別の方式として選ぶ理由は小さい。

### (d) 大域のフィールド：排他性か不変条件

G の 6 関数と、146 のうち大域を根とする 26 以上のためのもの。U15 の (h1) は、名指した大域のバイトを各ステップの後に任意にした。大域にフィールドを置くには、そのバイトを任意にしない根拠が要る。

- (d1) 排他的な大域：`global SYM rw excl` のような行で、ハボックしない大域を名指す。「関数の実行中、ほかの実行主体はその大域に書かない」を仮定にする（FreeRTOS のクリティカルセクションやスケジューラの停止の中で呼ばれる関数）。U15 の (h1) の決定を、名指した大域について覆す。仮定が偽なら定理の主張が偽になる。
- (d2) 不変条件：すべての書き手（割り込みを含む）が保つ不変条件をトークン（`TokDef`）で述べる。プログラム全体の検査が要る。
- (d3) 初期化の後に変わらない大域：`pmu_hal.2` のように初期値から変わらない大域。ファームウェアのどの命令もそこに書かないことを示す必要があり、ポインタを通した書き込みは見えない。
- 受理できるもの：模型で +3（`prvResetNextTaskUnblockTime`、`pvTaskIncrementMutexHeldCount`、`spi_flash_needs_reset_check`）。リストをたどる 3 つは、リストの長さの測度も要る。
- (d) は、呼び出し元が HAL の関数に大域のコンテキストを渡すとき（要点 4）にも要る。U18 の後に、呼び出し元の対象と合わせて別に設計する。

### (e) 拒否を続ける

今のまま。増分は 0。

### 共通の論点

- **`pre_sat` の証拠のメモリとコード（質問 3）。** 生成するモジュールは `pre_sat`（入口の状態が存在する）と `loaded`（イメージを持つメモリが存在する）を別々に述べる。前提がメモリを読むと、2 つを同時に満たす状態があることは、どちらからも出ない。`ro` のフィールドの範囲がコードのセグメント（ROM を含む）と重なり、フィールドの値がコードのバイトと違えば、`pre_sat` は通るのに、読み込んだイメージの上では前提を満たす状態がない。U15 は同じ問題を `ro` の定数の範囲で、`satOk` に「コードのセグメントと交わらない」を足して避けた。
- **大域との重なり（質問 5）。** `Separated` は排他的な能力だけを縛るので、`ro` の引数の借用と `ro` の大域の範囲は重なりうる。重なったバイトは各ステップの後に任意になる。(a1) の検査器は、フィールドのバイトが定数の範囲と交わらないことを含意で示す。窓とスタックの領域は `Sig.Pre` がすでに除く。
- **`havoc_widen`（U15a の `Reach.widen`）。** U15 の設計は、この補題の筋に「`Sig.Post` はフィールドのない能力ではメモリを読まない」を使った（[`u15-globals-design.md`](u15-globals-design.md) の 235 行）。Lean の証明（`RV32/Call.lean` の `Reach.widen`）は、増えたハボックのバイトが callee の範囲に交わらないことを前提にしていて、フィールドのバイトは callee の範囲の中にある。U18 はフィールドのある関数の呼び出しを拒否するので、この補題の前提には触れない。フィールドを呼び出しに渡すときに見直す。
- **環境の仮定が安全性を支えるようになる（質問 6）。** 今、引数の借用に他の実行主体が書いても、読んだ語を使わないので安全性は崩れない（定理は「ほかが書かない」を前提に述べるが、偽でも書き込みの範囲の主張は実機で成り立つ）。フィールドがあると、他の実行主体が書き換えたポインタをたどるので、仮定が偽なら実機で範囲の外に書きうる。
- **番地に固定した借用の拒否は定理の外にある。** U15 の `infer::fixed_borrows` は、入口の制約が基底を 1 つの番地に固定する借用を拒否し、`global` の行に書き換えさせる。基底を 2 つの番地のどちらかに絞る借用は拒否しない（[`u15-globals-design.md`](u15-globals-design.md) の 483 行）。フィールドがあると、割り込みが書く大域を引数の借用として書き、フィールドを置く抜け道になる。これを防ぐのは Rust の発見法と、上の環境の仮定だけである。
- **`ioDeny` の 2 つの論点（質問 7、8）。** PAU は拒否表の基準に当たる（要点 3）。MODEM_SYSCON と MODEM_LPCON は、拒否表の基準ではなく「次の基底までを 1 つのブロックとする」規則で CPU_APM に入っている（`trust.md` の 426〜432 行）。どちらも `ioDeny` という信頼の根拠の定数を変える。
- **模型が見ないもの（U18d）。** 読み出したポインタを通して窓の語を待つループ（2 関数）と、読み出したポインタを NULL までたどるループ（3 関数）は、模型では受理されうると数える。

### 比較

| | (a1) 凍ったフィールド | (a2) 変わるフィールド | (b) 不変の範囲 | (c) 定数の値だけ | (d) 大域のフィールド | (e) 拒否 |
| --- | --- | --- | --- | --- | --- | --- |
| 共有の `Typed` | 変えない | 変えない | 変えない | 変えない | `TokDef` を使うなら RV32 の意味だけ | 変えない |
| RV32 の信頼の根拠 | 定義は変えない（「暫定」の記述を確定。`pre_sat` は質問 3） | (a1) と同じ | `Code.Loaded`、`Protected` をデータに広げる | (a1) と同じ | (d1) は `Perm.sh` から外す大域と新しい仮定 | 変えない |
| 新しい仮定 | なし（既存の仮定に名前を付ける） | なし | データの区画が変わらない | なし | (d1) 排他性 | なし |
| 38 の中で受理できるもの（推定） | 10（8、+16） | 10（8、+16） | 0 | 10（8、+5） | +3 | 0 |
| 見積もり | Lean 400〜700、Rust 300〜500 | (a1) に Lean 600〜1000 を足す | 中 | (a1) より少し小さい | 大 | 0 |

括弧の中は、PAU を禁止したとき（8）と、CPU_APM を狭めたときの増分（+16、+5）。

## 推奨

(a1) を推す。

- 38 の中で受理できる関数は、(a1) と (a2) で同じで、(a2) の追加の機構に対象がない。(b) は 0、(d) は信頼の根拠に新しい仮定を足し、受理できるのは 3 で、リストをたどるループは別に測度が要る。
- (a1) は、共有の `Typed` も `RV32/Sem.lean` の定義も変えない。質問 8 は、`Sem.lean` に書いてある 4 バイトの読み方に確定するだけで答えられる（U7 の質問 2 の (b)）。
- (a1) は RV32 の検査器の形（`Ty` に能力がなく、借用は全点の事実）を保つ。フィールドは全点の事実に足すだけで、辺の検査もループの頭も変わらない。
- 空虚さの経路（証拠のメモリ、コードとの重なり、大域との重なり）は、どれも `satOk` か検査器の含意で塞げる。

あわせて、PAU を `ioDeny` に足すこと（質問 7）を推す。拒否表の基準に当たり、U18 の `pau_hal_*` が PAU に書く最初の関数になるからである。CPU_APM を狭めること（質問 8）は、U18c の最初に TRM で 2 つのブロックを確かめてから行うことを推す。

## 作業単位

各単位はコミットを小さく分け、CI を通してから次へ進む。

### U18a：Lean の規則と健全性

- `RV32/Check.lean`：`borrowOk`（定数の範囲でない借用の語のフィールド、`outFields` は空か同じ）、`globFacts`（フィールドの位置）、`loadTy`（フィールドの型）、`storeOk`（入る `rw` の借用のフィールドのバイトと交わらない）、定数の範囲との非交差、署名にフィールドがある関数の生きた呼び出しと末尾呼び出しの拒否。
- `RV32/Sound/`：`Holds` にフィールドの成立を足し、ストア、ハボック（窓、スタック、定数の範囲）、ロードで示す。出口のフィールドは不変条件から出す。
- `RV32/Sound/Sat.lean`：`Wit` にメモリの語の並びを足し、`Wit.state` はそれを書いたメモリにする。`satOk` は各フィールドが成り立つこと、フィールドのバイトがコードのセグメントと交わらないこと（質問 3 の (a)）を確かめる。
- `TypedTests/`：2 段のフィールド（`c` の `+0` が `h`、`h` の `+0` が窓の番地）を読んで窓に書く手書きの関数を、カーネルで検査する。フィールドのバイトに書く関数、フィールドを持つ大域、呼び出しを持つフィールドの関数が拒否されることも確かめる。
- 終わりの確認：`lake build` が通り、`grep -rnwE "sorry|admit|axiom|native_decide" lean --include='*.lean' --exclude-dir=.lake` が 4 件のまま。`TypedTests` の例の `#print axioms` が標準の 3 つ。

### U18b：Rust と 1 段の HAL の関数

- `crates/nocompiler-typed/src/sig.rs` と `rv32/ann.rs`：riscv32 では語のフィールドの幅を 4 にする（重なりの検査と出力）。`rv32/check.rs`：U18a と同じ規則。`rv32/witness.rs`：フィールドのメモリの値を証拠に入れる。`rv32/lean.rs`：フィールドを出力する（今もある `fields` の書き出し）。
- 対象（推定で受理できるもの）：
  - `pmu_hal_hp_set_sleep_active_backup_enable`：`a5 := *(a0)`、`*(a5 + 0x84) |= 0x80000000`、`*(a5 + 0x1c) |= 0x20000000`。`.ann` は `borrow h ↦ bytes[4] ro {0: int(0x600B0000)}`、`where 4 ∣ h`、`stack 0`。残る 5 つの `pmu_hal_hp_set_*` も同じ形（`+0x1c`、`+0x50`、`+0x84` の読み書き）。
  - `spi_flash_hal_check_status`：`a5 := *(a0 + 4)`、`*(a5)` と `*(a5 + 0xa4)` を読んで状態のビットを返す。`.ann` は `borrow h ↦ bytes[8] ro {4: int(0x60003000)}`。
  - `spi_flash_hal_gpspi_check_status`：`*(*(a0 + 4))` のビット 24 を返す。フィールドの値は `0x60081000`（SPI2 は禁止のブロックだが読める）。
- 終わりの確認：8 関数がそれぞれ `safe prove` で `proved` になり、モジュールの `fn.sig` の借用に `0x600B0000`（1611333632）のフィールドが出て、`pre_sat` の証拠がメモリの語を持つこと。フィールドの値を `0x600B1C00`（LP_WDT、禁止）にした `.ann` が `[store]` で拒否されること。フィールドを外した `.ann` が今と同じ `[load]` で拒否されること。CLI のテスト（`crates/nocompiler-cli/tests/rv32.rs`）に 1 つの実行として足す。

### U18c：拒否表（質問 7、8 の答えしだい）

- 質問 7 の (a)：`ioDeny` に PAU（`0x60093000`、`0x2000`、HP_SYSTEM の基底まで）を足す。`trust.md` の表の説明を直す。`pau_hal_set_regdma_entry_link_addr` と `pau_hal_set_regdma_wait_timeout` が `[store]` で拒否されることを確かめる。
- 質問 8 の (a)：最初に、ESP32-C61 の TRM で MODEM_SYSCON と MODEM_LPCON の範囲と機能（命令の取得、DMA、権限、リセットに関わるレジスタがないか）、モデムの電源が切れているときのアクセスの扱い（IO-2）を確かめる。当たるものがあれば止めて相談する。なければ CPU_APM を `0x6009A000..0x6009B000` と、MODEM_SYSCON と MODEM_LPCON を除く残りに分ける。
- 対象（質問 8 の (a) のとき）：
  - 1 段の 5 つ：`modem_clock_hal_enable_modem_common_fe_clock`（`a1 ≠ 0` なら `*(*(a0) + 0x14) |= 0x8000` と `|= 0x2000`）、`…_private_fe_clock`、`modem_clock_hal_deselect_all_{ble_rtc_timer,coex,wifi}_lpclk_source`（`*(*(a0 + 4) + k)` の 4 つのビットを落とす）。
  - 2 段の 11：`modem_clock_*_configure`（`a5 := *(*(a0))`、`*(a5 + 0x14)` などのビットを 1 つ書き換える。`wifi_*` は `*(a0 + 0x20)` の旗も読む）。`.ann` は `borrow c ↦ bytes[36] ro {0: int(h)}`、`borrow h ↦ bytes[8] ro {0: int(0x600A9C00), 4: int(0x600AF000)}`。
- 終わりの確認：16 関数が `proved` になり、狭めた後も残す範囲（`0x6009B000..0x600A9BFF` など）に書く `.ann` が拒否されること。

### U18d：計測と文書

- `coverage.py`：読み出したポインタを基底にした窓の語を待つループと、読み出したポインタを NULL までたどるループを、別の阻害要因（たとえば `LOOP:poll-loaded`、`LOOP:list`）として数える。フィールドで受理できる形（引数を根とし、生きた呼び出しがなく、フィールドのバイトに書かない）だけ `MEM:loaded-ptr` を外す模型にする。HAL のポインタの先の番地は模型からは見えないので、`ioDeny` に当たる関数は自己検査の名前の表で扱う。
- [`coverage.md`](coverage.md) に「U18 の後」、この文書に各単位の完了と「U18 のまとめ」、`trust.md` にフィールドの読み方と仮定、`docs/typed/cli.md` にフィールドの構文を書く。
- 終わりの確認：`coverage.py` の自己検査が通り、U18b と U18c で `proved` にした関数が候補で、`spi_flash_hal_poll_cmd_done` などが新しい阻害要因を持つこと。

## 人間が決めること

1. 方式
   - (a1) 凍ったフィールド：引数の借用に全点で同じ語のフィールドを置き、フィールドの位置の `lw` がその型を得る。ストアはフィールドのバイトに触れない。フィールドを持つ関数は呼び出しをしない（推奨）
   - (a2) 変わるフィールド：点ごとにフィールドを持ち、ストアで更新する（RV64 の `storeFields`）
   - (c) フィールドの値を定数に限る（(a1) の部分集合）
   - (d) 大域のフィールド（排他性の仮定か不変条件）
   - (e) 拒否を続ける
2. 語のフィールドの幅（質問 8、U7 の質問 2）
   - (a) `RV32/Sem.lean` の今の読み方（4 バイト境界の 4 バイトの語、リトルエンディアン）に確定する。共有の `Typed/Lang.lean` は変えず、Rust の riscv32 の幅を 4 にする（推奨）
   - (b) `Typed.Field` に幅を足す（共有のファイルで、RV64 と AArch64 に及ぶ）
3. `pre_sat` とメモリ
   - (a) 証拠にメモリの語を持たせ、`satOk` はフィールドの範囲がコードのどのセグメントとも交わらないことを確かめる。生成する定理の主張は変えない（推奨。U15 の `ro` の定数の範囲と同じ）
   - (b) (a) に加えて、`pre_sat` の主張に `Code.Loaded` を足す（入口の状態のメモリがイメージを持つ）。主張は強くなるが、生成するモジュールの定理の文面が変わる
   - (c) メモリを持たない証拠のまま、フィールドを持つ署名は `proved` にしない
4. フィールドを持つ関数の呼び出し
   - (a) U18 では、署名にフィールドがある関数の生きた呼び出しと末尾呼び出しを拒否し、callee の署名のフィールドも今のとおり拒否する（推奨）
   - (b) RV64 の `fieldsLent` のように、呼び出し元のフィールドを callee に貸す規則を入れる（callee に引数の借用を貸す規則が先に要る）
5. フィールドのバイトと大域の範囲
   - (a) 検査器が、フィールドのバイトが署名のどの定数の範囲とも交わらないことを含意で示す（推奨）
   - (b) `Sig.Pre` に「フィールドを持つ借用は定数の範囲と交わらない」を足す（信頼の根拠の変更）
   - (c) フィールドと定数の範囲を同じ署名に持たせない
6. 環境の仮定
   - (a) `trust.md` に「フィールドを持つ引数の借用には、関数の実行中にほかのタスク、割り込みハンドラ、DMA が書かない」を名前付きの仮定として書き、フィールドがあると安全性がこれに依ることと、番地に固定した借用の拒否（`fixed_borrows`）が定理の外であることを書く（推奨）
   - (b) 今の環境の仮定の文面のままにする
7. PAU
   - (a) `ioDeny` に PAU（`0x60093000..0x60094FFF`、HP_SYSTEM の基底まで）を足す。`pau_hal_*` の 2 つは対象から外れる（推奨。拒否表の基準「DMA を始めるブロック」に当たる）
   - (b) 足さない。IO-1 の仮定に PAU を含めたまま `pau_hal_*` を対象にする
8. CPU_APM の禁止範囲と MODEM_SYSCON、MODEM_LPCON
   - (a) U18c の最初に TRM で 2 つのブロックの範囲と機能を確かめ、命令の取得、DMA、権限、リセットに関わらなければ、CPU_APM の禁止範囲から除く。当たるものがあれば止めて相談する（推奨。+16）
   - (b) 今のまま禁止する（16 関数は拒否のまま）
9. リストと大域
   - (a) L のリスト（(a2) が要る）と G の大域（(d) が要る）は U18 で扱わず、U18 の後に対象と合わせて改めて決める（推奨）
   - (b) U18 の中で (a2) か (d) の設計案も出す
10. 模型
    - (a) U18d で `coverage.py` に、読み出したポインタを通した待ちのループとリストをたどるループの阻害要因を足し、フィールドで受理できる形だけ数える（推奨）
    - (b) 模型は今のままにし、この文書の分類の表を正とする

## 分からないこと

- SPI の HAL のコンテキストの `spi` の値。`spi_flash_hal_check_status` を MSPI1、`spi_flash_hal_gpspi_check_status` を GPSPI2 と推定したが、ELF の初期化の経路は読んでいない。どちらも読むだけなので、禁止のブロックでも受理は変わらない。
- MODEM_SYSCON と MODEM_LPCON のレジスタの範囲と機能、モデムの電源領域が切れているときのアクセスの結果。ESP-IDF の ELF は 2 つの基底を絶対記号として持つだけで、`reg_base.h` にはない。
- PAU の範囲。U14 の規則（次の基底まで）では `0x2000` バイトで、TRM では確かめていない。PAU の書き込みのうち、連結リストの番地や待ち時間の設定だけで DMA が始まるかは読んでいない（`PAU_START` のビットを書けば始まる）。
- PMU への書き込みの影響。`pmu_hal_hp_set_*_backup_*` は、次の電源の遷移で REGDMA の退避を起こす設定である（関数名と ESP-IDF の構成からの推定）。呼び出しの間に DMA を始めるとは読んでいないので、IO-1 の範囲と判断した。PMU は U14 で禁止しないと決めた。
- `pmu_hal.2` を書き換える命令がファームウェアにあるか。初期値だけを読んだ。
- 146 のうち、(a1) で実際に受理できる関数の数。38 だけを 1 つずつ調べた。残る 108 は別の阻害要因を持つ。
- Lean の検査の時間。フィールドの事実が `globFacts` に増えると、どの含意の問い合わせにも入る。対象の関数は小さいので問題にならないと推定するが、測っていない。

## 出典

- RV32：`lean/NoCompiler/RV32/{Check,Sem,Step,Spec,Call}.lean`、`lean/NoCompiler/RV32/Sound/{Basic,Sat}.lean`、`crates/nocompiler-typed/src/{sig.rs,rv32/check.rs}`、`docs/isa/trust.md`（RV32 の節、88、426〜445、625〜645 行）、[`phase4-design.md`](phase4-design.md)（質問 8、411 行）、[`phase5-widening-design.md`](phase5-widening-design.md)（U7、質問 2）、[`u14-periph-design.md`](u14-periph-design.md)、[`u15-globals-design.md`](u15-globals-design.md)（235、236、477、483 行）、[`u17-rom-design.md`](u17-rom-design.md)、[`coverage.md`](coverage.md)
- RV64 と AArch64：`lean/NoCompiler/Typed/{Lang,Check}.lean`、`lean/NoCompiler/Typed/Sound/{MemLoad,MemStore}.lean`、`lean/NoCompiler/A64/Check.lean`、[`docs/typed/syntax.md`](../typed/syntax.md)、[`docs/typed/checkers.md`](../typed/checkers.md)
- ESP-IDF v6.1.1（2026-12-06 に `https://raw.githubusercontent.com/espressif/esp-idf/v6.1.1/` から取得）：`components/soc/esp32c61/register/soc/reg_base.h`、`components/soc/esp32c61/register/soc/pau_reg.h`、`components/esp_hal_pmu/esp32c61/include/hal/pau_ll.h`
- ファームウェア：`tests/rv32/fixtures/esp32c61.elf`、`tests/rv32/fixtures/esp32c61_rev100_rom.elf`、`llvm-objdump`、`llvm-nm`（`/opt/homebrew/opt/llvm/bin`）、`scripts/rv32/coverage.py`

## U18a の完了

2026-12-06。人間が選んだ推奨の答え（`AGENTS.md` の「U18 の方式」）のうち、U18a（Lean の規則と健全性）を入れた。Rust の検査器は変えていない（U18b）。信頼の根拠の `RV32/{Step,Spec,Sem,Isa,Compressed,Machine,Adequacy}.lean`、共有の `lean/NoCompiler/Typed/`、`lean::audit` が固定する文面はどれも変えていない。`check_sound_in`、`pre_sat`、`Prog.sound` の主張も同じ。CI は走らせていない（push していない）。

### 検査器の規則（`RV32/Check.lean`）

- `borrowOk`：定数の範囲でない借用に、語のフィールド（`byte = false`、型の変数は引数）を許す。`outFields` は空か入口のフィールドと同じ。定数の範囲（`Cap.constRange`）の借用にフィールドがあれば拒否する（質問 5 の前提）。
- `capFactsOf`（`globFacts` の一部）：各フィールドについて `off + 4 ≤ len` と `4 ∣ base + off`。どちらも `Cap.valid` の `Cap.Field.holds` から出る。
- ロード：4 バイトの `lw` の番地が、あるフィールドの番地と 2^32 を法として等しいこと（`entEq`）を示せれば、結果はそのフィールドの型になる（`fieldTy`、`loadTyOf`）。`lb`、`lbu`、`lh`、`lhu` は今までどおり未知の語。
- `storeOk`：`rw` の借用に入るストアは、その借用の各フィールドの 4 バイトと交わらないことを含意で示す。ほかの借用のフィールドとは、`rw` の範囲がほかの範囲と交わらないこと（`Separated`）から交わらない。
- `fieldsOk`（`check` の新しい連言）：各フィールドの 4 バイトが署名のどの定数の範囲とも交わらないことを、大域の事実（`globFacts`）だけから含意で示す（質問 5 の (a)）。問い合わせは点の型を使わず、証明書は `.search` になる。
- `fieldless`：生きた呼び出し（`callAfter`）と末尾呼び出し（`tailOk`）は、呼び出し元の署名にフィールドがないときだけ受理する（質問 4 の (a)）。callee の署名のフィールドは、今までどおり `calleeSigOk` が拒否する。

フィールドのない記録では、どの問い合わせも内容と順序が前と同じである。フィールドのない関数について、既存の `.table` の証明書と生成するモジュールは変わらない。

### 健全性（`RV32/Sound/`）

- `Basic.lean`：`Holds` に最後の連言 `fields`（入口の評価 `ι0` のもとで、各フィールドの語が `int(ty)`）を足した。`FieldByte`（フィールドの 4 バイトのどれか）と `FieldsClear`（フィールドのバイトはスタック領域、窓、共有の領域のどれにもない）を定義した。
- `Field.lean`（新規）：`fields_clear`（`Sig.Pre` と `fieldsOk` から `FieldsClear`）、`store_fields`（`storeOk` が通ったストアはどのフィールドのバイトにも触れない。同じ借用は検査器の含意、ほかの借用は `Separated`）、`fieldTy_sound`（`fieldTy` が型を与えたロードの語はその型）、`Holds.field_holds`（任意の点でフィールドが成り立つ）。`fp_params`、`separated_params` を `Ret.lean` から、`mem_nat`、`mem_int` を `Sat.lean` からここへ移した。
- `Stack.lean`：`FieldsHold.frame`、`FieldsHold.write`。`Holds.havoc`、`Holds.havoc_io`、`Holds.store_out`、`Holds.store_stack`、`store_stack_sound` は、フィールドのバイトが失われる、得られる、窓、共有のどのバイトでもないこと、またはストアがフィールドのバイトに触れないことを仮定に取る。
- `Entry.lean`：`borrowOk_spec` と `cap_shape` がフィールドの形を返す。`cap_valid_bytes`（フィールドを持つ範囲の `Cap.valid` は範囲とフィールドの連言）、`exitCap_fp`、`exitCap_exclusive`、`exitCaps_eq`（出口の能力は `Borrow.exitCap`）、`separated_exit`。`init_holds` は `Cap.valid` から `fields` を出す。
- `Ret.lean`：出口の能力の `Cap.valid` は、範囲は入口から、フィールドは `outFields` が空なら空虚に、入口と同じなら `Holds.field_holds` から出す。`Separated` は `separated_exit` で出口の能力に移す。
- `Rules.lean`：`loadTyOf_holds`（`loadTy_holds` を一般化）。借用のロードは `fieldTy_sound`、借用のストアは `store_fields`、窓とスタックのストアと sp を書く命令のハボックは `FieldsClear` を使う。`succs_sound` は `FieldsClear` と `Separated` を受け取る。
- `Call.lean`、`Tail.lean`：`fieldsHold_of_fieldless`。`afterCall_holds` は呼び出しの後のフィールドの成立を仮定に取り、`fieldless` から空虚に与える。
- `Main.lean`：`check_sound_in` が `init_holds` の後に `fields_clear` で `FieldsClear` を作り、`point_sound` と戻りのハボックに渡す。

### `pre_sat`（`RV32/Sound/Sat.lean`）

- `Wit` に `words : List (Word × Word) := []` を足した。`Wit.mem` は各語を 4 バイトのリトルエンディアンで 0 のメモリに書いたもので、`Wit.state` のメモリにする。既定値が空なので、既存の証拠と Rust が出力する証拠はそのまま通る。
- `satOk` に 2 つの連言を足した。フィールドを持つ能力の範囲が像のどのセグメントとも交わらないこと（`hasFields`、`Protected` の連言に入れた）と、各フィールドが証拠のメモリで成り立つこと（`Cap.Field.holds` の `Decidable` を本体の形で与え、カーネルで決める）。
- `Cap.valid` の証明は `cap_valid_bytes` に替えた。

### テスト

- `lean/TypedTests/RV32Field.lean`（新規）：手書きの関数（`c.lw a5, 0(a0)`、`c.lw a5, 0(a5)`、`c.sw a0, 0(a5)`、`ret`）。`c` の `+0` が `h`、`h` の `+0` が HP_SYSTEM の語 `w` で、2 段のフィールドを読んで窓に書く。`check_sound` と、語を 2 つ持つ証拠の `pre_sat` をカーネルで検査し、公理は標準の 3 つ。出口のフィールドを入口と同じにした署名も受理する。拒否する場合はそれぞれ受理する対と並べた：入口と違う出口のフィールド、2 つ目のフィールドが成り立たない証拠、フィールドを持つ範囲がコードの先頭の語にある証拠（同じ範囲をコードの直前に置けば受理）、フィールドの番地の `lhu`（型を得ず、次のロードが拒否される）、定数の範囲と交わりうるフィールド（`fieldsOk`）、定数の範囲の借用のフィールド（`structOk`）、フィールドを持つ `flash_init_state`（`RV32Tail.lean`。点 2 の呼び出しと点 5 の末尾呼び出しだけが拒否され、フィールドを外せば受理）。
- `lean/TypedTests/RV32Store.lean`：フィールドを持つ借用は今まで `structOk` で拒否されていた。今は、オフセット 0 のフィールドはオフセット 16 のストアと交わらず受理し、オフセット 16 のフィールドはストアの点で拒否することを確かめる。
- `crates/nocompiler-typed/tests/rv32_lean.rs`：`lean_decides_what_rust_decides` の 2 つの場合（`nc_sum` と `vListInitialiseItem` の「borrow with a field」）は、Lean が受理し Rust が拒否するようになった（Rust のほうが厳しく、健全性は損なわない）。2 つとも「入口と違う出口のフィールド」に替え、両方が構造で拒否することを確かめる形にした。語のフィールドの一致の確認は U18b で戻す。
- 手元の結果（2026-12-06、macOS arm64）：`lake build` は 677 ジョブで成功。`cargo build --locked --release -p nocompiler-cli` は成功。`cargo test --locked --release -p nocompiler-typed -p nocompiler-rel --no-fail-fast` はすべて成功（`rv32_lean` の 5 件を含む）。`NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32` は 34 件すべて成功。`cargo fmt --all --check` と `cargo clippy --release --workspace --all-targets -- -D warnings` は通った。禁止語の数は 4 のまま。
- フィクスチャの一括証明（U17c と同じスクリプト、`--rom` 付き）：U17c の結果と 1 行ずつ同じ。116 個が `proved`、`__udivdi3` と `__umoddi3` は単独では予期どおり拒否、`nc_sum_contradiction` はその名前の関数がない（前と同じ）。

### 設計案からの違い

- `satOk` がコードと比べるのは、フィールドのバイトではなく、フィールドを持つ能力の範囲全体である。質問 3 の (a) は「フィールドの範囲」、U18a の項目は「フィールドのバイト」と書いていた。範囲全体のほうが強く、U15 の `ro` の定数の範囲と同じ形で、証拠を探す側（U18b の `witness.rs`）も単純になる。
- 定数の範囲の借用にフィールドを許さない規則は `borrowOk` に置いた（`structOk` で拒否）。
- 生きた呼び出しの拒否は「署名にフィールドがある関数」の全体についてで、呼び出しの点でフィールドがどうかは見ない。

### U18b に残ること

- `rv32/check.rs` に `storeOk` のフィールドの問い合わせ、`fieldTy`、`fieldsOk`、`fieldless`、`borrowOk` の変更を写す。`.table` の証明書では、点の型の問い合わせ（`storeOk` の `apart`、`fieldTy` の `entEq`）を `oks` に入れる。`fieldsOk` は `.search` の空の型で問い合わせるので `oks` は要らない。
- `witness.rs`：フィールドの語を `Wit.words` に出し、フィールドを持つ範囲をコードから離す。`lean.rs` は `words` を書き出す。
- riscv32 の語のフィールドの幅を 4 にする（`sig.rs`、`rv32/ann.rs`）。
- 今の `lean.rs` は `outFields` が `None`（`->` なし）のとき `[]` を出す。構文では `->` がなければ出口は入口と同じなので、出口のフィールドを失う。Lean では `[]` も受理されるので健全だが、U18b で入口と同じものを出すか決める。
- `rv32_lean.rs` に、語のフィールドを持つ受理の場合と、フィールドに書く拒否の場合を戻す。
- `trust.md`：質問 6 の (a) の仮定（フィールドを持つ引数の借用には、実行中にほかのタスク、割り込みハンドラ、DMA が書かない）は、設計案では U18d で書く。`safe prove` がフィールドを持つ署名に `proved` を出すのは U18b からなので、遅くとも U18b で書く（順序は人間が決める）。`trust.md` の 88 行目（「the first checker rejects fields」）と 685 行目（RV32 の対象に「none with fields」、拒否するものに「fields」）は、Lean の検査器については U18a で古くなった。Rust はまだフィールドを拒否するので、出力される結果については今も正しい。

## U18b の完了

2026-12-06。U18b（Rust の検査器と 1 段の HAL の関数）を入れた。Lean のファイルと信頼の根拠（`RV32/{Step,Spec,Sem,Isa,Compressed,Machine,Adequacy}.lean`、共有の `lean/NoCompiler/Typed/`、`lean::audit` が固定する文面）は変えていない。CI は走らせていない（push していない）。

### 検査器（`crates/nocompiler-typed/src/rv32/check.rs`）

U18a の Lean の規則を同じ順序で写した。

- `borrow_ok`（`borrowOk`）：定数の範囲でない借用に、パラメータだけを使う語のフィールドを許す。出口のフィールドは、なし、空、入口と同じのどれか。バイトのフィールド（`u8`）は今までどおり拒否する。
- `sig_facts`（`globFacts` の `capFactsOf`）：各フィールドの `off + 4 ≤ len` と `4 ∣ base + off` を足した。証拠を探す側もこの事実の下で値を選ぶ。
- ロード：借用の範囲に入る `lw` の番地が、あるフィールドの番地と 2^32 を法として等しいと出れば、結果はそのフィールドの式になる（`field_ty`、`load_ty_of`）。探す順は借用の順、その中はオフセットの順で、Lean の `findSome?` と同じ。
- `store_ok`：`rw` の借用に入るストアは、その借用の各フィールドの 4 バイトと交わらないことを含意で示す。示せなければその借用は使わず、次の借用を見る（Lean の `any`）。
- `fields_ok`（`fieldsOk`）：`struct_ok` と `points_ok` の間に置いた。空の型（大域の事実だけ）で問い合わせる。拒否は `[sig]`、`First::FieldsOk` で、生成するモジュールは `fn.structOk = true` と `fn.fieldsOk = false` を述べる。
- `fieldless`：生きた呼び出し（`call_after` の側条件）と末尾呼び出し（`tail_ok`）を、署名にフィールドがあれば `[call]` で拒否する。

`.table` の証明書の `oks` は書いていない。RV32 のモジュールは型に `certs` を書かず、どの問い合わせも探索（`.search`）で決めるので、写すものがない。

### 証拠と生成するモジュール

- `witness.rs`：`Witness` に `words`（番地と値）を足した。値はフィールドの式を評価して 2^32 で割った余り、番地は `base + off`（`field_words`）。`check_in` は `satOk` の 2 つの連言を写した。フィールドを持つ範囲は書き込める範囲と同じくコードのどのセグメントとも交わらないこと（`apart_facts` にも足したので、値はその下で選ばれる）と、各フィールドが証拠のメモリ（先に書いた語が勝つ、`Wit.mem` と同じ）で成り立つことである。
- `lean.rs`：`Wit` に `words := [...]` を書く。出口のフィールドは `->` がなければ入口のフィールドを書く（`SigCap::exit_fields`）。構文の意味どおりで、Lean はどちらも受理する。フィールドのない借用では今までと同じ `[]` になるので、既存のモジュールは変わらない。

### 語のフィールドの幅（`crates/nocompiler-typed/src/sig.rs`）

`resolve_for` が riscv32 のときだけ、語のフィールドの重なりを 4 バイトで調べる。riscv64 と aarch64 は 8 バイトのまま。`rv32/ann.rs` は署名を解決しない（`rv32/infer.rs` が `resolve_for(.., Target::Riscv32)` を呼ぶ）ので、変えていない。フィールドの幅は Lean に出力しない（RV32 の `Cap.Field.holds` は 4 バイトの語を読む）。

### 対象の関数

8 関数の `.ann` を `tests/rv32/fixtures/` に置いた。値は設計案のとおりで、HAL のコンテキストのポインタの値はファームウェアの初期化からは読んでいない（`.ann` の主張である）。

| 関数 | 借用 | 窓 | `safe prove`（手元、1 関数ずつ） |
| --- | --- | --- | --- |
| `pmu_hal_hp_set_sleep_active_backup_enable` | `bytes[4] ro {0: int(0x600B0000)}` | PMU の読み書き | `proved`、11.2 秒（最初の実行） |
| `pmu_hal_hp_set_sleep_active_backup_disable` | 同じ | 同じ | `proved`、2.3 秒 |
| `pmu_hal_hp_set_sleep_modem_backup_enable` | 同じ | 同じ | `proved`、1.8 秒 |
| `pmu_hal_hp_set_sleep_modem_backup_disable` | 同じ | 同じ | `proved`、1.8 秒 |
| `pmu_hal_hp_set_modem_active_backup_enable` | 同じ | 同じ | `proved`、1.8 秒 |
| `pmu_hal_hp_set_modem_active_backup_disable` | 同じ | 同じ | `proved`、1.9 秒 |
| `spi_flash_hal_check_status` | `bytes[8] ro {4: int(0x60003000)}` | MSPI1 の読み出し | `proved`、2.1 秒 |
| `spi_flash_hal_gpspi_check_status` | `bytes[8] ro {4: int(0x60081000)}` | SPI2 の読み出し | `proved`、1.8 秒 |

時間は `safe prove` が出力する Lean の検査の時間（測定）。最初の 1 つだけ長いのは、Lean のライブラリをディスクから読む時間が入ったためと推定する。モジュールの `fn.sig` の借用には `1611333632`（`0x600B0000`）のフィールドが入口と出口に出て、`wit` はその語を 1 つ持つ（CLI のテストで確かめる）。

設計案の終わりの確認のうち、フィールドの値を `0x600B1C00`（LP_WDT）にした `.ann` は `[store]`（`+0xe` のストアが LP_WDT から離れると示せない）、フィールドを外した `.ann` は `[load]`（`+0xa`、番地が未知の語）で拒否される。

### テスト

- `sig.rs` の単体テスト：同じ節を riscv32、riscv64、aarch64 で解決し、4 バイト離れた 2 つのフィールドが riscv32 だけで通り、2 バイト離れたものはどれでも重なりとして拒否されることを確かめる。
- `tests/rv32_check.rs`：8 関数の受理と証拠の語、`lw` の後の a5 が PMU の基底になること。拒否：フィールドなし（`[load]`）、LP_WDT（`[store]`）、フィールドへのストア、大域と交わりうるフィールド（`FieldsOk`）とそれを `where` で離した受理、定数の範囲のフィールド、フィールドを持つ関数の呼び出し（`realtime_getres`、`[call]`）。幅と位置：4 バイト離れた 2 つは受理、重なる 2 つは注釈の誤り、4 の倍数でないオフセットと範囲をはみ出すフィールドは事実が矛盾して証拠がない。U18a まで「フィールドは範囲外」を確かめていた 2 つのテストは、バイトのフィールドと違う出口のフィールドの拒否、ストアがよけるフィールドの受理に替えた。
- `tests/rv32_lean.rs`：Lean と Rust が同じ判定をする場合に、語のフィールドの受理 6 つ（値が 0 でないので、`Wit.words` が成り立たせる）と拒否 4 つを足した。`pre_sat` を Lean が拒否する場合に、フィールドの語を書かない証拠と、フィールドを持つ範囲をコードに置いた証拠（フィールドはメモリで成り立つ）を足した。
- `crates/nocompiler-cli/tests/rv32.rs`：`safe_prove_proves_functions_with_word_fields` は 3 関数（`pmu_hal_hp_set_sleep_active_backup_enable`、2 つの `spi_flash_hal_*check_status`）を 1 回の実行（Lean は 1 プロセス）で `proved` にし、モジュールのフィールドと証拠の語を読む。`safe_prove_refuses_word_fields_it_cannot_prove` は Lean を使わない 6 つの拒否（LP_WDT、フィールドなし、フィールドへのストア、大域、呼び出し、4 の倍数でないオフセット）を確かめる。
- `lean_decides_a_closed_set` にはフィールドを持つ関数の呼び出しを足していない。Rust が先に拒否して Lean に渡らない。Lean の拒否は U18a の `TypedTests/RV32Tail.lean`（`flash_init_state`）が確かめている。

### 文書

- `docs/isa/trust.md`：フィールドの読み方を確定とし（88 行目）、「Word fields」の節を足した。`pre_sat` の証拠がフィールドの語を持つこと、環境の仮定 FIELD-1（質問 6 の (a)：フィールドを持つ借用には、実行中にほかのタスク、割り込みハンドラ、DMA が書かない。安全性がこれに依る理由と、`fixed_borrows` の拒否が定理の外であること）、フィールドを拒否すると書いていた行（大域の節、既知の穴の RV32 の項）を直した。
- `docs/typed/cli.md`：riscv32 の語のフィールドの構文、拒否、使っている `.ann` を書いた。

### 設計案からの違い

- `.table` の `oks` は写していない（上の「検査器」）。
- 出口のフィールドは、`->` がなければ入口のものを出すことにした。
- `RV32/Sem.lean` のコメントはまだ読み方を「暫定」と書いている。信頼の根拠のファイルなので U18b では変えず、`trust.md` にその旨を書いた。
- 設計案は CLI のテストを 1 つの実行としていたが、Lean を使う証明と、Lean を使わない拒否の 2 つのテストに分けた。

### 手元の確認（2026-12-06、macOS arm64）

- `cargo build --locked --release -p nocompiler-cli`：成功。
- `cargo test --locked --release --workspace --lib --bins --no-fail-fast`（CI と同じ環境変数）：すべて成功。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --locked --release -p nocompiler-typed -p nocompiler-rel --no-fail-fast`：すべて成功。ただしこの実行の `rv32_check` と `rv32_lean` は古いバイナリだった（作業用のコピーを `cp` で戻したファイルの更新時刻が古く、Cargo が作り直さなかった）。2 つは `touch` の後に作り直して実行し、`rv32_check` 74 件、`rv32_lean` 5 件が成功した。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32`：36 件すべて成功（139 秒）。
- `cargo fmt --all --check`、`cargo clippy --release --workspace --all-targets -- -D warnings`：通った。禁止語の数は 4 のまま。
- フィクスチャの一括証明（U17c と同じスクリプト、`--rom` 付き）：U17c の結果と 1 行ずつ同じ（違うのは時間の数字だけ）で、新しい 8 関数が加わった。124 個が `proved`、`__udivdi3` と `__umoddi3` は単独では予期どおり拒否、`nc_sum_contradiction` はその名前の関数がない（前と同じ）。

## U18c の完了

2026-12-06。U18c（拒否表）を入れた。人間の決定（`AGENTS.md` の「U18c の MODEM と監視ブロック」）に従い、設計案の質問 8 の (a)「CPU_APM の範囲から MODEM_SYSCON と MODEM_LPCON を除く」ではなく、語単位の (a′) にした。信頼の根拠で変えたのは `RV32/Step.lean` の `ioDeny` の表とそのコメントだけで、補題（`ioDeny_fits`、`iostore_sound`）は表の要素ごとに働くので、証明は変えていない。CI は走らせていない（push していない）。

### `ioDeny`（15 から 24 の要素）

| 範囲 | 名前 | 変更 |
| --- | --- | --- |
| `⟨0x6001A000, 0x1000⟩` | PSARM_MEM_MONITOR | 追加。TRM v1.0 の表 5.3-2 の「Memory Access Monitor 2」。`reg_base.h` にはなく、今までは PVT の禁止しない範囲にあった |
| `⟨0x60093000, 0x2000⟩` | PAU | 追加。HP_SYSTEM の基底まで。`PAU_REGDMA_CONF_REG`（+0x0）に `PAU_START`、+0xc〜+0x18 に REGDMA の連結リストの番地 |
| `⟨0x6009A000, 0xFC00⟩` | CPU_APM | 今までの `⟨0x6009A000, 0x16000⟩` を MODEM_SYSCON の基底で切った |
| `⟨0x600A9C00, 0x4⟩` | MODEM_SYSCON | TEST_CONF |
| `⟨0x600A9C08, 0xC⟩` | MODEM_SYSCON_CLK_CONF_FORCE_ON | +0x8〜+0x13（MODEM_RST_CONF を含む） |
| `⟨0x600A9C18, 0x53E8⟩` | MODEM_SYSCON_WIFI_BB_CFG | +0x18 から MODEM_LPCON の基底まで |
| `⟨0x600AF000, 0x4⟩` | MODEM_LPCON | TEST_CONF |
| `⟨0x600AF010, 0x8⟩` | MODEM_LPCON_MODEM_SRC_CLK_CONF | +0x10〜+0x17 |
| `⟨0x600AF01C, 0x7E4⟩` | MODEM_LPCON_CLK_CONF_FORCE_ON | +0x1c から I2C_ANA_MST の基底まで（RST_CONF +0x24 を含む） |
| `⟨0x600AF800, 0x800⟩` | I2C_ANA_MST | モデムの `reg_base.h` が名指すブロック。PMU の基底まで |

CPU_APM の基底から PMU の基底までで、ストアが書けるのは 24 バイトだけになった。MODEM_SYSCON の +0x4（CLK_CONF）と +0x14（CLK_CONF1）、MODEM_LPCON の +0x4〜+0xF（LP_TIMER_CONF、COEX_LP_CLK_CONF、WIFI_LP_CLK_CONF）と +0x18（CLK_CONF）である。名前は各範囲の最初のレジスタで、Rust の表と出力に同じ名前を使う。I2C_ANA_MST を独立の要素にしたのは指示にない追加で、禁止の範囲は変わらず、拒否のメッセージと出力の名前が正しくなる。

### Rust と道具

- `check::IO_BLOCKS`：51 から 66 の区画。PSARM_MEM_MONITOR とその後の RESERVED、PAU を禁止に、モデムの区画を上の表と書ける 4 つのレジスタの範囲（LPCON の +0x4〜+0xF は 3 つのレジスタに分けた）で並べた。`io_deny()` は 24 の要素を返し、`lean_io_deny_is_the_rust_table` が Lean と `rfl` で一致を確かめる。`--assume` の発見法とストアの規則は `io_deny()` を読むので、そのまま追従する。単体テストは、名前が一度ずつ使われること（出力は区画の番号を名前に写すので、重複すると同じ名前が 2 回出る）、禁止の大きさ、CPU_APM から PMU までで書けるのがちょうど 0x18 バイトであることを確かめる。
- `witness.rs`：フィールドを持つ 2 つの範囲を離す事実を探索に加えた。`Sig.Pre` は読み出し専用の範囲どうしの重なりを許すが、重なると 2 つのフィールドが 1 つの語に別の値を求める。今までの探索はそういうメモリを選び、2 段の `.ann` はすべて `[sig] the precondition has no satisfying assignment found` になった。探索の手がかりにすぎず、証拠は Lean の `pre_sat` が検査する。今の署名にフィールドを持つ範囲が 2 つあるものはない。
- `coverage.py`：表の要素数の確認を 24 にした。`PERIPH:store-deny-modem` はモデムの禁止の語へのストアの意味になる。計測では 8 関数から 3 関数に減った。外れた 5 つ（`modem_clock_i2c_master_configure`、`calibrate_ocode`、`regi2c_ctrl_*` の 3 つ。どれも MODEM_LPCON の +0x18 に書く）は callee が阻むので候補にならず、候補は 195（`--rom` で 203）のまま。`PERIPH:store-deny` は 24 関数のままで、定数の番地で PAU か PSARM_MEM_MONITOR に書く関数はない。自己検査は `--rom` の有無とも通った。

### 対象の関数

16 関数の `.ann` を `tests/rv32/fixtures/` に置いた。1 段の 5 つは `borrow h ↦ bytes[8] ro {0: int(0x600A9C00), 4: int(0x600AF000)}`、2 段の 11 は `borrow c ↦ bytes[36] ro {0: int(h)}` とその `h`（36 は `modem_clock_context.0`、8 は `modem_clock_hal.1` の大きさ）。分岐の合流点に `join` を書いた（`wifi_*` の 4 つと `enable_modem_*_fe_clock` の 2 つ）。値は設計案のとおりで、HAL のコンテキストの中身は `.ann` の主張である。

| 関数 | 段 | 書くレジスタ | `safe prove`（手元、1 関数ずつ） |
| --- | --- | --- | --- |
| `modem_clock_hal_enable_modem_common_fe_clock` | 1 | SYSCON +0x14 | `proved`、2.8 秒 |
| `modem_clock_hal_enable_modem_private_fe_clock` | 1 | SYSCON +0x14 | `proved`、4.3 秒 |
| `modem_clock_hal_deselect_all_ble_rtc_timer_lpclk_source` | 1 | LPCON +0x4 | `proved`、3.9 秒 |
| `modem_clock_hal_deselect_all_coex_lpclk_source` | 1 | LPCON +0x8 | `proved`、4.1 秒 |
| `modem_clock_hal_deselect_all_wifi_lpclk_source` | 1 | LPCON +0xc | `proved`、3.9 秒 |
| `modem_clock_wifi_mac_configure` | 2 | SYSCON +0x14 | `proved`、3.9 秒 |
| `modem_clock_wifi_bb_configure` | 2 | SYSCON +0x14 | `proved`、3.8 秒 |
| `modem_clock_wifi_apb_configure` | 2 | SYSCON +0x14 | `proved`、4.0 秒 |
| `modem_clock_wifi_bb_44m_configure` | 2 | SYSCON +0x14 | `proved`、4.6 秒 |
| `modem_clock_ble_mac_configure` | 2 | SYSCON +0x14 | `proved`、3.2 秒 |
| `modem_clock_ble_i154_bb_configure` | 2 | SYSCON +0x14 | `proved`、3.2 秒 |
| `modem_clock_bt_apb_configure` | 2 | SYSCON +0x14、+0x4 | `proved`、4.8 秒 |
| `modem_clock_bt_peripheral_configure` | 2 | SYSCON +0x4 | `proved`、20.9 秒 |
| `modem_clock_etm_configure` | 2 | SYSCON +0x4 | `proved`、3.4 秒 |
| `modem_clock_data_dump_configure` | 2 | SYSCON +0x4（ビット 31 CLK_DATA_DUMP_EN、21 CLK_DATA_DUMP_MUX） | `proved`、4.5 秒 |
| `modem_clock_coex_configure` | 2 | LPCON +0x18 | `proved`、9.8 秒 |

時間は `safe prove` が出力する Lean の検査の時間（測定）。`bt_peripheral_configure` が長いのは、窓へのストアが 5 つあり、それぞれ 24 の要素について離れていることを問うためと推定する（Rust の問い合わせは 1019 回で、ほかは 130〜430 回）。

`pau_hal_set_regdma_entry_link_addr` と `pau_hal_set_regdma_wait_timeout` は、PAU のフィールドの `.ann` で `[store] ... is not known to be apart from PAU [0x60093000, 0x60095000)` として拒否される（測定）。フィールドの値だけを HP_SYSTEM（`0x60095000`）にすると `checked` になるので、拒否は PAU の要素による。

### テスト

- `lean/TypedTests/RV32IoStore.lean`：禁止の範囲の並びのすぐ外の語に、モデムの書ける 4 つの範囲（LPCON の +0x4〜+0xF は 3 語）と PSARM_MEM_MONITOR、PAU の前後を足した。PAU の REGDMA_CONF と連結リストの番地、2 つのリセットのレジスタ、CPU_APM の 4 KB の後の予約の語、I2C_ANA_MST の語が拒否されることを足した。
- `crates/nocompiler-typed/tests/io/mod.rs`：`ios_param` の範囲を書ける各レジスタにした変種（受理、`STORE_MODEM`）と、SYSCON +0x10、LPCON +0x10、LPCON +0x24、PAU の先頭、PSARM_MEM_MONITOR の最後の語に届く変種（拒否）。`rv32_check.rs` と、Lean と Rust の判定の一致（`rv32_lean.rs`）の両方で走る。
- `crates/nocompiler-cli/tests/rv32.rs`：`safe_prove_proves_the_modem_clock_functions` は 3 関数（2 段で LPCON +0x18、1 段で SYSCON +0x14、LPCON +0xc）を 1 回の実行（Lean は 1 プロセス）で `proved` にし、出力のレジスタ名と証拠の語を確かめる。`safe_prove_refuses_stores_the_deny_list_keeps` は Lean を使わない 4 つの拒否（PAU、LPCON +0x24、SYSCON +0x10、PSARM_MEM_MONITOR。フィールドの値を変えて届かせ、メッセージが範囲を名指す）。

### 文書

- `docs/isa/trust.md`：拒否表の説明を書き直し、U18c で足した、変えた要素の表に出典（TRM の sha256、表 5.3-2 の 208〜209 ページ、ESP-IDF v6.1.1 のモデムの `reg_base.h`、`modem_syscon_reg.h`、`modem_lpcon_reg.h`、`_Static_assert` の 0x2c と 0x50）と理由を書いた。リセットのレジスタと、ヘッダーが名前以上を書かないレジスタは禁止のまま、CLK_DATA_DUMP_EN と CLK_DATA_DUMP_MUX はクロックのビットとして扱うこと、TRM はこの範囲を Reserved としか書かないので許した語はヘッダーとドライバの使い方だけに依ることを書いた。IO-2 に、モデムの電源が切れているときにこれらの語へのロードとストアがどうなるかを述べた資料は見つからず、根拠はヘッダーとドライバの使い方だけであることを足した。
- `docs/typed/cli.md`：窓へのストアの節と出力の名前、2 段のフィールド、フィールドを使う `.ann` の一覧。

### 設計案からの違い

- (a′) は人間の決定による（上記）。設計案の (a) なら MODEM_SYSCON と MODEM_LPCON の全体を書けた。
- I2C_ANA_MST を独立の要素にした（禁止の範囲は同じ）。
- 2 段のフィールドには `witness.rs` の変更が要った（上記）。設計案は 2 段の `.ann` の形だけを書いていた。
- `coverage.py` の `MEM:loaded-ptr` の扱いと自己検査の名前の表は U18d のまま（変えていない）。

### 手元の確認（2026-12-06、macOS arm64）

- `lake build`：677 ジョブで成功。禁止語の数は 4 のまま。
- `cargo build --locked --release -p nocompiler-cli`：成功。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --locked --release -p nocompiler-typed -p nocompiler-rel --no-fail-fast`：すべて成功（`rv32_check` 75 件、`rv32_lean` 5 件を含む。`SKIPPED` なし。テストのソースを `touch` してから実行）。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32`：38 件すべて成功（161 秒）。
- `cargo fmt --all --check`、`cargo clippy --release --workspace --all-targets -- -D warnings`：通った。
- フィクスチャの一括証明（U17c と同じスクリプト、`--rom` 付き）：U18b の結果と 1 行ずつ同じ（違うのは時間だけ）で、新しい 16 関数が加わった。140 個が `proved`、`__udivdi3` と `__umoddi3` は単独では予期どおり拒否、`nc_sum_contradiction` はその名前の関数がない（前と同じ）。同じ 127 行の時間の合計は 357 秒から 369 秒。最も増えた `Cache_Get_Line_Size`（1.7 秒から 11.8 秒）は窓に触れず、スクリプトが最初に証明する関数で、もう一度測ると 6.6 秒と 5.7 秒だった。Lean のライブラリを読む時間の揺れと推定する。

## U18d の完了

2026-12-06。U18d（計測と文書）を入れた。設計案の質問 10 の (a) に従い、`scripts/rv32/coverage.py` の模型を変え、[`coverage.md`](coverage.md) に「U18 の後」を書いた。Lean と Rust のファイル、信頼の根拠は変えていない。CI は走らせていない（push していない）。

### 模型（`coverage.py`）

- メモリから読んだ語に、その語を読んだ番地の根（引数から定数のオフセットをたどる道、定数の番地、その他、合流で混ざったもの）を持たせた。設計の「計測の方法」の作業用のスクリプトと同じ考え方である。根を持たせただけの段階で、`--rom` の有無とも出力と `--json` が前と同じであることを確かめた。
- 引数を根とする道を基底にしたアクセスは阻害要因にしない。フィールドのバイトに書く関数（`MEM:loaded-ptr-store`、(a2)）と、フィールドを持ち生きた経路で呼び出す関数（`MEM:loaded-ptr-call`、`fieldless`）は止める。定数の番地から読んだポインタは `MEM:loaded-ptr-global`（(d)）、根が引数でないものは `MEM:loaded-ptr-other` とした。
- 読み出したポインタを通して窓の語を待つループを `LOOP:poll-loaded`、運ばれるポインタを自分を通して読むループを `LOOP:list` とした。
- ポインタの先の番地は模型から見えないので、`ioDeny` に当たる関数は自己検査の名前の表 `FIXTURE_MODEL_ONLY` で扱う。模型の数は構造だけで決め、表の関数は候補に数えたまま、候補であることを確かめる。
- 自己検査に、U18b と U18c で `proved` にした 24 関数と、38 の分類の 6 関数の阻害要因を足した。

### 結果

| 項目 | U18 の前 | U18 の後 |
| --- | --- | --- |
| 受理されうる関数（`--rom` なし） | 195 | 223 |
| 受理されうる関数（`--rom`） | 203 | 231 |

増えた 28 は、`proved` の 24 と、模型だけの 4（PAU の 2 つ、`spi_flash_hal_gpspi_device_config`、`uart_hal_write_txfifo`）である。`MEM:loaded-ptr-*` と 2 つの `LOOP` を取り除くと、203 から 241（38）になり、この文書の「38 の分類」と行ごとに一致した。大域から読む 6（うち 3 つは `LOOP:list` も持つ）、フィールドに書く 2（`uxListRemove`、`vListInsertEnd`）、読み出したポインタを通した待ち 2 である。

`spi_flash_hal_gpspi_device_config` は、作業用の `.ann`（`{4: int(0x60081000)}` と `join` 2 つ）で `safe check` を走らせ、SPI2 へのストアの `[store]` で拒否されることを測った。設計の表の「できない（SPI2 は禁止のブロック）」は推定だったが、測定になった。`uart_hal_write_txfifo` は走らせていない。

新しい阻害要因を逆アセンブルと照らした関数は、`LOOP:list` が `find_desc_for_int.constprop.0`、`find_entry_and_check_all_reset`、`task_wdt_timer_feed`、`vListInsert`、`heap_caps_enable_nonos_stack_heaps`、`LOOP:poll-loaded` が `spi_flash_hal_poll_cmd_done`、`spi_flash_hal_gpspi_read`、`MEM:loaded-ptr-store` が `uxListRemove` である。`LOOP:list` の最初の版が拾った `SysTickIsrHandler` と `heap_bubble_down` はリストではなかったので、規則を狭めた（[`coverage.md`](coverage.md) の「U18 の後」）。

### 設計案からの違い

- 設計案は U18d で `trust.md` にフィールドの読み方と仮定を、`docs/typed/cli.md` にフィールドの構文を書くとしていた。どちらも U18b と U18c で書いたので、U18d では変えていない。
- 設計案は「フィールドで受理できる形だけ `MEM:loaded-ptr` を外す」としていた。外さない形を 4 つの名前に分け、次に足す規則の増分を形ごとに数えられるようにした。
- レジスタ越しのジャンプ（`JUMP:reg`）も、`fieldless` では末尾呼び出しとして数える。フィールドを持つ関数のレジスタ越しのジャンプは、読んだ範囲ではどれも文脈の関数ポインタへの末尾呼び出しだった。

### 手元の確認（2026-12-06、macOS arm64）

- `python3 -I scripts/rv32/coverage.py --no-build` と、`--rom tests/rv32/fixtures/esp32c61_rev100_rom.elf` を付けた実行：自己検査は両方とも通った。
- `--rules lenient` と `--n1-branches eq` の自己検査は U18d の前から通らない（6 件と 11 件）。U18d の後は 6 件と 12 件である。増えた 1 件は `--n1-branches eq` の `pau_hal_set_regdma_wait_timeout` で、`abort` への経路を殺す事実が符号つきの比較の分岐（U13）から来るので、U13 の前の模型では候補にならない（予期どおり）。
- `grep -rnwE "sorry|admit|axiom|native_decide" lean scripts/rv32 --include='*.lean' --exclude-dir=.lake | wc -l` は 4 のまま。Lean と Rust は変えていないので、`lake build` と Cargo のテストは走らせていない。

## U18 のまとめ

2026-12-06。U18a〜d で、引数の借用に全点で同じ語のフィールド（凍ったフィールド、(a1)）を置き、読み出したポインタを基底にしたアクセスを受理するようにした。

### 証明した関数

24 関数を `safe prove` で `proved` にした（測定、手元）。どれも生きた経路で何も呼ばない葉で、単独の定理である。

| 単位 | 関数 | 先 |
| --- | --- | --- |
| U18b | `pmu_hal_hp_set_*_backup_{enable,disable}` の 6 | PMU（1 段） |
| U18b | `spi_flash_hal_check_status`、`spi_flash_hal_gpspi_check_status` | MSPI1、SPI2 の読み出し（1 段） |
| U18c | `modem_clock_hal_enable_modem_{common,private}_fe_clock`、`modem_clock_hal_deselect_all_{ble_rtc_timer,coex,wifi}_lpclk_source` | MODEM_SYSCON、MODEM_LPCON のクロックのレジスタ（1 段） |
| U18c | `modem_clock_*_configure` の 11 | 同じ（2 段） |

フィクスチャの一括証明は U17c の 116 から 140 になった（U18b で 124、U18c で 140）。U18a〜c は U18c の CI run `47640508304` で成功した。模型の候補は 195 から 223（`--rom` で 203 から 231）で、そのうち 4 は検査器が拒否する。

### 信頼の根拠の変更

- `RV32/Step.lean` の `ioDeny`：15 から 24 の要素（U18c）。PSARM_MEM_MONITOR と PAU を足し、CPU_APM を MODEM_SYSCON の基底で切り、MODEM_SYSCON と MODEM_LPCON を語単位にした（書けるのはクロックのレジスタの 24 バイト）。I2C_ANA_MST を独立の要素にした（禁止の範囲は同じ）。
- `docs/isa/trust.md`：語のフィールドの読み方（4 バイト境界の 4 バイトの語、リトルエンディアン）を確定とし（U18b）、環境の仮定 FIELD-1（フィールドを持つ借用には、関数の実行中にほかのタスク、割り込みハンドラ、DMA が書かない。安全性がこれに依る）を足した（U18b）。IO-2 に、モデムの電源が切れているときにモデムの語へのロードとストアがどうなるかを述べた資料は見つからず、根拠はヘッダーとドライバの使い方だけであることを書いた（U18c）。
- 変えていないもの：`RV32/{Spec,Sem,Isa,Compressed,Machine,Adequacy}.lean` の定義と `Step.lean` の `ioDeny` 以外、共有の `lean/NoCompiler/Typed/`、`check_sound_in`、`pre_sat`、`Prog.sound` の主張。`pre_sat` の証拠はフィールドの語を持つようになった（`Wit.words`）が、主張の文面は同じである。

### 残ること

- リスト（(a2)）：`uxListRemove` と `vListInsertEnd` は項のフィールドに書くので、変わるフィールドが要る。輪のリストでは `Separated` が実行時にふつうに現れる状態を前提から除く（「L のリスト」）。リストをたどるループ（`LOOP:list`、ファームウェアの 17 関数）は、長さの測度も要る。
- 大域のフィールド（(d)）：大域から読んだポインタ（`MEM:loaded-ptr-global`、48 関数、単独で +3）。U18 の HAL の関数の呼び出し元は、大域の HAL のコンテキストを渡すので、これも要る（要点 4）。
- 呼び出し元がフィールドを持つ文脈を渡せない：`calleeSigOk` は callee の借用を大域の範囲に限り、`fieldless` はフィールドを持つ関数の呼び出しを拒否する。`MEM:loaded-ptr-call` は 65 関数で、単独では 0、貪欲な順序の 8 段目（callee に能力を渡す規則とスタックの番地を渡す規則の後）で +50 である。
- フィールドの値は、PMU と MODEM のものも含めて `.ann` の主張である。PMU と MODEM の値は、ELF の `pmu_hal.2` の初期値と `MODEM_CLOCK_instance` が書く値に一致するが、その後に書き換えられないことは示していない（「HAL のコンテキストの中身」）。SPI の HAL のコンテキストの `spi`（MSPI1 `0x60003000`、SPI2 `0x60081000`）は設計の推定で、ファームウェアからは読んでいない。
- `RV32/Sem.lean` のコメントは、まだ読み方を暫定とし、「最初の検査器はフィールドを拒否する」と書いている。信頼の根拠のファイルなので変えていない（`trust.md` の 88 行目にその旨がある）。
- `srl` と `srli` の規則：結果に上限しか与えないので、`__udivdi3` の `__clz_tab` の添字（U17c、2 つの除算を仮定して `proved_assuming`）と `uart_hal_write_txfifo` の長さの上限が出ない。
- `ets_delay_us` と Zicsr：次に 1 つ足す規則の表で Zicsr が +20 と最も大きい（`--rom`）が、`mcycle` の差を待つループは測度を持たないので、上限である。
- 窓の語を待つループ（`LOOP:poll` と `LOOP:poll-loaded`）は、読むたびに任意の語なので測度がない。
- ROM の `wdt_hal_*` は、模型ではフィールドで候補になる。書く先はフィールドの値で決まり、LP_WDT（`ioDeny`）でありうる。呼び出し元は `CALLEE:cap` で止まる。
