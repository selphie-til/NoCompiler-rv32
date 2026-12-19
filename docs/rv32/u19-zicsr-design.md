# U19 の設計案：Zicsr（CSR 命令）

2026-12-07 時点。対象はブランチ `feat/rv32-esp32c61` の `f44cb42f`。これは設計案で、コードは変更していない。どの選択肢も RV32 の信頼の根拠（`RV32/Isa.lean` の命令と復号、`RV32/Machine.lean` の状態と `exec`、`RV32/Step.lean` の `InstrOk` と `Perm.Havoc`、`docs/isa/trust.md` の環境の仮定）を変える。Phase 1 の決定（「A、Zicsr、Zifencei、`fence`、`ecall` は未対応として拒否する」）も覆す。そこで、実装は人間の決定の後に始める（`AGENTS.md` の「解釈、範囲の拡大、破壊的変更は、選択肢と推奨案を示して人間の決定を待つ」）。推奨の答えでは、共有の `Typed` も `.ann` の構文も `Meets` の形も変えない。

関数の数は `scripts/rv32/coverage.py`（`f44cb42f`、`--rom tests/rv32/fixtures/esp32c61_rev100_rom.elf --no-build`、既定の `--rules strict` と `--n1-branches all`）の模型と、それをモジュールとして読み込む作業用のスクリプトで数えた。スクリプトは、各関数の復号できない parcel を CSR の番号と形（読むだけ、立てる、落とす、書く）に分け、その組ごとに阻害要因を置き換えて閉包を取り直す。スクリプトはコミットしていない。書き方は U18 までと同じで、模型の数は上限なので「模型」と書く。逆アセンブル（`llvm-objdump -d --mattr=+c,+m,+a,+zicsr`、LLVM 23.1.7）とソースから読んだが検査器を走らせていないことは「推定」、ELF、TRM、ヘッダから値を読んだことは「測定」と書く。`safe check` と `safe prove` は走らせていない。今の復号器は CSR 命令を `none` にするので、走らせても `[profile]` で止まるだけである。

## 目的

人間は、U18 の次に広げる規則として Zicsr を選んだ（`AGENTS.md` の 2026-12-07「U18 の後に広げる規則」）。[`coverage.md`](coverage.md) の「U18 の後」では、Zicsr、`fence`、`ecall` をまとめて許すと、受理されうる関数は模型で 231 から 251 に増える（+20）。今は 3 つとも復号器が `none` を返し、`Step` が詰まる。

この文書は、ファームウェアと ROM が実際にどの CSR をどの命令で触るかを数え、CSR を定理にどう入れるかの選択肢を比べ、推奨案、作業単位、人間が決めることを示す。

## 要点

調べて分かったことのうち、設計の前提を変えるものを先に書く。

1. **+20 の内訳は、`mintthresh` の書き込み 9、`ets_delay_us` の 6、CSR の読み出しだけ 3、`wfi` と `ebreak` の 2 である（模型）。** `mstatus` の書き込みは単独で 0、PMP、PMA、`mtvec`、`mtvt`、`mhcr`、トリガ、`mcycle` の書き込みも、それぞれ単独で 0 である（「増分の内訳」）。
2. **ESP32-C61 の割り込みの禁止は `mstatus.MIE` ではなく、CLIC の CSR `mintthresh`（`0x347`）で行う（測定）。** `vPortEnterCritical` は `li a5, 0x7f; csrrw a5, 0x347, a5` で閾値を上げ、古い値を大域 `port_uxOldInterruptState` に退避する。ESP-IDF v6.1.1 の `csr_clic.h` は C61 を `INTTHRESH_STANDARD` の対象とし、`RVHAL_EXCM_LEVEL_CLIC` は `CLIC_INT_THRESH(RVHAL_EXCM_LEVEL - 1)`、つまり `(3 << 5) | 0x1f = 0x7f` である。依頼文の「`mstatus` の MIE を切り替える臨界区間」は、このチップでは割り込みハンドラの入口と出口、`esp_intr_{enable,disable}_source`、`esp_restart_noos` など 11 関数にしかない。TRM は、CLIC モードでは `mie` と `mip` が働かない（「INACTIVE IN CLIC MODE」、読み出し専用）とする。
3. **`mstatus` の書き込みの増分 0 は、たまたまではない（模型と逆アセンブル）。** `mstatus` に書く関数のうち阻害要因がそれだけのもの（`esp_intr_enable_source` など）は、ROM の `esprv_intc_int_enable` と `esprv_intc_int_disable` を呼ぶ。これらは CLIC のメモリマップされたレジスタ（`clicintie[i]`、`0x20801001 + 4i`）に `sb` で書く。番地は周辺レジスタの窓（`0x60000000..0x600CFFFF`）の外で、窓に入れても U14 の拒否表の基準（割り込みのブロック）に当たる。したがって `mstatus` を許しても、今の決定の下では増えない。
4. **`ecall` は 1 つもない（測定）。** `coverage.py` の `PROFILE:ecall-priv`（5 関数）の中身は、`mret` 2（`_interrupt_handler`、`_panic_handler`）、`wfi` 1（`esp_cpu_wait_for_intr`）、`ebreak` 2（`esp_panic_handler`、`semihosting_call_noerrno`）である。`fence` はファームウェアに 0 で、ROM の 2 関数（`ets_sha_process`、`ets_stack_guard_setup`）にあるが、どちらも別の阻害要因を持つ。`fence` を許したときの増分は 0 である。
5. **`wfi` と `ebreak` の +2 は、実質の増分ではない（推定）。** `semihosting_call_noerrno` の `ebreak` は、デバッガが付いていなければブレークポイント例外になり、戻らない。`wfi` を何もしない命令としてモデル化することは仕様上許される（「a legal implementation is to simply implement the WFI instruction as a NOP」）。しかし ESP32-C61 は `wfi` で CPU のクロックを止め、割り込みが来るまで待つ（TRM の `PCR_CPU_WAITI_CONF_REG`）。何もしない命令としてモデル化すると、`Meets` は「関数が終わる」と述べ、許可された割り込みが来なければ実機では偽になる。`wfi` には「割り込みが来る」という進行の仮定が要り、`ets_delay_us` と同じ種類の問題になる。
6. **`ets_delay_us`（6 関数）は、CSR を任意の値として読むどの選択肢でも停止を示せない（逆アセンブル）。** 本体は `t0 := mcycle; a0 := us × s_ticks_per_us; do d := mcycle − t0 while d <u a0` である。読むたびに任意の値なら、同じ値を読み続ける実行があり、`Meets`（すべての実行が終わる）はモデルの中で偽になる。`mcycle` を単調に増えるカウンタにしても、さらに 3 つが要る。(i) ループの目標 `a0` の上限。ところが `s_ticks_per_us` は ROM の大域で、U15 の (h1) により各ステップの後に任意になる。(ii) 呼び出しの間に誰も `mcycle` を書かず、カウンタが止まらない、という仮定。`esp_clk_init` は `mcycle` を書く（測定）。`mcountinhibit.CY` とデバッグの `stopcount` はカウンタを止める。(iii) 状態の関数として書ける測度。これは今の環境の仮定にない「環境が進む」という種類の仮定である（選択肢 (c)）。
7. **`mintthresh` の書き込みを許すことは、U14 で割り込みのブロック（INTMTX、INTPRI）への書き込みを拒んだことと矛盾しうる（質問 3）。** U14 が拒んだ理由は「書き込みで割り込みが起こりうる」（名前からの推定）で、増分を 1 しか失わない予防的な決定だった。閾値の CSR は、割り込みを経路に結び付けたりハンドラを入れ替えたりはしない。すでに許可されて経路のある割り込みの、どれが割り込めるかを変えるだけである。今の割り込みの仮定は「割り込みはどの命令の間にも起こりうる」なので、閾値を上げても下げても、モデルの実行の集合は変わらない。ただし `vPortClearInterruptMaskFromISR(v)` は呼び出し元の値を書くので、閾値を下げられる。下げて入ってきた割り込みのハンドラが入っていなければ、実機では戻らない。この点に名前を付けた仮定が要る（CSR-3）。
8. **CSR の意味は、qemu との照合では確かめられない（推定）。** `qemu-riscv32` のユーザーモードは M モードの CSR を実行できない。`trust.md` の意味論の行は、CSR については「読んで確かめた」だけになる。復号は `llvm-mc` と照合できるが、CSR の名前の表が LLVM の版で違う（手元の 23 は `mcycle` を名前で、`0x347` を `839` と 10 進で出す）。32 ビットの無作為な 10 万語では opcode `0x73` は約 1/128 しか出ないので、SYSTEM の網羅的な列挙が要る（「共通の論点」）。
9. **模型は CSR の命令の結果を見ていない（`coverage.py` を読んだ）。** 復号できない parcel はデータフローで飛ばされるので、`csrr a4, mcycle` の後の `a4` は前の値のままである。増分は上限である。推奨案で増える 12 関数は、すべて逆アセンブルを読んだ（「対象の関数」）。callee のうち `ets_get_cpu_frequency`、`xTaskGetSchedulerState`、`xTaskGetTickCount` はすでに `proved` で、`xPortInIsrContext` と `xTaskGetTickCountFromISR` は模型だけである。

## 現状

### CSR 命令の今の扱い

| 層 | 今の扱い | 場所 |
| --- | --- | --- |
| 復号（信頼の根拠） | opcode `0x73`（SYSTEM）と `0x0F`（MISC-MEM）は `none`。「ECALL, EBREAK, CSR instructions, FENCE, FENCE.I ... `decode` returns `none`」 | `RV32/Isa.lean` の冒頭と `decode`、Rust の写し `crates/nocompiler-rv/src/rv32.rs` |
| 機械の状態 | `State` は `regs`、`pc`、`mem` だけで、CSR を持たない。「There is no ECALL, no CSR and no exit status」 | `RV32/Machine.lean` |
| ステップ | 取得した命令が `none` なので `Step` が詰まり、`Meets` が成り立たない | `RV32/Step.lean` |
| 信頼の文書 | 「ECALL, atomics, CSR instructions and fences are not in the model.」 | `docs/isa/trust.md` の環境の仮定の最後 |
| 検査器 | 復号できない parcel は `[profile]` | `crates/nocompiler-typed/src/rv32/check.rs` |
| `--assume` の発見法 | 「すべての parcel が RV32IMC の命令にデコードできる（... CSR は拒否）」 | `rv32::assume::screen`（[`phase5-widening-design.md`](phase5-widening-design.md) の U9c） |
| 計測 | `classify_x` が opcode `0x73` の `f3 ≠ 0` を `PROFILE:Zicsr`、`f3 = 0` を `PROFILE:ecall-priv`、`0x0F` を `PROFILE:fence` か `PROFILE:Zifencei` にする | `scripts/rv32/coverage.py` |
| 復号の照合 | 基本の opcode のうち RV32IM の外のもの（SYSTEM を含む）は、例外として数えて照合しない | `scripts/rv32/check-decode.py` |

### 関係する環境の仮定

`trust.md` の RV32 の節にある仮定のうち、CSR に関係するものを挙げる。

- 割り込み（2026-12-03）：ハンドラは、割り込まれたコードの現在の `sp` より下と、関数が権限を持たないメモリと、大域（U15a）にだけ書き、すべてのレジスタを戻す。割り込みが**いつ**起こるかについては何も仮定しない。定理は、割り込みがどの 2 命令の間にも起こりうる実行を覆う（U8-5、U8-6 のスタックのハボック、U14a の窓のハボック、U15a の大域のハボック）。
- IO-1〜IO-3（U14a）：窓へのアクセスは窓の外のメモリを変えず（IO-1）、例外を起こさず（IO-2）、チップを止めない（IO-3）。
- 「Every address of a capability is RAM the hart may access」：モデルのメモリは全域なので、アクセスの例外は定理が除かない。

CSR を入れるとき、この「割り込みは常に起こりうる」がそのまま安全側の近似として効く。割り込みを禁止する書き込みは、起こりうる実行を減らすだけだからである。

## 実際の CSR アクセス

### 計測の方法

`rv32_dump` の出力（`coverage.py` が `TMPDIR` に書く 2 つの TSV）の `X` 行を、作業用のスクリプトで復号した。SYSTEM の 32 ビット語は `f3`、`rd`、`rs1`（または `uimm`）、CSR の番号（ビット 31..20）に分ける。CSR の名前は ESP32-C61 TRM v1.0 の 2.5.1 節の表で付けた（`0x347` は `mintthresh`、`0xFB1` は `mintstatus`、`0x307` は `mtvt`、`0x7C1` は `mhcr`、`0x7E1` は `mexstatus`、`0x7A5` は `tcontrol`、`0xBC0 + n` は `pma_cfgn`、`0xBD0 + n` は `pma_addrn`）。形は命令の符号化で決める。値では決めない。

- 読むだけ：`csrrs`/`csrrc` で `rs1 = x0`、`csrrsi`/`csrrci` で `uimm = 0`。
- 立てる、落とす：`csrrs`/`csrrsi`、`csrrc`/`csrrci` で `rs1 ≠ x0` か `uimm ≠ 0`。
- 書く：`csrrw`/`csrrwi`。`rd ≠ x0` なら古い値も読む。

増分は、関数の `PROFILE:*` を `CSR:<名前>:<形>` と `SYS:<命令>` に置き換え、選択肢ごとに受け入れる組を除いて `coverage.closure` を取り直して数えた。置き換える前の候補は 231 で、`coverage.md` と同じである。

### ファームウェアの CSR

ファームウェア（`esp32c61.elf`）には CSR 命令が 168 あり、68 個の CSR に触れる。関数にまとめると 25 である（測定）。

| CSR | 番号 | TRM の種別 | 命令（形） | 関数 | 何をするか（TRM、仕様） |
| --- | --- | --- | --- | --- | --- |
| `pma_cfgn`、`pma_addrn` | `0xBC0+n`、`0xBD0+n` | R/W（独自） | 書く 56 | 1：`esp_cpu_configure_region_protection` | 物理メモリの属性（PMAC）。アクセスの可否を変える |
| `pmpcfgn`、`pmpaddrn` | `0x3A0..0x3A3`、`0x3B0+n` | R/W | 立てる 15、落とす 7、書く 22 | 1：同上 | 物理メモリ保護。アクセスの可否を変える |
| `mstatus` | `0x300` | R/W | 読む 4、立てる 6、落とす 6、書く 2 | 11（下） | MIE（全体の割り込み許可）、MPP、MPIE、MPRV（ロードとストアの実効特権）、TW |
| `mintthresh` | `0x347` | R/W（CLIC） | 読む 3、書く 4 | 7（下） | 割り込みの閾値。閾値以下の水準の割り込みは割り込めない |
| `mepc` | `0x341` | R/W | 読む 3、書く 3 | 4：`_interrupt_handler`、`_panic_handler`、`rv_core_critical_regs_{save,restore}` | トラップの戻り番地。`mret` が使う |
| `mtvec` | `0x305` | R/W | 読む 3、書く 2 | 5：`_panic_handler`、`call_start_cpu0`、`panic_prepare_frame_from_ctx`、`rv_core_critical_regs_{save,restore}` | トラップの入口。書けば割り込みハンドラが変わる |
| `mcause` | `0x342` | R/W | 読む 3、書く 2 | 4 | トラップの原因 |
| `mhcr` | `0x7C1` | R/W（独自） | 立てる 3、落とす 2 | 5：`call_start_cpu0`、`start`、`end`、`spi_flash_{disable,enable}_interrupts_caches_and_other_cpu` | 分岐予測（RS、BPE、BTB）の有効化 |
| `mtval` | `0x343` | R/W | 読む 2、書く 1 | 3 | トラップの値 |
| `mhartid` | `0xF14` | RO | 読む 2 | 2：`_panic_handler`、`panic_prepare_frame_from_ctx` | ハートの番号 |
| `mscratch` | `0x340` | R/W | 読む 1、書く 1 | 1：`rv_core_critical_regs_save` | 作業用 |
| `mie`、`mip` | `0x304`、`0x344` | RO（CLIC モードでは働かない） | 読む 1、書く 1 ずつ | 2：`rv_core_critical_regs_{save,restore}` | CLIC モードでは働かない |
| `mintstatus` | `0xFB1` | RO（CLIC） | 読む 2 | 2：`lock_acquire_generic`、`lock_release_generic` | 今の割り込みの水準。ISR の中かどうかの判定に使う |
| `cycle` | `0xC00` | RO | 読む 2 | 2：`esp_log_early_timestamp`、`esp_clk_init` | `mcycle` の読み出し専用の影 |
| `mtvt` | `0x307` | R/W（CLIC） | 書く 1 | 1：`call_start_cpu0` | ベクタ割り込みの表の基底 |
| `mexstatus` | `0x7E1` | R/W（独自） | 落とす 1 | 1：`call_start_cpu0` | バスエラーの例外の設定など |
| `mcycle` | `0xB00` | R/W | 書く 1 | 1：`esp_clk_init` | サイクルカウンタ（`rv_utils_set_cycle_count`） |
| `tselect`、`tcontrol`、`tdata1`、`tdata2` | `0x7A0..0x7A2`、`0x7A5` | R/W | 書く 4 | 1：`esp_cpu_set_breakpoint` | ハードウェアのブレークポイント |

`mstatus` に触れる 11 関数：`_interrupt_handler`、`_panic_handler`、`esp_intr_disable_source`、`esp_intr_enable_source`、`esp_intr_noniram_disable`、`esp_intr_noniram_enable`、`esp_restart_noos`、`panic_prepare_frame_from_ctx`（読むだけ）、`rv_core_critical_regs_restore`、`rv_core_critical_regs_save`（読むだけ）、`xPortStartScheduler`。`mintthresh` に触れる 7 関数：`vPortEnterCritical`、`xPortSetInterruptMaskFromISR`、`vPortClearInterruptMaskFromISR`、`lock_acquire_generic`（読む）、`lock_release_generic`（読む）、`rv_core_critical_regs_save`（読む）、`rv_core_critical_regs_restore`（書く）。

### ROM の CSR

ROM の ELF（`esp32c61_rev100_rom.elf`）には CSR 命令が 38 あり、16 個の CSR に触れる（測定）。

| CSR | 命令（形） | 関数 |
| --- | --- | --- |
| `pma_cfgn`、`pma_addrn` | 読む 8、書く 12 | 8：`riscv_pma_{init,flash_boot,ram_boot,direct_boot}_cfg`、`check_condCOUNTER.*` の 4 つ |
| `mstatus`、`mepc`、`mcause`、`mtval` | 読む 4、立てる 1、落とす 1、書く 2 | 1：`_interrupt_handler` |
| `mcycle` | 読む 2 | 1：`ets_delay_us` |
| `mhartid` | 読む 2 | 2：`ets_fatal_exception_handler`、`main` |
| `mintthresh` | 書く 1 | 1：`esprv_intc_int_set_threshold`（`slli a0, a0, 5; ori a0, a0, 0x1f; csrw 0x347, a0; ret`） |
| `tselect`、`tcontrol`、`tdata1`、`tdata2` | 4 | 1：`ets_fatal_exception_handler` |
| `mhcr` | 立てる 1 | 1：`main` |

### CSR 以外の SYSTEM 命令と `fence`

| 命令 | ファームウェア | ROM | 仕様と実機での意味 |
| --- | --- | --- | --- |
| `ecall` | 0 | 0 | 環境呼び出しの例外 |
| `mret` | 2：`_interrupt_handler`、`_panic_handler` | 1：`_interrupt_handler` | トラップからの戻り。`mepc` へ飛び、特権を `mstatus.MPP` に戻す |
| `wfi` | 1：`esp_cpu_wait_for_intr` | 2：`ets_waiti0`、`main` | 割り込みが来るまでクロックを止める（TRM 8.50）。仕様は何もしない命令として実装してよいとする |
| `ebreak` | 2：`esp_panic_handler`、`semihosting_call_noerrno` | 0 | ブレークポイント例外。セミホスティングではデバッガへの呼び出し |
| `fence` | 0 | 2：`ets_sha_process`、`ets_stack_guard_setup` | メモリの順序。1 つのハートだけなら効果がない |

### 28 関数と阻害要因

SYSTEM か `fence` の parcel を持つファームウェアの関数は 28 である（`PROFILE:Zicsr` 25 と `PROFILE:ecall-priv` 5。`_interrupt_handler` と `_panic_handler` は両方を持つ）。ほかに、ROM の `ets_delay_us` を呼ぶ 6 関数が `CALLEE:blocked` で止まる。

| 関数 | SYSTEM の parcel | ほかの阻害要因（模型） | 全部を許すと |
| --- | --- | --- | --- |
| `vPortEnterCritical`、`xPortSetInterruptMaskFromISR`、`vPortClearInterruptMaskFromISR` | `mintthresh` を書く | なし | 候補 |
| `esp_log_early_timestamp` | `cycle` を読む | なし | 候補 |
| `panic_prepare_frame_from_ctx` | `mstatus`、`mtvec`、`mhartid` を読む | なし | 候補 |
| `esp_cpu_wait_for_intr` | `wfi` | なし | 候補 |
| `semihosting_call_noerrno` | `ebreak` | なし | 候補 |
| `esp_intr_enable_source`、`esp_intr_disable_source` | `mstatus` の MIE を落として戻す | ROM の `esprv_intc_int_{enable,disable}`（`RULE:jal-link`、`MEM:unknown-base`） | 止まる |
| `xPortStartScheduler` | `mstatus` の MIE を立てる | ROM の `esprv_intc_int_set_threshold` は通るが、`vPortYield` などが止まる | 止まる |
| `esp_intr_noniram_{disable,enable}`、`esp_restart_noos` | `mstatus` | `CALL:noreturn` など | 止まる |
| `lock_acquire_generic`、`lock_release_generic` | `mintstatus`、`mintthresh` を読む | `CALL:noreturn` など | 止まる |
| `start`、`end`、`spi_flash_{disable,enable}_interrupts_caches_and_other_cpu` | `mhcr` | callee が CACHE に書く | 止まる |
| `call_start_cpu0`、`esp_clk_init`、`esp_cpu_configure_region_protection`、`esp_cpu_set_breakpoint`、`rv_core_critical_regs_{save,restore}`、`_interrupt_handler`、`_panic_handler`、`esp_panic_handler` | 起動、保護、トラップ、デバッグの CSR | `FRAME:*`、`GP:write`、`MEM:*`、`CALL:*` など | 止まる |

### 増分の内訳（+20）

| 受け入れる組 | 増分 | 増える関数 |
| --- | --- | --- |
| すべて（Zicsr、SYSTEM、`fence`） | 20 | 下の 3 つの行と `esp_cpu_wait_for_intr`、`semihosting_call_noerrno` |
| Zicsr だけ | 18 | |
| SYSTEM と `fence` だけ | 2 | `esp_cpu_wait_for_intr`（`wfi`）、`semihosting_call_noerrno`（`ebreak`） |
| `fence` だけ | 0 | |
| `mcycle` の読み出しだけ | 6 | `pvt_auto_dbias_init`、`pvt_func_enable`、`rtc_clk_8m_enable`、`rtc_clk_fast_src_set`、`rtc_dig_clk8m_enable`、`rtc_dig_clk8m_disable`（ROM の `ets_delay_us` を通して） |
| `mcycle` 以外の読み出し（R） | 3 | `esp_log_early_timestamp`、`esp_log_timestamp`、`panic_prepare_frame_from_ctx` |
| `mintthresh` の読み書きだけ（T） | 9 | `vPortEnterCritical`、`xPortSetInterruptMaskFromISR`、`vPortClearInterruptMaskFromISR`、`__atomic_fetch_or_8`、`_multi_heap_lock`、`esp_cache_sync_ops_enter_critical_section`、`periph_rcc_enter`、`periph_rcc_acquire_enter`、`periph_rcc_release_enter` |
| R と T | 12 | 上の 2 つの行の和 |
| R と T と `mstatus` のすべての書き込み | 12 | 同じ |
| R と T と `mhcr` | 12 | 同じ |
| R と T と `wfi` | 13 | 上に `esp_cpu_wait_for_intr` |

ROM の関数では、R と T で `esprv_intc_int_set_threshold` とその表の項 `__call_esprv_intc_int_set_threshold` が新しく候補になる。すべてを許すと、さらに `ets_delay_us`、`ets_waiti0`、`riscv_pma_direct_boot_cfg`、`riscv_pma_ram_boot_cfg` が候補になる（模型）。

### 対象の関数（逆アセンブルを読んだ）

- `vPortEnterCritical`（`0x408047a2`、42 バイト）：`a5 := 0x7f`、`csrrw a5, mintthresh, a5`、`port_uxCriticalNesting`（`0x40809050`）を 1 増やし、1 になったら古い閾値を `port_uxOldInterruptState`（`0x4080904c`）に書く。`.ann` は `global port_uxCriticalNesting rw`、`global port_uxOldInterruptState rw`、`stack 0`（推定）。
- `xPortSetInterruptMaskFromISR`（10 バイト）：`a0 := 0x7f`、`csrrw a0, mintthresh, a0`、`ret`。古い閾値を返す。
- `vPortClearInterruptMaskFromISR`（12 バイト）：`csrw mintthresh, a0`、`nop` 3 つ、`ret`。呼び出し元の値を書く。
- `__atomic_fetch_or_8`（60 バイト）：上の 2 つで挟んで、`a0` の指す 8 バイトを読み、`a1`/`a2` と OR して書き戻す。`.ann` は `borrow p ↦ bytes[8] rw`、`where 4 ∣ p`。定理は原子性を述べない（メモリ安全性だけ）。
- `_multi_heap_lock`：`a0 = 0` なら戻る。そうでなければ `xPortInIsrContext` を呼び、`vPortEnterCritical` へ末尾呼び出しする。
- `esp_cache_sync_ops_enter_critical_section`、`periph_rcc_enter`：`vPortEnterCritical` への末尾呼び出しだけ。
- `periph_rcc_acquire_enter`、`periph_rcc_release_enter`：`vPortEnterCritical` を呼び、`gp + 0x728`（`ref_counts`、13 バイト）の `a0` 番目のバイトを読む。`.ann` は `global ref_counts ro`、`in gp: int(__global_pointer$)`、`where a0 < 13`（推定）。
- `esp_log_early_timestamp`：`rdcycle s0`（`csrrs s0, cycle, x0`）、ROM の `ets_get_cpu_frequency` を呼び、`s0 / (a0 × 1000)` を返す。`--rom` が要る。
- `esp_log_timestamp`：`xTaskGetSchedulerState`、`esp_log_early_timestamp`、`xPortInIsrContext`、`xTaskGetTickCount(FromISR)` を呼び、大域（`0x40808fa8`）を読み書きする。
- `panic_prepare_frame_from_ctx`：`mstatus`、`mtvec`、`mhartid` を読んで、`a0 + 0x80`、`+ 0x84`、`+ 0x90` に書く（`+ 0x88`、`+ 0x8c` には `0xdeadc0de`）。`.ann` は `borrow f ↦ bytes[148] rw`、`where 4 ∣ f`（推定）。
- ROM の `esprv_intc_int_set_threshold`：`mintthresh := (a0 << 5) | 0x1f`。

## ハードウェアと仕様の事実

| 事実 | 出典 | 確かめた範囲 |
| --- | --- | --- |
| 実装された CSR の一覧（上の表の番号と種別）。標準の CSR も、ビットの一部しか実装していない | ESP32-C61 TRM v1.0（sha256 `98bea704…6fec4`）2.5.1 節「Register Summary」 | 表を読んだ |
| CLIC モードでは `mideleg`、`mie`、`mip` は働かず、読み出し専用 | 同上 | 表の注記を読んだ |
| `mintthresh` は「8-bit level threshold」。実効の閾値は `mintthresh.TH` と `mintstatus.MIL` の大きい方で、それ以下の水準の割り込みは割り込めない | TRM のレジスタ 2.17、2.8.2 節 | 読んだ。レジスタの図は TH をビット 31..24 に置くが、ESP-IDF は下位 8 ビットに書く（「分からないこと」） |
| C61 は標準の CLIC の CSR（`mintthresh = 0x347`、`mintstatus = 0xFB1`）を使い、臨界区間の閾値は `CLIC_INT_THRESH(RVHAL_EXCM_LEVEL - 1)`、`RVHAL_EXCM_LEVEL = 4` | ESP-IDF v6.1.1 `components/riscv/include/riscv/csr_clic.h`、`rv_utils.h` | 読んだ。`0x7f` は逆アセンブルと一致する |
| `vPortEnterCritical` は `portSET_INTERRUPT_MASK_FROM_ISR()` で閾値を上げ、入れ子の数を数え、最初に古い値を退避する | ESP-IDF v6.1.1 `components/freertos/FreeRTOS-Kernel/portable/riscv/port.c` の 602 行 | 読んだ |
| `rv_utils_intr_enable` は `RV_CLEAR_CSR(mstatus, MIE)` の後、`RV_SET_CSR(mstatus, old & MIE)` で戻す | `rv_utils.h` の 225〜241 行 | 読んだ。`esp_intr_enable_source` の逆アセンブルと一致する |
| `mstatus` の MPRV を立てると、ロードとストアは `MPP` の特権で行われる | TRM のレジスタ 2.5 | 読んだ |
| `mhcr` は分岐予測（RS、BPE、BTB）の有効化 | TRM のレジスタ 2.107 | 読んだ |
| `mcycle` は「the lower 32 bits of the machine mode cycle counter」。`mcountinhibit.CY` で止まる。デバッグの `stopcount` でも止まりうる | TRM のレジスタ 2.37、2.33、2.94 | 読んだ |
| `mcycle` は「counts the number of clock cycles」、書ける | RISC-V 特権仕様（タグ `riscv-isa-release-bbc8ddc-2026-12-02`、`src/priv/machine.adoc`、sha256 `03a6c130…15e7`）の `norm:mcycle_op`、`norm:mcycle_minstret_rst` | 読んだ |
| `cycle` は `mcycle` の読み出し専用の影 | 同、`norm:cycle_instret_hpmcounter_op_rdonly` | 読んだ |
| `csrrs`/`csrrc` で `rs1 = x0` なら CSR に書かず、書き込みの副作用も、読み出し専用の CSR への例外も起こさない。`rs1 ≠ x0` なら、値が 0 でも CSR 全体への書き込みの副作用は起こる。`csrrsi`/`csrrci` で `uimm = 0` も書かない。`csrrw`/`csrrwi` で `rd = x0` なら読まない | 非特権仕様（同タグ、`src/unpriv/zicsr.adoc`、sha256 `23ea2af7…9e19`）の `norm:csrrs_csrrc_rs1_x0`、`norm:csrrsi_csrrci_uimm_zero`、`norm:csrrwi_rd_x0` | 読んだ |
| `wfi` は何もしない命令として実装してよい。許可された割り込みが保留になったらハートは再開しなければならない | 特権仕様の `norm:wfi_resume_reason`、`norm:wfi_resume_any_priv` | 読んだ |
| ESP32-C61 は `wfi` の後、割り込みが来るまで CPU のクロックを止める（`PCR_CPU_WAIT_MODE_FORCE_ON` が 0 のとき） | TRM のレジスタ 8.50 `PCR_CPU_WAITI_CONF_REG` | 読んだ |
| `esp_cpu_wait_for_intr` は、デバッガが付いていて待ちのモードが 0 なら `wfi` をしない | ESP-IDF v6.1.1 `components/esp_hw_support/cpu.c` の 52 行 | 読んだ。逆アセンブル（`0x600960ec` は PCR の `+0xEC`）と一致する |
| フィクスチャのアプリケーションは M モードで動く | `sdkconfig.defaults` に ESP-TEE の項目がない。割り込みハンドラは `mret` で戻る | 推定。ESP-TEE を使うと、アプリケーションは U モードで動き、M モードの CSR の読み出しは例外になる |
| 存在しない CSR へのアクセスや、読み出し専用の CSR への書き込みは不正命令の例外 | 非特権仕様の Zicsr 章 | 一般的な規則として読んだ。C61 で未実装の番号が例外になるかは確かめていない |

## 選択肢

### CSR の状態をモデルにどう入れるか

どの選択肢でも、CSR の読み出しは「読むたびに任意の値」でなければならない。カウンタは進み、割り込みハンドラは `mepc` や `mcause` を書き、ハードウェアは状態のビットを変えるからである。入れ方は U14 と同じく 2 つある。

#### (s1) 状態に CSR の表を足し、各ステップの後に任意にする（推奨）

```lean
-- RV32/Machine.lean
structure State where
  regs : Reg → Word
  pc : Word
  mem : Word → Byte
  csr : BitVec 12 → Word := fun _ => 0

-- RV32/Isa.lean
inductive CsrOp | rw | rs | rc
inductive CsrSrc | reg (rs1 : Reg) | imm (uimm : BitVec 5)
inductive Instr
  ...
  | csr (op : CsrOp) (rd : Reg) (src : CsrSrc) (c : BitVec 12)

-- exec：src を読んでから rd を書く（rd = rs1 でもよい）
  | .csr op rd src c =>
    let old := s.csr c
    let v := match src with | .reg r => s.reg r | .imm u => u.setWidth 32
    let new := match op with | .rw => v | .rs => old ||| v | .rc => old &&& ~~~v
    let s' := if CsrSrc.writes op src then { s with csr := State.upd s.csr c new } else s
    some ((s'.setReg rd old).setPc next)
```

（形は案で、名前は実装時に決める。）

- 復号：opcode `0x73` で `f3 ∈ {1, 2, 3}` は `.reg`、`{5, 6, 7}` は `.imm`。CSR の番号は 4096 個すべて復号する。`f3 = 0`（`ecall`、`ebreak`、`mret`、`wfi`）と `f3 = 4` は `none` のまま。圧縮形の CSR 命令はない。
- 書くかどうか（`CsrSrc.writes`）は符号化で決める。`rw` は常に書く。`rs`/`rc` は `rs1 ≠ x0` か `uimm ≠ 0` のとき書く。値が 0 でも書く（仕様の注記）。
- `Perm.Havoc` は `regs`、`pc`、`mem` だけを縛るので、文面を変えなくても、各ステップの後に `csr` はすべて任意になる。`HwIoStep` と `HwEnvStep` も同じで、CSR が命令の間に変わる機械になる。`HwStep` は決定的なままで、CSR を値を保つレジスタとして扱う。文面が変わらず意味が広がるので、`Step.lean` の注釈と `trust.md` にそれを書く。
- `HwStep.toStep` と `Step.toHw` の主張は変わらない（`HwStep` はハボックしない選択）。`Exec.hw_*`、`hwio_*`、`hwenv_*` の主張も変わらない。証明は `State` の欄が増えた分だけ直す（`State.mk.injEq` を使う `Sound/Main.lean` の 217 行など）。
- 既定値があるので、`State` を欄の名前で作る箇所（`Sound/Sat.lean` の 61 行、`TypedTests/RV32*.lean` の 5 か所）は変えなくてよい。
- 入口の状態の `csr` は `Sig.Pre` が何も言わないので任意である。`pre_sat` の証拠は既定値の 0 でよい。

#### (s2) `Step` に CSR の構成子を足し、読み出しに任意の値を入れる

`State` は変えず、`exec` は CSR 命令に `none` を返す。`Step` に「`rd` に任意の語を入れて次へ進む」構成子を足す。

- `HwStep` は CSR 命令で詰まるので、`Step.toHw`（`Step` の 1 歩は機械の 1 歩）が CSR の歩で成り立たない。`Exec.hw_safe` など 3 族の適合性の定理を、CSR を任意に返す `HwCsrStep` について述べ直すことになる。U14 の (o) が退けられたのと同じ理由である。
- `Core.Rank` の測度に CSR の値を使えない（状態にないので）。(c) を後で入れる道を閉ざす。

| | (s1) 状態の表とハボック | (s2) 構成子 |
| --- | --- | --- |
| `Machine.lean` | `State` に欄 1 つ（既定値つき）、`exec` に 1 つの場合 | `exec` に `none` の場合 |
| `Step.lean` | `InstrOk` に CSR の表。`Havoc` は文面を変えない | 構成子 1 つと表 |
| 適合性の定理 | 主張は変わらない | 3 族を述べ直す |
| 前例 | U14 の (h)、U15 の (h1) | なし |

### (a) 読み出しだけ

CSR の読み出しを、表 `csrRead` に入った CSR について認める。書き込み（上の `CsrSrc.writes` が真のもの）はすべて拒否する。

- 信頼の根拠：上の (s1) に加え、`Step.lean` に読み出しの表を置く。`InstrOk` は CSR 命令に「読むなら `c ∈ csrRead`、書くなら `c ∈ csrWrite`」を求める。(a) では `csrWrite = []`。読むかどうかも符号化で決める（`rw` で `rd = x0` なら読まない）。

  ```lean
  def csrRead : List (BitVec 12) := [0xC00, 0xF14, 0x300, 0x305, 0x347, 0xFB1]
    -- cycle, mhartid, mstatus, mtvec, mintthresh, mintstatus
  def csrWrite : List (BitVec 12) := []
  ```

  表は対象が要るものだけにする（質問 4）。読み出しに副作用のある `mnxti`（`0x345`）と、書き込みつきで入れ替わる `mscratchcsw`（`0x348`、`0x349`）は入れない。
- 検査器（Lean の `RV32/Check.lean` と Rust の `rv32/check.rs`）：`Instr.effect` に、表に入った CSR 命令は `.write rd .any`、それ以外は `.reject` を足す。`rd` が `sp` か `gp` のものは、今の規則（`sp` を `addi` 以外で書く、`Effect.writesGp`）で拒否される。
- 健全性：CSR の歩は、`rd` だけを任意の語にし、メモリと他のレジスタを変えず、`pc` を次へ進める。今の `.write rd .any` の場合と同じ補題で示せる見込み（推定）。`Holds` は CSR に触れない。
- `.ann`：変えない。CSR は署名に現れない。
- 定理の意味：`Meets` の形は変わらない。実行は表の CSR を読んでよく、読んだ値は任意の語である。同じ CSR を 2 回読めば別々の値になる。終わったときの CSR の値については何も述べない。
- 空虚にならないか：`Sig.Pre` は CSR を述べないので、前提を満たす状態の集合は変わらない。`Havoc` が `csr` を縛らないので、詰まる状態も増えない。
- 受理できるもの：3（`esp_log_early_timestamp`、`esp_log_timestamp`、`panic_prepare_frame_from_ctx`。模型）。`mcycle` を表に入れても `ets_delay_us` は `[rank]` で拒否され、増えない（要点 6）。
- 仮定：CSR-1（M モード。表の CSR の読み出しは例外を起こさない）、CSR-2（表の CSR の読み出しは副作用を持たない）。下の「共通の論点」。

### (b) (a) と、書き込みの許可表（`mintthresh`）

(a) に加え、`csrWrite = [0x347]` とする。`mintthresh` には、どの値をどの形で書いてもよい。

- 信頼の根拠：(a) と同じ形で、表の要素が 1 つ増える。
- 書き込みの意味：(s1) の `exec` は `csr` の表に書くが、次のハボックで消える。モデルは割り込みの閾値を何にも使わない。割り込みの仮定は「割り込みはどの 2 命令の間にも起こりうる」なので、閾値を上げても下げても、モデルの実行の集合は変わらない。閾値を上げた区間で大域が変わらないことも、モデルは使わない（U15 の (h1) が大域を毎回任意にする）。臨界区間に頼る証明は通らないが、偽の定理にはならない。
- U14 の拒否表との関係（質問 3）：U14 は INTMTX と INTPRI への書き込みを、「書き込みで割り込みが起こりうる」（名前からの推定）として拒んだ。INTMTX は割り込みの源を CPU の線に結び付け、INTPRI は線の許可や優先度とソフトウェア割り込みを持つ（名前と ESP-IDF の使い方からの推定）。結び付けを変えると、ハンドラのない線に割り込みが入りうる。`mintthresh` は結び付けも許可も変えず、許可された線のどれが割り込めるかだけを変える。閾値を下げて入ってくるのは、許可された線の割り込みに限られる。ESP-IDF は、ハンドラを登録してから線を許可する（`esp_intr_alloc`、推定）。この最後の点を CSR-3 として名前を付ける。
- IO-2 との関係：閾値を下げたとき、ハンドラの入る前に許可された線があれば、実機では既定のハンドラが panic する（戻らない）。IO-2 と IO-3 は窓へのアクセスについての仮定なので、CSR の書き込みには CSR-3 として別に書く。
- 受理できるもの：(a) と合わせて 12（模型）。ROM の `esprv_intc_int_set_threshold` も候補になる。
- 見積もり：(a) と (b) で、Lean 250〜450 行（`Isa.lean`、`Machine.lean`、`Step.lean`、`Adequacy.lean` の修正、`Check.lean`、`Sound/` の場合、`TypedTests`）、Rust 250〜450 行（`rv32.rs` の復号と `Instr::Csr`、`check.rs`、`lean.rs`、`assume.rs`、`rv32_dump`、テスト）、`check-decode.py` 80〜150 行と推定する。

#### (b′) さらに `mstatus` の MIE だけの書き込み

`mstatus` の書き込みのうち、変わるビットが MIE（ビット 3）だけのものを認める。`InstrOk` を状態に依らない表のままにするなら、`csrrci rd, mstatus, 8` と `csrrsi rd, mstatus, 8` だけになり、`rv_utils_intr_enable` の戻し（`andi s0, s0, 8; csrrs s0, mstatus, s0`）は拒否される。戻しも認めるには、`InstrOk` が状態を見て「`(new ^^^ old) &&& ~~~8 = 0`」を求め、検査器が `s0 ∈ {0, 8}` を示す必要がある。今の型（`andi` の下位マスクは上限 8 の語）からは示せない（推定）。増分は 0（要点 3）。

### (c) `mcycle` を単調なカウンタにし、待ちのループの停止を示す

(s1) の上で、`Perm.Havoc` が `mcycle` だけは「前の値から 1 以上 `D` 以下進む」ように縛る。`ets_delay_us` のループを、測度 `a0 − (mcycle − t0)` で受理する。

- 信頼の根拠：`Perm.Havoc` と `HwEnvStep` に `mcycle` の制約を足す（今までの「任意」と違い、環境を縛る文面）。`Core.Rank` の測度に CSR の値を使える形を足す。検査器は `mcycle` の差を追う型か、専用のループの規則が要る。
- 仮定：CSR-C1「関数の 2 命令の間に、`mcycle` は 1 以上 `D` 以下進む」。ここには穴が 3 つある。
  - `esp_clk_init` は `mcycle` を書く（`rv_utils_set_cycle_count`、測定）。ほかのタスクか割り込みがループの間に書けば、単調性が破れる。
  - `mcountinhibit.CY` とデバッグの `stopcount` はカウンタを止める。
  - 割り込みのハンドラや優先度の高いタスクは、2 命令の間に任意に長く走りうる。`D` を大きくとる（たとえば `2^31` サイクル、160 MHz で約 13.4 秒）しかない。
- 停止の論証：`d <u a0` かつ `d + D < 2^32` なら、次の `d` は回り込まずに 1 以上増える。そのためには `a0 ≤ 2^32 − D` が要る。`a0 = us × s_ticks_per_us` で、`s_ticks_per_us` は ROM の大域（U17b、`global s_ticks_per_us ro`）なので、U15 の (h1) の下では各ステップの後に任意である。`a0` の上限は出ない。大域の値の不変条件（`coverage.md` の「invariants on global values」の行、まだ設計していない）か、`s_ticks_per_us` についての新しい仮定が要る。
- 前例との違い：今の環境の仮定は、どれも「何をしないか」を述べ、関数の停止は環境が何もしなくても成り立つ。CSR-C1 は「環境が進む」ことに停止を依らせる、初めての仮定になる。`wfi` の WFI-1（下）も同じ種類である。
- 受理できるもの：6（`ets_delay_us` を呼ぶ 6 関数、模型）。ただし大域の値の不変条件が先に要る。
- U17 の質問 9（`ets_delay_us` と UART を抽象的な契約で扱う (a) の時期）と同じ 6 関数である。2 つを別々に決めないよう、ここでまとめて質問にする（質問 6）。

### (d) 拒否を続ける

今のまま。増分は 0。Phase 1 の決定はそのまま残る。

### SYSTEM の残り：`wfi`、`ebreak`、`mret`、`ecall`、`fence`

- `wfi`：何もしない命令としてモデル化するのは仕様上正しいが、`Meets` の停止の主張は、実機では「許可された割り込みがいつか来る」ときだけ成り立つ。仮定 WFI-1 として書けば `esp_cpu_wait_for_intr`（+1）が受理されうる。(c) と同じく、停止を環境の進行に依らせる仮定である（質問 7）。
- `ebreak`：デバッガがなければブレークポイント例外で、戻らない。`semihosting_call_noerrno` は、呼び出し元が `rv_utils_dbgr_is_attached` を確かめてから呼ぶ（`esp_cpu_set_breakpoint` の逆アセンブル）。モデルに入れる意味がない。拒否のまま。
- `mret`、`ecall`：トラップの出入りで、関数の規律（同じ `ra` に戻る）に合わない。`ecall` はファームウェアにない。拒否のまま。
- `fence`：1 つのハートでは効果がなく、何もしない命令としてモデル化できる。他の主体の書き込みは、すでにハボックで覆われている。増分は 0 なので、対象ができるまで入れない（質問 8）。

### 共通の論点

- **復号は 4096 個の CSR をすべて読み、制限は `InstrOk` に置く（質問 9）。** 復号は命令の構文で、CSR が実装されているかは意味の問題である。U14 の窓と拒否表（`ioWindow`、`ioDeny`）と同じく、どの CSR を読み書きしてよいかを `Step.lean` の定数にし、定理がそれを述べる。`llvm-mc` もすべての番号を復号するので、照合が単純になる。
- **復号の照合（`check-decode.py`）。** 4 つ目の群として SYSTEM を網羅する。`f3` の 8 通り、CSR の 4096 個、`(rd, rs1)` の組（`(0,0)`、`(0,5)`、`(5,0)`、`(5,5)`、`(15,31)`）で約 16 万語を、`llvm-mc --disassemble -triple=riscv32 -mattr=+zicsr -M no-aliases` と比べる。`llvm-mc` は知っている CSR を名前で、知らないものを 10 進で出し、名前の表は版で違う。名前は同じ `llvm-mc` で `csrrs x0, NAME, x0` を `--show-encoding` で組み立て直して番号に戻す。版に依らない比べ方になる。`f3 = 0` と `f3 = 4` は、Lean が `none` のままであることを確かめる。Rust の写しは `tests/rv32_decode.rs` の比較に SYSTEM の網羅を足す。
- **意味の照合。** `qemu-riscv32`（ユーザーモード）は M モードの CSR を実行できないので、`tests/rv32_semantics.rs` の無作為なプログラムに CSR 命令は入れられない。`trust.md` の意味論の行に「CSR は読んで確かめただけ」と書く。読み出しの値は任意なので、照合で確かめられるのは「`rd` 以外のレジスタとメモリを変えない」ことだけである。
- **符号化で分類する。** 仕様は、`rs1 ≠ x0` の `csrrs` は値が 0 でも書き込みとする。表の判定（読むか、書くか）は値ではなく符号化で決め、`InstrOk` は状態に依らない。
- **`--assume` の発見法。** `rv32::assume::screen` は今 CSR を拒否する。表の CSR 命令を `InstrOk` と同じ条件で通すように変える（定理の外）。変えなければ、`mintthresh` を書く callee は `--assume` で仮定できない。
- **`csrr` の行き先が `sp` か `gp`。** 今の規則で拒否される。ファームウェアにそのような命令は 0（測定）。
- **臨界区間を前提にした性質は証明できない。** `__atomic_fetch_or_8` の定理はメモリ安全性で、原子性ではない。`vPortEnterCritical` の定理は、閾値が上がったまま戻ることを述べない。
- **空虚さ。** CSR は `Sig.Pre` に現れず、`Havoc` が縛らない。前提を満たす状態の集合も、詰まる状態も増えない。空虚さが生じうるのは許可表が広すぎる場合（`mtvec` を書いてハンドラを変える、PMP を書いて例外を起こす、MPRV を立てる）で、それは表に入れないことで防ぐ。

### 比較

| | (a) 読み出しだけ | (b) (a) と `mintthresh` | (b′) (b) と `mstatus.MIE` | (c) 単調なカウンタ | (d) 拒否 |
| --- | --- | --- | --- | --- | --- |
| `Machine.lean` | `State.csr`、`exec` の 1 つの場合 | (a) と同じ | (a) と同じ | (a) と同じ | 変えない |
| `Step.lean` | `csrRead`、`InstrOk` | `csrWrite = [0x347]` | 状態を見る `InstrOk` | `Havoc` に `mcycle` の制約 | 変えない |
| 新しい仮定 | CSR-1、CSR-2 | CSR-3 を足す | 同じ | CSR-C1（環境の進行）、大域の値の不変条件 | なし |
| 増分（模型） | 3 | 12 | 12（+0） | +6（大域の不変条件の後） | 0 |
| 見積もり | Lean 200〜350、Rust 200〜350 | (a) に少し | (b) に中 | 大 | 0 |

## 推奨

(s1) の上で (b) を推す。書き込みの表は `mintthresh` だけにする。

- 増分 12 のすべてを (b) が受理し、`mstatus` も `mhcr` も 12 を変えない。表を小さく保てる。
- (s1) は U14 の (h) と U15 の (h1) と同じ形で、`HwStep.toStep` と `Step.toHw` の主張と、3 族の適合性の定理の主張を変えない。`State` の欄には既定値があり、既存の状態の作り方は変わらない。
- 新しい仮定（CSR-1〜CSR-3）は、どれも「CSR の操作が、関数の触れるメモリと関数の停止に影響しない」ことを述べる。今の割り込みの仮定がそのまま安全側の近似として効く。
- `ets_delay_us`（(c)）、`wfi`、`mstatus` の書き込み、`fence` は、U19 では扱わない。(c) と `wfi` は停止を環境の進行に依らせる新しい種類の仮定が要り、(c) はさらに大域の値の不変条件が先に要る。`mstatus` と `fence` は今の増分が 0 である。

## 作業単位

各単位はコミットを小さく分け、CI を通してから次へ進む。

### U19a：信頼の根拠（検査器は変えない）

- `RV32/Isa.lean`：`CsrOp`、`CsrSrc`、`Instr.csr`、`decode` の opcode `0x73`（`f3 ∈ {1,2,3,5,6,7}`）。冒頭の注釈を直す（CSR は復号する、`ecall`、`ebreak`、`mret`、`wfi`、`fence` は `none` のまま）。
- `RV32/Machine.lean`：`State.csr`（既定値 `fun _ => 0`）、`exec` の CSR の場合。冒頭の「There is no ... CSR」を直す。
- `RV32/Step.lean`：`csrRead`、`csrWrite`（U19a では、質問 3 と 4 の答えに従った表を置く。推奨の答えなら上の 6 個と `[0x347]`）、`InstrOk` の CSR の場合。`Perm.Havoc`、`HwIoStep`、`HwEnvStep` の注釈に、CSR が各ステップの後に任意になることを書く。
- `RV32/Adequacy.lean`、`RV32/Frame.lean`、`RV32/Sound/`：欄が増えた分の証明の修正。検査器は CSR 命令を今までどおり `.reject` にする。
- Rust：`crates/nocompiler-rv/src/rv32.rs` の `Instr::Csr` と復号、`tests/rv32_decode.rs` の SYSTEM の網羅。`rv32_dump` が CSR 命令を `I` 行で出す。
- `scripts/rv32/check-decode.py`：SYSTEM の群と、名前を番号に戻す正規化。
- `docs/isa/trust.md`：RV32 の節に「CSR instructions (unit U19a)」。定義、`Havoc` の意味が広がること、意味論は読んで確かめただけであること、CSR-1〜CSR-3。「CSR instructions ... are not in the model」を直す。
- 終わりの確認：`lake build` が通る。`grep -rnwE "sorry|admit|axiom|native_decide" lean --include='*.lean' --exclude-dir=.lake` が 4 件のまま。`check-decode.py` が手元の LLVM 23 と CI の LLVM 18 で通り、SYSTEM の群の件数を出す。`NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32` で、今までの `proved` の関数がすべて `proved` のまま。`vPortEnterCritical` は今までどおり拒否される（検査器が `.reject`）。

### U19b：読み出しの規則

- `RV32/Check.lean` と `rv32/check.rs`：表の CSR を読むだけの命令は `.write rd .any`。`RV32/Sound/` に CSR の歩の補題。`rv32/lean.rs` が `Instr.csr` を出力する。`rv32::assume::screen` が表の読み出しを通す。
- `TypedTests/RV32Csr.lean`（名前は案）：`cycle` を 2 回読み、値が違えば番地 0 を読む関数が空の署名を満たさないこと（U14 の `Twice.twice_not_meets` と同じ形）。表にない CSR（`mnxti`）を読む関数が拒否されること。
- 対象：
  - `esp_log_early_timestamp`（`rdcycle s0`、ROM の `ets_get_cpu_frequency` の呼び出し、`mul`、`divu`）。`--rom`。
  - `panic_prepare_frame_from_ctx`（`mstatus`、`mtvec`、`mhartid` を読んで `a0` の 148 バイトの `rw` の借用に書く）。
  - `esp_log_timestamp`（上の関数と `xTaskGetSchedulerState`、`xPortInIsrContext`、`xTaskGetTickCount`、`xTaskGetTickCountFromISR` を閉じた集合で。大域の行が要る）。
- 終わりの確認：3 関数が `safe prove` で `proved`。`TypedTests` の例がカーネルで検査され、`#print axioms` が標準の 3 つ。CLI のテストに足す。

### U19c：`mintthresh` の書き込み

- 検査器：`mintthresh` を書く命令（`csrrw`、`csrw`）を `.write rd .any` にする。U19a の表がすでに許しているので、信頼の根拠は変えない。
- `TypedTests`：`mtvec` と `pmpcfg0` に書く関数が拒否されること。
- 対象：`vPortEnterCritical`、`xPortSetInterruptMaskFromISR`、`vPortClearInterruptMaskFromISR`、`__atomic_fetch_or_8`（`borrow p ↦ bytes[8] rw`）、`_multi_heap_lock`、`esp_cache_sync_ops_enter_critical_section`、`periph_rcc_enter`、`periph_rcc_acquire_enter`、`periph_rcc_release_enter`（`global ref_counts ro`、`where a0 < 13`）、ROM の `esprv_intc_int_set_threshold`（`--rom`）。
- 終わりの確認：10 関数が `proved`。表にない CSR に書く実際の関数（`call_start_cpu0` の `csrw mtvec`、`esp_cpu_configure_region_protection` の PMP）が、CSR の命令で拒否されること（拒否の文面は実装で決める）。

### U19d：計測と文書

- `coverage.py`：CSR 命令を `rv32_dump` の `I` 行として読み、`rd` を新しい未知の値にする。表の外の CSR は `CSR:<名前>` の阻害要因、`mcycle` の差を待つループは `LOOP:counter` の阻害要因にする。推奨の表では `ets_delay_us` は `CSR:mcycle` と `LOOP:counter` の 2 つを持つ（後で `mcycle` を表に足しても、模型が候補と数えないため）。`wfi`、`ebreak`、`mret`、`fence` は今の `PROFILE:*` のまま。自己検査に U19b と U19c の `proved` と、`ets_delay_us` が 2 つの阻害要因を持つことを足す。
- [`coverage.md`](coverage.md) に「U19 の後」、この文書に各単位の完了と「U19 のまとめ」、`AGENTS.md` の対象の行（「命令：RV32IMC」）を人間の決定に合わせて直す。
- 終わりの確認：`coverage.py` の自己検査が `--rom` の有無とも通り、候補が 231 から 243 になる（模型の推定。CSR の結果を追うようになって減るなら、理由を書く）。

## 人間が決めること

1. 方式
   - (a) 読み出しだけ（+3）
   - (b) (a) と、書き込みの許可表 `mintthresh`（+12、推奨）
   - (b′) (b) と `mstatus` の MIE だけの書き込み（+0）
   - (c) `mcycle` を単調なカウンタにし、`ets_delay_us` の停止を示す（+6、大域の値の不変条件と環境の進行の仮定が先に要る）
   - (d) 拒否を続ける
2. CSR の状態の入れ方
   - (s1) `State` に CSR の表（既定値つき）を足し、各ステップの後に任意にする。`HwStep` は決定的なまま、適合性の定理の主張は変わらない（推奨。U14 の (h) と同じ形）
   - (s2) `Step` に任意の値を返す構成子を足す。適合性の定理を述べ直す
3. `mintthresh` の書き込みと U14 の拒否表
   - (a) 認める。閾値は割り込みの結び付けを変えず、今の割り込みの仮定（割り込みは常に起こりうる）が安全側の近似として覆う。CSR-3「閾値を下げて割り込める割り込みは、ESP-IDF がハンドラを登録してから許可した線のものに限る」を `trust.md` に書く（推奨）
   - (b) 閾値を上げる書き込み（`0x7f` を書くもの）だけを認める。`vPortClearInterruptMaskFromISR` と、それを呼ぶ `__atomic_fetch_or_8` は対象から外れる。状態に依らない表では「上げる」を表せないので、`InstrOk` が値を見る
   - (c) 認めない（(a) に戻る）
4. 読み出しの表
   - (a) 対象が要るものだけ：`cycle`、`mhartid`、`mstatus`、`mtvec`、`mintthresh`、`mintstatus`（推奨。対象が増えたら足す）
   - (b) TRM の表の M モードの CSR のうち、読み出しに副作用のないものすべて（`mnxti`、`mscratchcsw`、`mscratchcswl` を除く）
5. 仮定の書き方
   - (a) `trust.md` に CSR-1（関数は M モードで動き、表の CSR の読み出しは例外を起こさない。ESP-TEE を使うビルドでは偽）、CSR-2（表の CSR の読み出しは副作用を持たない）、CSR-3（質問 3）を名前付きで書く（推奨）
   - (b) CSR-1 を、`sdkconfig` に ESP-TEE がないことを Rust で確かめる検査にもする（ELF から設定を読めるかは確かめていない）
6. `ets_delay_us`（6 関数）と U17 の質問 9
   - (a) U19 では扱わない。`ets_delay_us` は、`mcycle` が読み出しの表にないので CSR の命令で拒否のまま（表に足しても `[rank]` で拒否される）。U17 の質問 9（抽象的な契約）と (c)（単調なカウンタ）を、大域の値の不変条件の設計と合わせて後で決める（推奨）
   - (b) U19 の中で (c) の設計を詰める
   - (c) U17 の (a)（`ets_delay_us` を 1 回の遷移として扱う契約）の設計案を出す
7. `wfi`
   - (a) 拒否のまま（推奨。停止が環境の進行に依る仮定 WFI-1 が要り、増分は 1）
   - (b) 何もしない命令としてモデル化し、WFI-1「`wfi` の後、許可された割り込みがいつか保留になる」を書く
8. `fence`
   - (a) 拒否のまま（推奨。増分 0）
   - (b) 何もしない命令としてモデル化する
9. 復号の範囲
   - (a) CSR の番号 4096 個をすべて復号し、どれを読み書きしてよいかを `Step.lean` の表に置く（推奨。`llvm-mc` と同じ範囲で照合できる）
   - (b) 表の CSR だけを復号する
10. `ebreak`、`mret`、`ecall`
    - (a) 拒否のまま（推奨）
    - (b) 設計案を出す
11. 模型
    - (a) U19d で `coverage.py` が CSR 命令の結果を追い、`LOOP:counter` を足す（推奨）
    - (b) 模型は今のままにし、この文書の表を正とする

## 分からないこと

- `mintthresh` のビットの位置。TRM のレジスタ 2.17 の図は TH をビット 31..24 に置くが、ESP-IDF（`INTTHRESH_STANDARD`）は下位 8 ビットに `0x7f` を書く。どちらが正しいかは確かめていない。(s1) のハボックの下では値を使わないので、健全性には効かない。
- C61 で、未実装の CSR の番号へのアクセスが不正命令の例外になるか、0 を返すか。表の外は拒否するので、定理には効かない。
- ESP-IDF が線を許可する前に必ずハンドラを登録するか（CSR-3）。`esp_intr_alloc` の流れは読んでいない。
- フィクスチャのアプリケーションが M モードで動くこと。`sdkconfig.defaults` に ESP-TEE の項目がないことからの推定で、ELF の `_tee_interrupt_handler` の役割は読んでいない。
- INTMTX と INTPRI の書き込みが割り込みを起こすかと、レジスタの機能。U14 の名前からの推定のままで、TRM の章は読んでいない。
- 推奨案の 12 関数が実際に `proved` になるか。逆アセンブルを読んだだけで、`.ann` は書いていない。`esp_log_timestamp` の大域の行と、`periph_rcc_*` の添字の上限は推定である。
- `ets_delay_us` の呼び出し元が渡す値（`rtc_clk_8m_enable` は 50、`rtc_clk_fast_src_set` は 3）は読んだが、`s_ticks_per_us` が実行時にとる値の範囲は確かめていない。

## 出典

- RV32：`lean/NoCompiler/RV32/{Isa,Compressed,Machine,Step,Spec,Sem,Check,Adequacy}.lean`、`crates/nocompiler-rv/src/rv32.rs`、`crates/nocompiler-typed/src/rv32/check.rs`、`scripts/rv32/check-decode.py`、`scripts/rv32/coverage.py`、`docs/isa/trust.md`（RV32 の節、「Accesses below sp」、「The peripheral window」、「Global variables」、環境の仮定）、[`phase0.md`](phase0.md)、[`u14-periph-design.md`](u14-periph-design.md)（「ハードウェアの事実」、質問 3）、[`u15-globals-design.md`](u15-globals-design.md)、[`u17-rom-design.md`](u17-rom-design.md)（要点 3、質問 9）、[`u18-loaded-ptr-design.md`](u18-loaded-ptr-design.md)、[`coverage.md`](coverage.md)（「U18 の後」）
- ESP32-C61 TRM v1.0（PDF の sha256 `98bea704a3913c6bc47519a9fa5ad65ec6026fdccdd19943733bca761e96fec4`、U18c で取得したもの）：2.5.1 節「Register Summary」、レジスタ 2.5（`mstatus`）、2.17（`mintthresh`）、2.18（`mintstatus`）、2.33（`mcountinhibit`）、2.37（`mcycle`）、2.60（`mexstatus`）、2.107（`mhcr`）、2.8.2 節（CLIC）、レジスタ 8.50（`PCR_CPU_WAITI_CONF_REG`）
- RISC-V ISA manual（タグ `riscv-isa-release-bbc8ddc-2026-12-02`、2026-12-07 に `raw.githubusercontent.com` から取得）：`src/unpriv/zicsr.adoc`、`src/priv/machine.adoc`
- ESP-IDF v6.1.1（2026-12-07 に `https://raw.githubusercontent.com/espressif/esp-idf/v6.1.1/` から取得）：`components/riscv/include/riscv/{csr_clic.h,rv_utils.h,csr.h}`、`components/freertos/FreeRTOS-Kernel/portable/riscv/port.c`、`components/freertos/FreeRTOS-Kernel/portable/riscv/include/freertos/portmacro.h`、`components/esp_hw_support/cpu.c`、`components/esp_rom/patches/esp_rom_sys.c`
- ファームウェア：`tests/rv32/fixtures/esp32c61.elf`、`tests/rv32/fixtures/esp32c61_rev100_rom.elf`、`examples/rv32/esp-idf/sdkconfig.defaults`、`llvm-objdump`、`llvm-nm`、`llvm-mc`（`/opt/homebrew/opt/llvm/bin`、LLVM 23.1.7）

## U19a の完了

2026-12-07。人間の決定（`AGENTS.md` の 2026-12-07「U19 の方式」の行。質問 1〜11 はすべて推奨の答え）に従い、U19a（信頼の根拠の変更。検査器は変えない）を実装した。コミットは `lean(rv32/U19a)`、`rust(rv32/U19a)`、`scripts(rv32/U19a)`、`docs(rv32/U19a)`（`trust.md` とこの記録）。RV64、AArch64、共有の `lean/NoCompiler/Typed/` は変えていない。生成するモジュールの定理の文面と `lean::audit` が固定する文面も変えていない。CI は走らせていない（push していない）。

### 信頼の根拠の変更

`lean/NoCompiler/RV32/Isa.lean`：

- `CsrOp`（`rw`、`rs`、`rc`、57 行目）、`CsrSrc`（`reg rs1`、`imm uimm`、62 行目）、`Instr.csr (op) (rd) (src) (c : BitVec 12)`。
- `CsrOp.writes`（69 行目）：`rw` は常に書く。`rs` と `rc` は `rs1 ≠ x0` か `uimm ≠ 0` のとき書く。`CsrOp.reads`（76 行目）：`rs` と `rc` は常に読む。`rw` は `rd ≠ x0` のとき読む。どちらも符号化で決め、値では決めない。
- `decode` の opcode `0x73`（176 行目）：`f3 ∈ {1,2,3}` は `.reg`、`{5,6,7}` は `.imm`。CSR の番号はビット 31..20（`immI`）で、4096 個すべてを復号する。`f3 = 0` と `f3 = 4` は `none` のまま。

`lean/NoCompiler/RV32/Machine.lean`：

- `State.csr : BitVec 12 → Word := fun _ => 0`（39 行目）と `State.setCsr`（56 行目）。
- `exec` の CSR の場合（186 行目）：古い値 `s.csr c` を読み、源（`s.reg r` か `uimm.setWidth 32`）を `rd` を書く前に読み、`rw` は源、`rs` は `old ||| v`、`rc` は `old &&& ~~~v` を、`op.writes src` のときだけ書く。`rd` に古い値を入れ、pc を 4 進める。

`lean/NoCompiler/RV32/Step.lean`：

- `csrRead := [0xC00, 0xF14, 0x300, 0x305, 0x347, 0xFB1]`（205 行目）、`csrWrite := [0x347]`（211 行目）。
- `InstrOk` の CSR の場合（219 行目）：`(op.reads rd = true → c ∈ csrRead) ∧ (op.writes src = true → c ∈ csrWrite)`。状態に依らない。
- `Perm.Havoc`、`HwIoStep`、`HwEnvStep` の文面は変えていない。どれも `State.csr` を縛らないので、各ステップの後に CSR はすべて任意になる。`HwStep` は決定的なまま。冒頭の注釈と各定義の注釈にそれを書いた。

`docs/isa/trust.md`：RV32 の表の「Decoding」「Instruction semantics」「The step relations」の行と、「The hardware implements RV32I, M, C and Zicsr」。新しい節「CSR instructions (unit U19a, decided 2026-12-07)」に定義、ハボックの意味、`exec` がハードウェアで例外になる CSR 命令にも結果を返すこと（表だけが証明された実行をそこから遠ざける）、表の出典（TRM v1.0 の 2.5.1 節、ESP-IDF v6.1.1 の `csr_clic.h`）、意味論は読んで確かめただけであること、CSR-1〜CSR-3 を書いた。環境の仮定の最後の行「ECALL, atomics, CSR instructions and fences are not in the model」を直した。

### 設計案からの違い

- 名前：設計案の `CsrSrc.writes op src` は `CsrOp.writes op src` に、読むかどうかは `CsrOp.reads op rd` にした（設計案は「名前は実装時に決める」としていた）。
- `rs1 ≠ x0` の判定は `rs1.val != 0` で書いた。`Reg`（`Fin 32`）の `!=` は `Classical.choice` を使う `BEq` を通り、`exec` と、それを使う `VerifiedImg.hw` などの公理に `Classical.choice` が加わって、`TypedTests` の `#guard_msgs`（`[propext, Quot.sound]`）が崩れたため。`.val` で比べると公理は増えない。
- `rv32_dump` は CSR 命令を、設計案の `I` 行ではなく、今までどおり `X` 行で出す。`coverage.py` は `X` 行を `PROFILE:Zicsr` に分類し、データフローで飛ばす。`I` 行にすると、`coverage.py` が知らない種類の命令として扱い、模型の数が U19d より前に変わる。`I` 行への切り替えは、`coverage.py` が CSR の結果を追う U19d で行う。U19a の前後で `coverage.py` の出力（`--rom` の有無とも、`--json` も）が同じことを確かめた（候補は `--rom` なしで 223、ありで 231）。
- `Perm.Agree`（`Call.lean`、U15a の `havoc_widen`）に `csr` の欄（`u.csr = u'.csr`）を足した。CSR の読み出しは CSR を `rd` に入れるので、CSR が違う 2 つの状態は同じ歩で違うレジスタになる。`Reach.widen` が作る状態は、比べる相手の状態の CSR をとる。`Agree` は信頼の根拠ではなく、`VerifiedImg.call_widen` の主張が少し強くなるだけである。

### 既存の証明の保ち方

- `exec_frame`（`Adequacy.lean`）：CSR の歩はメモリを変えない。
- `Nest.instrOk`（`Call.lean`）：CSR の場合は許可に依らないので、そのまま渡す。
- `instrOk_of_regs`、`exec_agree`、`Reach.widen`（`Call.lean`）：状態の分解を 4 つの欄にし、CSR の場合を足した（`Agree.setCsr`）。
- 戻り（`Sound/Main.lean`）：ハボックの後の状態はメモリだけでなく CSR も違いうるので、`Holds` を移す状態を `{ s with mem := s'.mem, csr := s'.csr }` にした。`Holds` は CSR を見ない。
- `Instr.effect`（`Check.lean`）に `| .csr .. => .reject`。効果の補題（`Sound/Rules.lean` の 8 つ）に CSR の場合を足した。
- `State` の欄には既定値があるので、欄の名前で作る箇所（`Sound/Sat.lean`、`TypedTests`、`scripts/rv32/Sim.lean`）は変えていない。適合性の定理の主張は変わらない。

### Rust と道具

- `crates/nocompiler-rv/src/rv32.rs`：`CsrOp`、`CsrSrc`、`Instr::Csr`、opcode `0x73` の復号、`lean()`（`DumpTerm.lean` と同じ項 `.csr .rs 10 (.reg 0) 0x300#12`）、`asm()`（CSR は 16 進の番号）。
- 検査器（`crates/nocompiler-typed/src/rv32/check.rs`）は `Instr::Csr` を今までどおり `Effect::Reject`（`[profile]`）にする。今までは CSR の parcel が復号できず `starts` で止まっていたので、拒否の文面は変わる。`vPortEnterCritical` は、`.ann` に `join` を 2 つ（`+0x8` と `+0x28`）書くと、`safe check` で次のように拒否される：

  ```text
  vPortEnterCritical: REJECTED vPortEnterCritical+0x4 (0x408047a6): [profile] `csrrw a5, 0x347, a5` is outside the profile (...)
  ```

  `join` のない `.ann` では、推論が `Reject` の命令の後へ進まないので、先に `+0x8` の `[annotation]` が出る（`Reject` になる他の命令と同じ）。
- 拒否は到達する命令についてだけになった。今までは関数のどこかに CSR の parcel があれば、実行されない場所（U11 の到達しない点）でも `starts` で拒否した。今は復号できるので、到達しない点の CSR 命令には効果が問われず、関数は通りうる。命令は実行されないので健全で、結果は Lean が決める。
- `rv32::assume::screen` は CSR 命令を明示的に拒否する（今までは復号できずに拒否していた）。`--assume vPortEnterCritical=…` は「the CSR instruction `csrrw a5, 0x347, a5` at 0x408047a6 (+0x4): the checker has no rule for CSR instructions」で拒否される。
- 呼び出し先の発見（`rv32/mod.rs`）：今までは CSR の parcel で走査が止まっていた。CSR 命令の `rd` の定数を忘れて先へ進む。
- `scripts/rv32/Dump.lean`、`DumpTerm.lean` に CSR 命令の出力を足した。
- `crates/nocompiler-rv/tests/rv32_semantics.rs`：qemu のユーザーモードは M モードの CSR を実行できないので、生成器は CSR 命令を出さない。それを冒頭の注釈に書き、生成したプログラムに CSR 命令があれば失敗する検査を足した。

### 復号の照合（`check-decode.py`）

4 つ目の群（SYSTEM）を足した。`f3` の 8 通り、CSR の 4096 個、`(rd, rs1)` の 5 組（`(0,0)`、`(0,5)`、`(5,0)`、`(5,5)`、`(15,31)`）の 163,840 語を、`llvm-mc --disassemble -mattr=+m,+zicsr -M no-aliases -M numeric` と比べる。`llvm-mc` が名前で出した CSR は、同じ `llvm-mc` で `csrrs x0, NAME, x0` を組み立てて番号に戻す。戻らない名前は違いとして数える。`f3 = 0` と `f3 = 4` は、Lean が `none` であることだけを確かめる。`0xc0001073`（`csrrw x0, cycle, x0`）を `llvm-mc` は `unimp` と出すので、その 1 語だけ読み替える。3 つ目の群（無作為の 10 万語）の SYSTEM の語は 4 つ目の群に回し、数を出す。

手元の LLVM 23.1.7 の結果：

```text
32-bit decode: 97093 checked, 0 differ
    SYSTEM words of the sample left to the SYSTEM group: 2907
SYSTEM decode: 163840 checked, 0 differ
    Zicsr forms compared with llvm-mc: 122880; CSR names llvm-mc printed: 441, turned back into numbers: 441
    funct3 0 or 4, none in Lean: 40960 (llvm-mc's answers: none 40890, sfence.vma 64, ecall 1, ebreak 1, sret 1, wfi 1, mret 1, dret 1)
    `unimp` read as csrrw x0, cycle, x0: 1
```

CSR の番号の取り出しをわざと 1 ずらした `Dump.lean` では、61,440 語が違いとして出た（確かめた後に戻した）。CI の LLVM 18 では走らせていない。名前の表の違いは組み立て直しで吸収する作りだが、LLVM 18 が `-mattr=+zicsr` で同じように名前を出し、同じ名前を組み立てられるかは CI で確かめる。

### 新しい TypedTests（`lean/TypedTests/RV32.lean`）

- 復号：`csrrs a0, mstatus, x0`、`csrrw a5, 0x347, a5`、`csrrsi a1, mstatus, 8`、`csrrc a2, 0xfb1, a3`、`csrrs a0, 0x345, x0` の項。`ecall`、`ebreak`、`mret`、`wfi`、`f3 = 4` は `none`（今までの「CSR の読み出しは `none`」の例を置き換えた）。
- `exec`：`csrrw a0, 0x347, a0` は源を `rd` より先に読む（`a0` は古い CSR、CSR は古い `a0`）。`csrrs a0, 0x347, x0` は CSR を変えない。`csrrw x0, 0x347, a0` は `a0` を変えない。`csrrsi` と `csrrci` はビットを立て、落とす。
- `InstrOk`：`mtvec` への書き込み、`mnxti` の読み出し、`rs1 ≠ x0` の `csrrs` での `cycle` は許さない。`csrrw a5, mintthresh, a5`、`csrw mintthresh, a0`、`rdcycle` は許す。

### 検査（手元、macOS arm64）

- `(cd lean && lake build)`：677 ジョブで成功。`grep -rnwE "sorry|admit|axiom|native_decide" lean scripts/rv32 --include='*.lean' --exclude-dir=.lake | wc -l` は 4 のまま。`#guard_msgs` で固定した公理の一覧（`VerifiedImg.hw`、`Twice.twice_not_meets` など）は変わらない。
- `cargo build --locked --release -p nocompiler-cli`：成功。
- `scripts/rv32/check-decode.py`（LLVM 23.1.7）：4 つの群とも違い 0（上）。`--self-test` も通る。
- `cargo test --locked --release -p nocompiler-rv -p nocompiler-typed -p nocompiler-rel`（CI と同じ設定）：失敗は RV64 の `decoder_agrees_with_llvm_mc` だけ（手元の LLVM 23 で起きる既知の失敗。ベースラインと同じ）。`rust_decoder_agrees_with_lean`（Lean を走らせる）、`csr_forms`、`outside_the_profile`、`generated_programs_decode_and_reach_the_whole_profile`、`lean_*` は実行された。qemu との照合（`qemu_*`）は `ld.lld` がないので `SKIPPED`（未実行）。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32`：38 件成功。
- フィクスチャの全 143 の `.ann` を `safe prove`（`--rom` つき、閉じた集合を広げる作業用のスクリプト）で回した：140 が `proved`/`proved_assuming`、`__udivdi3` と `__umoddi3` は予定どおり拒否、`nc_sum_contradiction` は作業用のスクリプトの扱い（ELF にその名前のシンボルがない）で、U18c の時点の結果と同じ。時間の合計は 418 秒（U18c は 462 秒）。関数ごとの増加は最大 0.7 秒。
- `scripts/rv32/coverage.py --no-build`（`--rom` の有無とも）：出力と `--json` が U19a の前と同じ。
- `cargo fmt --all --check`、`cargo clippy --release --workspace --all-targets -- -D warnings`：問題なし。

### 残ること

- 検査器の規則（U19b の読み出し、U19c の `mintthresh` の書き込み）。今は CSR 命令を `.reject` にする。`--assume` の発見法も U19b で表の読み出しを通す。
- `check-decode.py` の SYSTEM の群を CI の LLVM 18 で走らせること（push の後）。
- `coverage.py` が CSR 命令の結果を追うことと、`rv32_dump` の `I` 行（U19d）。

## U19b の完了

2026-12-07。読み出しの規則を検査器（Lean と Rust）に入れた。信頼の根拠（`Isa`、`Machine`、`Step`、`Spec`、`Sem`、`Adequacy`、共有の `Typed`）は変えていない。生成するモジュールの定理の文面と `lean::audit` が固定する文面も変えていない。コミットは `lean(rv32/U19b)`、`rust(rv32/U19b)`、`docs(rv32/U19b)`。

### 規則と補題

- `RV32/Check.lean`：`csrReadOnly op src c := !op.writes src && decide (c ∈ csrRead)`。`Instr.effect` の CSR の場合は `if csrReadOnly op src c then .write rd .any else .reject`。CSR に書かない命令は `csrrs`/`csrrc` なので必ず読み、`InstrOk` の 2 つの条件は `csrReadOnly` から出る。`rd` が `sp` か `gp` のものは、今の規則（`sp` は `addi` などの線形の形だけ、`Effect.writesGp`）で拒否される。
- `RV32/Sound/Rules.lean`：`effect_csr`（`rfl`）。`write_sound` の CSR の場合は、`csrReadOnly` から `InstrOk` を出し、`op.writes src = false` なので `exec` が CSR を変えずに `rd` へ古い値を入れることを示す。主張は他の書き込みと同じ形なので、`succs_sound` は変えていない。効果を逆にたどる 7 つの補題（`effect_branch` など）の CSR の場合は `split` で 2 つに分けた。
- `.write rd .any` は、`ioLoadOk` の窓の読み出しと同じく、毎回新しい変数を作る。同じ CSR を 2 回読んでも値は関係づかない。

### Rust の写しと `--assume` の発見法

- `crates/nocompiler-rv/src/rv32.rs`：`CsrOp::writes`、`CsrOp::reads`（Lean の `CsrOp.writes`、`CsrOp.reads` の写し）。
- `crates/nocompiler-typed/src/rv32/check.rs`：`CSR_READ`、`CSR_WRITE`（`csrRead`、`csrWrite` の写し。`tests/rv32_lean.rs` の `lean_csr_tables_are_the_rust_tables` が Lean の `rfl` で同じことを確かめる）、`csr_read_only`、`csr_refusal`。規則のない CSR 命令は今までどおり `[profile]` で、文面がどちらの表に当たらないかを言う（`it reads CSR 0x345, which is not in csrRead (...)`、`it writes CSR 0x347; the checker's CSR instructions write no CSR (...)`）。ほかの命令の `[profile]` の文面の一覧に「CSR reads of csrRead」を足した。
- `rv32::assume::screen`：項目 1 を「CSR 命令は規則のあるものだけ（`csr_refusal` が `None`）」にした。拒否の文面は `csr_refusal` の理由と「the model has no step for it, so the contract could not hold」。

### 設計からの違い

- 発見法に、ループの中で CSR を読む命令を拒否する条件を足した（項目 6 と同じ扱い）。設計案にない。CSR の読み出しは毎回任意の語なので、CSR を待つループ（`ets_delay_us` の形）は、モデルでは終わらないことがあり、契約（callee は戻る）が偽になる。書くだけの命令（`csrw`）は読まないので対象にしない。

### テスト

- `lean/TypedTests/RV32Csr.lean`（新規）：`Twice.twice_not_meets`（`cycle` を 2 回読み、値が違えば番地 0 を読む関数は空の署名を満たさない。最初の読み出しの後のハボックで CSR を 1 にした実行が番地 0 の読み出しで詰まる。公理は `propext`、`Quot.sound`）。`csrr a0, mstatus; ret` の記録が通り、`check_sound` で `Meets`。`cycle` を 2 回読んで差が 0 という主張は `ret` で拒否。`mnxti` の読み出し、`rs1 ≠ x0` の `csrrs`、0 でない即値の `csrrsi` は `.reject`。
- `crates/nocompiler-typed/tests/csr/mod.rs`（新規、`rv32_check.rs` と `rv32_lean.rs` が共有）：受理 3（`csr_mstatus`、`csr_twice`、`csr_kinds`：`mhartid`、`mtvec`、`csrrc` の `mintstatus`、即値 0 の `csrrsi` の `mintthresh`）、`.ann` の変形の拒否 1（差が 0）、命令の拒否 8（`mnxti`、`csrrs cycle, a1`、`csrrsi mstatus, 8`、`csrw mtvec`、`csrw pmpcfg0`、`csrrw mintthresh`、`csrr sp`、`csrr gp`）。Rust と Lean が同じ判定をすることを `rv32_lean.rs` が確かめる。
- `rv32::assume` の単体テスト：`csrr a0, mstatus` は通り、`mnxti`、`mtvec`、`mintthresh`（U19b の時点）は拒否、`rdcycle` を待つループは拒否、ループの前で 1 回読むものは通る。
- CLI（`tests/rv32.rs` の `safe_prove_proves_functions_with_csr_instructions`）：下の 8 関数と表の項 1 つを、1 回の Lean の実行で `proved`。

### 証明した関数

`.ann` は `tests/rv32/fixtures/` に足した（`panic_prepare_frame_from_ctx`、`esp_log_early_timestamp`、`esp_log_timestamp`、`xPortInIsrContext`、`xTaskGetTickCountFromISR`）。時間は手元（macOS arm64）の `safe prove` の全体。

| 関数 | 閉じた集合 | 結果と時間 |
| --- | --- | --- |
| `panic_prepare_frame_from_ctx` | 単独 | `proved`、8.3 秒 |
| `esp_log_early_timestamp` | ROM の `ets_get_cpu_frequency` と表の項 `__call_ets_get_cpu_frequency`（`--rom`） | `proved`、2.4 秒 |
| `esp_log_timestamp` | `esp_log_early_timestamp`、`ets_get_cpu_frequency`、`xTaskGetSchedulerState`、`xPortInIsrContext`、`xTaskGetTickCountFromISR`、`xTaskGetTickCount` と表の項（8 つ） | `proved`、6.8 秒 |

- `panic_prepare_frame_from_ctx.ann`：`borrow f ↦ bytes[148] rw`、`where 4 ∣ f`（設計案の推定どおり）。
- `esp_log_early_timestamp.ann`：`global s_ticks_per_us ro`（callee の大域を覆う）、`stack 16`。
- `esp_log_timestamp.ann`：設計案の推定と違い `stack 32`（自分の 16 バイトと、呼び出しのときの `esp_log_early_timestamp` の 16 バイト）。大域は `base.0 rw`（関数の静的変数、`0x40808fa8`）と callee の 5 つ（`xSchedulerRunning`、`uxSchedulerSuspended`、`port_uxInterruptNesting`、`xTickCount`、`s_ticks_per_us`、すべて `ro`）。`join` が 2 つ（`+0x2c`、`+0x36`）。`esp_log_early_timestamp` への末尾呼び出し（U12）も通る。

### 検査（手元、macOS arm64）

- `(cd lean && lake build)`：678 ジョブで成功。`grep -rnwE "sorry|admit|axiom|native_decide" lean scripts/rv32 --include='*.lean' --exclude-dir=.lake | wc -l` は 4 のまま。
- `cargo build --locked --release -p nocompiler-cli`：成功。
- `cargo test --locked --release -p nocompiler-typed -p nocompiler-rel`：すべて成功（`rv32_lean` は Lean を走らせた。`lean_csr_tables_are_the_rust_tables` は `NOCOMPILER_REQUIRE_RV32_ORACLES=1` でも成功）。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32`：39 件成功（新しい 1 件を含む）。
- 全 148 の `.ann`（新しい 5 つを含む）の `safe prove`（`--rom` つき、閉じた集合を広げる作業用のスクリプト）：145 が `proved`/`proved_assuming`、`__udivdi3` と `__umoddi3` は予定どおり拒否、`nc_sum_contradiction` は作業用のスクリプトの扱いで、U19a と同じ。時間の合計は 426 秒（U19a は 418 秒。差は新しい 5 つ）。
- `scripts/rv32/coverage.py`（`--rom` の有無とも）：出力と `--json` が U19a と同じ。模型は CSR 命令を今も `PROFILE:Zicsr` として扱う（U19d で直す）。
- `cargo fmt --all --check`、`cargo clippy --release --workspace --all-targets -- -D warnings`：問題なし。

## U19c の完了

2026-12-07。`mintthresh` の書き込みの規則を検査器（Lean と Rust）に入れた。U19a の表（`csrWrite = [0x347]`）がすでに許していたので、信頼の根拠は変えていない。生成するモジュールの定理の文面と `lean::audit` が固定する文面も変えていない。コミットは `lean(rv32/U19c)`、`rust(rv32/U19c)`、`docs(rv32/U19c)`。

### 規則と補題

- `RV32/Check.lean`：U19b の `csrReadOnly` を `csrOk op rd src c := (!op.reads rd || decide (c ∈ csrRead)) && (!op.writes src || decide (c ∈ csrWrite))` に置き換えた。`InstrOk` の CSR の条件をそのまま判定するもので、受理する CSR 命令は `InstrOk` が許すものと一致する。効果は U19b と同じ `.write rd .any`。書いた値は記録しない（次のハボックで消え、読み戻せない）。
- `RV32/Sound/Rules.lean`：
  - `write_sound` の主張を、命令の後の状態が「レジスタを書いた状態の CSR の表を `cs` にしたもの」（`∃ v cs, exec i len s = some { (s.setReg rd v).setPc .. with csr := cs }`）とする形に広げた。CSR 以外の命令は `cs` が元の表で、構造体の η で `rfl` のまま通る。CSR の場合は、`op.writes src` で分け、書くときは `State.setReg_setPc_csr`（CSR を書いた後のレジスタの書き込みは、レジスタを書いた状態の CSR を変えたもの）で示す。
  - `Perm.Havoc.withCsr`：`P.Havoc s { s₁ with csr := cs } s'` から `P.Havoc s s₁ s'`。ハボックは `s₁` の `regs`、`pc`、`mem`、sp しか見ないので、3 つの欄をそのまま渡す。`succs_sound` の書き込みの場合（sp を書くものと書かないもの）は、これで今までの証明に戻す。ほかの場合は変えていない。

### Rust の写しと `--assume` の発見法

- `check.rs`：`csr_ok`（`csrOk` の写し）。`csr_refusal` は、表の外の読み出しと、`mintthresh` 以外への書き込みを拒否の理由として返す（`it writes CSR 0x305, which is not in csrWrite (mintthresh; ...)`）。
- 発見法は `csr_refusal` を使うので、`mintthresh` を書く callee を通す。`_multi_heap_lock` を `--assume vPortEnterCritical=... --assume xPortInIsrContext=...` で `proved_assuming` にした（CLI のテスト）。

### テスト

- `lean/TypedTests/RV32Csr.lean`：`csrw mintthresh, a0; ret` が通り、`check_sound` で `Meets`（公理は標準の 3 つ）。`csrw mtvec, a0` と `csrw pmpcfg0, a0` は `check = false`、命令 0 で `instr = false`。効果の例：`csrrw a5, 0x347, a5`、`csrwi 0x347, 7`、`csrrsi a0, 0x347, 8`、`csrrc a0, 0x347, a1` は `.write`、`mtvec`、`pmpcfg0`、`mcycle`、`mstatus` への書き込みは `.reject`。
- `tests/csr/mod.rs`：受理に `csr_mintthresh`（`csrrw a0, 0x347, a0`）、`csr_clear`（`csrw` の後に読み戻し）、`csr_threshi`（即値の形と、ビットを立てる、落とす）を足した（受理 6）。命令の拒否は 7（`csrrw mintthresh` を受理へ移した）。Rust と Lean が同じ判定をすることを `rv32_lean.rs` が確かめる。
- 実際の関数の拒否（`rv32_check.rs` の `a_real_csr_write_outside_the_write_table_is_refused`）：`rv_core_critical_regs_save`（`csrw mscratch, t0` で始まる）に、拒否される命令の後ごとに `join` を置いた `.ann`（18 個）で、最初の拒否が命令 0 の `[profile]`（`writes CSR 0x340, which is not in csrWrite`）になり、`mcause`、`mtval`、`mie`、`mip`、`mepc` の読み出しも `not in csrRead` で拒否される。
- `rv32::assume` の単体テスト：`csrrw a5, 0x347, a5` が通るようになった。
- CLI（`safe_prove_proves_functions_with_csr_instructions`）：U19b の集合、U19c の集合（下の 11 関数、1 回の Lean の実行）、`_multi_heap_lock` の `--assume` の 3 回。

### 証明した関数

対象の 10 関数をすべて `proved` にした。手元（macOS arm64）で、`--rom` をつけた 1 回の `safe prove` の閉じた集合（11 関数、呼び出し先の `xPortInIsrContext` を含む）で、全体 19.1 秒。

| 関数 | CSR 命令 | `.ann` の要点 |
| --- | --- | --- |
| `vPortEnterCritical` | `csrrw a5, 0x347, a5`（しきい値を上げ、古い値を退避） | 大域 `port_uxCriticalNesting`、`port_uxOldInterruptState`（`rw`）、`+0x28` の `join` |
| `xPortSetInterruptMaskFromISR` | `csrrw a0, 0x347, a0` | `out a0: int` |
| `vPortClearInterruptMaskFromISR` | `csrw 0x347, a0` | 引数なし |
| `__atomic_fetch_or_8` | 上の 2 つを呼ぶ | 借用 `p ↦ bytes[8] rw`、`4 ∣ p`、`stack 32` |
| `_multi_heap_lock` | `vPortEnterCritical` と `xPortInIsrContext` を呼ぶ | 大域 3 つ、`stack 16` |
| `esp_cache_sync_ops_enter_critical_section`、`periph_rcc_enter` | `vPortEnterCritical` への末尾呼び出し | 大域 2 つ（`rw`） |
| `periph_rcc_acquire_enter`、`periph_rcc_release_enter` | `vPortEnterCritical` を呼ぶ | `in gp: int(__global_pointer$)`、大域 `ref_counts`（`ro`）、`0 ≤ i ∧ i < 13`、`stack 32` |
| `esprv_intc_int_set_threshold`（ROM、`0x4001bdfc`） | `csrw 0x347, a0` | `stack 0` |

`--assume` で呼び出し先を仮定したもの：`_multi_heap_lock`（`vPortEnterCritical` と `xPortInIsrContext` を仮定、5.8 秒）、`__atomic_fetch_or_8`（`xPortSetInterruptMaskFromISR` と `vPortClearInterruptMaskFromISR` を仮定、4.0 秒）。どちらも `proved_assuming`。

### 設計からの違い

- 設計案は、表にない CSR に書く実際の関数として `call_start_cpu0`（`csrw mtvec`）と `esp_cpu_configure_region_protection`（PMP）が CSR の命令で拒否されることを確かめるとしていた。どちらも CSR の命令に届く前に別の理由で止まる。`call_start_cpu0` は、最初の `rv_utils_dbgr_is_attached` の呼び出しが閉じた集合の外で `[call]`（その後に ROM の `ets_delay_us` の呼び出しと `auipc gp` が `csrw mtvec` より前にある）。`esp_cpu_configure_region_protection` は、戻らない `software_reset` の呼び出しの後の詰め物（`+0x19c` の 0 の parcel）が復号できず `[points]` で、記録が作れない（最初の CSR 命令は PMP ではなく PMA の `csrwi 0xbc0, 0`）。代わりに `rv_core_critical_regs_save` で、実際のバイト列の CSR の書き込みが拒否されることを確かめた。

### 検査（手元、macOS arm64）

- `(cd lean && lake build)`：678 ジョブで成功。`grep -rnwE "sorry|admit|axiom|native_decide" lean scripts/rv32 --include='*.lean' --exclude-dir=.lake | wc -l` は 4 のまま。
- `cargo build --locked --release -p nocompiler-cli`：成功。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --locked --release -p nocompiler-typed -p nocompiler-rel`：すべて成功（`rv32_check` 79 件、`rv32_lean` 6 件）。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32`：39 件成功。全体で 333 秒（U19b の 136 秒より長いのは、手元のメモリが足りずスワップしていたため。CSR のテストだけを走らせると 37 秒）。
- 全 158 の `.ann`（新しい 10 個を含む）の `safe prove`（`--rom` つき、閉じた集合を広げる作業用のスクリプト）：155 が `proved`、`__udivdi3` と `__umoddi3` は予定どおり拒否、`nc_sum_contradiction` は作業用のスクリプトの扱いで、U19b と同じ。
- `scripts/rv32/coverage.py`（`--rom` の有無とも）：出力と `--json` が U19a と同じ（模型の CSR 命令の扱いは U19d で直す）。
- `cargo fmt --all --check`、`cargo clippy --release --workspace --all-targets -- -D warnings`：問題なし。

## U19d の完了

2026-12-07。模型（`scripts/rv32/coverage.py`）が CSR 命令の結果と CSR の表を追うようにした（質問 11 の (a)）。Lean、検査器、信頼の根拠は変えていない。コミットは `rust(rv32/U19d)`（`rv32_dump`）、`scripts(rv32/U19d)`、`docs(rv32/U19d)`（[`coverage.md`](coverage.md) の「U19 の後」とこの記録）。

### 変えたこと

- `crates/nocompiler-rv/examples/rv32_dump.rs`：CSR 命令を `I` 行（種類 `csr`）で出す。U19a の「設計案からの違い」で `X` 行に残したものを、ここで切り替えた。命令名は `csrrw`、`csrrs`、`csrrc` と即値の形、`rs1` の欄は源のレジスタか `uimm`、`imm` の欄は CSR の番号である。ファームウェアに 168、ROM に 38 ある（別名を除く）。`X` 行の差はちょうどこの 168 で、ほかの行は変わらない。
- `coverage.py`：
  - CSR 命令はデータフローの命令になった。読み出しは `rd` に新しい語を入れる。模型の種類は `TYF` で、`UNK` にしても全関数の判定が同じだった（測定、`--rom` の有無とも）。
  - 生きた経路の CSR 命令のうち、`csrRead` にない CSR を読むか `csrWrite` にない CSR に書くものを `CSR:<名前>` にした。表は `RV32/Step.lean` から読む。PMP と PMA の CSR はそれぞれ `CSR:pmp`、`CSR:pma` にまとめた。
  - 生きた後ろ向きの辺とその行き先の間に CSR を読む命令があれば `LOOP:counter`。`--assume` の発見法（U19b の「設計からの違い」）と同じ規則である。
  - 発見法の模型に、すべての CSR 命令が表に収まることと、ループの中に CSR の読み出しがないことを足した。
  - `CSR` を族の順序で `PROFILE` の次に置いた。`wfi`、`ebreak`、`mret`、`ecall`、`fence` は今までどおり `PROFILE:*` である。opcode `0x73` の `funct3 = 4` は命令でないので `PROFILE:other` にした（ファームウェアと ROM に 0）。
  - 「次に 1 つ足す」の表の Zicsr の行を、表の外の CSR、CSR を読むループ、`mcycle` の待ち（2 つの組）、`fence` と SYSTEM の残り、U18 と比べる全部の組に分けた。
  - 自己検査に、U19b と U19c で `proved` にした関数、`ets_delay_us` が `CSR:mcycle` と `LOOP:counter` を持つこと、`rv_core_critical_regs_save` が `CSR:mscratch` を持つことを足した。

### 結果

| 項目 | U19 の前（U19c の模型） | U19 の後 |
| --- | --- | --- |
| 受理されうる関数（`--rom` なし） | 223 | 233 |
| 受理されうる関数（`--rom`） | 231 | 243 |
| 自己検査 | 通る | 通る（`--rom` の有無とも） |

設計の推定（231 から 243）と一致した。増えた 12 は推奨案の 12 関数そのもので（`--rom` なしでは `esp_log_early_timestamp` と `esp_log_timestamp` を除く 10）、すべて `proved` である。減った関数はない。CSR と SYSTEM をすべて許す組は +8 で累計 251 になり、U18 の後の +20 と合う。`mcycle` の待ちの組は +6 で、設計の表の「`mcycle` の読み出しだけ」と同じ 6 関数である。

`ets_delay_us` 以外に `LOOP:counter` を持つ関数はない。ループの中で CSR を読む関数は、ファームウェアにも ROM にもほかにない（模型の数）。

逆アセンブルで確かめたもの：`ets_delay_us`（`CSR:mcycle`、`+0x16` の辺の `LOOP:counter`）、`esp_intr_enable_source`（`csrrci`/`csrrs` の `mstatus`）、`start`（`csrrc` の `mhcr`）。`rv_core_critical_regs_save` の `CSR:mscratch` は、U19c で検査器の拒否を測定したものと同じである。

模型が新しく見るようになった命令もある。`lock_release_generic` は分岐の行き先が CSR 命令で、前の模型はその後を到達しない点にしていた。今は `xQueueGiveFromISR` などの呼び出しが見え、阻害要因が増えた（前から `CALL:noreturn` で止まるので、数は変わらない）。貪欲な順序の累計が U18 の後の 506 から 501（`LOOP:counter` を加えたとき）に減ったのはこの 5 関数のためである（[`coverage.md`](coverage.md) の「U19 の後」）。

### 設計からの違い

- 設計案の U19d は `AGENTS.md` の対象の行（「命令：RV32IMC」）を人間の決定に合わせて直すとしていた。この単位では `AGENTS.md` を変えていない（作業の指示で変更が禁じられていたため）。直す内容は「命令：RV32IMC と Zicsr（読み出しは `csrRead` の 6 個、書き込みは `mintthresh` だけ）。A、Zifencei、`fence`、`ecall`、`ebreak`、`mret`、`wfi` は拒否する」である。
- `LOOP:counter` は、分岐が CSR の値を見るかを問わない。検査器はカウンタ以外の測度があるループを受理しうるので、この規則は検査器より厳しい。今は該当するのが `ets_delay_us` だけなので、数に差はない。

### 検査（手元、macOS arm64）

- `cargo build --locked --release -p nocompiler-rv --example rv32_dump`：成功。`cargo fmt --all --check`、`cargo clippy --locked --release -p nocompiler-rv --all-targets -- -D warnings`：問題なし。
- `python3 -I scripts/rv32/coverage.py --no-build`（`--rom` の有無とも）：自己検査が通る。`--rules lenient` と `--n1-branches eq` の食い違いは U18d と同じ 6 件と 12 件で、関数も同じ。
- `grep -rnwE "sorry|admit|axiom|native_decide" lean scripts/rv32 --include='*.lean' --exclude-dir=.lake | wc -l`：4 のまま。
- U19a の残り「`check-decode.py` の SYSTEM の群を CI の LLVM 18 で走らせること」：CI run `47731136289`（`58a4f4ab`、全ジョブ成功）の `core` で、SYSTEM の群 163,840 語が違い 0、LLVM 18 が名前で出した CSR 405 個がすべて番号に戻った。

## U19 のまとめ

2026-12-07。U19a〜U19d で、CSR 命令（Zicsr）を RV32 のモデルに入れ、表の CSR の読み出しと `mintthresh` の書き込みを検査器が受理するようにした。

### 証明した関数

| 単位 | 関数 | 結果 |
| --- | --- | --- |
| U19b | `panic_prepare_frame_from_ctx`、`esp_log_early_timestamp`（`--rom`）、`esp_log_timestamp`（`--rom`。閉じた集合の callee `xPortInIsrContext`、`xTaskGetTickCountFromISR` も新しく証明） | `proved` |
| U19c | `vPortEnterCritical`、`xPortSetInterruptMaskFromISR`、`vPortClearInterruptMaskFromISR`、`__atomic_fetch_or_8`、`_multi_heap_lock`、`esp_cache_sync_ops_enter_critical_section`、`periph_rcc_enter`、`periph_rcc_acquire_enter`、`periph_rcc_release_enter`、ROM の `esprv_intc_int_set_threshold` | `proved`。`_multi_heap_lock` と `__atomic_fetch_or_8` は `--assume` でも `proved_assuming` |

推奨案の対象 13 関数（ファームウェアの 12 と ROM の 1）をすべて `proved` にした。模型の候補は 231 から 243（`--rom`）、223 から 233（`--rom` なし）になった。どれも定理はメモリ安全性で、臨界区間の原子性や、閾値が上がったまま戻ることは述べない。

### 信頼の根拠の変更（U19a）

- `RV32/Isa.lean`：`CsrOp`、`CsrSrc`、`Instr.csr`、`CsrOp.reads`、`CsrOp.writes`。`decode` は opcode `0x73` の `funct3 ∈ {1,2,3,5,6,7}` を、CSR の番号 4096 個すべてについて復号する。`ecall`、`ebreak`、`mret`、`wfi`、`funct3 = 4`、MISC-MEM（`fence`、`fence.i`）は `none` のまま。
- `RV32/Machine.lean`：`State.csr`（既定値 `fun _ => 0`）、`State.setCsr`、`exec` の CSR の場合。
- `RV32/Step.lean`：`csrRead = [cycle, mhartid, mstatus, mtvec, mintthresh, mintstatus]`、`csrWrite = [mintthresh]`、`InstrOk` の CSR の場合（符号化で読むか書くかを決め、状態に依らない）。`Perm.Havoc`、`HwIoStep`、`HwEnvStep` は CSR を縛らないので、各ステップの後に CSR はすべて任意になる。`HwStep` は決定的なまま、適合性の定理の主張も変わらない。
- `docs/isa/trust.md`：節「CSR instructions」と仮定 CSR-1（関数は M モードで動き、表が許すアクセスは例外を起こさない）、CSR-2（`csrRead` の CSR の読み出しは副作用を持たない）、CSR-3（`mintthresh` を下げて入る割り込みは、ESP-IDF がハンドラを登録してから許可した線のものだけ）。CSR の意味は qemu で照合できず、読んで確かめただけである。復号は `check-decode.py` の SYSTEM の群で `llvm-mc` と照合した（手元の LLVM 23 と CI の LLVM 18 で違い 0）。

検査器の側（信頼の根拠の外）：`csrOk`、効果 `.write rd .any`、`write_sound` の CSR の場合、`Perm.Havoc.withCsr`（U19b、U19c）。`Perm.Agree` に `csr` の欄を足した（U19a）。`rv32::assume::screen` は表の CSR 命令を通し、ループの中の CSR の読み出しを拒否する。

### 残ること

- `ets_delay_us` と `mcycle`。ROM の `ets_delay_us` を呼ぶ 6 関数（`pvt_auto_dbias_init`、`pvt_func_enable`、`rtc_clk_8m_enable`、`rtc_clk_fast_src_set`、`rtc_dig_clk8m_enable`、`rtc_dig_clk8m_disable`）は、`mcycle` が読み出しの表になく（`CSR:mcycle`）、`mcycle` の差を待つループに測度がない（`LOOP:counter`）ので止まる。停止を示すには、U17 の質問 9（`ets_delay_us` を 1 回の遷移とする抽象的な契約）か選択肢 (c)（単調なカウンタ）が要り、どちらも大域の値の不変条件（`s_ticks_per_us` の上限。U15 の (h1) で大域は各ステップの後に任意）と、環境が進むという新しい種類の仮定（呼び出しの間に誰も `mcycle` を書かず、`mcountinhibit` もデバッグもカウンタを止めない）を先に決める必要がある（質問 6 の (a)）。
- `wfi`、`fence`、`ebreak`、`mret`、`ecall` は拒否のまま（質問 7、8、10）。許すと増えるのは `esp_cpu_wait_for_intr`（`wfi`）と `semihosting_call_noerrno`（`ebreak`）の 2 だが、どちらも停止を示せない（設計の要点 5）。`fence` は増分 0、`ecall` はファームウェアにない。
- 表の外の CSR（`CSR:*` を持つファームウェアの関数 18）。トラップ、起動、保護、デバッグの関数（`rv_core_critical_regs_save`、`rv_core_critical_regs_restore`、`_interrupt_handler`、`_panic_handler`、`call_start_cpu0`、`esp_cpu_configure_region_protection`、`esp_cpu_set_breakpoint`、`esp_clk_init`、`esp_restart_noos` など）は、`mepc`、`mtvec`、PMP、PMA、トリガ、`mcycle` に書き、別の阻害要因も持つ。表に足すと空虚さを招くもの（`mtvec`、PMP、MPRV）は対象外である。`mstatus` の MIE の書き込み（`esp_intr_{enable,disable}_source`、`xPortStartScheduler`）と `mhcr`（`start`、`end`、`spi_flash_{disable,enable}_interrupts_caches_and_other_cpu`）は、callee が止まるので今は増分 0 である。
- `vPortExitCritical` と、それを（直接か callee を通して）呼ぶ 15 関数。`vPortExitCritical` は大域 `port_uxCriticalNesting` が 0 なら `__assert_func` を呼ぶ。U19c で末尾呼び出し先が候補になり、残る阻害要因はこの assert だけになった。そのため「生きた経路の終わらない callee」の規則の増分は 15 から 31 になった（[`coverage.md`](coverage.md) の「U19 の後」）。n2 か n3、または大域の値の不変条件が要る。
- `AGENTS.md` の対象の行（U19d の「設計からの違い」）。
