# U14 の設計案：周辺レジスタ（メモリマップされた I/O）

2026-12-05 時点。対象はブランチ `feat/rv32-esp32c61` の `a483e244`。これは設計案で、コードは変更していない。RV32 の信頼の根拠（`RV32/Step.lean`、`RV32/Sem.lean` の `Sig.Pre`、`docs/isa/trust.md`）を変えるので、実装は人間の決定の後に始める（`AGENTS.md` の「解釈、範囲の拡大、破壊的変更は、選択肢と推奨案を示して人間の決定を待つ」）。

関数の数は、`scripts/rv32/coverage.py`（`a483e244`、`--no-build`、既定の `--rules strict` と `--n1-branches all`）の模型と、それを読み込んで周辺レジスタのアクセスを細かく分けたスクリプトで数えた。スクリプトはコミットしていない（方法は「計測の方法」に書く）。模型の数は上限であり、`.ann` を書いて `proved` になった数ではない。

## 目的

人間は、次に広げる規則として周辺レジスタを選んだ（`AGENTS.md` の 2026-12-04「Actions の無料枠切れ」の行の再開手順）。`coverage.py` は「周辺レジスタの模型」で受理されうる関数が 51 増えると見積もる（[`coverage.md`](coverage.md) の「U13 の後」）。

周辺レジスタは普通のメモリではない。読むたびに値が変わりうるし、読み書きが周辺回路の状態を変える。書き込みが DMA を始めたり、命令を取るフラッシュのキャッシュを変えたりもする。この文書は、それを RV32 のモデルにどう入れるかの選択肢を比べ、推奨案、作業単位、人間が決めることを示す。

## 現状

### モデルは周辺レジスタへのアクセスをどう扱うか

| 層 | 今の扱い | 場所 |
| --- | --- | --- |
| `Step`（証明が辿る遷移） | ロードとストアは `InstrOk` が `P.canRead` / `P.canWrite` を要求する。番地が `rd`、`wr`、`stk`（現在の sp 以上）のどれにもなければ後続がなく、実行は詰まり、`Meets` は偽になる | `RV32/Step.lean` の `InstrOk`、`Step.exec` |
| `HwStep`（機械） | 周辺レジスタを区別しない。ロードは `s.mem` を読み、ストアは `s.mem` に書く。決定的で、割り込みも周辺回路もない | `RV32/Step.lean` の `HwStep`、`RV32/Machine.lean` の `exec` |
| 検査器 | `loadOk` / `storeOk` が、番地が借用したバイト列に入ることを含意で示せなければ拒否する（`[load]`、`[store]`）。ロードした値は常に新しい未知の語（`writeTy S rd .any`） | `RV32/Check.lean` の `loadOk`、`storeOk`、`Fn.instr` |
| `trust.md` の環境の仮定 | 「No peripheral register is given as a capability: the model has ordinary memory only.」と書くだけで、道具は確かめない | `docs/isa/trust.md` の RV32 の節の末尾 |
| `--assume` の発見法 | `rv32::assume::screen` が、`lui` / `auipc` で `0x60000000..0x7fffffff` の定数を作る callee を拒否する（P5 を避けるため） | `crates/nocompiler-typed/src/rv32/assume.rs` の `PERIPHERAL` |
| 計測 | `coverage.py` の `PERIPH` は、同じ窓の定数を `lui` / `auipc` で作るか、その番地を基にロード・ストアする関数 | `scripts/rv32/coverage.py` の `PERIPH` |

AArch64 にも前例はない（`trust.md` の Known gaps：「AArch64: no exceptions, interrupts or MMIO」）。

### 塞がれていない抜け道：周辺レジスタを借用として渡す

周辺レジスタの番地を、借用したバイト列として `.ann` に書くと、今のツールは `proved` を出す。`esp_mspi_get_io` がフラッシュの表を `where t = 1107369612` で指したのと同じ書き方で、番地を EFUSE の窓に置く。

```text
#: fn efuse_hal_get_minor_chip_version [t]
#:   borrow t ↦ bytes[80] ro
#:   where  t = 1611352064          -- 0x600B4800、EFUSE0
#:   out    a0: int
#:   stack  0
```

```sh
target/release/nocompiler safe prove tests/rv32/fixtures/esp32c61.elf \
  --function efuse_hal_get_minor_chip_version --ann efuse_minor_borrow.ann
# efuse_hal_get_minor_chip_version: proved (theorem RV32Prove.fn_efuse_hal_get_minor_chip_version.proved;
#   axioms propext, Classical.choice, Quot.sound)
```

2026-12-05 に手元（macOS arm64）で実行した。`.ann` は作業用の一時ファイルで、コミットしていない。`Fn.satOk`、`Sig.Pre`、Rust の検査器のどれも、借用が周辺レジスタの窓に入ることを拒否しない。この `proved` は次の点で誤解を招く。

- 読み出しを、変わらないメモリとして扱う。同じレジスタを 2 回読むと、モデルでは必ず同じ値になる。実機ではそうとは限らない（`efuse_hal_blk_version` は `0x600B484C` を 2 回読む。「実際の関数」の節）。
- フレームの定理 `VerifiedImg.frame` は、`ro` の借用のバイトが呼び出しの間変わらないと述べる。周辺レジスタでは偽になりうる。
- `rw` で借用すれば、ストアは普通の書き込みとしてモデル化される。書き込みでビットが消えるレジスタ（write-1-to-clear）や、書き込みで DMA が始まるレジスタの効果は、モデルに出ない。

既存の `tests/rv32/fixtures/*.ann` に、借用を `0x60000000` 以上へ置くものはない（10 桁の数を検索して確かめた）。どの選択肢を採っても、この抜け道を塞ぐかどうかを決める必要がある（質問 4）。

### 計測の方法

`coverage.py` をモジュールとして読み込み、`build` の後に `PERIPH` を持つ関数ごとに `analyse` をやり直した。データフローの結果から、窓の中の定数を基底とするロードとストア（種類、幅、番地）を取り出し、番地をブロックの名前に引いた。ブロックの名前は ESP-IDF の `reg_base.h`（次節）による。選択肢ごとに、`PERIPH` を「その選択肢でも拒否される関数」だけに残して `closure` を計算し直した。callee を通して増える関数も数える。スクリプトは作業用のディレクトリにあり、コミットしていない。

### 実際の関数（計測）

| 項目 | 関数の数 |
| --- | --- |
| `PERIPH` を持つ | 124 |
| うち、窓の番地へのロードかストアを模型が追える | 100（ロードあり 92、ストアあり 72） |
| うち、窓の定数を作るがアクセスを追えない | 24 |
| `PERIPH` だけが自分の阻害要因 | 54 |
| `PERIPH` を外すと受理されうる（callee を含む） | 51 |

51 の内訳は次のとおりである。

| 内訳 | 数 | 関数 |
| --- | --- | --- |
| 周辺レジスタに触れない（模型の誤り） | 3 | `spi_flash_hal_supports_direct_read`、`spi_flash_hal_supports_direct_write`（引数の構造体から読んだポインタを `0x60003000` と比べるだけ）、`strcmp`（`lui` が作る `0x7f7f8000` はマスクで、番地ではない） |
| 終わらない callee への経路が、周辺レジスタから読んだ値で決まる | 6 | `rtc_clk_xtal_freq_get`、`mmu_hal_pages_to_bytes`、`regi2c_enable_block`、`rtc_clk_cpu_freq_get_config` と、それを呼ぶ `esp_clk_xtal_freq`、`rtc_clk_cpu_freq_mhz_to_config` |
| 残り | 42 | 下の表 |

`spi_flash_hal_supports_direct_write` は、`borrow p ↦ bytes[8] ro`、`where 4 ∣ p` の `.ann` で、今のツールのまま `proved` になった（2026-12-05、手元）。模型が `lui` だけで `PERIPH` を付けたためである。窓を `0x7fffffff` まで取るので、`strcmp` のマスクも拾う。TRM の窓は `0x600CFFFF` で終わる（次節）。

2 つ目の 6 関数は、たとえば `rtc_clk_xtal_freq_get` が `0x600960E8`（PCR）を読み、値が 40 でなければ `__assert_func` を呼ぶ。読んだ値はどの選択肢でも新しい未知の語なので、入口の事実でこの経路を到達不能にはできない（U11 の死んだ点の規則が使えない）。模型の `dead_points` は値の出所を見ないので、死にうると数えた。これらは終わらない callee の (n2) が要る（質問 7）。

残る 42 関数のうち、少なくとも `spi_flash_encryption_hal_done` は状態ビットが変わるまで回るループ（`beq a5, a3` で同じ `lw` に戻る）を持つ。RV32 の `Meets` は停止を主張するので、読むたびに任意の値を返すモデルでは証明できない。ループを持つと模型が数えたのは 7 関数で、確かめたのは 5 つ（ポーリングは 1 つ）である。42 は上限である。

選択肢ごとの増分（上の 3 関数を今も受理されるものとして基準に入れ、6 関数を拒否として数えた）：

| 選択肢 | 増分（上限） |
| --- | --- |
| 窓の中のロードとストアをすべて認める | 42 |
| ロードだけ（ストアは拒否） | 24 |
| ストアのうち、命令の取得と DMA に関わるブロック（MSPI0、MSPI1、CACHE、AHB_DMA、SPI2）を拒否 | 33 |
| さらに権限、割り込み、ウォッチドッグ、監視のブロック（TEE、HP_APM、CPU_APM、LP_TEE、LP_APM、INTMTX、INTPRI、LP_WDT、BUS_MONITOR、MEM_MONITOR）へのストアも拒否 | 32 |
| 4 バイトの語のアクセス（`lw`、`sw`）だけ | 42（失うものなし） |
| 番地が定数（添字なし）のアクセスだけ | 42（失うものなし） |

124 関数の窓へのアクセスで模型が追えたものは、すべて `lw` と `sw` だった。添字を付けたアクセスは 1 関数だけで、増える 42 関数には入らない。窓にアクセスする 100 関数のうち 81 は、1 つのブロックの中だけを読み書きする。

ブロック別に、窓にアクセスする 100 関数のうち触れる数と書く数：

| ブロック | 触れる | 書く | ブロック | 触れる | 書く |
| --- | --- | --- | --- | --- | --- |
| PCR | 24 | 16 | MSPI1 | 6 | 6 |
| MSPI0 | 15 | 13 | BUS_MONITOR | 5 | 1 |
| EFUSE0 | 10 | 0 | PVT | 4 | 4 |
| PMU | 10 | 8 | LP_ANA、HP_SYSTEM、TIMG0 | 各 3 | 各 3 |
| CPU_APM | 9 | 9 | INTPRI | 3 | 2 |
| LP_AON | 9 | 6 | ほか 9 ブロック | 各 1 | 各 1 |
| CACHE | 7 | 4 | | | |
| LP_CLKRST | 7 | 6 | | | |

HAL の関数の多くは、周辺レジスタの構造体へのポインタを引数か構造体のフィールドで受け取る。模型はそれを引数のポインタ（`arg_const`）か読み出したポインタ（`MEM:loaded-ptr`）として数え、`PERIPH` には数えない。124 は下限である（`coverage.md` の「分からないこと」）。

## ハードウェアの事実

| 事実 | 出典 | 確かめた範囲 |
| --- | --- | --- |
| 周辺レジスタの窓は `0x60000000` から `0x600CFFFF` まで。SRAM（`0x40800000`〜）、外部メモリの写像（`0x42000000`〜`0x43FFFFFF`）、ROM（`0x40000000`〜）とは番地が重ならない | ESP32-C61 TRM v1.0 表 5.3-1（[`phase0.md`](phase0.md) の「アドレス空間」） | Phase 0 で表を読んだ |
| ブロックの基底番地（下の表） | ESP-IDF v6.1.1 `components/soc/esp32c61/register/soc/reg_base.h`（2026-12-05 に `raw.githubusercontent.com` から `curl` で取得） | ファイルの `DR_REG_*_BASE` を抜き出し、下の表と照合した。ELF の絶対シンボルとも、両方にある 29 ブロックで一致する |
| フィクスチャの ELF は 29 個のブロックの基底を絶対シンボル（`llvm-nm` の型 `A`）として持つ。`reg_base.h` と番地が一致する（名前は `SPIMEM0` = MSPI0、`TIMERG0` = TIMG0、`ADC` = SARADC、`GPSPI2` = SPI2）。`MODEM_SYSCON`（`0x600A9C00`）と `MODEM_LPCON`（`0x600AF000`）は `reg_base.h` にない | `llvm-nm -n tests/rv32/fixtures/esp32c61.elf` | 実行した。シンボルを定義するリンカスクリプトのファイル名は確かめていない |
| CPU 内の CLINT は `0x20000000`（窓の外） | `reg_base.h` の `DR_REG_CLINT_M_BASE` | ファイルを読んだ。この設計では扱わない |
| 読むたびに値が変わるレジスタがある（カウンタ、状態ビット） | 一般的な性質。`rtc_time_get` は LP_TIMER の `+0x10` にビットを立ててから `+0x14` と `+0x18` を読む（更新の合図とその後の読み出しに見える） | コードからの推定。TRM のレジスタの記述は読んでいない |
| 読み出しに副作用があるレジスタがある（FIFO の取り出し、読むと消えるビット） | 一般的な性質 | ESP32-C61 のどのレジスタがそうかは読んでいない |
| 書き込みに特別な意味があるレジスタがある（1 を書いて消す、書くと動作が始まる） | 一般的な性質。`esp_cache_err_clear_active_err` は CACHE の `+0x16C` に 31 を書く（関数名から割り込みを消すレジスタと推定） | TRM のアクセス種別は読んでいない |
| 書き込みで DMA が始まりうるブロック：AHB_DMA（`0x60080000`、汎用 DMA）、SPI2（`0x60081000`、DMA を使う SPI）。DMA は SRAM に書く | `reg_base.h` の名前と一般的な性質 | SHA、ECC、ECDSA などが DMA を使うかは確かめていない |
| CACHE（`0x600C8000`）と MSPI0（`0x60002000`。MMU の設定を含む。`mmu_hal_pages_to_bytes` は `+0x384` を読む）、MSPI1 は、フラッシュから命令を取る経路（XIP）を制御する。書き込みは、フラッシュの番地で取れる命令を変えうる | ESP-IDF の関数名（`cache_*`、`mmu_hal_*`、`spi_flash_*`）からの推定 | TRM の章は読んでいない |
| TEE、HP_APM、CPU_APM、LP_TEE、LP_APM はアクセス権を制御する。書き込みは、後のアクセスを例外にしうる | `reg_base.h` の名前からの推定。`apm_hal_enable_ctrl_filter_all` がこれらに書く | 確かめていない |
| INTMTX、INTPRI は割り込みの経路と優先度を制御する。書き込みで割り込みが起こりうる | `reg_base.h` の名前からの推定 | 確かめていない |
| LP_WDT、PMU、LP_AON への書き込みで、チップのリセットやスリープが起こりうる | 一般的な性質と名前からの推定 | どのレジスタかは確かめていない |
| ブロックの間の空き番地へのアクセスがバスエラーになるか、0 を返すか | — | 分からない |
| 周辺レジスタが 1 バイトや 2 バイトのアクセスを受け付けるか | — | 分からない。この ELF の窓へのアクセスで模型が追えたものは、すべて 4 バイト |
| ESP-IDF のアプリケーションが動く特権モードで、APM が既定で窓のアクセスを妨げないか | — | 分からない |
| 窓の中のブロックが別の番地にも見える（別名）か | — | 分からない。TRM の表 5.3-1 は窓を 1 つだけ挙げる |

`reg_base.h` の基底番地（窓の中、番地順）：

| 番地 | ブロック | 番地 | ブロック | 番地 | ブロック |
| --- | --- | --- | --- | --- | --- |
| `0x60000000` | UART0 | `0x60080000` | AHB_DMA | `0x600B0000` | PMU |
| `0x60001000` | UART1 | `0x60081000` | SPI2 | `0x600B0400` | LP_CLKRST |
| `0x60002000` | MSPI0 | `0x60089000` | SHA | `0x600B0C00` | LP_TIMER |
| `0x60003000` | MSPI1 | `0x6008B000` | ECC_MULT | `0x600B1000` | LP_AON |
| `0x60004000` | I2C | `0x6008E000` | ECDSA | `0x600B1C00` | LP_WDT |
| `0x60006000` | UART2 | `0x60090000` | IO_MUX | `0x600B2800` | LPPERI |
| `0x60007000` | LEDC | `0x60091000` | GPIO | `0x600B2C00` | LP_ANA |
| `0x60008000` | TIMG0 | `0x60091E00` | GPIO_EXT | `0x600B3400` | LP_TEE |
| `0x60009000` | TIMG1 | `0x60092000` | MEM_MONITOR | `0x600B3800` | LP_APM |
| `0x6000A000` | SYSTIMER | `0x60093000` | PAU | `0x600B4000` | LP_IO_MUX |
| `0x6000C000` | I2S | `0x60095000` | HP_SYSTEM | `0x600B4400` | LP_GPIO |
| `0x6000E000` | SARADC | `0x60096000` | PCR | `0x600B4800` | EFUSE0 |
| `0x6000F000` | USB_SERIAL_JTAG | `0x60098000` | TEE | `0x600B4C00` | OTP_DEBUG |
| `0x60010000` | INTMTX | `0x60099000` | HP_APM | `0x600C0000` | TRACE |
| `0x60013000` | SOC_ETM | `0x6009A000` | CPU_APM | `0x600C2000` | BUS_MONITOR |
| `0x60016000` | HINF | | | `0x600C5000` | INTPRI |
| `0x60017000` | SLC | | | `0x600C8000` | CACHE |
| `0x60018000` | HOST | | | | |
| `0x60019000` | PVT | | | | |

## 値の変化を `Step` にどう入れるか

どの選択肢でも、周辺レジスタの読み出しは「読むたびに任意の値」でなければならない。定理の主張がそれを言わなければ、検査器が値の安定に頼っていなくても、信頼する文面（`Meets` とフレーム）が実機について偽になる。入れ方は 2 つある。

### (h) U8-5 のハボックを広げる（推奨）

`Perm` に周辺レジスタの領域を足し、`Perm.Havoc` が、各ステップの後にその領域のバイトをすべて任意の値にしてよいとする。U8-5 と U8-6 が、sp をまたいだスタックのバイトに対してしたことと同じ形である。

```lean
structure Perm where
  rd : List Region
  wr : List Region
  stk : Region
  ioR : List Region   -- 読める周辺レジスタ
  ioW : List Region   -- 書ける周辺レジスタ（ioR に含まれる）

def Perm.ioMem (P : Perm) (x : Word) : Prop := ∃ r ∈ P.ioR, r.mem x

def InstrOk (P : Perm) : Instr → State → Prop
  | .load op _ rs1 off, s => P.canRead (s.reg Reg.sp) (ea s rs1 off) op.width ∨
      (op.width = 4 ∧ P.ioCovers P.ioR (ea s rs1 off) 4)
  | .store op rs1 _ off, s => P.canWrite (s.reg Reg.sp) (ea s rs1 off) op.width ∨
      (op.width = 4 ∧ P.ioCovers P.ioW (ea s rs1 off) 4)
  | _, _ => True

structure Perm.Havoc (P : Perm) (s s₁ s' : State) : Prop where
  regs : s'.regs = s₁.regs
  pc : s'.pc = s₁.pc
  mem : ∀ x, ¬ P.lost .. x → ¬ P.gained .. x → ¬ P.ioMem x → s'.mem x = s₁.mem x

def Perm.writable (P : Perm) (x : Word) : Prop := (∃ r ∈ P.wr, r.mem x) ∨ P.stk.mem x ∨ P.ioMem x
```

（形は案で、名前は実装時に決める。`op.width = 4` は質問 5 の推奨。）

- 読み出し：周辺レジスタのバイトは、直前のステップのハボックで任意の値になっている。入口の状態のそのバイトも、`Sig.Pre` が何も言わない（借用は窓と交わらない、質問 4）ので任意である。したがって、どの読み出しも任意の語を返す。同じレジスタを 2 回読めば、別々の任意の値になる。
- 書き込み：`exec` はバイトを書くが、次のハボックで消える。書いた値は残らない。1 を書いて消すレジスタや、書くと動作が始まるレジスタも、この意味で覆われる（周辺回路の内部状態は、窓のバイトの任意の変化として現れる）。
- `RV32/Machine.lean` の `exec` と `HwStep` は変わらない。`HwStep` は決定的なままで、`HwStep.toStep` は今と同じく「ハボックしない」選択で成り立つ。`Step.toHw` も主張は変わらない（`∃ s₁, HwStep s s₁ ∧ P.Havoc s s₁ s'`）。
- フレーム：`Step.frame` は「`P.writable` でないバイトは変わらない」である。ハボックするバイトを `writable` に入れないと、この定理が壊れる。そこで `writable` に `ioMem` を入れる（ストアを許さない読み出し専用のレジスタも、値が変わるので入れる）。フレームの定理は「周辺レジスタは変わりうる」と述べることになり、実機に忠実になる。
- `Protected`：`writable` が窓を含むので、`Protected` はコードのセグメントが窓と交わらないことも要求する。定数の比較で、`decide` で決まる。フラッシュ（`0x420...`）と IRAM（`0x408...`）のコードは交わらない。
- 健全性：不変条件 `Holds`（`RV32/Sound/Basic.lean`）がメモリに触れるのはスタックのスロットだけである（`slots`）。スタック領域が窓と交わらなければ（質問 4）、ハボックはスロットに届かない。今の `Holds.havoc` に、その場合分けを 1 つ足すことになる見込み（推定。証明は書いていない）。周辺レジスタのロードの結果は `.any` で、どの値でも型が成り立つ。

### (o) ロードの遷移で任意の値を返す

`Step` に周辺レジスタのロードの構成子を足し、`rd` に任意の語を入れる。ストアはメモリを変えない構成子にする。

- `Machine.lean` の `exec` は変えずに済むが、`HwStep` のストアは `s.mem` に書き、`Step` のストアは書かないので、2 つの状態が一致しない。`HwStep.toStep` を「窓の外で一致する」という模倣の関係に作り直す必要があり、`Adequacy.lean` の定理がすべてそれを運ぶ。
- 代わりに `HwStep` に外からの値（オラクル）を持たせると、`State` か `exec` が変わる。信頼の根拠の `Machine.lean` に及ぶ。

| | (h) ハボック | (o) ロードの遷移 |
| --- | --- | --- |
| `Step.lean` | `Perm` に 2 つの欄、`InstrOk`、`Havoc`、`writable` | `Step` に構成子 2 つ、`Perm` に欄 |
| `Machine.lean` | 変えない | 変えない（オラクルなら変える） |
| `HwStep` | 変えない。決定的 | 変えない（オラクルなら変える） |
| `Adequacy.lean` | `HwStep.toStep`、`Step.toHw` の主張は変わらない | 模倣の関係を通して書き直す |
| 前例 | U8-5、U8-6 | なし |

### 機械の上での主張（Adequacy）

`HwStep` には周辺回路がないので、`Exec.hw_safe` などの定理は、窓のバイトが変わらない機械の実行について述べる。実機の実行は、命令の間に窓のバイトが変わる。(h) では、それが `Step` の実行に含まれる。これを機械の言葉で述べるには、`HwStep` の後に窓のバイトを任意に変える遷移 `HwIoStep` を定義し（信頼の根拠に入る定義が 1 つ増える）、`Exec.hw_safe` と同じ形の定理を `HwIoStep` について証明する。証明は `Step.toHw` と同じ考えで、`HwIoStep` の 1 歩が `Step` の 1 歩になる（ハボックが窓の変化を含む）ことから出る見込み。割り込みについては今、`HwStep` に入れず `trust.md` の文章で扱っている。どちらにするかは質問 8。

## 選択肢

### (0) 今のまま：周辺レジスタを借用として書く

上の「抜け道」の節のとおり、今のツールで `proved` が出る。信頼の根拠を変えないが、主張が実機について偽になりうる（読み出しの安定、フレーム、書き込みの効果）。採らない。

### (a) 大域の窓（推奨の土台）

`Spec.perm` が、どの関数にも同じ定数の領域を与える。

| 項目 | 内容 |
| --- | --- |
| `Perm` / `Step` | 上の (h)。`ioR` と `ioW` は `Step.lean` に定義する定数（`ioR = [⟨0x60000000, 0xD0000⟩]`）。`ioW` は `ioR` から書き込みを拒むブロックを除いたもの（質問 3） |
| `Spec` / `Sem` | `Spec.perm` が `ioR`、`ioW` を入れる。`Sig.Pre` に「借用の範囲とスタック領域が窓と交わらない」を足す（質問 4）。`Meets` の引数は変わらない |
| 定理が言うこと | 今の `Meets` に加えて「周辺レジスタの窓の中の語だけを読み、書いてよいブロックの語だけに書く。周辺レジスタの値は読むたびに任意」 |
| `.ann` | 変わらない。周辺レジスタの範囲を書く行はない |
| 検査器の規則 | `ioLoadOk`：番地 `e` が `0x60000000 ≤ e ∧ e + 4 ≤ 0x600D0000` と `4 ∣ e` を含意で示せ、幅が 4。結果は `.any`。`ioStoreOk`：番地が `ioW` のどれかの範囲に入り、幅が 4。何も記録しない（スロットは窓と交わらないので消さなくてよい） |
| 呼び出し | `Perm.Nest` に `ioR`、`ioW` の包含が要るが、同じ定数なので自明。周辺レジスタに触れる callee も今の呼び出し規則で通る（能力ではないので `calleeSigOk` に引っかからない） |
| `pre_sat` | `Fn.satOk` に、借用の範囲、スタック領域、コードのセグメントが窓と交わらないことの検査を足す。証拠の探索（`witness.rs`）は sp と借用を窓の外に選ぶ |
| 増分 | 42（質問 3 の推奨で 32） |

`trust.md` に足す仮定（名前は案）：

- IO-1（記憶への効果）：関数が周辺レジスタに対して行うアクセスは、呼び出しの間、窓の外のメモリを変えない。DMA を始めず、命令を取る経路（キャッシュ、MMU、フラッシュの制御器）を変えず、関数が権限を持つメモリを変えない。書き込みを拒むブロック（質問 3）は、この仮定が成り立たないと分かっているものを定理から除くためにある。残りのブロックについては仮定である。
- IO-2（故障しない）：定理が許す窓へのアクセスは、バスエラーや例外を起こさない（番地が実装されている、APM が許す、4 バイトのアクセスを受け付ける）。今の「Every address of a capability is RAM the hart may access」の周辺レジスタ版である。
- IO-3（止まらない）：関数の書き込みは、呼び出しの間、チップをリセットせず、CPU を止めず、スリープさせない。`Meets` は戻ることを主張するので、これが破れると実機で戻らない実行がある。
- 割り込み：書き込みが起こした割り込みは、今の割り込みの仮定（ハンドラは現在の sp より下と、関数が権限を持たないメモリにだけ書き、レジスタを戻す）で覆う。ハンドラが周辺レジスタに書くことは、ハボックで覆われる。
- 今の「No peripheral register is given as a capability」は、`Sig.Pre` の条件になり（質問 4 の推奨）、仮定から外れる。

危険：定理は、ある関数がどのブロックに触れるかを言わない。IO-1〜IO-3 が成り立つかは、関数のコードか Rust の出力（信頼の外）を見て判断することになる。書き込みを拒むブロックの表を信頼の根拠に入れれば、少なくともその表の外には書かないことが定理になる。

### (b) 関数ごとに宣言した範囲

`.ann` に関数が触れる周辺レジスタの範囲を書き（たとえば `#:   io ro 0x600B4800 0x400`）、定理がその範囲を名指す。

| 項目 | 内容 |
| --- | --- |
| `Perm` / `Step` | (h) と同じ欄。値は関数ごと |
| `Spec` / `Sem` | 署名 `Typed.Sig`（`lean/NoCompiler/Typed/Lang.lean`）は RV64 と AArch64 と共有で、U7 の決定は共有の Typed を変えないとした。範囲は RV32 の `Fn` の欄として持ち、`Sig.spec σ T io`、`Meets code D entry T σ io` のように引数を足す。`Spec` か `Pre` に「宣言した範囲は窓の中」を入れる |
| 定理が言うこと | 「宣言した範囲の語だけを読み書きする」。範囲は生成するモジュールの文面に出る |
| `.ann` | `io` の行が増える。呼び出し元は、callee の範囲を含む範囲を宣言する |
| 検査器の規則 | (a) と同じ形で、範囲が関数の宣言 |
| 呼び出し | `Perm.Nest` に「callee の範囲 ⊆ 呼び出し元の範囲」。呼び出し規則で検査する。`--assume` の `assumed` の各項目に範囲が入る |
| `pre_sat` | (a) と同じ検査を、宣言した範囲について行う |
| 増分 | (a) と同じ（範囲を宣言すれば失うものはない） |

仮定は (a) と同じだが、IO-1〜IO-3 を範囲ごとに判断できる。たとえば EFUSE0 を読むだけの関数なら、IO-1 と IO-3 は「EFUSE の読み出しは DMA もリセットも起こさない」という小さな主張になる。

費用：`Meets` の形が変わるので、生成するモジュールの文面と `lean::audit` が固定した文面がすべて変わる。`.ann` の構文、Rust の読み込み、呼び出しの包含の規則、`assumed` の形が増える。範囲を後から (a) から (b) に変えると、文面の変更が 2 回になる。

### (c) より狭い選択肢

| 案 | 変更 | 増分 | 仮定への効果 |
| --- | --- | --- | --- |
| (c1) 読み出しだけ | (a) か (b) で `ioW = []` | 24 | 書き込みがないので IO-3 はほぼ不要。IO-1 は「読み出しは DMA も命令の経路の変化も起こさない」に縮む。読み出しの副作用（FIFO の取り出しなど）は窓の中の変化として覆われる |
| (c2) 書き込みを拒むブロックの表 | `ioW` からブロックを除く（質問 3） | 33 または 32 | 除いたブロックについて IO-1 と IO-3 が不要になる |
| (c3) 番地が定数のアクセスだけ | 検査器が、番地の式が定数であることも要求する | 42（失わない） | 変わらない。引数で周辺レジスタの構造体を受け取る HAL の関数（下記）を閉め出すだけで、得るものがない |
| (c4) 4 バイトのアクセスだけ | `InstrOk` で幅 4 を要求する | 42（失わない） | IO-2 のうちアクセス幅の不明点を定理から除く |

### (d) モデル化しない

今の拒否を続ける。増分は 0 である。この場合も、抜け道（質問 4）は塞ぐのがよい。

### 共通の論点

- 読み出した値の型：今の `loadOk` と同じく `.any`（新しい未知の語）にする。ポインタにはしない。その値を基底にしたアクセスは、範囲を示せないので拒否される（`MEM:unknown-base` と同じ扱い）。値を比べてから使う範囲の検査は、U13 の比較の事実がそのまま使える。
- 終わらない callee：読んだ値で `__assert_func` への経路が決まる関数（6 関数）は、どの選択肢でも、入口の事実でその経路を消せない。(n2)（「戻るか、宣言した終わらない関数を呼ぶ」を `Done` にする）が要る。
- ポーリングのループ：状態ビットが変わるまで回るループは、読むたびに任意の値というモデルでは停止を示せない。部分的な意味（(n3)）か、「ハードウェアはいずれビットを立てる」という新しい仮定が要る。U14 の範囲の外とする。
- 周辺レジスタの構造体を引数で受け取る HAL の関数：検査器の規則は「番地が窓（か宣言した範囲）に入ることを含意で示す」なので、借用ではなく入口の制約で扱える。たとえば `where 0x60000000 ≤ p ∧ p + 0x1000 ≤ 0x600D0000 ∧ 4 ∣ p` とする。呼び出し元は定数（`0x60000000` など）を渡し、呼び出し規則が入口の制約を確かめる。ただし ESP-IDF の HAL の多くは、そのポインタを構造体のフィールドから読む（`host->spi`）。これは読み出したポインタ（[`phase4-design.md`](phase4-design.md) の質問 8、`MEM:loaded-ptr`）が先に要る。何関数がこの形かは数えていない。
- U8 のスタックと割り込み：窓はスタック領域と交わらない（`Sig.Pre`）。`spOk`、`lost`、`gained` は変わらない。割り込みの仮定は、ハンドラが周辺レジスタに書いてよいことを除いて変わらない。
- `pre_sat`：証拠は、借用、スタック領域、コードのセグメントがすべて窓の外にあることを示す。`.ann` が借用を窓の中に固定すると、前提が満たせず `REJECTED [sig]` になる。これが抜け道を塞ぐ仕組みである。
- 閉じた集合と `--assume`（P5）：(a) では callee の権限の周辺レジスタは呼び出し元と同じなので、閉じた集合は今の規則で通る。`--assume` で仮定する callee が周辺レジスタに触れても、`hA` はもはやモデルの都合で偽にならない（P5 の解消）。ただし `rv32::assume::screen` は `lui` / `auipc` が窓の定数を作る callee を拒否し続けるので、発見法も変える必要がある（ロードは許し、書き込みを拒むブロックへの定数は拒否する、など）。発見法を変えなければ、P5 は定理の側でだけ解けて、ツールの挙動は変わらない。
- 窓の幅：`assume::screen` と `coverage.py` は `0x60000000..0x7fffffff` を窓とする。TRM の窓は `0x600CFFFF` で終わる。広い窓は `strcmp` のマスク `0x7f7f8000` を周辺レジスタと誤る。モデルの定数は TRM の窓にし、発見法と計測もそれに合わせるのがよい（質問 6）。

## 推奨

(a) の大域の窓を、(h) のハボックで入れる。次を組み合わせる。

1. 読み出しは窓 `0x60000000..0x600CFFFF` 全体の 4 バイトの語。
2. 書き込みは、窓から命令の取得、DMA、権限、割り込み、ウォッチドッグ、監視のブロック（MSPI0、MSPI1、CACHE、AHB_DMA、SPI2、TEE、HP_APM、CPU_APM、LP_TEE、LP_APM、INTMTX、INTPRI、LP_WDT、BUS_MONITOR、MEM_MONITOR）を除いた範囲の 4 バイトの語。表は `Step.lean` の定数にし、定理がそれを述べる。
3. `Sig.Pre` に「借用の範囲とスタック領域が窓と交わらない」を足し、抜け道を塞ぐ。
4. 機械の上の主張として `HwIoStep` と、それについての `Exec.hw_safe` などの定理を足す。
5. Rust は、関数が触れたブロックの一覧を出力と台帳に出す（信頼の外）。

理由：

- (h) は U8-5 と U8-6 の形をそのまま使い、`Machine.lean`、`exec`、`HwStep` を変えない。`HwStep.toStep` と `Step.toHw` の主張も変わらない。
- (a) は `Meets` の形、`.ann` の構文、呼び出しの規則を変えない。(b) の利点（定理が関数ごとのブロックを名指す）の多くは、書き込みを拒むブロックの表を信頼の根拠に入れることで、大域の主張として得られる。読み出しは 4 バイトで、IO-1 と IO-3 に関わりにくい。
- 書き込みの表は、増分を 42 から 32 に減らすだけで、仮定 IO-1 と IO-3 のうち成り立たないと分かっているものを定理から除く。広い表は狭い表（MSPI0/MSPI1/CACHE/AHB_DMA/SPI2 だけ、33）より 1 関数（`apm_hal_enable_ctrl_filter_all`）しか失わない。
- 4 バイトに限っても、定数の番地に限っても、この ELF では何も失わない。幅は IO-2 の不明点を減らすので入れる。定数の番地は HAL の関数を閉め出すだけなので入れない。
- 抜け道の封鎖は、(h) の健全性にも要る（スタックのスロットが窓と交わらないこと）。どの選択肢でも `Sig.Pre` の変更は避けられない。

(b) は、関数ごとの名指しが要るとなったときに、RV32 の `Fn` の欄として後から足せる。そのときは `Meets` の文面が変わる。

## 作業単位

各単位の終わりに検査がある。CI は人間に確認して PR で走らせる（`AGENTS.md` の CI の節）。以下は、質問 1〜5 と 8 に推奨の答えを選んだときの単位である。質問 8 が (b) なら、U14a から `HwIoStep` とその定理を除き、`trust.md` の文章に置き換える。質問 3 が (iv) なら U14c はない。

### U14a：信頼の根拠（検査器は変えない）

- `RV32/Step.lean`：`Perm.ioR`、`ioW`、`ioMem`、`InstrOk`、`Havoc`、`writable` と窓の定数。`HwIoStep` の定義。
- `RV32/Spec.lean`：`Spec.perm` が窓の定数を入れる。
- `RV32/Sem.lean`：`Sig.Pre` に窓との離れ。
- `RV32/Adequacy.lean`、`RV32/Frame.lean`、`RV32/Call.lean`（`Perm.Nest`）、`RV32/Sound/`（`Holds.havoc`、`Sat`）：証明の追従。`Fn.satOk` と `witness.rs` に窓の検査。
- `docs/isa/trust.md`：IO-1〜IO-3、「No peripheral register is given as a capability」を条件に移したこと。
- 検査：
  - `lake build` と、既存の `safe prove` の関数がすべて `proved` のまま（`crates/nocompiler-cli/tests/rv32.rs`）。
  - `lean/TypedTests/` に、手書きの parcel 列で「同じ番地を 2 回読み、値が違えば範囲外を読む」関数が `Meets` を満たさないことの証明（変わらないメモリのモデルなら満たす。`Relower.relower_not_meets` と同じ作り）。
  - 「抜け道」の節の `.ann` が `REJECTED [sig] the precondition has no satisfying assignment found` になる Rust のテスト。

### U14b：読み出しの規則

- `RV32/Check.lean` の `ioLoadOk`、`RV32/Sound/Load.lean` の場合分け、Rust の写し（`crates/nocompiler-typed/src/rv32/check.rs`）、[`docs/typed/cli.md`](../typed/cli.md)。
- 対象の関数（`.ann` を `tests/rv32/fixtures/` に置き、`safe prove` で `proved`）：
  - `esp_hw_stack_guard_get_pc`（`0x420017E8`、8 バイト）：`lui a5, 0x600C2` / `lw a0, 64(a5)` / `ret`。BUS_MONITOR の `0x600C2040` を読む。
  - `efuse_hal_get_minor_chip_version`（`0x40800718`、14 バイト）：`lui` / `addi` で `0x600B4800`、`lw a0, 76(a5)`（`0x600B484C`）、`andi a0, a0, 15`、`ret`。
  - `get_act_lp_dbias`（`0x420037A8`、52 バイト）と callee の `efuse_hal_blk_version`（`0x408006BA`、32 バイト）の閉じた集合。callee は同じ `0x600B484C` を 2 回読み（`lw a5, 76(a4)`、`lw a0, 76(a4)`）、値を別々に使う。呼び出し元はフレームを作り、`auipc ra` + `jalr ra` で呼び、EFUSE0 の `+0x50` を読んで比べる。
- 検査：上の 3 件が `proved`。`efuse_hal_get_minor_chip_version` に窓の外の番地を読ませた手書きの例が `[load]` で拒否される。

### U14c：書き込みの規則

- `ioStoreOk`、`RV32/Sound/Store.lean` の場合分け、Rust の写し。
- 対象の関数：
  - `spi_flash_encryption_hal_disable`（`0x40801E1E`、12 バイト）：`lui a4, 0x60095`（HP_SYSTEM）/ `lw a5, 0(a4)` / `andi a5, a5, -2` / `sw a5, 0(a4)` / `ret`。読んで書き戻す形。
  - `esp_reset_reason_set_hint`（`0x4080449C`、42 バイト）：引数が `0x8000` 未満でなければ `__assert_func` を呼び（`where a0 < 32768` で死んだ点になる、U11 と U13）、`0x80000000 | a0 << 16 | a0` を LP_AON の `+0x18` に `sw` する。
- 検査：上の 2 件が `proved`。書き込みを拒むブロックへのストア（`esp_cache_err_clear_active_err`、CACHE の `+0x16C`）が `[store]` で拒否される。

### U14d：発見法と計測

- `rv32::assume::screen` と `coverage.py` の窓を `0x600D0000` までにする。発見法は、窓の定数を作るだけの callee を許し、書き込みを拒むブロックの定数を作る callee を拒否する。`coverage.py` の `PERIPH` を、ロード、許すストア、拒むストアに分ける。
- `--assume` の例：`get_act_hp_dbias` から `efuse_hal_blk_version` を仮定する `proved_assuming` と、閉じた集合の `Meets` から仮定を外す TypedTests（`RV32Call.lean` の `getres_discharged` と同じ形）。
- 検査：`coverage.py` の自己検査が通る。[`coverage.md`](coverage.md) に「U14 の後」の数を足す。

規模は見積もらない。周辺レジスタの前例は RV64 にも AArch64 にもない。

## 人間が決めること

1. 方式
   - (a) 大域の窓。`.ann` と `Meets` の形は変わらない（推奨）
   - (b) 関数ごとに宣言した範囲。RV32 の `Fn` の欄として持ち、`Meets` に引数が増える
   - (c1) 読み出しだけ（(a) か (b) の上で）
   - (d) モデル化しない
2. 値の変化の入れ方
   - (h) `Perm.Havoc` が各ステップの後に窓のバイトを任意にする。`Machine.lean` と `HwStep` は変えない（推奨）
   - (o) `Step` に周辺レジスタのロードとストアの構成子を足す。`Adequacy.lean` を模倣の関係で書き直す
   - (o') `HwStep` に外からの値を持たせる（`Machine.lean` の変更）
3. 書き込んでよいブロック
   - (i) 窓全体
   - (ii) 命令の取得と DMA のブロック（MSPI0、MSPI1、CACHE、AHB_DMA、SPI2）を除く（増分 33）
   - (iii) さらに権限、割り込み、ウォッチドッグ、監視のブロック（TEE、HP_APM、CPU_APM、LP_TEE、LP_APM、INTMTX、INTPRI、LP_WDT、BUS_MONITOR、MEM_MONITOR）を除く（増分 32。推奨）
   - (iv) 書き込みは認めない（増分 24）
   - 表を信頼の根拠（`Step.lean` の定数）に置くか、検査器だけに置くか：信頼の根拠に置く（推奨）。検査器だけに置くと、定理は窓全体への書き込みを許す
4. 抜け道（周辺レジスタを借用として書く `.ann` が `proved` になる）
   - (i) `Sig.Pre` に「借用の範囲とスタック領域が窓と交わらない」を足す。信頼する主張が変わり、`pre_sat` が拒否する（推奨。(h) の健全性にも要る）
   - (ii) `Fn.satOk` だけで検査する。証拠の 1 つの状態について調べるだけで、主張は変わらないので、塞いだことにならない
   - (iii) Rust の検査器だけで拒否する。`checked` と `proved` の判定に Rust を信頼することになる
   - (iv) 今のまま `trust.md` の仮定にとどめる
5. アクセスの幅
   - (a) 窓へのアクセスは `lw` と `sw`（4 バイト、4 バイト境界）だけ。`InstrOk` で要求する（推奨。この ELF で失う関数はない）
   - (b) 幅を問わない。1 バイトと 2 バイトのアクセスの挙動は IO-2 の仮定にする
6. 発見法と計測の窓
   - (a) `assume::screen` と `coverage.py` の窓を TRM の `0x60000000..0x600CFFFF` に狭める（推奨。`strcmp` のマスクの誤りが消える）
   - (b) `0x7fffffff` までのまま
7. 読んだ値で決まる終わらない経路（6 関数）とポーリングのループ（少なくとも 1 関数）
   - (a) U14 では扱わず、記録する。(n2) と (n3) は別に決める（推奨）
   - (b) U14 で (n2) も入れる（RV32 の `Spec` の変更）
8. 機械の上での主張
   - (a) `HwIoStep`（`HwStep` の後に窓のバイトを任意に変える）を定義し、`Exec.hw_safe` などを証明する。信頼の根拠の定義が 1 つ増える（推奨）
   - (b) `HwStep` の定理は今のままにし、命令の間に窓が変わる実機の実行が `Step` の実行であることを `trust.md` の文章で述べる（割り込みと同じ扱い）

## 分からないこと

- 周辺レジスタのアクセス種別（読むと消える、1 を書いて消す、書くと動作が始まる）は、ESP32-C61 TRM のレジスタの記述を読んでいない。(h) はどの種別も窓の任意の変化として覆うので、モデルの健全性には要らないが、IO-1 と IO-3 を判断するには要る。
- ブロックの間の空き番地へのアクセス、1 バイトと 2 バイトのアクセス、APM の既定の設定で、例外が起こるか。IO-2 の中身である。
- 書き込みを拒むブロックの表が十分か。SHA、ECC_MULT、ECDSA、I2S、HOST、SLC などが DMA を使うか、PMU や LP_AON のどの書き込みがリセットやスリープを起こすかは確かめていない。表は名前からの推定である。
- 窓の中のブロックが別の番地にも見えるか。TRM の表 5.3-1 は窓を 1 つだけ挙げる。
- 関数の数は `coverage.py` の模型による上限である。42 のうち `.ann` を書いて確かめたものはない。ループを持つ 7 関数のうち、ポーリングかどうか確かめたのは 5 つ。`panic_soc_fill_info` と `rtc_clk_32k_enable` の「ループ」は確かめていない。
- 窓の定数を作るがアクセスを追えない 24 関数のうち、本当に周辺レジスタに触れないものがいくつあるか。2 つ（`spi_flash_hal_supports_direct_read`、`spi_flash_hal_supports_direct_write`）は触れないことをコードで確かめ、後者は `proved` にした。
- 周辺レジスタの構造体へのポインタを引数か構造体のフィールドで受け取る HAL の関数の数。模型からは見えない。
- (h) の健全性の追加が `Holds.havoc` への場合分けで済むことは、`Holds` の定義を読んだうえでの推定で、証明は書いていない。
- `HwIoStep` の定理の証明の量は見積もっていない。

## 出典

- RV32：`lean/NoCompiler/RV32/{Step,Spec,Sem,Check,Adequacy,Frame,Call}.lean`、`lean/NoCompiler/RV32/Sound/Basic.lean`、`lean/NoCompiler/Typed/Lang.lean`、`crates/nocompiler-typed/src/rv32/assume.rs`、`docs/isa/trust.md`、[`phase5-widening-design.md`](phase5-widening-design.md)（U9 の (iii) と P5）、[`coverage.md`](coverage.md)、[`phase0.md`](phase0.md)
- ハードウェア：ESP32-C61 TRM v1.0 表 5.3-1（[`phase0.md`](phase0.md) 経由）、ESP-IDF v6.1.1 `components/soc/esp32c61/register/soc/reg_base.h`（`https://raw.githubusercontent.com/espressif/esp-idf/v6.1.1/components/soc/esp32c61/register/soc/reg_base.h`、2026-12-05 取得）
- ファームウェア：`tests/rv32/fixtures/esp32c61.elf`（ESP-IDF v6.1.1、GCC 15.2.0、`-Os`）、`llvm-nm`、`nocompiler safe disasm`、`scripts/rv32/coverage.py`
- 実行（2026-12-05、手元、macOS arm64）：`safe check` と `safe prove` を、作業用の `.ann` で `efuse_hal_get_minor_chip_version`（周辺レジスタの借用）と `spi_flash_hal_supports_direct_write`（引数の借用）に対して実行し、どちらも `proved`

## U14a の完了

2026-12-05。人間の決定（`AGENTS.md` の 2026-12-05 の行。質問 1〜8 はすべて推奨の答え）に従い、U14a（信頼の根拠の変更。検査器は変えない）を実装した。コミットは `lean(rv32/U14a)`、`rust(rv32/U14a)`、`docs(rv32/U14a)`（この記録を含む）。RV64、AArch64、共有の `lean/NoCompiler/Typed/`、`RV32/Machine.lean` は変えていない。CI は走らせていない（push していない）。

### 信頼の根拠の変更

`lean/NoCompiler/RV32/Step.lean`：

- `ioWindow : Region := ⟨0x60000000, 0xD0000⟩`（窓、59 行目）、`ioDeny : List Region`（書き込みを拒む 15 ブロック、66 行目）、`ioMem`（84 行目）、`ioWritable`（窓の中で `ioDeny` のどのブロックにも入らないバイト、87 行目）。
- `Perm.writable`（145 行目）に `∨ ioMem x`。窓は `ioDeny` のブロックも含めて全体が変わりうるので、フレームと `Protected` にとって書かれうるバイトになる。
- `InstrOk`（163 行目）：ロードは `P.canRead … ∨ (op.width = 4 ∧ ∀ i < 4, ioMem (ea + i))`、ストアは `P.canWrite … ∨ (op.width = 4 ∧ ∀ i < 4, ioWritable (ea + i))`。
- `Perm.Havoc`（225 行目）の `mem` に `¬ ioMem x →` を足した。各ステップの後、窓のバイトはすべて任意の値になりうる。
- `HwIoStep`（239 行目）：`HwStep s s₁` の後、レジスタと pc は `s₁` のまま、窓の外のメモリも `s₁` のまま、窓のバイトは任意。`HwStep` は変えず、決定的なまま。

`lean/NoCompiler/RV32/Sem.lean` の `Sig.Pre`（138 行目）の最後に 2 つの連言を足した：capability の足跡と、スタック領域のどのバイトも `ioMem` でない。

### 設計案からの違い

- `Perm` に `ioR`、`ioW` の欄を足さず、窓と拒否の表を `Step.lean` の大域の定数にした。(a) では窓がどの関数でも同じ定数なので、欄にしても値は常に同じで、`Spec.perm`、`Perm.Nest`（包含が自明）、`{ rd, wr, stk }` の字面をすべて書き換えることになる。設計案は形を「案」としていた（「形は案で、名前は実装時に決める」）。その結果、`Spec.perm` は変えていない（作業単位の「`Spec.perm` が窓の定数を入れる」はしていない）。定理の主張は同じである。
- 書き込みを許す範囲を `ioW`（許すブロックの一覧）ではなく、拒否の表 `ioDeny` で書いた。人間の決定の「拒否の表を信頼の根拠の定数にする」をそのまま写すため。
- ブロックの大きさの決め方：各ブロックは `reg_base.h` の基底から、そのファイルの次の基底まで（CACHE は窓の終わり `0x600D0000` まで）。設計の計測（番地をブロック名に引く）と同じ切り方で、実際のブロックより広く拒否しうる。CPU_APM は `0x6009A000` から PMU の `0x600B0000` までで、ELF が名前を持つが `reg_base.h` にない `MODEM_SYSCON`（`0x600A9C00`）と `MODEM_LPCON`（`0x600AF000`）を含む。SPI2 は `0x8000` バイト、INTMTX は `0x3000` バイト。広く拒否すると、書き込みの許可が狭まるだけである。基底は 2026-12-05 に `reg_base.h` を取得して照合した。ブロックの実際の大きさは TRM で確かめていない。U14c で MODEM ブロックへの書き込みを持つ関数が拒否される可能性がある（数えていない）。
- 4 バイト境界は `InstrOk` に入れていない。`exec` が境界のずれたアクセスに結果を返さないので、`Step` の 1 歩になる窓のアクセスは必ず 4 バイト境界である（`trust.md` に書いた）。幅 4 は `InstrOk` で要求する（RV32IMC で幅 4 のロードは `lw` だけ、ストアは `sw` だけ）。

### 既存の証明の保ち方

- `Havoc.eq_of_sp`（sp を変えない歩は `s' = s₁`）は偽になったので、`Havoc.mem_of_sp`（窓の外で `s'.mem = s₁.mem`）に置き換えた。
- 不変条件 `Holds` がメモリを見るのはスタックのスロットだけである。`Holds.havoc` の仮定に「スロットのバイトは窓にない」を足し、`Holds.havoc_io`（`Sound/Stack.lean`）を加えた。スロットはスタック領域にあり（`slot_mem`）、`Sig.Pre` の新しい連言がスタック領域を窓から離す。`lands_havoc_of_sp` と `succs_sound` は、この連言（`hstkio`）を受け取る。
- 戻り（`Sound/Main.lean`）：ハボックの後の状態に `Holds` を移し（窓だけが違う）、`ret_sound` をその状態に使う。`exit_sound` は、capability にフィールドがないのでメモリを読まない。
- 呼び出しと末尾呼び出し（`Sound/Call.lean`、`Sound/Tail.lean`）：callee の入口を、ハボックの後の状態（レジスタと pc は `exec` の結果のまま）に取り直した。callee の `Sig.Pre` には「callee のスタック領域は窓にない」が要り、`Perm.Nest` で呼び出し元のスタック領域に入ることから出す（`callee_io`）。`callee_pre` はその仮定を受け取る。呼び出しの後のスロットの保存は、callee のフレームの定理（`writable` に窓が入った）と、スロットが窓にないことから出す。
- `InstrOk` が選言になったので、既存のロードとストアの規則の証明を `Or.inl` で包んだ（`Sound/Load.lean`、`Sound/Stack.lean`、`Sound/Rules.lean`、`Call.lean` の `Nest.instrOk`）。`Step.nest_up` と `nest_down` はハボックの追加の仮定をそのまま渡す。
- `Fn.satOkIn`（`Sound/Sat.lean`）に 3 つの検査を足した：capability の範囲、スタック領域、コードの各セグメントが窓の外。`pre_sat_in` は新しい連言と、`Protected` の窓の場合を示す。補題 `ioMem_nat` と `stackRegion_io` は `Sound/Basic.lean`。
- `Adequacy.lean`：`exec_frame`、`Step.frame` を窓に合わせ、`HwIoStep.toStep`、`HwStep.toIo`、`HwIoRun`、`Exec.hwio_run`、`Exec.hwio_safe`、`Exec.hwio_final`、`Exec.hwio_terminates`、`VerifiedImg.hwio` を加えた。`HwStep` の定理（`Exec.hw_safe` など）はそのまま残る。
- TypedTests：`RV32Spec`、`RV32Adequacy`、`RV32Frame`、`RV32Image`、`RV32Call` の手書きの前提と `Protected` に新しい場合を足した。`RV32Frame` の 3 つの定理（`raise_not_meets`、`raise_wrap_not_meets`、`lower_below_base_not_meets`）は、前提の証明が `Classical.choice` を使うようになり、`#guard_msgs` の公理の一覧を `[propext, Classical.choice, Quot.sound]` に直した（許された 3 つの中）。

### 生成するモジュールと監査

`meets`、`pre_sat`、`proved` の文面（`crates/nocompiler-typed/src/rv32/lean.rs` の `PRE_SAT_THEOREM`、`PROVED_THEOREM` と、閉じた集合の文）は変わらない。`Meets`、`Sig.spec … pre`、`Protected` の名前が指す定義が変わっただけなので、`lean::audit` と `audit_set` が固定する文面は直していない。

### Rust

`crates/nocompiler-typed/src/rv32/witness.rs`：`check_in`（`Fn.satOkIn` の写し）に同じ 3 つの検査を足し、`apart_facts` に「各範囲は窓の外」の選言を足した。基底が自由な借用は窓の外に置かれ、窓の中に固定された借用には証拠がない。既存のフィクスチャの証拠は変わらない（sp `0x40820000`、範囲は RAM、セグメントはフラッシュと IRAM）。

### 抜け道の結果

「抜け道」の節の `.ann`（`efuse_hal_get_minor_chip_version`、`borrow t ↦ bytes[80] ro`、`where t = 1611352064`）は、`safe check` では `checked` のまま、`safe prove` では次になった（終了コード 1、Lean は走らない）。

```text
efuse_hal_get_minor_chip_version: REJECTED [sig] the precondition has no satisfying assignment found (no assignment keeps the read-write ranges apart from each other and from the code, and every range off the peripheral window)
efuse_hal_get_minor_chip_version: not proved (the precondition cannot hold; Lean was not run)
```

CLI のテスト `safe_prove_riscv32_refuses_a_borrow_in_the_peripheral_window`（`crates/nocompiler-cli/tests/rv32.rs`、Lean は要らない）がこれを確かめる。Lean の側では `TypedTests/RV32Io.lean` の `Hatch.hatch_pre_false` が、この署名の前提を満たす状態がないことを示す。

### 新しい TypedTests（`lean/TypedTests/RV32Io.lean`）

- `Twice.twice_not_meets`：`lui a5, 0x60000`、`c.lw a0, 0(a5)`、`c.lw a1, 0(a5)`、`beq a0, a1, 8`、`lw a2, 0(zero)`、`ret` は空の署名を満たさない。1 回目の読み出しの後のハボックで `0x60000000` のバイトを 1 にすると、2 回目の値が違い、番地 0 のロードで実行が詰まる。窓が値を保つメモリなら（借用として書いた場合）、2 つの値は等しく、ロードに着かない。公理は `propext`、`Quot.sound`。
- `Hatch.hatch_pre_false`：上の署名には入口の状態がない。公理は `propext`。

### 検査（手元、macOS arm64）

- `cargo build --locked --release -p nocompiler-cli`：成功。
- `(cd lean && lake build)`：668 ジョブで成功。`grep -rnwE "sorry|admit|axiom|native_decide" lean scripts/rv32 --include='*.lean' --exclude-dir=.lake | wc -l` は 4 のまま。
- `cargo test --locked --release -p nocompiler-typed -p nocompiler-rel`：130 件成功、失敗 0、ignored 1。RV32 の `rv32_check` と `rv32_lean`（Lean を走らせる）は実行された。AArch64 と RV64 の 10 件ほどは、`ld.lld` と `qemu-aarch64-static` が手元にないので `SKIPPED` を出して通った（未実行。U14a はそれらに触れない）。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32`：23 件成功（追加 1 件）。Lean を使う `safe prove` のテスト（単独の 5 関数、調査で証明した関数、閉じた集合、`proved_assuming`）は `proved` のまま。
- テストにない `.ann`（`pmu_hp_system_analog_param_default`、`pmu_hp_system_digital_param_default`、`pmu_hp_system_retention_param_default`、`pmu_lp_system_analog_param_default`、`pmu_lp_system_power_param_default`、`spi_flash_chip_gd_get_caps`、`systimer_us_to_ticks`）も、`safe prove` で 1 つずつ `proved` を確かめた。
- `cargo fmt --all --check`、`cargo clippy --release --workspace --all-targets -- -D warnings`：問題なし。

### 残ること

- 検査器の規則（U14b の `ioLoadOk`、U14c の `ioStoreOk`）。今の検査器は窓へのアクセスを `[load]`、`[store]` で拒否する。
- 発見法と計測の窓（U14d）。`rv32::assume::screen` と `coverage.py` は `0x60000000..0x7fffffff` のまま。
- 読んだ値で決まる終わらない経路とポーリングのループ（質問 7）は扱わない。

## U14b の完了

2026-12-05。U14b（周辺レジスタの窓からのロード）を検査器に入れた。信頼の根拠（`RV32/{Step,Spec,Isa,Compressed,Machine,Adequacy,Sem}.lean`）、共有の `lean/NoCompiler/Typed/`、RV64、AArch64 は変えていない。定理の文面と、`lean::audit` が固定する文面も変えていない。ストア（U14c）、発見法（`rv32::assume::screen`、U14d）は扱っていない。CI は走らせていない（push していない）。

### 規則

`lean/NoCompiler/RV32/Check.lean`：

```lean
def ioLoadOk (S : Ty) (e : IExpr) (w : Nat) : Bool :=
  w == 4 && f.ent S (.le (.lit 0x60000000) e) && f.ent S (.le (e.add (.lit 4)) (.lit 0x600D0000)) &&
  f.ent S (.dvd 4 e)
```

`succs` のロードは、`loadOk`（借用）、`stackOk`（フレーム）、`ioLoadOk`（窓）の順に試し、`ioLoadOk` で通ったときは `writeTy S rd .any` を返す。新しい変数は `freshAt` から取るので、同じレジスタを 2 回読めば別々の変数になり、2 つの値の関係は何も記録されない。値はポインタにならない（型は変数 1 つの式で、借用の範囲にもスタックにも窓にも入ることを示せない）。スロットは変えない（窓はスタック領域と交わらない、`Sig.Pre`）。

- 番地の型 `e` は語を 2^32 で割った余りとしてしか決めないが、`0x60000000 ≤ e` と `e + 4 ≤ 0x600D0000` が成り立てば `e` は `[0, 2^32)` にあり、語の `toNat` は `e` そのものになる。4 バイトがすべて `ioWindow` に入る（`ioMem` は `(x - 0x60000000).toNat < 0xD0000`）。
- `ioDeny` は見ない。`InstrOk` のロードの場合は窓全体を許す（BUS_MONITOR を読む `esp_hw_stack_guard_get_pc` が通るのはこのため）。
- 4 バイト境界は `InstrOk` には要らないが、`exec` が境界のずれたロードに結果を返さないので、点の証明（`exec … = some s₁`）に要る。
- 3 番目に置いたので、U14b の前に受理された関数は、すべて同じ経路で受理される。

### 健全性

| 補題 | 場所 | 内容 |
| --- | --- | --- |
| `ioload_sound` | `RV32/Sound/Load.lean` | `ioLoadOk` が通れば、`InstrOk` の窓の場合（幅 4、4 バイトとも `ioMem`）と境界が成り立つ。権限 `P` は何も使わない |
| `point_sound` のロードの場合 | `RV32/Sound/Rules.lean` | `loadOk` の場合と同じ形。結果は `.any`（`writeTy_holds`）、後続の状態はハボックの後のもの（`lands_havoc_of_sp`。U14a で窓のハボックを扱うようにしてある） |

公理は標準の 3 つ（`TypedTests/RV32IoLoad.lean` の `#print axioms`）。`sorry`、`admit`、新しい `axiom`、`native_decide` はない（grep は 4 件のまま）。

### Rust

`crates/nocompiler-typed/src/rv32/check.rs` の `io_load_ok` が同じ 4 つの条件を同じ含意の手続きで調べ、`succs` も同じ順で試す。条件を調べる順（幅を下限の後に見る）だけが Lean と違い、判定は同じで、拒否の文面だけが変わる。番地が `0x60000000` 以上と分かるときに限り、`[load]` の文面の末尾に `; and it is not a word of the peripheral window: ...` を足し、成り立たない条件（幅、窓の終わり、4 の倍数）を書く。それ以外の `[load]` の文面は変わらない（CLI のテストが固定する `nc_sum` の文面を含む）。`infer.rs` と `lean.rs` は変えていない（記録の型は `.any` で、形が同じ）。

### テスト

- `lean/TypedTests/RV32IoLoad.lean`（新規）：`efuse_hal_get_minor_chip_version` の実際の parcel と手書きの記録で `check = true` と `Meets`（`0 ≤ r < 16`）、`esp_hw_stack_guard_get_pc` で同じく安全のみ。拒否（`check = false`、どの点で落ちるかも示す）：マスク 15 の後に `r < 8`、マスクのない値に `r < 16`、同じレジスタを 2 回読んだ差が 0 という主張（`ret` で落ちる）、読んだ値を番地にしたロード、`0x600CFFFE` のロード（窓の最後の語 `0x600CFFFC` は受理）。定数の番地での `ioLoadOk`：`0x600CFFFC` は通り、`0x600D0000`（上限だけが落ちる）、`0x5FFFFFFC`（下限だけ）、`0x600B484E`（境界だけ）、幅 2 は通らない。
- `crates/nocompiler-typed/tests/io/mod.rs`（`rv32_check.rs` と `rv32_lean.rs` が共有）：受理する 4 つ（`esp_hw_stack_guard_get_pc` のバイト列、2 回の読み出し、窓の最後の語、入口の制約 `1610612736 ≤ p ∧ p + 4 ≤ 1611464704 ∧ 4 ∣ p` の下の引数の番地）、拒否する変種 5 つ（マスクのない上限、2 回の読み出しが等しい、番地が窓の終わりでありうる・下でありうる・境界がずれうる）、拒否するプログラム 6 つ（読んだ値を番地に使う、`0x600CFFFE`、`0x600D0000`、`0x5FFFFFFC`、`0x600B484E`、`lhu`）。`rv32_check` は拒否の規則とオフセットと文面を確かめる。`rv32_lean` は、これらと 2 つのファームウェアの葉関数と 1 つの変種で、Rust と Lean の判定が一致すること（受理する側の公理が標準の 3 つであること）を確かめる。
- `crates/nocompiler-cli/tests/rv32.rs` の `safe_prove_proves_the_surveyed_firmware_functions`：U12 の 5 関数の集合に、下の 4 関数を足した。

### 実際の関数

対象の 3 件は、`tests/rv32/fixtures/` の `.ann` で `safe prove` が `proved` を出した（手元、macOS arm64、公理は標準の 3 つ）。

| 関数 | 主張 | 時間 |
| --- | --- | --- |
| `esp_hw_stack_guard_get_pc` | 安全のみ | 1.7 s（冷えた状態では 12.1 s） |
| `efuse_hal_get_minor_chip_version` | `0 ≤ r < 16` | 1.8 s |
| `get_act_lp_dbias` + `efuse_hal_blk_version`（閉じた集合） | `20 ≤ r ≤ 31`（3 つの辺が合流する点に `join [v] a4: int(v) where 20 ≤ v ∧ v ≤ 31`）、callee は `0 ≤ r ≤ 307` | 4.6〜5.9 s |

`efuse_hal_blk_version` は `0x600B484C` を 2 回読み、片方からビット 11〜12、もう片方からビット 8〜10 を取る。2 つの読み出しは別々の新しい変数になり、主張 `0 ≤ r ≤ 307` は 2 つの値の関係に頼らない。`get_act_lp_dbias` の `bgeu` の事実（U13）は、`a5 + 19` の `a5` がマスクで `[0, 16)` にあるので窓の条件が成り立ち、`a4 ≤ 31` を与える。

ほかに、`scripts/rv32/coverage.py` が U14b の後に候補とした関数から 15 関数を、`.ann` を書いて `proved` にした（[`coverage.md`](coverage.md) の「U14b の後」）。同じレジスタを 3 回読む `mmu_ll_check_valid_paddr_region.isra.0` と、同じレジスタを 2 回読む `spimem_flash_ll_get_source_freq_mhz` を含む。CI には入れていない。

CI のテストの集合（U12 の 5 関数に 4 関数を足した 9 関数）の `safe prove` は、5 関数で 2.0〜2.7 s、9 関数で 6.0〜9.8 s だった（手元、ばらつきが大きい）。増加の大半は `get_act_lp_dbias` の集合で、単独で 4.6〜5.9 s かかる。CLI のテスト全体は 33 s だった。

### 計測（`coverage.py`）

窓を `0x60000000..0x600cffff` に狭め（質問 6）、定数の番地の窓の語の `lw` を阻害要因から外した。ストアは `PERIPH:store` として残る。受理されうる関数は 123 から 150 になった。設計案の「ロードだけ」の上限 24 に、設計案が基準に入れた「模型の誤り」3 関数を足した数と一致する。詳細と、模型の直し（`TYF`：窓から読んだ値で `__assert_func` への経路が決まる関数を、死にうる経路とみなさない）は [`coverage.md`](coverage.md) の「U14b の後」。

### 検査（手元、macOS arm64）

- `cargo build --locked --release -p nocompiler-cli`：成功。
- `(cd lean && lake build)`：669 ジョブで成功。grep は 4 件のまま。
- `cargo test --locked --release -p nocompiler-typed -p nocompiler-rel`：134 件成功、失敗 0、ignored 1。`rv32_check` と `rv32_lean`（Lean を走らせる）は実行された。AArch64 と RV64 の 12 件は、`ld.lld` と `qemu-aarch64-static` が手元にないので `SKIPPED` を出して通った（未実行で、合格に数えない。U14b はそれらに触れない）。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32`：23 件成功。
- `cargo fmt --all --check`、`cargo clippy --release --workspace --all-targets -- -D warnings`：問題なし。

### 残ること

- ストアの規則（U14c）と、発見法と `--assume` の例（U14d）。`rv32::assume::screen` は今も `0x60000000..0x7fffffff` の定数を作る callee を拒否するので、窓を読む callee は `--assume` では仮定できない（閉じた集合なら通る）。
- 引数で周辺レジスタの構造体を受け取る HAL の関数は、規則の上では入口の制約で書けるが（テストの `io_param`）、ESP-IDF の多くはそのポインタを構造体のフィールドから読む（`MEM:loaded-ptr`）。
- 読んだ値で決まる終わらない経路とポーリングのループ（質問 7）は扱わない。`efuse_hal_flash_encryption_enabled` のように `srli` で回るループは、`srli` の関係がないので測度を示せない（推定）。

## U14c の完了

2026-12-05。U14c（周辺レジスタの窓へのストア）を検査器に入れた。信頼の根拠（`RV32/{Step,Spec,Isa,Compressed,Machine,Adequacy,Sem}.lean`）、共有の `lean/NoCompiler/Typed/`、RV64、AArch64 は変えていない。`ioDeny` の範囲も変えていない。定理の文面と、`lean::audit` が固定する文面も変えていない。発見法（`rv32::assume::screen`、U14d）は扱っていない。CI は走らせていない（push していない）。

### 規則

`lean/NoCompiler/RV32/Check.lean`：

```lean
def ioStoreOk (S : Ty) (e : IExpr) (w : Nat) : Bool :=
  f.ioLoadOk S e w && ioDeny.all fun r =>
    f.ent S (.or (.le (e.add (.lit 4)) (.lit r.base.toNat)) (.le (.lit (r.base.toNat + r.size)) e))
```

`succs` のストアは、`storeOk`（借用）、`stackOk`（フレーム）、`ioStoreOk`（窓）の順に試し、`ioStoreOk` で通ったときは型を変えない。レジスタ、事実、スロットのどれも変わらない。

- 前半は `ioLoadOk` と同じ 4 つの条件（幅 4、`0x60000000 ≤ e`、`e + 4 ≤ 0x600D0000`、`4 ∣ e`）である。後半は `ioDeny` の各ブロック `[b, b + n)` について `e + 4 ≤ b ∨ b + n ≤ e` を含意で示す。これは 4 バイト `[e, e + 4)` がブロックと交わらないことそのものなので、この条件で失う番地はない。
- 表は `Step.lean` の `ioDeny` をそのまま回す。検査器が見る表と定理が述べる表は同じ定数である。
- 拒否の表の問い合わせは最後に置いた。`&&` が短絡するので、窓の語でないストアは 15 の問い合わせをしない。
- 3 番目に置いたので、U14c の前に受理されたストアは、すべて同じ経路で受理される。

### 健全性

| 補題 | 場所 | 内容 |
| --- | --- | --- |
| `ioDeny_fits` | `RV32/Sound/Store.lean` | `ioDeny` のどのブロックも番地空間を一周しない（`r.base.toNat + r.size ≤ 2^32`）。`decide` で示す |
| `iostore_sound` | `RV32/Sound/Store.lean` | `ioStoreOk` が通れば、`InstrOk` の窓の場合（幅 4、4 バイトとも `ioWritable`）と境界、4 バイトとも `ioMem` が成り立つ。権限 `P` は何も使わない。ブロックごとの選言と `ioDeny_fits` から、`omega` で `¬ r.mem (ea + i)` が出る |
| `point_sound` のストアの場合 | `RV32/Sound/Rules.lean` | `storeOk` の場合と同じ形。`Holds.store_out` は書いたバイトがスタック領域にないことを求める。それを `Sig.Pre` の連言（スタック領域のどのバイトも `ioMem` でない、U14a の `hstkio`）から出す。後続の状態はハボックの後のもの（`lands_havoc_of_sp`） |

借用の範囲の事実には何も要らない。`Holds` はスタックのスロット以外のメモリを読まず、借用の範囲はフィールドを持たないからである（U7 の経路）。公理は標準の 3 つ（`TypedTests/RV32IoStore.lean` の `#print axioms`）。`sorry`、`admit`、新しい `axiom`、`native_decide` はない（grep は 4 件のまま）。

### Rust

- `crates/nocompiler-typed/src/rv32/check.rs`：拒否の表の写しを `IO_DENY`（名前、基底、大きさ）として 1 つだけ持つ。`io_store_ok` は `io_load_ok` と同じ 4 つの条件（共通の `io_word_ok`。幅の文面だけが「store」になる）を調べ、次に各ブロックの選言を同じ含意の手続きで調べる。`succs` も Lean と同じ順で試す。
- 文面：番地が `0x60000000` 以上と分かるときに限り、`[store]` の文面の末尾に `; and it is not a word of the peripheral window a store may write: ...` を足す。成り立たない条件（幅、窓の終わり、4 の倍数）か、離れていると示せなかった最初のブロックを書く（`the 4-byte store at 1611432300 is not known to be apart from CACHE [0x600c8000, 0x600d0000), a block no store may write`）。それ以外の `[store]` の文面は変わらない。
- 表の一致：`crates/nocompiler-typed/tests/rv32_lean.rs` の `lean_io_deny_is_the_rust_table` が、`IO_DENY` から `example : NoCompiler.RV32.ioDeny = [⟨0x60002000, 0x1000⟩, …] := rfl` を書き、Lean に判定させる。違う表（1 ブロックだけの表）では `rfl` が失敗することを、手で確かめた。`scripts/rv32/coverage.py` は `Step.lean` の `def ioDeny` を読むので、3 つ目の写しはない。
- `infer.rs` と `lean.rs` は変えていない。

### テスト

- `lean/TypedTests/RV32IoStore.lean`（新規）
  - 受理：`spi_flash_encryption_hal_disable` の実際の parcel と手書きの記録で `check = true` と `Meets`。MSPI0 + MSPI1 の連なり（`0x60002000..0x60003FFF`）の直前の語 `0x60001FFC` と直後の語 `0x60004000`。HP_SYSTEM の範囲 `0x60095000 ≤ p ∧ p + 4 ≤ 0x60096000 ∧ 4 ∣ p` の引数の番地（含意でブロックごとの選言を示す。`Meets` も）。範囲が TEE の先頭で終わる引数の番地。
  - 拒否（`check = false`、落ちる点も示す）：`esp_cache_err_clear_active_err` の CACHE へのストア。連なりの最初の語と最後の語。`sb` と `sh`。範囲が TEE の最初の語に届く引数の番地。
  - 定数の番地での `ioStoreOk`：15 ブロックすべての最初と最後の語（拒否）、隣り合うブロックの連なり 8 つの外側の語 15 個（受理。最後の連なり BUS_MONITOR + INTPRI + CACHE は窓の終わりまで続くので、窓の最後の語 `0x600CFFFC` は拒否）、窓の最初の語と 2 つの対象の番地（受理）、`0x600D0000`、`0x600CFFFE`、`0x5FFFFFFC`、境界のずれた語、幅 1 と 2（拒否）。
- `crates/nocompiler-typed/tests/io/mod.rs`（`rv32_check.rs` と `rv32_lean.rs` が共有）
  - 受理する 5 つ：`spi_flash_encryption_hal_disable` のバイト列、HP_SYSTEM の引数の番地、フレームを作り `ra` のスロットを保存してから窓に書き、読み戻して戻る関数（窓へのストアがスロットを消さないこと）、連なりの直前と直後の語。
  - 拒否する変種 3 つ：引数の範囲が TEE に届く、MSPI0 の最初の語に届く、境界がずれうる。
  - 拒否するプログラム 9 つ：CACHE、連なりの最初の語、最後の語、`sb`、`sh`、境界のずれ、窓の終わりをまたぐ、窓の終わり、窓の下。
  - `rv32_check` は拒否の規則、オフセット、文面（ブロックの名前を含む）を確かめる。`rv32_lean` は、これらと 2 つのファームウェアの対象で Rust と Lean の判定が一致すること（受理する側の公理が標準の 3 つであること）を確かめる。
- `crates/nocompiler-typed/tests/rv32_check.rs` の `the_firmware_functions_that_write_the_window_are_checked`：2 つの対象を受理する。`esp_reset_reason_set_hint` では `__assert_func` への経路（parcel 3〜9）が死んでいる。入口の制約を `p < 32769` に広げると `[call]` で拒否される。`esp_cache_err_clear_active_err` は `[store]` で、文面が CACHE を名指す。
- `crates/nocompiler-cli/tests/rv32.rs`：`safe_check_and_prove_refuse_a_store_to_a_denied_block`（`esp_cache_err_clear_active_err` が `safe check` と `safe prove` で `[store]`、終了コード 1、Lean は走らない）を足した。`safe_prove_proves_the_surveyed_firmware_functions` の最初の集合に 2 つの対象を足した（7 関数が 9 関数）。

### 実際の関数

`tests/rv32/fixtures/` の `.ann` で、`safe prove` が `proved` を出した（手元、macOS arm64、公理は標準の 3 つ）。時間は `safe prove` が出す Lean の時間で、温まった状態の値である。

| 関数 | 書く番地 | 主張 | 時間 |
| --- | --- | --- | --- |
| `spi_flash_encryption_hal_disable` | `0x60095000`（HP_SYSTEM、読んで書き戻す） | 安全のみ | 1.8 s（冷えた状態では 12.2 s） |
| `esp_reset_reason_set_hint` | `0x600B1018`（LP_AON）。`where 0 ≤ p ∧ p < 32768` で `__assert_func` への経路が死ぬ | 安全のみ | 2.2〜2.4 s |
| `rtc_clk_32k_enable.part.0` | `0x600B042C`（LP_CLKRST）に 4 回、`0x600B00AC`（PMU）に 1 回 | 安全のみ | 3.9〜4.1 s（冷えた状態では 14.3 s） |
| `rtc_clk_32k_enable` + `rtc_clk_32k_enable.part.0` | 閉じた集合（`c.j` の末尾呼び出し）。`0x600B00AC` | 安全のみ | 4.7 s |
| `rtc_clk_32k_disable_external` | `0x60090000`（IO_MUX）、`0x600B102C`（LP_AON）、`0x600B00AC` | 安全のみ | 2.8 s |
| `rtc_time_get` | `0x600B0C10`（LP_TIMER）。16 バイトのフレームを通して 2 つのカウンタの語を読む | 上位の語 `0 ≤ h < 65536` | 2.9 s |
| `esp_crypto_dpa_protection_startup` | `0x60095008`（HP_SYSTEM）に 2 回 | 安全のみ | 2.2 s |
| `__esp_sys_init_fn_esp_security_init` + `esp_crypto_dpa_protection_startup` | 閉じた集合（`jal ra`）。`0x60096118`（PCR） | `a0 = 0` | 3.0 s |

否定の対象 `esp_cache_err_clear_active_err`（`0x600C816C`、CACHE）は、`safe check` と `safe prove` で `REJECTED esp_cache_err_clear_active_err+0xa (0x420012a8): [store] ... is not known to be apart from CACHE [0x600c8000, 0x600d0000), a block no store may write` になる（終了コード 1、Lean は走らない）。

`rtc_clk_32k_enable.part.0` が同じ大きさのロードだけの関数より遅いのは、窓へのストア 5 つがそれぞれ 15 の含意を `decide +kernel` で評価するためと推定する（ブロックごとの時間は測っていない）。定数の番地に限る速い経路は入れていない。

CI のテストの最初の集合（7 関数に 2 つの対象を足した 9 関数）の `safe prove` は 5.8〜6.0 s だった。7 関数では 4.7〜8.4 s（手元、各 3 回、ばらつきが大きい）。CLI のテスト全体は 33.6 s だった（U14b の後は 33 s）。

### 計測（`coverage.py`）

`coverage.py` は `Step.lean` の `ioDeny` を読み、定数の番地で窓の中の 4 バイト境界の語を書く `sw` のうち、どのブロックとも交わらないものを阻害要因から外す。交わるものは `PERIPH:store-deny` とする。CPU_APM のブロック（`0x6009A000..0x600AFFFF`）のうち、MODEM_SYSCON と MODEM_LPCON（`0x600A9C00..0x600AFFFF`）へのストアは `PERIPH:store-deny-modem`、最初の `0x1000` バイト（TEE と HP_APM の大きさ）の後から MODEM_SYSCON の前まで（`0x6009B000..0x600A9BFF`）は `PERIPH:store-deny-gap` として分けて数える。それ以外の窓へのストア（幅が 4 でない、添字がある）は `PERIPH:store` のままである。

受理されうる関数は 150 から 158 になった（+8）。U14b の後の見積もり +18 は `ioDeny` を見ない上限で、設計案の見積もり（拒否の表で 32、ロードだけで 24、差は 8）と一致する。増えた 8 関数は、上の表の 8 関数で、すべて `proved` にした。詳細は [`coverage.md`](coverage.md) の「U14c の後」。

#### MODEM_SYSCON と MODEM_LPCON

CPU_APM のブロックは `reg_base.h` の次の基底（PMU）まで取ったので、ELF が名前を持つが `reg_base.h` にない MODEM_SYSCON と MODEM_LPCON を含む（「U14a の完了」の「設計案からの違い」）。この部分へのストアを数えた。表は変えていない。

| 項目 | 関数の数 |
| --- | --- |
| MODEM の部分へのストアを持つ | 8（`calibrate_ocode`、`modem_clock_i2c_master_configure`、`regi2c_enable_block`、`regi2c_ctrl_read_reg_mask`、`regi2c_ctrl_write_reg`、`regi2c_ctrl_write_reg_mask`、`rtc_clk_cpu_freq_set_config`、`esp_system_reset_modules_on_exit`） |
| うち、自分の阻害要因がそれだけ | 4（`modem_clock_i2c_master_configure`、`regi2c_ctrl_read_reg_mask`、`regi2c_ctrl_write_reg`、`regi2c_ctrl_write_reg_mask`） |
| その部分への書き込みを許すと増える（callee を含む） | 0 |
| `0x6009B000..0x600A9BFF`（名前のない部分）へのストアを持つ | 0 |

書く番地は MODEM_LPCON の `0x600AF018`、`0x600AF024`、`0x600AF818`、`0x600AF81C` と、MODEM_SYSCON の `0x600A9C10` である。自分の阻害要因が MODEM の部分だけの 4 関数は、callee（`periph_rcc_acquire_enter`、`periph_rcc_release_exit` などは `gp` の大域、`vPortEnterCritical` は SRAM の大域を読み書きする）が受理されないので、表を狭めても今は増えない。CPU_APM の実際の大きさは TRM で確かめていない。

### 検査（手元、macOS arm64）

- `cargo build --locked --release -p nocompiler-cli`：成功。
- `(cd lean && lake build)`：670 ジョブで成功。`grep -rnwE "sorry|admit|axiom|native_decide" lean scripts/rv32 --include='*.lean' --exclude-dir=.lake | wc -l` は 4 のまま。
- `cargo test --locked --release -p nocompiler-typed -p nocompiler-rel`：139 件成功、失敗 0、ignored 1。`rv32_check`（57 件）と `rv32_lean`（Lean を走らせる。表の一致を含む 4 件）は実行された。`SKIPPED` の行は 12 で、すべて AArch64 のテスト（`a64_decode` 2、`a64_dotprod` 3、`a64_exec` 4、`a64_lean` 3）である。`ld.lld` と `qemu-aarch64-static` が手元にないので何も測らずに通った（未実行で、合格に数えない。U14c はそれらに触れない）。RV64 の `exec` は 64 関数を実行した（`skipped 0`）。`link` と `corpus` は外部の道具を使わない。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32`：24 件成功（追加 1 件）。
- `cargo fmt --all --check`、`cargo clippy --release --workspace --all-targets -- -D warnings`：問題なし。
- `python3 -I scripts/rv32/coverage.py`：自己検査が通る（`proved` の 55 関数が候補、`esp_cache_err_clear_active_err` が `PERIPH:store-deny` を持つ）。

### 残ること

- 発見法と `--assume` の例（U14d）。`rv32::assume::screen` は今も `0x60000000..0x7fffffff` の定数を作る callee を拒否するので、窓を読み書きする callee は `--assume` では仮定できない（閉じた集合なら通る）。
- CPU_APM のブロックが MODEM_SYSCON と MODEM_LPCON を含むままでよいか（人間が決めること）。今の ELF では、狭めても受理されうる関数は増えない（上の表）。
- 引数で周辺レジスタの構造体を受け取る HAL の関数、読んだ値で決まる終わらない経路、ポーリングのループ（質問 7）は、U14b の後と同じく扱わない。

## U14d の完了

2026-12-05。U14d（発見法、`--assume` の例、計測）と、推奨の 5 番目（Rust が関数の触れたブロックを出力と台帳に出す）を入れた。信頼の根拠（`RV32/{Step,Spec,Isa,Compressed,Machine,Adequacy,Sem}.lean`）、共有の `lean/NoCompiler/Typed/`、`ioDeny`、RV64、AArch64 は変えていない。定理の文面と、`lean::audit` が固定する文面も変えていない。CI は走らせていない（push していない）。

### 発見法の変更

`rv32::assume::screen`（`crates/nocompiler-typed/src/rv32/assume.rs`）は、`lui` / `auipc` が `0x60000000..0x7fffffff` の定数を作る callee をすべて拒否するのをやめた。代わりに、番地が定数と分かるロードとストアのそれぞれを、モデルに 1 歩があるかで調べる。

- 定数の追跡：`lui`、`auipc`、既知の定数への `addi` と `add` が定数を作り、ほかの書き込みは忘れる。入口から辿れる経路に沿って求め、経路が合流する点では一致する定数だけを残す（`consts`）。x0 は 0。
- 窓 `0x60000000..0x600CFFFF` に 1 バイトでも触れるアクセスは、4 バイト境界の `lw` で 4 バイトが窓に入るもの、または同じ形の `sw` で `ioDeny` のどのブロックとも交わらないものでなければ拒否する（`InstrOk` の窓の場合と、境界のずれたアクセスに結果を返さない `exec`）。拒否の文面はアクセス、番地、理由（幅、窓の終わり、境界、ブロックの名前）を書く。
- 窓の語を読む `lw` がループの中（後ろ向きの分岐かジャンプと、その行き先の間）にあれば拒否する。窓の読み出しはモデルでは毎回任意の語なので、状態ビットを待つループは終わらないことがあり、戻ることを主張する契約が成り立たない。ループの前に 1 回だけ読んだ値は見ない。
- 窓の定数を作るだけの callee、窓の外の定数（`strcmp` のマスク `0x7f7f8000`）を作る callee は拒否しない。

ブロックの表は Rust に 1 つだけ置いた。`check::IO_BLOCKS` が `reg_base.h` の窓の中の 51 個の基底（名前はこの文書の表のとおり）と、書き込みを拒むかの印を持つ。ブロックは基底から次の基底まで（CACHE は窓の終わりまで）で、`check::io_deny()` は印の付いたブロックを `(名前, 基底, 大きさ)` として返す。U14c の `IO_DENY` はこれに置き換えた。`rv32_lean.rs` の `lean_io_deny_is_the_rust_table` が、`io_deny()` と Lean の `ioDeny` が等しいことを `rfl` で確かめる（今回も通った）。`witness.rs` の窓の定数も `check::IO_LO`、`IO_HI` を使うようにした。

### 健全性

発見法は定理に入らない。`proved_assuming` の意味（「並べた callee が、それぞれ自分のバイト列の上で並べた署名を満たすなら」）も、Lean が検査する文面も変わらない。発見法がするのは拒否だけなので、どう変えても、出る `proved_assuming` の定理が偽になることはない。変わるのは、仮定が成り立ちえない callee をどこまで先に拒否するかである。

U14a の後、窓の語の `lw` と、`ioDeny` の外の語の `sw` は `Step` の 1 歩である。こうした callee の契約は、もはやモデルの都合で偽にならない（P5 の解消）。U14d の前の発見法は、この callee も拒否していたので、P5 は定理の側でだけ解けていた。今はツールの挙動も変わり、窓を読む callee を `--assume` で仮定できる。

拒否する形は、仮定が必ず偽になるものである。

| 形 | 仮定が偽になる理由 |
| --- | --- |
| `ioDeny` のブロックへの `sw`、1 バイトと 2 バイトのアクセス、窓の終わりをまたぐ語 | `InstrOk` が成り立たず、`Step` に後続がない。そのアクセスに着く実行は詰まる |
| 境界のずれた語 | `exec` が結果を返さず、`Step` に後続がない |
| ループの中の窓の読み出し | 読むたびに任意の値なので、ループを出ない実行がモデルにある（終わることを示せない。必ず偽とは限らないが、状態ビットを待つループはこの形） |

発見法が見ないもの（仮定は偽でありうる）：引数や読み出したポインタを通した窓のアクセス、合流で定数が一致しない経路のアクセス、ループの前に読んだ値で決まる終わらないループ、署名が述べないレジスタを通したアクセス。`docs/isa/trust.md` と `docs/typed/cli.md` に書いた。

### 設計案からの違い

- 設計案は「窓の定数を作るだけの callee を許し、書き込みを拒むブロックの定数を作る callee を拒否する」とした。`lui` が作る定数で判断すると、両方向に外れる。`lui 0x60004`（I2C）に `-2048` を足した `0x60003800` は MSPI1 で、拒否すべきストアを通す。`esp_hw_stack_guard_get_pc` は BUS_MONITOR（`ioDeny` のブロック）を読むだけで、定理はこれを覆うのに拒否する。設計案の P5 の節は「ロードは許し、書き込みを拒むブロックへの定数は拒否する、など」と意図を書いている。そこで、定数の番地のアクセスごとに `InstrOk` と同じ条件を調べる形にした。
- ループの中の窓の読み出しの拒否は、設計案になかった。U14d の前は、窓を読む callee は発見法の 2 番目の項目で拒否され、ループの項目（ループに出口があれば通す）まで届かなかった。窓を読む callee を許すと、ポーリングのループを持つ callee が通るので足した。
- 設計案の「`coverage.py` の `PERIPH` を、ロード、許すストア、拒むストアに分ける」は U14b と U14c で済んでいた。U14d では `coverage.py` の発見法の模型（`screen_ok`）を新しい発見法に合わせた（「計測」）。
- 設計案の `--assume` の例は `get_act_hp_dbias` で、そのまま使った。

### `--assume` の例

`get_act_hp_dbias`（`0x4200376C`、フラッシュ）は、16 バイトのフレームを作り、`auipc ra` + `jalr ra` で `efuse_hal_blk_version`（`0x408006BA`、IRAM。EFUSE0 の `0x600B484C` を 2 回読む）を呼び、EFUSE0 の 2 つの語を読む。`.ann` は `tests/rv32/fixtures/` の既存のもの（U14b で書いた）を使った。

```text
$ nocompiler safe prove tests/rv32/fixtures/esp32c61.elf --function get_act_hp_dbias --ann get_act_hp_dbias.ann \
    --assume efuse_hal_blk_version=efuse_hal_blk_version.ann
get_act_hp_dbias: proved_assuming (assumes efuse_hal_blk_version@0x408006ba: fn efuse_hal_blk_version [] out a0: int(r) where 0 ≤ r ∧ r ≤ 307 stack 0; peripheral reads EFUSE0; theorem RV32Prove.set_get_act_hp_dbias.proved; axioms propext, Classical.choice, Quot.sound; 2.9 s)

$ nocompiler safe prove tests/rv32/fixtures/esp32c61.elf --function get_act_hp_dbias --ann get_act_hp_dbias.ann \
    --function efuse_hal_blk_version --ann efuse_hal_blk_version.ann
get_act_hp_dbias: proved (closed set of 2: get_act_hp_dbias, efuse_hal_blk_version; calls efuse_hal_blk_version; peripheral reads EFUSE0; theorem RV32Prove.set_get_act_hp_dbias.proved; axioms propext, Classical.choice, Quot.sound; 4.3 s)
efuse_hal_blk_version: proved (closed set of 2: get_act_hp_dbias, efuse_hal_blk_version; peripheral reads EFUSE0; theorem RV32Prove.set_get_act_hp_dbias.proved; axioms propext, Classical.choice, Quot.sound; 4.3 s)
```

手元（macOS arm64）、温まった状態。`proved_assuming` は冷えた状態では 10.5〜12.7 s だった。U14d の前は、1 つ目のコマンドが `efuse_hal_blk_version: REJECTED [assume] \`lui\` at 0x408006ba (+0x0) builds 0x600b5000, in the peripheral registers' window ...` になった（2026-12-05、同じ手元で実行）。

- CLI のテスト `safe_prove_assumes_a_callee_that_reads_the_peripheral_window`（`crates/nocompiler-cli/tests/rv32.rs`、Lean が要る）が、2 つのコマンドの結果、台帳の `callees_assumed` と `peripherals`、`safe check` の報告を確かめる。
- `lean/TypedTests/RV32IoAssume.lean`（新規）：`--export-lean` が閉じた集合について書く `code` と記録から、`Prog.okA` で callee を仮定した `hp_assuming` と、閉じた集合の `Prog.sound` が同じバイト列について示す `blk_meets` で仮定を外す `hp_discharged` を証明する（`RV32Call.lean` の `getres_discharged` と同じ形）。仮定のない場合と callee の領域を短くした場合は `Prog.okA = false`。公理は標準の 3 つ。
- 否定の例：`safe_prove_refuses_an_assumed_callee_it_cannot_screen` の最初の例を `rtc_clk_xtal_freq_get`（窓を読むので以前は拒否、今は `__assert_func` への `jal` で拒否）から `esp_cache_err_clear_active_err`（CACHE へのストア）に替えた。文面は `the 4-byte store at 0x420012a8 (+0xa) writes 0x600c816c, in the peripheral window, but CACHE [0x600c8000, 0x600d0000) is a block no store may write (ioDeny)`。
- 発見法の単体テスト（`assume.rs`）：PCR と BUS_MONITOR の語の読み出しは通る。`strcmp` のマスクは通る。CACHE へのストア、`lui 0x60004` + `-2048` の MSPI1 へのストア、`lbu` は拒否。ポーリングのループは拒否し、ループの前に 1 回読むものと、定数でない番地のループは通す。

### 触れたブロックの報告

`check::Fn::io_blocks` が、受理された関数のロードとストアのうち、規則が窓のもの（`ioLoadOk`、`ioStoreOk`。借用とフレームのアクセスは数えない）を、死んでいない点で集める。番地が定数ならそのブロック、そうでなければ、事実が 4 バイトを離せないブロックをすべて数える（引数の番地が窓のどこでもありうるなら 51 ブロックすべて、HP_SYSTEM の中と分かれば HP_SYSTEM だけ）。報告のための含意の問い合わせは `queries` に数えない。判定には使わない。

| 出力 | 形 |
| --- | --- |
| `safe check` | `rtc_time_get: checked (185 queries, 1445 µs; peripheral reads LP_TIMER; peripheral writes LP_TIMER)` |
| `safe prove` | `rtc_clk_32k_disable_external: proved (peripheral reads IO_MUX, PMU, LP_AON; peripheral writes IO_MUX, PMU, LP_AON; theorem ...; axioms ...; 2.8 s)` |
| `--out` の行 | `"peripherals":{"reads":["IO_MUX","PMU","LP_AON"],"writes":["IO_MUX","PMU","LP_AON"]}`（Lean に送った関数の行。空でも欄はある） |
| `--ledger` | 各関数の項目に `peripherals`。`meaning` に「定理が述べない報告」と書いた |

窓に触れない関数の出力は変わらない。ブロックは表の番地順に並ぶ。CPU_APM は MODEM_SYSCON と MODEM_LPCON を含むので、その番地へのアクセスは CPU_APM と出る。仮定した callee のバイト列は検査しないので、その callee のブロックは出ない。テストは `rv32_check.rs` の `the_blocks_a_function_reads_and_writes_are_reported`（手書きの 5 つ、ファームウェアの 3 つ、拒否される 1 つ、`queries` が変わらないこと）と、上の CLI のテスト。

### 計測

`coverage.py` の `screen_ok` を新しい発見法に合わせた。定数の番地で窓に触れるアクセスのうちモデルが詰まるもの（`PERIPH:load`、`PERIPH:store`、`PERIPH:store-deny*` で、添字のないもの）を持つ関数と、窓の語の読み出しがループの中にある関数を落とす。`--assume` の callee の条件（スタック以外のメモリに触れない）では、モデルに 1 歩がある窓の語のアクセスをスタック以外のメモリに数えない。詳細は [`coverage.md`](coverage.md) の「U14 の後」。

| 項目 | U14c の後 | U14d の後 |
| --- | --- | --- |
| 受理されうる関数（閉じた呼び出し集合） | 158 | 158 |
| `--assume` の callee も許したとき | 158 | 158 |
| 発見法を通る関数 | 171 | 196 |

定数の番地で窓に触れる 100 関数のうち、モデルが詰まるアクセスを持つのは 33、発見法を通るのは 22、そのうちスタックと窓の語のほかにメモリに触れない（仮定できる）のは 18 で、18 はすべて閉じた集合ですでに候補である。この ELF では、窓に触れる callee を仮定できるようになっても、受理されうる関数は増えない。`--assume` は、callee の `.ann` を書かずに呼び出し元を証明する道、ROM の callee のように閉じた集合に入れられない callee のための道で、件数を増やすための道ではない。

### 検査（手元、macOS arm64）

- `cargo build --locked --release -p nocompiler-cli`：成功。
- `(cd lean && lake build)`：671 ジョブで成功。`grep -rnwE "sorry|admit|axiom|native_decide" lean scripts/rv32 --include='*.lean' --exclude-dir=.lake | wc -l` は 4 のまま。
- `cargo test --locked --release -p nocompiler-typed -p nocompiler-rel`：142 件成功、失敗 0、ignored 1。`rv32_check`（58 件）と `rv32_lean`（Lean を走らせる。表の一致を含む 4 件）は実行された。`--nocapture` で数えた `SKIPPED` の行は 12 で、すべて AArch64 のテスト（`a64_decode`、`a64_dotprod`、`a64_exec`、`a64_lean`）である。`ld.lld` と `qemu-aarch64-static` が手元にないので何も測らずに通った（未実行で、合格に数えない。U14d はそれらに触れない）。RV64 の `exec` は 64 関数を実行した（`skipped 0`）。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --release -p nocompiler-cli --test rv32`：25 件成功（追加 1 件）。CLI のテスト全体は 38.8 s（U14c の後は 33.6 s）。
- `cargo fmt --all --check`、`cargo clippy --release --workspace --all-targets -- -D warnings`：問題なし。
- `python3 -I scripts/rv32/coverage.py`：自己検査が通る。

## U14 のまとめ

2026-12-05。U14a〜U14d で、周辺レジスタ（メモリマップされた I/O）を RV32 のモデル、検査器、発見法、計測に入れた。人間の決定は質問 1〜8 のすべてで推奨の答え（(a) 大域の窓、(h) ハボック、(iii) 15 ブロックの拒否の表、(i) `Sig.Pre` で抜け道を塞ぐ、(a) 4 バイトの語だけ、(a) TRM の窓、(a) 終わらない経路とポーリングは扱わない、(a) `HwIoStep`）。

### 証明されること

`proved` は、U14 の前の主張に次を加える。

- 関数は、周辺レジスタの窓 `0x60000000..0x600CFFFF` の中では、4 バイト境界の語を `lw` で読み、`ioDeny`（MSPI0、MSPI1、INTMTX、AHB_DMA、SPI2、MEM_MONITOR、TEE、HP_APM、CPU_APM、LP_WDT、LP_TEE、LP_APM、BUS_MONITOR、INTPRI、CACHE）の外の語を `sw` で書くだけである。それ以外の窓のアクセスに着く実行はない。
- 窓のバイトは各ステップの後に任意の値になる（`Perm.Havoc`）。同じレジスタを 2 回読んでも、主張は 2 つの値の関係に頼らない。フレームの定理は窓が変わりうると述べる。
- 前提 `Sig.Pre` は、借用の範囲とスタック領域が窓と交わらないことを含む。周辺レジスタを借用として書いた `.ann` は `REJECTED [sig]` になる（抜け道の封鎖）。
- 機械の上の主張は、命令の間に窓のバイトが任意に変わる機械 `HwIoStep` についても成り立つ（`Exec.hwio_safe`、`hwio_final`、`hwio_terminates`、`VerifiedImg.hwio`）。
- `proved_assuming` の callee が窓を読み書きしても、モデルに 1 歩があるアクセスなら、仮定はモデルの都合で偽にならない（P5 の解消）。発見法もそれに合わせた（U14d）。

証明した実際の関数は、U14b の 19（CI に入れたのは 4）、U14c の 8（CI に 2）、U14d の `get_act_hp_dbias` の `proved_assuming` と閉じた集合（CI に 1）である。`coverage.py` の受理されうる関数は、U13 の後の 123 から U14b で 150、U14c で 158 になり、U14d では変わらない。

### 仮定（`docs/isa/trust.md` の「The peripheral window」）

- IO-1（記憶への効果）：関数が窓に対して行うアクセスは、呼び出しの間、窓の外のメモリを変えない（DMA を始めない、命令を取る経路を変えない、関数が権限を持つメモリを変えない）。`ioDeny` は、成り立たないと分かっているブロックを定理から除くためにあり、残りのブロックについては仮定である。
- IO-2（故障しない）：定理が許す窓のアクセスは、バスエラーも例外も起こさない（番地が実装されている、APM が許す、4 バイトのアクセスを受け付ける）。
- IO-3（止まらない）：関数の書き込みは、呼び出しの間、チップをリセットせず、CPU を止めず、スリープさせない。
- 定理は関数がどのブロックに触れるかを言わない。IO-1〜IO-3 が成り立つかは、Rust の報告（U14d、信頼の外）かコードを見て判断する。

### 残ること

- 読んだ値で決まる終わらない経路とポーリングのループ（質問 7）。`rtc_clk_xtal_freq_get` のように窓から読んだ値で `__assert_func` への経路が決まる関数は、入口の事実でその経路を消せない（(n2) が要る）。状態ビットを待つループは、読むたびに任意の値というモデルでは停止を示せない（(n3) か「ハードウェアはいずれビットを立てる」という仮定が要る）。発見法は、ループの中で窓を読む callee を拒否する（U14d）。
- CPU_APM のブロックの範囲。`reg_base.h` の次の基底（PMU）まで取ったので、MODEM_SYSCON と MODEM_LPCON を含む。狭めても、今の ELF では受理されうる関数は増えない（U14c で数えた）。実際の大きさは TRM で確かめていない。
- 引数か構造体のフィールドで周辺レジスタの構造体を受け取る HAL の関数。引数なら入口の制約で書けるが、ESP-IDF の多くはポインタを構造体のフィールドから読む（`MEM:loaded-ptr`、[`phase4-design.md`](phase4-design.md) の質問 8）。
- 拒否の表が十分か（SHA、ECC_MULT、ECDSA、I2S などが DMA を使うか、PMU や LP_AON のどの書き込みがリセットやスリープを起こすか）、ブロックの間の空き番地へのアクセス、APM の既定の設定。TRM のレジスタの記述を読んでいない。IO-1〜IO-3 の中身である。
- 発見法が見ない窓のアクセス（ポインタ越し、合流で定数が一致しない経路）と、ループの前に読んだ値で決まる終わらないループ。`proved_assuming` の仮定が偽になりうる形として、`trust.md` と `cli.md` に書いた。
- `ioDeny` のブロックへのストアだけが自分の阻害要因の関数が 14 ある（U14c）。表を外すと +10 だが、表の目的（IO-1 と IO-3 が成り立たないと分かっているブロックを除く）に反する。
