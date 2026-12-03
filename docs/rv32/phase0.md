# Phase 0 調査：RV32 / ESP32-C61 対応

2026-12-03 時点。対象は NoCompiler `ac0df4d1`、ESP-IDF `v6.1.1`、ESP32-C61 Technical Reference Manual（TRM）Version 1.0。コードは変更していない。`riscv32-esp-elf` は未導入なので、コンパイラの出力そのものは確認していない。

## 対象命令セット

ESP-IDF の `components/soc/project_include.cmake` が GCC に渡す ESP32-C61 の既定値は次のとおり。

```
-march=rv32imac_zicsr_zifencei_zaamo_zalrsc
```

`_zcb_zcmp_zcmt` が追加されるのは `CONFIG_COMPILER_ENABLE_RISCV_ZCMP=y` のときだけである。この設定の既定は無効で、C61 は `SOC_CPU_ZCMP_WORKAROUND=1` のため自動では有効にならない。FPU はなく、`-mabi=ilp32f` は付かない。`-mabi` の指定自体がこのファイルにないので、ILP32 になることはツールチェーン導入後に確認する。

ハードウェアはコンパイラの既定より広い。TRM 2.2 節と 2.6 節、`misa` レジスタは、I、M、A、C、B（Zb 一式）、Zcb、Zcmp、Zcmt を実装すると述べている。`misa` は固定配線なので C は無効にできない。

したがって第一期の対象プロファイルは **RV32IM**（コンパイラ出力のうち、C、A、CSR、`fence` を除く部分）とするのが妥当で、Zb は後から足せる。ビルド側の前提として `CONFIG_COMPILER_ENABLE_RISCV_ZCMP=n` を固定する。

誤整列アクセスについて、TRM は AMO・LR・SC が例外になると述べている。通常のロード・ストアはハードウェアが分割して実行しうる（TRM のバスエラーの節に記述がある）。現行モデルは誤整列に後続を与えないので、この保守的な扱いは RV32 でも維持できる。

## 指示書の前提との差分

- `lean/scripts/kernelcheck.py` は存在しない。Rust に移植され `nocompiler safe prove` になった。
- `equiv prove` は AArch64 にも対応している（`lean/NoCompiler/A64/Rel/`、`docs/typed/relational.md`）。指示書と SKILL.md の「RISC-V のみ」は古い。
- 検査経路の AArch64 分岐は `nocompiler-arch` ではなく、`nocompiler-typed`（`target.rs`、`a64/`）と `nocompiler-rel`（`a64.rs`、`a64_infer.rs`）にある。`nocompiler-arch` は命令デコーダで、両者から依存されている。
- `Word := BitVec 64`、32 ビット固定フェッチ、2^64 で wrap する `Region` は指示書のとおりだった。

## RV64 依存箇所

### Lean

| 層 | 依存の内容 |
| --- | --- |
| `Isa.lean` | `Word := BitVec 64`。RV64 の命令（`ld` `sd` `lwu`、`*w` 系、6 ビットシフト量）、デコーダ、`decode_encode` |
| `Machine.lean` | レジスタ・pc・メモリアドレスが 64 ビット。`pc + 4`、分岐先は 4 の倍数のみ、`mulh` は 128 ビット経由 |
| `Step.lean` | `Region` が 2^64 で wrap。`Code.fetch` は 4 の倍数のオフセットで 32 ビット語を取る |
| `Env.lean` | Linux のシステムコール（`write` `read` `exit`） |
| `Spec.lean` | `Entry` が `ra` の 4 バイト境界と `sp` の 16 バイト境界を要求。保存レジスタは sp、gp、tp、s0〜s11 |
| `Typed/` | 型 `int(e)` は「64 ビット語が e mod 2^64」。`Check.lean` と `CheckBase.lean` に 2^64 と 2^63 の定数。フレームの退避スロットは 8 バイトの `sd`/`ld` 固定。値を追跡するフィールドも 8 バイト |

語長に触れるファイル数（`BitVec 64`、`Word`、2^64 の出現）は次のとおり。

| ディレクトリ | ファイル | 行 | 該当ファイル |
| --- | --- | --- | --- |
| `NoCompiler/` 直下 | 10 | 1,714 | 10 |
| `Core/` | 3 | 498 | 0 |
| `Typed/` | 18 | 4,475 | 14 |
| `Typed/Sound/` | 47 | 10,495 | 31 |
| `Rel/`（`Gen/` を除く） | 27 | 10,631 | 27 |

語長に依存しないのは `Core/`（`Reach`、`Equiv`、`Rank`）と、`Typed/` の `Lin`、`Presburger`、`Search`、型言語の構文（`Lang.lean` の `IExpr` と `Constr`）である。

### Rust

- `nocompiler-rv/src/elf.rs` は ELF64 だけを読む。
- `nocompiler-rv/src/lib.rs` の `Text::of_elf` は、`e_flags` に RVC がある ELF を全体として拒否する。
- `.text` というセクション名を固定している（`Text::of_elf`、`nocompiler-typed/src/object.rs` の `text_words`、`nocompiler-rel` の `prove.rs` と `kernel.rs`）。
- アセンブルとリンクのフラグが `--target=riscv64-unknown-elf -march=rv64im_zba_zbb -mabi=lp64`（`prove.rs`）。
- `nocompiler-typed` の検査器（`check.rs` 4,137 行、`isa.rs`、`asm.rs`、`export.rs`）は RV64 を前提にする。

### ESP-IDF の ELF で問題になる点

ESP-IDF の最終 ELF は、コードを `.flash.text`（`ld.flash.sections`）と `.iram0.text`（`ld.iram.sections`）に置く。`.text` はない。アプリ全体は C 有効でコンパイルされるので `e_flags` に RVC が立ち、セクションには 16 ビット命令が混在する。現行のローダーはどれにも対応できない。完了条件の「ESP-IDF 製の RV32 関数 ELF を読み込める」には、セクション全体ではなくシンボルの範囲を切り出して読む仕組みが必要になる。

## AArch64 の前例

| 区分 | 内容 |
| --- | --- |
| 共有 | `Core/`、型言語と Presburger、RV64 の `Typed/Sound/` の一部（`Word`、`Addr`、`CallSpec`、`CallStep`、`Congr`、`FrameGeom`、`Inv`、`MemStore`）、`Typed.Check`、`Rel/Gen/` と `Rel` の項・正規化・証明書 |
| 複製・新設 | 機械（取り込んだ `Arm64` 意味論）、`A64/Check`、`A64/Sound/`、`A64/Rel/`。Lean は約 22,700 行（うち `safe` 相当の `A64/`、`Sound/`、`Ext/` が約 12,800 行）、Rust は `typed/src/a64/` と `rel/src/a64*.rs` で約 8,500 行 |

AArch64 が `Typed/Sound/` を再利用できたのは語長が同じ 64 ビットだからである。RV32 を別サブツリーにする場合、64 ビット依存の層は共有できず、AArch64 より複製が多くなる。

## 健全性に関わる制約

### C 拡張と戻り番地

対象関数だけを C なしでコンパイルしても足りない。C 有効の呼び出し元は 2 バイト境界の戻り番地を渡しうるが、現行モデルは `Entry.retAligned` で 4 バイト境界を要求し、`jumpTo` は 4 の倍数以外への分岐に後続を与えない。そのような呼び出しは定理の対象外になる。

C なしの対象関数については、現行の「4 バイト境界の pc から 32 ビット命令を読む」意味論はハードウェアと一致する。差が出るのは分岐先の境界条件で、実機は IALIGN=16 なので、戻り番地の条件を 2 バイト境界に緩めるのが実機に忠実な修正になる。対象コード内の 2 mod 4 への分岐は、命令が取れないので引き続き証明できない。

### 割り込み

現行モデルは、他にメモリへ書き込む主体がないことを仮定する（`docs/isa/environment.md`）。ESP-IDF の割り込み入口は、割り込まれたタスクのスタックで `addi sp, sp, -cxt_size` を実行してレジスタを退避する（`components/riscv/vectors.S` の `save_general_regs`）。つまり現在の sp より下は、いつでも書き換わりうる。

型検査器はフレームを閉じるときにスロットとその権限を捨て（`Check.lean` の `framePop`）、スロットへのアクセスはフレームを確保している間に限る。コードを読んだ限り、受理される関数は現在の sp より下を参照しない。ただし、これは定理として述べられておらず、定理は割り込みの実行を含まない。実機への適用には「割り込みは現在の sp より下と、関数が権限を持たないメモリにだけ書き、レジスタを復元する」という仮定を `trust.md` に明記する必要がある。割り込みハンドラや DMA が対象のバッファに触れないことも同じ仮定に含まれる。

### 環境呼び出しと MMIO

ESP-IDF は Linux ではないので `Env.lean` のシステムコールモデルは使えない。周辺レジスタ（`0x6000_0000` 以降）は値が変化するメモリで、現行の意味論では表せない。

### アドレス空間

TRM 表 5.3-1 で実装されている領域は ROM（`0x4000_0000`〜）、SRAM（`0x4080_0000`〜）、外部メモリ（`0x4200_0000`〜`0x43FF_FFFF`）、周辺（〜`0x600C_FFFF`）で、すべて `0x8000_0000` 未満である。表の外にある CPU 内の CLIC 領域も `0x2000_0000` 台にある。

## Phase 1 の判断ポイント

### 1. 語長の扱い

| 案 | 内容 | 利点 | 欠点 |
| --- | --- | --- | --- |
| A. コアを XLEN でパラメータ化 | `Word` を `BitVec w` にする | 重複がない | 約 2 万行の証明が 64 の定数と `omega`/`bv_decide` に依存しており、改修が広い。本家の取り込みが難しくなる |
| B. RV32 サブツリー新設 | AArch64 の方式。32 ビットの機械、検査器、健全性証明を別に持つ | 前例がある。信頼の根拠が単純で、既存コードに触れない | 64 ビット依存の `Typed/` と `Sound/`（計約 1.5 万行）に相当する分を複製する |
| C. 64 ビット上に埋め込む | RV32 のレジスタ値を符号拡張した 64 ビット値として表し、命令を RV64 の命令（`add`→`addw` など）に写して既存の検査器にかける。本物の 32 ビット機械との模倣定理を証明する | 検査器と健全性証明の大半を再利用できる | 未検証。`mulh` `mulhsu` `mulhu` は対応する命令がなく追加が必要。4 バイトの退避スロット追加は必要。シグネチャの `int(e)` が符号付きの値として解釈され、2^31 以上の符号なし値の書き方が不自然になる |

C が成り立つ根拠は、RV32IM の他の命令が「レジスタは 32 ビット値の符号拡張」という不変条件を保つ RV64 命令に対応することと、実装メモリがすべて `0x8000_0000` 未満でポインタの符号拡張がゼロ拡張と一致することである。これは命令の対応を調べた見込みで、証明はまだない。

推奨は、**C の小さな試作を先に行い、通らなければ B**。試作の合格条件は、`add`、`addi`、`lw`、`sw`、条件分岐、`jalr` について 32 ビット機械との模倣定理が `sorry` なしで通り、配列総和の関数が `Meets` まで到達することとする。A は推奨しない。

### 2. C 拡張

| 案 | 内容 | 利点 | 欠点 |
| --- | --- | --- | --- |
| a. 呼び出し関係ごと C なし | 対象関数と呼び出し元・呼び出し先を C なしにする | モデルの変更がない | ESP-IDF の呼び出し元まで制約することは実際には難しい |
| b. 対象は C なし、境界条件は IALIGN=16 | 対象関数と呼び出し先だけ C なし。戻り番地と分岐先の条件を 2 バイト境界にする | 実機に忠実で、通常のアプリから呼べる | 意味論と `Entry` の変更が必要。C 有効のライブラリ関数は呼べない |
| c. 可変長デコードを導入 | C 命令もモデル化する | コンパイラの既定出力をそのまま検査できる | デコーダ、フェッチ、検査器、証明すべてが大きくなる |

推奨は **b**。対象ファイルだけ `-march=rv32im` を指定する方法で試す。リンク時の緩和が対象関数に 16 ビット命令を作らないことは、ツールチェーン導入後に逆アセンブルで確認する。

### 3. 対象範囲の段階

| 案 | 内容 |
| --- | --- |
| a. `safe` を先行し、`equiv` は第一期の後 | 指示書の完了定義（`safe` が必須）に合う |
| b. `safe` と `equiv` を第一期に含める | RV64 の `Rel/` は約 1.1 万行が 64 ビット依存。`Rel/Gen/` は命令セットを差し替えられるが 64 ビットの項を共有する |

推奨は **a**。判断 1 で C を採ると `equiv` も再利用できる可能性があるので、Phase 4 の後に見直す。

あわせて、証明の対象とするバイナリを決める必要がある。`safe prove` は現在、`clang` と `ld.lld` で再リンクした ELF について証明する。ESP-IDF のファームウェア ELF から関数のバイト列を取って証明する（推奨）か、アセンブリを再リンクした単独の ELF を対象にするか。後者は実装が軽いが、実機で動くバイト列についての定理にはならない。

### 4. A 拡張

現行モデルは単一スレッドを仮定し、予約（LR/SC）の状態を持たない。推奨は、デコードを `none` にして未対応とすること。AMO の追加は後で検討する。

### 5. ABI

RISC-V psABI の整数呼び出し規約（ILP32）に従う。引数は `a0`〜`a7`、戻り値は `a0`/`a1`、保存レジスタは `s0`〜`s11`、`sp` は入口で 16 バイト境界。推奨は、32 ビットの整数とポインタを対象にし、2×XLEN の値（`long long` など、レジスタ対で渡る）の専用サポートと、浮動小数点、可変長引数、参照渡しの大きな構造体は対象外にすること。

### 6. 環境モデル

推奨は次のとおり。

- `ecall` は後続なし（検査で拒否）。
- 周辺レジスタを指す権限は認めない。
- 割り込みと DMA についての仮定を上記のとおり `trust.md` に書き、定理の外に置く。

代案は割り込みをモデル化する（任意の時点で sp より下を書き換える遷移を加える）ことで、仮定は弱くなるが、全ての健全性証明に影響する。

## 未確認の事項

- `riscv32-esp-elf` の実際の出力（`-mabi` の既定、生成される命令、リンク時緩和）。
- libgcc や ROM の補助関数（64 ビット除算、`memcpy` など）が C 付きかどうか。付いていれば、それを呼ぶ関数は初期対象から外れる。
- CI の x86-64 Linux で RV32 のオラクル（`qemu-riscv32`、Sail の RV32 構成）が使えるか。Phase 2 の差分テストに必要。
- 割り込みの仮定が ESP-IDF の全ての割り込み経路（レベル、パニック、ネスト）で成り立つか。確認したのは `vectors.S` の退避マクロだけである。

## 出典

- ESP-IDF `v6.1.1`：`components/soc/project_include.cmake`、`components/soc/esp32c61/include/soc/soc_caps.h`、`Kconfig`、`components/esp_system/ld/`、`components/riscv/vectors.S`
- [ESP32-C61 TRM](https://www.espressif.com/sites/default/files/documentation/esp32-c61_technical_reference_manual_en.pdf) Version 1.0：2.2 節、2.6 節、`misa` レジスタ、表 5.3-1
- [RISC-V psABI](https://github.com/riscv-non-isa/riscv-elf-psabi-doc/blob/master/riscv-cc.adoc)
