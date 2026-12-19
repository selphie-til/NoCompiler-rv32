# AGENTS.md

このフォークで作業する人と AI は、最初にこのファイル、次に [`skills/nocompiler/SKILL.md`](skills/nocompiler/SKILL.md) を読む。
フォーク元の指示書は `instructions.md`（未追跡ファイル）。

## プロジェクト概要

NoCompiler はコンパイル後の機械語を対象にする検証ツールで、コマンドは `nocompiler` ひとつ。

- `nocompiler safe`：型付きアセンブリ（`#:` コメントの注釈）によるメモリ安全性の検査。RV64 と AArch64。
- `nocompiler equiv`：2 つの関数の機能等価性。`equiv prove` は RV64 と AArch64（[`docs/typed/relational.md`](docs/typed/relational.md) の AArch64 節）。`equiv check`、`infer` などは RV64 のみ。
- `nocompiler verify`：安全性と置換の証明。RV64 のみ。

指示書 §2 と SKILL.md は等価性検証を RISC-V のみとしているが、現行のソースと文書は AArch64 の `equiv prove` を含む。

役割分担は次のとおり。Rust の検査器は速い診断用で、`prove` と `verify` が Lean モジュールを生成してカーネルに検査させた結果が最終判定になる。結果は `checked`（Rust のみ）、`proved`（Lean）、`proved_assuming`（外部 callee の契約を仮定）を区別して報告する。いずれも関数の入口契約が前提。信頼の根拠は [`docs/isa/trust.md`](docs/isa/trust.md) にある。

解析ツールキット（`info`、`disasm`、`decompile` など）の出力は、保証の入力にならない。

## このフォークの目的

M5Stack Core Matrix の ESP32-C61（RISC-V 32 ビット、FPU なし、シングルコア）向けに、ESP-IDF の `riscv32-esp-elf` でコンパイルした関数を検査・証明できるようにする。

- 対象：`--target riscv32` での ELF32 読み込み、型検査器によるメモリ安全性検査と Lean の健全性証明、Phase 6 の実証手順の文書化。
- 命令：RV32IMC と Zicsr。C は可変長フェッチとしてモデル化する。Zicsr は U19 から、読み出しは `csrRead` の 7 個（U23c で `mcycle` を追加）、書き込みは `mintthresh` だけを許す（それ以外の CSR は拒否）。A、Zifencei、`fence`、`ecall`、`ebreak`、`mret`、`wfi` は未対応として拒否する。Zb、Zcb、Zcmp、Zcmt は第一期の対象外で、ビルド側は `CONFIG_COMPILER_ENABLE_RISCV_ZCMP=n` を前提にする。
- ABI：ILP32 の整数とポインタ。レジスタ対で渡る 64 ビット値の専用対応、浮動小数点、可変長引数は対象外。
- 構成：RV64 に触れない RV32 サブツリー。
- 証明の対象：ESP-IDF のファームウェア ELF から切り出した関数のバイト列。
- 後回し：`equiv`（第一期の後。方式は Phase 4 の後に決める）。
- 対象外（現時点）：実機ファームウェアへの組み込み（着手前に人間に相談する）。

ESP-IDF v6.1.1 の既定は `rv32imac_zicsr_zifencei_zaamo_zalrsc`。ハードウェアは Zb と Zcb/Zcmp/Zcmt も持つ。第一期の対象は RV32IMC（Phase 1 で決定）。詳細は [`docs/rv32/phase0.md`](docs/rv32/phase0.md)。

## ディレクトリ地図

| パス | 内容 |
| --- | --- |
| `lean/NoCompiler/{Isa,Machine,Step,Env,Mem,Run}.lean` | RV64 の命令・機械状態・実行 |
| `lean/NoCompiler/{Spec,Adequacy,Lemmas,Arith}.lean` | RV64 の仕様定義と妥当性定理 |
| `lean/NoCompiler/Core/` | アーキテクチャ共通の定義（`Reach`、`Equiv`、`Rank`） |
| `lean/NoCompiler/Typed/` | 型言語、型の意味、Presburger 判定、Lean 検査器と健全性（`Sound/`） |
| `lean/NoCompiler/Rel/` | 関係検査器（等価性）。RV64 の本体と、`Gen/` のアーキテクチャ共通部分 |
| `lean/NoCompiler/A64/` | AArch64 の並行サブツリー（`Machine`、`Sem`、`Check`、`Sound/`、`Rel/`、`Ext/`） |
| `lean/NoCompiler/RV32/` | ESP32-C61 向け RV32IMC（`Isa`、`Compressed`、`Machine`、`Step`、`Spec`、`Adequacy`、停止の `Stop`、テスト用の `Run`）と、型検査器（`Sem`、`Check`）と健全性（`Sound/`、`Fn.check_sound`）、終わらなくてもよい結果の補題（`Partial`、U23a）。RV64 の定義を import しない |
| `lean/Arm64/` | 外部から取り込んだ AArch64 意味論（変更しない） |
| `lean/TypedTests/`、`lean/RelTests/` | カーネル検査されるテスト |
| `crates/nocompiler-typed` | 型検査器（Rust）。`src/target.rs` が対象 ISA の分岐、`src/a64/` が AArch64、`src/isa.rs` が RISC-V、`src/rv32/` が RV32（`.ann` の読み込み、検査器、Lean 記録の書き出し） |
| `crates/nocompiler-rel` | 関係検査器と Lean ドライバ。`src/kernel.rs` が `safe prove` のカーネル検査（`src/kernel/rv32.rs` が RV32 の関数）、`src/a64.rs` と `a64_infer.rs` が AArch64 |
| `crates/nocompiler-rv` | RV64IM + Zba + Zbb のデコーダと ELF 読み込み、Lean モデルとの差分テスト |
| `crates/nocompiler-frontend` | `nocompiler compile`（C / C++ / Rust から RV64） |
| `crates/nocompiler-cli` | `nocompiler` バイナリ |
| `crates/nocompiler-{arch,asm,sleigh,sla,format,core,ir,analysis,decomp,diff,db,types,api}` | 解析ツールキット。`nocompiler-arch` は x86 / AArch64 / ARM の命令デコーダで、`typed` と `rel` も依存している |
| `docs/rv32/`、`scripts/rv32/` | RV32 対応の調査と設計、デコーダと `llvm-mc` の照合、Lean の出力用ドライバ |
| `crates/nocompiler-rv/src/{rv32,rv32_elf}.rs` | RV32IMC のデコーダ（Lean の写し）と、ELF32 から関数を Lean の `Code` として切り出す処理 |
| `examples/rv32/esp-idf/`、`tests/rv32/fixtures/` | ESP-IDF v6.1.1 の小さなプロジェクトと、CI（`rv32-fixture.yaml`）でビルドしたファームウェア ELF |
| `examples/` | `typed/`、`rel/`、`c-typed/`、`rust-typed/`、`musl/` など |
| `tests/typed/corpus/` | 両検査器が共有する型付きプログラムと期待判定 |
| `docs/typed/`、`docs/isa/` | 注釈構文・検査器・CLI の仕様と、機械モデル・信頼範囲 |

指示書 §2 は AArch64 の Rust 側前例として `nocompiler-arch` を挙げているが、検査経路の分岐は `nocompiler-typed`（`target.rs`、`a64/`）と `nocompiler-rel`（`a64*.rs`）にある。

## ビルド・テスト・証明チェック

Cargo は常に `--release` を使う（dev プロファイルの `target/debug` はこのリポジトリで禁止）。現在の開発機は RAM 128GB・16 スレッド（Windows Native）なので、Cargo と Lake の並行実行や並列テスト（`--test-threads=8` 程度。旧 8GB 端末向けの直列・`--test-threads=2` 制限は不要）を行ってよい。

```sh
cargo build --locked --release -p nocompiler-cli
(cd lean && lake build)            # NoCompiler, TypedTests, RelTests
```

テスト（CI と同じ設定）：

```sh
export CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS=true
export CARGO_PROFILE_RELEASE_LTO=false CARGO_PROFILE_RELEASE_CODEGEN_UNITS=256
cargo test --locked --release --workspace --lib --bins --no-fail-fast   # CI の macos ジョブ相当
cargo test --release -p nocompiler-rv -p nocompiler-typed --no-fail-fast  # 要 llvm-mc, ld.lld, qemu-riscv64, Sail
crates/nocompiler-rel/tests/verify.sh                                    # RV64 の置換証明の回帰
cargo fmt --all --check
cargo clippy --release --workspace --all-targets -- -D warnings
```

オラクル（`llvm-mc`、`ld.lld`、`qemu-riscv64`、Sail）がないと一部のテストは何も測らずに通る。その結果は「未実行」と記録し、合格に数えない。CI の全体像は `.github/workflows/ci.yaml`、Linux での再現は `scripts/ci/local.sh`（systemd と Docker が前提）。

証明のカーネル検査（指示書の `lean/scripts/kernelcheck.py` は Rust へ移植されて存在しない）：

```sh
target/release/nocompiler safe prove --mem 16G --timeout 600 FILE.s[:fn]
```

macOS / Windows では `systemd-run` の代わりに Lean の `-M` でメモリを制限する。128GB 端末では既定の `4G` だと大きい集合の証明が `-M4096` で落ちる場合があるため、通常は `KERNEL_MEM=16G`（大規模な関数では `--mem 32G` 等）を使い、並列実行時も合計メモリが 128GB に収まる範囲（例：8 並列 × 16G 上限）で調整する。

RV32（ESP32-C61）の関数は ELF から切り出して検査・証明する。`checked` は Rust の検査器だけ、`proved` は Lean のカーネルが `Meets` を検査し、公理の監査（`propext`、`Classical.choice`、`Quot.sound` だけ）を通ったときだけ：

```sh
target/release/nocompiler safe check tests/rv32/fixtures/esp32c61.elf --function nc_sum --ann tests/rv32/fixtures/nc_sum.ann
target/release/nocompiler safe prove tests/rv32/fixtures/esp32c61.elf --function nc_sum --ann tests/rv32/fixtures/nc_sum.ann [--mem 16G] [--timeout SECS] [--log-dir DIR]
NOCOMPILER_REQUIRE_RV32_ORACLES=1 KERNEL_MEM=16G cargo test --release -p nocompiler-cli --test rv32 -- --test-threads=8   # `safe prove` の検証を含む。Lean（`lake build` 済みの `lean/`）が要る。128GB・16 スレッド環境では 8 並列で安定動作
# 呼び出しを含む関数：閉じた集合を一度に証明する（`proved`）。呼び出し先を仮定するときは --assume（`proved_assuming`、終了コードは 0）
target/release/nocompiler safe prove tests/rv32/fixtures/esp32c61.elf --function realtime_getres --ann tests/rv32/fixtures/realtime_getres.ann --function esp_system_get_time_resolution --ann tests/rv32/fixtures/esp_system_get_time_resolution.ann
target/release/nocompiler safe prove tests/rv32/fixtures/esp32c61.elf --function realtime_getres --ann tests/rv32/fixtures/realtime_getres.ann --assume esp_system_get_time_resolution=tests/rv32/fixtures/esp_system_get_time_resolution.ann
```

仕様は [`docs/typed/cli.md`](docs/typed/cli.md)、仮定は [`docs/isa/trust.md`](docs/isa/trust.md) の RV32 の節。

RV32 のデコーダの照合（`lake build NoCompiler` の後。`llvm-mc` が必要。CI の `core` でも実行）：

```sh
scripts/rv32/check-decode.py
```

## 証明の規律

- `sorry`、`admit`、新しい `axiom`、`native_decide` を追加しない。許される公理は `propext`、`Classical.choice`、`Quot.sound`。
- 混入確認は次のコマンドで行う。2026-12-03 の基準値は、コメント中の英単語 `admit` が 4 件、それ以外は 0 件。

  ```sh
  grep -rnwE "sorry|admit|axiom|native_decide" lean --include='*.lean' --exclude-dir=.lake
  ```

- 各フェーズのゲートは、既存の RV64 / AArch64 のビルドとテストが通ること。直せない破壊は報告して止まる。
- 未対応の命令は明示的に失敗させる。意味を推測で与えない。
- 証明が詰まったら、詰まった補題と試した方針を記録して人間に報告する。
- ISA の事実は ESP32-C61 の公式文書、NoCompiler の仕様は `docs/` とソースで確認する。分からないことは分からないと書く。
- 解釈、範囲の拡大、破壊的変更は、選択肢と推奨案を示して人間の決定を待つ。
- コミットは小さく、1 コミットに 1 つの関心事。メッセージにフェーズを含める。`instructions.md` はコミットしない。

## 移植計画と進捗

作業ブランチは `feat/rv32-esp32c61`（`h5i-dev/NoCompiler` の `ac0df4d1` から分岐）。

| remote | 先 | 用途 |
| --- | --- | --- |
| `origin` | `selphie-til/NoCompiler-rv32`（2026-12-05 から public） | 作業先。push と CI はここ |
| `upstream` | `h5i-dev/NoCompiler` | 本家の取り込み（fetch のみ） |
| `public-fork` | `selphie-til/NoCompiler`（公開フォーク） | 使わない（push を無効化） |

`v*` タグを push すると `release.yaml` がリリースを作るので、タグは push しない。

CI（`ci.yaml`）は PR と手動実行（`gh workflow run ci.yaml --ref BRANCH`）で動く。手動実行は macOS を含む全ジョブを走らせるため、実行前に人間に確認する（2026-12-04 までの private 期間は実行時間が課金枠を消費した）。

| フェーズ | 内容 | 状態 |
| --- | --- | --- |
| 準備 | ブランチ、ベースライン、AGENTS.md | 完了（2026-12-03） |
| 0 | RV64 依存箇所、A64 前例、ESP32-C61 の ISA を調査 | 完了（2026-12-03、[`docs/rv32/phase0.md`](docs/rv32/phase0.md)） |
| 1 | 設計判断（人間の承認が必須） | 完了（2026-12-03、下の記録） |
| 2 | RV32 の Lean 意味論とデコーダ（IMC、可変長フェッチ） | 完了（2026-12-03、CI run `47049951368` で全ジョブ成功、`typed-smoke` を含む） |
| 3 | Rust 側（ELF32、`--target riscv32`） | 完了（2026-12-03、CI run `47061898051` で全ジョブ成功。qemu-riscv32 との照合を含む） |
| 4 | 型検査器と健全性証明 | 完了（2026-12-03、U1〜U6。ローカルで `safe prove` が 3 関数を `proved`。CI run `47098316002` で全ジョブ成功し、`core` で 3 関数の `safe prove` が実行された（`core` は約 27 分、上限 40 分）。[`docs/rv32/phase4-design.md`](docs/rv32/phase4-design.md) の「U6 の完了」） |
| 5 | 関係検査器 | 第一期の対象外（Phase 1） |
| 6 | ESP-IDF 製の関数で end-to-end 実証 | 前半完了（2026-12-04 記録、CI run `47098316002`）：CI でビルドしたファームウェアの `nc_qmul`、`nc_pixel_index`、`nc_sum` を `safe prove` で `proved`。後半（Core Matrix 実機のファームウェア、AI による最適化の実験）は未着手 |

### ベースライン（2026-12-03、macOS arm64、無改造）

Rust 1.96.1、Lean 4.35.0。

| 項目 | 結果 |
| --- | --- |
| `cargo build --locked --release -p nocompiler-cli` | 成功 |
| `lake build`（既定ターゲット、576 jobs） | 成功。deprecation などの警告あり。既存の `lean/.lake` キャッシュがある状態で実行 |
| `cargo test --workspace --lib --bins` | 22 スイートで 542 件成功、1 件失敗（下記） |
| `nocompiler safe check examples/typed/sum.s` | 3 関数とも `checked` |
| `nocompiler safe prove examples/typed/sum.s` | `link failed`。`ld.lld` がないため |
| `cargo test -p nocompiler-rv -p nocompiler-typed`（CI `core` の一部） | 16 スイートで 53 件成功、1 件失敗、1 件 ignored。成功のうち一部はオラクル不足で `SKIPPED` を出力しただけ |
| `verify.sh`、`safety_oracles_`、`a64-rust-infer.sh`、他クレートの結合テスト、fmt、clippy | 未実行 |

- 単体テストの失敗は `nocompiler-db` の `work::tests`（解析ツールキット側）で、失敗するテストは実行ごとに変わる。原因は推定で、テストが時刻とプロセス ID から一時ディレクトリ名を作り、macOS の時刻がマイクロ秒精度（失敗時の名前の末尾が `000`）なので並列テストが衝突する。`--test-threads=1` では 10 回すべて 49 件成功。
- 結合テストの失敗は `nocompiler-rv` の `decoder_agrees_with_llvm_mc`。原因は推定で、手元の LLVM 23.1.7 は無効な命令語を 2 バイト単位で読み飛ばすため、テストの 1 語 1 行の対応がずれる。CI は Ubuntu 24.04 の LLVM を使う。
- オラクル：`llvm-mc`、`clang`、`llvm-objdump`（`/opt/homebrew/opt/llvm/bin`）、`z3`、`jq` はある。`ld.lld`、`qemu-riscv64`、Sail エミュレータ、Docker はない。
- ESP-IDF と `riscv32-esp-elf` は未導入。
- したがって、RV64 / AArch64 の Lean 証明経路を CI の `core` ジョブと同じ範囲で確認できていない。Lean を変更する Phase 2 より前にオラクルを揃える必要がある。

### CI のベースライン（2026-12-03、`32db3ea2`、draft PR #1、コード変更なし）

`check`、`core`（約 21 分）、`test`、`macos`、`determinism`、`recall`、`installer`、`typed-plan`、`rust-typed` が成功。`typed-smoke` と全回帰の 3 シャードは差分が文書だけのためスキップ。ローカルで失敗した 2 件は CI では成功した。

- `core` の `nocompiler-rv` では、qemu と Sail の意味論照合が `SKIPPED` を出力して `ok` になる。必要なツールは導入されているので、原因は推定で、elan が `--default-toolchain none` のため、`lean-toolchain` のないクレートのディレクトリで `lake --version` が失敗する。RV64 の意味論は CI で照合されていない前提で扱う。
- RV32 の意味論照合は、ツール不足を失敗として扱う形で Phase 3 に追加し、Phase 4 に入る前のゲートにする。
  - 実装済み：`core` では `NOCOMPILER_REQUIRE_RV32_ORACLES=1` により、lake、clang、ld.lld、qemu-riscv32 が欠けると RV32 のテストが失敗する。この変数のない環境（`test` ジョブや手元）では `SKIPPED rv32 ...` を出して通る。

### Phase 3 で分かったこと

- 手元の Rust は 2026-12-03 に 1.100.1 へ更新した（CI と同じ版）。1.96.1 で出ていたワークスペースの clippy エラー 8 件は、1.100.1 では出ない。
- `.gitignore` に `*.elf` があるので、ELF のテスト用ファイルは `git add -f` で追加する。
- CI の LLVM は 18.1.3。`check-decode.py` は、古い llvm-mc が仕様と違って逆アセンブルする符号（RV32 のシフト量 32 以上、`c.lui` の予約と HINT）を、版とクラスを限って受け入れ、件数を表示する。
- `rv32-fixture.yaml` は、そのファイルか `examples/rv32/esp-idf/` を変えたコミットを push したときだけ走る（ESP-IDF のコンテナは約 4GB）。
- Phase 3 までは `safe check` / `prove` / `verify` / `equiv` は riscv32 を終了コード 3 で拒否し、読み出し専用の `nocompiler safe disasm FILE --function SYM [--lean]` だけが動いた。Phase 4 で `safe check` と `safe prove` が ELF32 の関数について動く。他のコマンドは今も拒否する。

## 本家の記述と実態の食い違い

このフォークでは修正していない。

- `docs/isa/trust.md` と `lean/NoCompiler/Isa.lean` は `decode_encode` を証明済みの定理として挙げるが、`lean/` にその定理の宣言はない（2026-12-03、全 `.lean` を検索）。RV32 のデコーダの根拠は `llvm-mc` との照合で、この定理に依存しない。
- `trust.md` は RV64 の意味論を qemu と Sail で照合すると述べるが、このフォークの CI では上記のとおり `SKIPPED` になる。

## 判断ポイントの記録

人間が下した判断と理由を追記する。覆す場合は元の行を残し、経緯を書き足す。

| 日付 | 論点 | 決定 | 理由 |
| --- | --- | --- | --- |
| 2026-12-03 | AGENTS.md の初版 | 承認し Phase 0 へ進む | |
| 2026-12-03 | リポジトリの公開範囲 | private ミラー `selphie-til/NoCompiler-rv32` に移す | 公開フォークは private にできない |
| 2026-12-03 | 検証環境 | GitHub Actions を使う。`lld`、Linux VM、ESP-IDF はローカルに導入しない（必要になれば改めて相談） | |
| 2026-12-03 | CLAUDE.md | `@AGENTS.md` だけの CLAUDE.md を置く | 後続セッションが AGENTS.md から始めるため |
| 2026-12-03 | 語長 | RV64 に触れない RV32 サブツリーを新設 | AArch64 の前例。64 ビット上への埋め込みは RV64 の信頼の根拠への変更が必要 |
| 2026-12-03 | C 拡張 | C 命令もモデル化する（推奨案「対象は C なし」は不採用） | コンパイラの既定出力をそのまま検査するため |
| 2026-12-03 | 対象範囲と対象バイナリ | `safe` を先行し、実ファームウェア ELF の関数を証明する | 実機で動くバイト列についての定理にする |
| 2026-12-03 | 環境モデル | 割り込み、他タスク、DMA の仮定を `trust.md` に明記。`ecall` と周辺レジスタは未対応 | 健全性証明の範囲を保つ |
| 2026-12-03 | A 拡張、ABI | 推奨の既定（A は未対応、ILP32 の整数とポインタ）で進め、異議なし | |
| 2026-12-03 | ESP-IDF の ELF の用意 | CI（`rv32-fixture.yaml`、`espressif/idf:v6.1.1`）でビルドし、テスト用ファイルとしてコミットする | 手元に ESP-IDF を入れない方針のまま、実物の ELF で試すため |
| 2026-12-03 | `ci.yaml` への RV32 の検査 | `core` に追加する（`check-decode.py`、qemu-riscv32 との照合、ツール不足は失敗） | 本家のファイルを変えるが、照合が黙ってスキップされるのを防ぐため |
| 2026-12-03 | RV64 の照合が CI で `SKIPPED` になる件 | 記録だけにして直さない | このフォークの目的の外 |
| 2026-12-03 | `safe disasm` の新設 | 承認 | RV32 の関数を CLI から読み出す唯一の手段（Phase 3） |
| 2026-12-03 | riscv32 を拒否するときの終了コード | 3（既存の target 不一致と同じ） | |
| 2026-12-03 | Phase 4 の進め方 | 設計案（選択肢と推奨案）を先に出し、承認後に着手する | 最も重いフェーズのため |
| 2026-12-03 | Phase 4 の方式 | (c) RV32 専用の狭い検査器と健全性証明を作り、段階的に広げる。語長に依存しない共有部分（Typed の構文、Presburger、Core）は AArch64 と同じく import する。RV32 の機械モデルは RV64 を import しない | [`docs/rv32/phase4-design.md`](docs/rv32/phase4-design.md)。(a) は RV64 の信頼の根拠を変え、(b) は約 14,800 行の複製になる |
| 2026-12-03 | 注釈の渡し方 | 関数ごとの `.ann` ファイル（`safe annotate` の形式、`.L<sym>_<オフセット>` のラベル）。命令列は ELF から直接読む | ファームウェアの関数にはアセンブリのソースがない |
| 2026-12-03 | ILP32 の入口と保存レジスタ | ra は 2 バイト境界、sp は 16 バイト境界。sp、gp、tp、s0–s11 を保存する | RV64 の Spec にそろえる。ESP-IDF が gp/tp を書き換えるかは未確認 |
| 2026-12-03 | Phase 4 の範囲 | U1〜U6 で葉関数（`nc_*` の 3 関数）を `proved` にするまで。署名は安全性のみ。生成する定理に `Meets` を明示する。ストア、スタックフレーム、関数呼び出しは 1 つずつ別に判断する | 呼び出し先の契約が空虚になる問題を先に解く必要がある |
| 2026-12-04 | Phase 4 の後の方向 | 検査器を広げる。ストア（U7）、スタックフレーム（U8）、関数呼び出し（U9）を 1 つずつ設計し、判断を仰ぐ | 実機の関数のほとんどはフレームか呼び出しを持つ |
| 2026-12-04 | Phase 6 前半 | `nc_*` の 3 関数の `proved` で完了と記録する | |
| 2026-12-04 | 前提が矛盾した署名 | 前提を満たす入口状態が存在することの証拠を、生成するモジュールに定理として加える。次の作業の最初に行う（完了 2026-12-04、`pre_sat`。[`docs/rv32/phase4-design.md`](docs/rv32/phase4-design.md) の「pre_sat の完了」） | 矛盾した `.ann` でも `proved` になり、結果が空虚になるため |
| 2026-12-04 | U7〜U9 の順序 | 完了（2026-12-04、U9c の CI run `47309542681`）。U7（ストア）→ U8（フレーム）→ U9（呼び出し）。各単位で CI を通してから次へ | [`docs/rv32/phase5-widening-design.md`](docs/rv32/phase5-widening-design.md) |
| 2026-12-04 | U7 のフィールドと Q8 | 完了（2026-12-04、U7）。書き込み可能なバイト範囲もフィールドなしに限る。Q8 は保留。共有の Typed は変えない | |
| 2026-12-04 | 現在の sp より下 | 完了（2026-12-04、U8-1）。「現在の sp より下には触らない」を定理で述べる（RV32 の Step/Spec の変更） | 割り込みがそこに書き込むため |
| 2026-12-04 | U9 の方針 | 完了（2026-12-04、U9a〜U9c、CI run `47309542681`）。コードをセグメントのリストにする（RV32 の信頼の根拠の変更）。閉じた集合を `proved`、その後に実際のバイト列上の契約を仮定する `proved_assuming`。ROM を呼ぶものと、到達しうる戻らない関数への呼び出しは拒否する | 呼び出し先の契約が空虚になる経路 P1〜P5 を避けるため |
| 2026-12-04 | 割り込みと sp の上げ下げ | 完了（2026-12-04、U8-5、CI run `47267606172`）。sp を上げる命令の後、新しい sp より下になったバイトを任意の値とする（RV32 の Step の変更）。U8-1 の「現在の sp より下には触らない」に加える | sp を上げて下げ直す間に割り込みが書き換えたスロットを読む経路を、検査器の規則ではなく定理で除くため |
| 2026-12-04 | 割り込みの残る穴 | 完了（2026-12-04、U8-6、CI run `47279790591`）。U9 の前に U8-6 として定理で閉じる。(1) sp をスタック領域の上端（入口の sp）より上げる命令はステップとして認めない。(2) sp を下げたときも、新しく sp 以上になったスタックのバイトを任意の値とする | 検査器の規則ではなく定理で、割り込みが sp より下に書く環境を扱うため |
| 2026-12-04 | sp の一周 | 完了（2026-12-04、U8-6、CI run `47279790591`）。Step の `spOk` に下限（スタック領域の下端以上）も加える（U8-6 の続き） | sp が 2^32 をまたいで 0 に戻ると、モデルではスロットが残るが実機では割り込みの退避領域と重なりうるため |
| 2026-12-04 | `proved_assuming` の終了コード | 0（`proved` と同じ）のまま | RV64 の `safe prove` とそろえる。`--assume` を書くことが仮定を受け入れる意思表示になる |
| 2026-12-04 | U9 の後の方向 | 完了（2026-12-04、[`docs/rv32/coverage.md`](docs/rv32/coverage.md)、`scripts/rv32/coverage.py`）。まずテスト用の ELF の全関数について、今の検査器が拒否する理由を機械的に数える（コードは変えない）。その結果から次に広げる規則を選ぶ | |
| 2026-12-04 | 次に広げる規則 | 完了（2026-12-04、U10、[`docs/rv32/u10-arith.md`](docs/rv32/u10-arith.md)。CI run `47339964722` で検証のジョブはすべて成功。結果をまとめる `rust-typed` だけが Actions の無料枠切れで起動しなかった）。算術命令の規則をそろえる（U10）。信頼の根拠は変えない | 推定で候補が 77 から 106 に増え、他のどの規則の前提にもなる |
| 2026-12-04 | 測定で証明した 6 関数 | CI のテスト（`safe_prove_proves_firmware_functions`）に入れる | 今後の変更でも実際のファームウェアの関数が証明できることを確かめ続けるため |
| 2026-12-04 | Actions の無料枠切れ | 枠が回復するまで作業を止める。push もしない | 課金はしない方針のため。再開時は、次に広げる規則（周辺レジスタ、読み出したポインタ、グローバル変数など。[`docs/rv32/coverage.md`](docs/rv32/coverage.md)）を選ぶところから |
| 2026-12-05 | 作業先の公開範囲 | `selphie-til/NoCompiler-rv32` を public にし、作業を再開する（2026-12-03 の「private ミラーに移す」と 2026-12-04 の「作業を止める」を覆す） | public リポジトリでは標準の GitHub-hosted runner が無料のため |
| 2026-12-05 | 再開後の作業（「続きをひたすらやって」） | 信頼の根拠と共有の `Typed` を変えない規則だけを進めた。U11（終わらない callee への呼び出しを、型の事実で到達不能な点に限り受理する。U9 で承認済みの (n1)、[`docs/rv32/u11-noreturn.md`](docs/rv32/u11-noreturn.md)、CI run `47466702345`）、U12（閉じた集合と `--assume` の callee への末尾呼び出し、[`docs/rv32/u12-tail.md`](docs/rv32/u12-tail.md)、CI run `47471286089`）、U13（比較の分岐が事実を足す、[`docs/rv32/u13-branch-facts.md`](docs/rv32/u13-branch-facts.md)、CI run `47474878935`）。候補は 106 から 123、`proved` の関数は 28 | 周辺レジスタ、読み出したポインタ（Q8）、グローバル変数、ROM の契約は信頼の根拠か共有部分を変えるので、人間の判断を待つ |
| 2026-12-05 | 次に広げる規則 | 周辺レジスタ（U14）。[`docs/rv32/u14-periph-design.md`](docs/rv32/u14-periph-design.md) | 推定の増分が最大（上限 +51、設計の精査で +32〜42） |
| 2026-12-05 | U14 の方式 | 推奨案一式：(a) 大域の窓 `0x60000000..0x600CFFFF`（`.ann` と `Meets` の形は変えない）、(h) 値の変化は `Perm.Havoc` の拡張で入れる、書き込み禁止の表（命令取得、DMA、権限、割り込み、ウォッチドッグ、監視のブロック）を信頼の根拠の定数に置く、窓へのアクセスは `lw`/`sw` だけ、発見法と計測の窓を `0x600CFFFF` までに狭める、読んだ値で決まる終わらない経路とポーリングは扱わず記録する、`HwIoStep` を定義する | RV32 の信頼の根拠の変更（仮定 IO-1〜IO-3） |
| 2026-12-05 | 周辺レジスタを借用として書く抜け道 | `Sig.Pre` に「借用の範囲とスタック領域が窓と交わらない」を足して定理の前提で塞ぐ（U14 の最初の単位） | 設計の調査で、周辺の番地を借用にした `.ann` が `proved` になり、実機では偽の主張になると分かったため |
| 2026-12-05 | U14 の完了 | 完了（U14a〜U14d。CI run `47483397329`、`47486378629`、`47489954984`、`47502119543`）。候補は 123 から 158、U14 で `proved` にした関数は 27。CPU_APM の禁止範囲は MODEM_SYSCON と MODEM_LPCON を含んだまま（狭めても今は増えない、U14c で計測） | [`docs/rv32/u14-periph-design.md`](docs/rv32/u14-periph-design.md) の「U14 のまとめ」 |
| 2026-12-05 | U14d の発見法（AI の判断、2026-12-05 に人間が承認） | `--assume` の発見法は、定数の番地のアクセスごとに `InstrOk` と同じ条件を見る（設計案の「禁止ブロックの定数を作る callee を拒否」から変更）。窓の読み出しがループの中にある callee も拒否する | 字義どおりの規則は MSPI1 へのストアを通し、BUS_MONITOR の読み出しを拒否するため。設計案の P5 の意図（読み出しは許し、書き込みを拒むブロックは拒否）に従った。発見法は定理の外 |
| 2026-12-05 | U14 の後に広げる規則 | グローバル変数（SRAM と `gp` 相対の大域）。まず設計案と選択肢を出す | 推定の増分が最大（上限 +34） |
| 2026-12-05 | U15 の方式 | 推奨案一式（[`docs/rv32/u15-globals-design.md`](docs/rv32/u15-globals-design.md)）：(a) `.ann` の `global SYM ro\|rw` 行（Rust が定数の範囲の借用に展開、共有の Typed は変えない）、(h1) 定数の範囲の能力のバイトは各ステップの後に任意（RV32 の信頼の根拠の変更、補題 `havoc_widen`、`pre_sat` は `ro` の定数の範囲もコードと比べる）、`gp` は署名の `in gp: int(__global_pointer$)`、大域の能力を持つ callee は呼び出し元が覆うときに許す（`--assume` も同じ）、パラメータを番地に固定した借用は Rust で拒否して `global` 行に書き換える、名指せるのは大きさのあるオブジェクトのシンボルだけ、`HwIoStep` と同様の遷移を定義する | 割り込みが書く大域（`xTickCount` など）では、排他性の仮定が実機で偽になるため |
| 2026-12-05 | `gp` を書く命令 | 検査器（Lean と Rust）で拒否する（`[gp]`）。書き換えて戻すものも拒否する。環境の仮定にはしない | ESP-IDF の割り込みの入口は `gp` を設定し直さず、ハンドラは `gp` から大域を読み書きするため。失う関数は 0 |
| 2026-12-05 | U15 の完了 | 完了（U15a〜U15d。CI run `47512301922`、`47515786745`、`47524074726`、`47536302561`）。候補は 146 から 181（`CTRL:back-tail` を数える模型で比べる。数えない模型では 158 から 195）。新しい候補 35 のうち 34 を `proved`（`psa_free_key_slot` は Lean の検査が時間内に終わらない） | [`docs/rv32/u15-globals-design.md`](docs/rv32/u15-globals-design.md) の「U15 のまとめ」。計測で、`-Os` の共通の戻り処理への後ろ向きのジャンプ（`CTRL:back-tail`）を検査器がループとして拒否すると分かった |
| 2026-12-06 | U15 の後に進める規則 | `CTRL:back-tail` の修正（U16）。検査器の規則だけで、信頼の根拠は変えない。変える必要が出たら止めて相談する | 推定 +14。ほかの規則を足したときにも効くため先に済ませる |
| 2026-12-06 | U16 の完了 | 完了（CI run `47580941430`）。記録の `tails`（戻り処理の地点の集合、信頼しない手がかり）に入る後ろ向きの辺は測度を要らない。停止は順位の先頭の「各集合に入ったか」で示す。信頼の根拠は変えていない。候補は 181 から 195、実際の 10 関数を `proved` | [`docs/rv32/u16-back-tail.md`](docs/rv32/u16-back-tail.md) |
| 2026-12-06 | U16 の後に広げる規則 | ROM の callee の契約（U17）。まず設計案と選択肢を出す | 推定の増分が最大（上限 +42） |
| 2026-12-06 | U17 の方式 | 推奨案一式（[`docs/rv32/u17-rom-design.md`](docs/rv32/u17-rom-design.md)）：(b) 公開された ROM の ELF（`esp32c61_rev100_rom.elf`、sha256 を固定、`tests/rv32/fixtures/` にコミット）のバイトをセグメントとして読み、閉じた集合は `proved`、`--assume` は `proved_assuming`。仮定 ROM-1（チップの mask ROM がその ELF と同じ。v1.1 で同じかは不明と `trust.md` に書く）。出力と台帳に ROM の ELF 名と sha256。表の項 `__call_X` は Rust が 4 バイトの関数として切り出す。`software_reset` 類は名前で拒否。ROM のデータと `.rodata` の大きさのあるオブジェクトを `global` で名指せる（起動後にヒープになる部分は `ro` だけ）。64 ビット除算は証明を試し、だめなら `--assume`。`ets_delay_us` と UART（抽象的な契約）は U17 の後に決める。CACHE とウォッチドッグなどは拒否のまま | 推定 +42 のうち 23 は今の決定で受理できず、実際の増分は +6〜19。ROM のバイトは公開されていて、今の道具で証明できる |
| 2026-12-06 | U17 の完了 | 完了（U17a〜U17d。CI run `47591723660`、`47604784508`、`47607759667`）。`--rom` で ROM の ELF のバイトをセグメントにし、ROM 関数を含む閉じた集合で 8 関数を `proved`（`cache_hal_get_cache_line_size`、`esp_reset_reason_init`、`esp_clk_cpu_freq` など）。`rtc_time_us_to_slowclk` は 64 ビット除算を仮定して `proved_assuming`。`__udivdi3`/`__umoddi3` は可変シフトの `srl` の型のため証明できない（検査器の規則の変更が要る）。候補は 195 から 203。Lean と信頼の根拠は変えていない（仮定 ROM-1 を `trust.md` に追加） | [`docs/rv32/u17-rom-design.md`](docs/rv32/u17-rom-design.md) の「U17 のまとめ」、[`docs/rv32/coverage.md`](docs/rv32/coverage.md) の「U17 の後」 |
| 2026-12-06 | U17 の後に広げる規則 | 読み出したポインタ（U18、Q8）。まず設計案と選択肢を出す | 推定の増分が最大（上限 +38） |
| 2026-12-06 | U18 の方式 | 推奨案一式（[`docs/rv32/u18-loaded-ptr-design.md`](docs/rv32/u18-loaded-ptr-design.md)）：(a1) 凍ったフィールド（引数の借用に全点で同じ語のフィールド、ストアはフィールドのバイトに触れない、フィールドを持つ関数は呼び出しをしない）。語のフィールドは `RV32/Sem.lean` の今の読み方（4 バイト境界の 4 バイト）に確定し、共有の `Typed` は変えない。`pre_sat` の証拠にメモリを持たせ、フィールドの範囲がコードと交わらないことを確かめる。フィールドのバイトが定数の範囲と交わらないことは検査器が示す。`trust.md` にフィールドを持つ借用の排他性を名前付きの仮定として書く。リストと大域のフィールドは U18 の後に決める。`ioDeny` に PAU を足す。MODEM_SYSCON/LPCON は U18c の最初に TRM で確かめ、命令取得・DMA・権限・リセットに関わらなければ CPU_APM の範囲から除く（当たれば止めて相談） | 推定 +38 のうち今の決定で受理できるのは 10（PMU 6、SPI 2、PAU 2。PAU は禁止に入るので 8）。MODEM を除けば +16。PAU は拒否表の基準（DMA を始めるブロック）に当たる |
| 2026-12-06 | U18c の MODEM と監視ブロック | U18c の調査で MODEM_SYSCON（+0x10）と MODEM_LPCON（+0x24）にモデム内ブロックのリセットのレジスタと用途不明のレジスタがあり、TRM はこの範囲を Reserved としか書かないと分かったため、U18 の方式の「CPU_APM の範囲から除く」を覆す。(a′) 語単位で、対象が書くクロックのレジスタ（SYSCON +0x4、+0x14、LPCON +0x4〜+0xF、+0x18）だけを許し、残りは禁止のまま。電源が切れたモデム領域へのアクセス（IO-2）に根拠がないことを `trust.md` に書く。TRM にある PSARM_MEM_MONITOR（`0x6001A000`、0x1000）を PAU と一緒に `ioDeny` に足す | リセットは命令取得・DMA・権限・リセットの基準に当たる。監視ブロックは MEM_MONITOR と同じ基準 |
| 2026-12-06 | U18 の完了 | 完了（U18a〜U18d。CI run `47628321481`、`47632319466`、`47640508304`、`47654826292`）。凍った語のフィールド（Lean の規則と健全性、Rust、仮定 FIELD-1）で HAL の 24 関数を `proved`（PMU 6、SPI 2、modem_clock 16）。`ioDeny` は MODEM を語単位にし、PAU と PSARM_MEM_MONITOR を足した。候補は 203 から 231（`--rom`）。残る課題：フィールドを持つ文脈を callee に渡す規則、大域のフィールド (d)、リスト (a2)、SPI のフィールドの値は推定 | [`docs/rv32/u18-loaded-ptr-design.md`](docs/rv32/u18-loaded-ptr-design.md) の「U18 のまとめ」、[`docs/rv32/coverage.md`](docs/rv32/coverage.md) の「U18 の後」 |
| 2026-12-07 | U18 の後に広げる規則 | Zicsr（U19）。まず設計案と選択肢を出す | 推定の増分が最大（上限 +20） |
| 2026-12-07 | U19 の方式 | 推奨案一式（[`docs/rv32/u19-zicsr-design.md`](docs/rv32/u19-zicsr-design.md)）：(s1) `State` に CSR の表を足し各ステップの後に任意（`HwStep` は決定的なまま）。(b) 読み出しの表 `cycle`、`mhartid`、`mstatus`、`mtvec`、`mintthresh`、`mintstatus`、書き込みの表は `mintthresh`（0x347）だけ。上げる書き込みも下げる書き込みも認め、仮定 CSR-3（閾値を下げて割り込めるのはハンドラを登録して許可した線だけ）を書く。仮定 CSR-1（M モード、ESP-TEE なし）、CSR-2（表の CSR の読み出しに副作用なし）。CSR の番号は 4096 個すべて復号し、許すものは `Step.lean` の表に置く（`llvm-mc` と全数照合）。`ets_delay_us` は U19 で扱わない。`wfi`、`fence`、`ebreak`、`mret`、`ecall` は拒否のまま | 推定 +20 のうち +12。C61 の割り込みの抑止は CLIC の `mintthresh`。`mintthresh` は割り込みとハンドラの結び付けを変えず、今の割り込みの仮定が安全側で覆う |
| 2026-12-07 | U19 の完了 | 完了（U19a〜U19d。CI run `47718902240`、`47731136289`、`47742645355`）。`Instr.csr` と `State.csr`（各ステップの後に任意）、`InstrOk` の CSR の表、仮定 CSR-1〜3。CSR の読み出しと `mintthresh` への書き込みで 13 関数を `proved`（`vPortEnterCritical`、`periph_rcc_*`、`esp_log_timestamp`、ROM の `esprv_intc_int_set_threshold` など）。SYSTEM 命令は LLVM 23 と CI の LLVM 18 で全数照合。候補は 231 から 243（`--rom`）。`ets_delay_us`（`mcycle` の待ち）は扱わない | [`docs/rv32/u19-zicsr-design.md`](docs/rv32/u19-zicsr-design.md) の「U19 のまとめ」、[`docs/rv32/coverage.md`](docs/rv32/coverage.md) の「U19 の後」 |
| 2026-12-07 | U19 の後に広げる規則 | 生きた経路の終わらない呼び出し（U20）。まず設計案と選択肢を出す | 推定の増分が最大（上限 +31） |
| 2026-12-07 | U20 の方式 | 推奨案一式（[`docs/rv32/u20-noreturn-design.md`](docs/rv32/u20-noreturn-design.md)）：(n2) 「契約どおり戻るか、停止の番地に着く」。`DoneOrStop`、`VerifiedImgStop`、`MeetsStop` を今の定義の横に足し、今の定理の文面と意味は変えない（RV32 の信頼の根拠の変更）。停止の表はファームウェアの `abort` と `__assert_func` だけ（番地で引く。`esp_restart` と ROM の `abort` は入れない）。停止の列は関数ごと（生きた点で呼ぶ停止と callee の列の和）。仮定 ABORT-1 と、停止の経路が書くものは覆わないことを `trust.md` に書く。停止しうる関数の結果は新しい状態 `proved_may_stop`（終了コード 0、行と台帳に停止の名前と番地）。`proved` は「必ず戻る」のまま。必ず停止する関数は署名が `ensures false` のときだけ受理。`--assume` の callee も停止の列を持てる。`coverage.py` で `CALL:stop` を分ける | 推定 +31 のうち実際は +27（5 は必ず停止）。assert は大域や周辺レジスタの値で決まり前提では除けない。ファームウェアの `abort` は `panic_abort` の `j .` で止まり呼び出し元に戻らない |
| 2026-12-08 | U20 の完了 | 完了（U20a〜U20d。CI run `47757301117`、`47826147759`、`47875756383`、`47881362232`）。`DoneOrStop`、`VerifiedImgStop`、`MeetsStop` を今の定義の横に足し（今の定理は不変）、停止の呼び出しと停止しうる callee（`--assume` も）を受理。23 関数を `proved_may_stop`（`vPortExitCritical`、`esp_clk_xtal_freq`、`periph_rcc_*_exit`、`xQueueGetMutexHolder` など）。候補は 243 から 270（`--rom`）。停止の経路そのものは検証しない（ABORT-1） | [`docs/rv32/u20-noreturn-design.md`](docs/rv32/u20-noreturn-design.md) の「U20 のまとめ」、[`docs/rv32/coverage.md`](docs/rv32/coverage.md) の「U20 の後」 |
| 2026-12-08 | U20 の後に広げる規則 | 周辺レジスタの残り（U21）。まず設計案と選択肢を出す | 推定の増分が最大（上限 +16） |
| 2026-12-08 | U21 の方式 | 推奨案一式（[`docs/rv32/u21-periph-rest-design.md`](docs/rv32/u21-periph-rest-design.md)）：`ioDeny` を語単位で開ける。CACHE +0x16C、MSPI0 の XTS_DESTINATION +0x344・XTS_DESTROY +0x354・XTS_PSEUDO_ROUND_CONF +0x38C、INTPRI +0x90（FROM_CPU_0）。INTPRI には仮定 IO-4（関数が起こす CPU 間割り込みのハンドラは戻る）を `trust.md` に書く（RV32 の信頼の根拠の変更）。I2C_ANA_MST の ANA_CONF1、MMU_ITEM_INDEX、XTS_RELEASE は禁止のまま。CLIC の窓と語より小さいアクセスは採らない。`coverage.py` のポーリングの見落としと保存レジスタのループ変数は U21d で直し、前後の数を記録する | 推定 +16 のうち検査器で確かめた上限は 13、この決定で +7（模型）。MMU_CONTENT、MSPI1 の suspend、APM は禁止の基準に当たる |
| 2026-12-08 | U21 の完了 | 完了（U21a〜U21d。CI run `47997629650`、`48000875493`、`48005515140`）。`ioDeny` から 5 語を開け（項目は 24 から 29）、仮定 IO-4 を `trust.md` に追加。`proved` 5 関数（`esp_cache_err_clear_active_err`、`panic_clear_active_interrupts`、`spi_flash_encryption_hal_enable`/`destroy`/`enable_pseudo_rounds`）、`proved_may_stop` 2 関数（`esp_crosscore_int_send`、`_yield`）。候補は 270 から 277（`--rom`）。`coverage.py` のポーリングの見落としを直し、`LOOP:kept` を足した（候補の数は不変）。U21d で、`mmu_hal_vaddr_to_paddr` の `[edge]` は `.ann` の書き方が原因と分かり、MMU_ITEM_INDEX を開ければ 1 関数増える見込み（問 3 の「増える関数なし」を訂正。開けるかは未決） | [`docs/rv32/u21-periph-rest-design.md`](docs/rv32/u21-periph-rest-design.md) の「U21 のまとめ」、[`docs/rv32/coverage.md`](docs/rv32/coverage.md) の「U21 の後」 |
| 2026-12-08 | MMU_ITEM_INDEX | 今は開けない | 増分は 1（`mmu_hal_vaddr_to_paddr`）で、書き込みの副作用の根拠がヘッダだけ。TRM に記述がない |
| 2026-12-08 | U21 の後に広げる規則 | callee に能力を渡す（U22）。まず設計案と選択肢を出す | 単独で +12（スタックの番地込み +18）。阻害要因として持つ関数が最も多く（206〜263）、停止の経路の検証（n4）の前提にもなる |
| 2026-12-08 | U22 の方式 | 推奨案一式（[`docs/rv32/u22-callee-cap-design.md`](docs/rv32/u22-callee-cap-design.md)）：(L1) フィールドのない引数の借用、(L2) フィールド、(L3) スタックの範囲を callee に貸す。Spec、Step、Sem、共有の `Typed` は変えない（スタックを貸す `Nest` の変種は `Call.lean` に置く）。U18 の「フィールドを持つ関数は呼び出しをしない」を覆し、`rw` で貸す範囲が呼び出し元のフィールドの語と交わらないときに呼び出しと末尾呼び出しを許す（元の決定は U18 の方式の行に残す）。`trust.md` に LEND-1（貸した範囲を、呼び出し元の実行中にほかの主体が書かない）を書き、借用のパラメータを含む値をメモリに書く callee にスタックを貸すことを Rust の発見法で拒否する。大域を貸すこと（L4）と `--assume` の callee への借用は拒否のまま。`rw` で貸した範囲は戻った後は任意の値。ROM の同名の関数は `--function rom:NAME`、`--assume rom:NAME=FILE` で名指す。模型の直しは U22d。join で保存レジスタに型を書けない件は記録だけ | 推定 +18 のうち、検査器で確かめて貸す規則だけで増えるのは 7（277 から 284、`--rom`）。停止の経路（n4）は U22 では届かない |
| 2026-12-08 | 規則を広げる作業の終わり | テスト用の ELF の全関数（851、別名を除く）を目標に広げ続ける。Phase 6 の後半より先に行う | 候補は 277（33%）、`coverage.py` の既知の規則をすべて足しても 482（57%）。残りは模型が分類していない理由で止まっているので、U22 の後にまず分類する。ABI の関数でないもの（`_vector_table` など）は、拒否の理由を記録して数から外すかを都度相談する |
| 2026-12-09 | U22 の完了 | 完了（U22a〜U22d。CI run `48026181236`、`48065767183`、`48075592196`）。(L1)(L2)(L3) で 7 関数を `proved`（`systimer_hal_init`、`esp_task_wdt_impl_*` の 3 つ、`modem_clock_modem_*_fe_configure` の 2 つ、`esp_panic_handler_disable_timg_wdts`）。ROM の `wdt_hal_*` も同じ集合で `proved`。Spec、Step、Sem、共有の `Typed` は不変で、仮定 LEND-1 を `trust.md` に追加。候補は 277 から 288（`--rom`、模型の直しを含む）。既知の規則の上限は 482 のまま。上限の外の 369 はすべて模型が理由を名指せ、323 は callee の連鎖で `LOOP:list`（`vListInsert` など）、`LOOP:poll`（`vPortYield` など）、ROM の `RULE:jal-link`、`LOOP:counter`（`ets_delay_us`）に着く。U22b のウォッチドッグの 3 関数は TIMG0 だけ（タイマーの番地を引数にすると Lean の検査が時間内に終わらない） | [`docs/rv32/u22-callee-cap-design.md`](docs/rv32/u22-callee-cap-design.md) の「U22 のまとめ」、[`docs/rv32/coverage.md`](docs/rv32/coverage.md) の「U22 の後」 |
| 2026-12-09 | U22 の後に広げる規則 | 止まらなくてもよい結果の状態（U23）。U20 の `proved_may_stop` と同じく今の定理の横に足し、ループが終わらなくてもそれまでの実行がメモリ安全であることを述べる。まず設計案と選択肢を出す | 上限の外の 369 のうち 323 は callee の連鎖で、終わることを示せないループ（`LOOP:list`、`LOOP:poll`、`LOOP:counter`）か ROM の `RULE:jal-link` に着く。3 種類のループをまとめて扱え、上限は 482 から最大 649（`jal t0` を含む） |
| 2026-12-09 | U23 の方式 | 推奨案一式（[`docs/rv32/u23-may-loop-design.md`](docs/rv32/u23-may-loop-design.md)）：(m1) `Core.ExecP` の上の `VerifiedImgP`、`MeetsP` を今の定義の横に足す（今の定理の文面と意味は不変、RV32 の信頼の根拠への追加）。(k1) 署名が `isPartial` の関数だけ、ループの頭への後ろ向きの辺で測度を落とす（共有の `Typed.Sig` の既存の旗、今のモジュールはバイト単位で不変）。(o1) `.ann` の `#: partial fn` で明示し、partial な callee を呼ぶ関数も partial。(s1) `decreases` を書かないループ。(v1) 空虚さは Rust の発見法で防ぐ（どの生きた点からも ret、末尾呼び出し、停止のどれかに行けること。`ensures false` は除く、定理の外）。`--assume` の callee も partial を持てる。新しい状態 `proved_may_loop`（終了コード 0、優先は `proved_assuming` > `proved_may_loop` > `proved_may_stop` > `proved`）。CSR の読み出しの表に `mcycle`（0xB00）を足す（信頼の根拠の表の変更、仮定 CSR-2 の範囲）。`RULE:jal-link` は別の単位。証明は AArch64 と同じく複製する。`trust.md` に主張しないことを書く。Lean の判定を関数ごとに分ける件は U23 の後に別の単位で決める | 今の増分は +14（`LOOP:poll` 5、`LOOP:poll-loaded` 2、`mcycle` 7、模型）。後の規則と合わせて上限は 482 から 557（`jal t0` 込み 649） |
| 2026-12-09 | U23 の完了 | 完了（U23a〜U23d。CI run `48203886749`、`48210346194`、`48238894256`）。`VerifiedImgP`、`MeetsP` を今の定義の横に足し（今の定理は不変）、`#: partial fn`、partial な callee と `--assume`、CSR の読み出しの表に `mcycle`。ファームウェアの 11 関数（`vPortYield`、`*_poll_cmd_done`、`rtc_clk_cpu_freq_to_xtal`、`rtc_dig_clk8m_enable` など）と ROM の 7 関数（`ets_delay_us`、`ets_efuse_read` など）を `proved_may_loop`。候補は 288 から 302（`--rom`）。`pvt_func_enable`、`pvt_auto_dbias_init`、`rtc_clk_cpu_freq_to_pll_160_mhz` は検査器が受理するが Lean の検査が時間内に終わらない（1 関数の `Fn.check` が遅く、関数ごとに分けても直らない）。上限は 482 から 557（`jal t0` 込み 649）。残りの 202 のうち 164 は、検査器が拒否する 14 関数の呼び出しの循環（`esp_log`、`pvPortMalloc`、`heap_caps_*` など）に着く | [`docs/rv32/u23-may-loop-design.md`](docs/rv32/u23-may-loop-design.md) の「U23 のまとめ」、[`docs/rv32/coverage.md`](docs/rv32/coverage.md) の「U23 の後」 |
| 2026-12-09 | U23 の後に進める単位 | 大きい関数の Lean の速度（U24）。まず原因を測り、設計案と選択肢を出す。生成するモジュールの文面か監査する定理の一覧が変わる場合は、設計案で改めて確認する | 検査器が受理する 4 関数（`pvt_func_enable`、`pvt_auto_dbias_init`、`rtc_clk_cpu_freq_to_pll_160_mhz`、`pmu_lp_system_init`）で Lean の検査が時間内に終わらない。`pvt_func_enable` の集合は、関数ごとに分けても、その 1 関数の `Fn.check` が 900 秒で終わらなかった（測定）。大きい関数はどの規則でも同じ問題に当たる |
| 2026-12-12 | U24 の方式 | 推奨案一式（[`docs/rv32/u24-kernel-speed-design.md`](docs/rv32/u24-kernel-speed-design.md)）：(a1) 案 A2（`RV32/Check.lean` と `RV32/Sound/` 内部の高速化：健全な区間・整除評価、メモリアクセスの 2 パス化、遅延 `fieldTy`、1 変数リネーム＋正規化不等式一致の高速 `edge`、`fold`-first `ent`。既存出力・`audit`・共有 `Typed`・信頼の根拠は不変）、(b1) 案 B1（Rust 側での死変数事実の剪定。死変数のない関数はバイト同一、`audit`・定理文面・共有 `Typed`・信頼の根拠は不変）。定理分割 (p0)、証明書テーブルと共有 `Typed` (c0)、2 プロセス公理監査 (d0) は U24 では入れず、疎ブロック実行 (b4) も U24 の範囲外とする。U24a（A2）→ U24b（B1）→ U24c（対象関数の実証・回帰・文書）の順に 1 単位ずつ CI を通して進める | 128 GB Windows（Lean 4.35.0）での再実測・試作・独立監査により、A2 のみで本番 CLI が 4 GiB で 6/9・16 GiB で 8/9 を通過し、B1 追加で `pmu_hp_system_init` の `def types` エラボレーション失敗を解消して 16 GiB で全 9/9 が通過すると確認できたため。共有 `Typed` と信頼の根拠を変えない最小構成 |
| 2026-12-12 | U24a・U24b の完了 | U24a（`a1e6f2db`、CI run `48900243108`）で RV32 の Lean 検査を高速化。U24b（`c354f886`、`3b3895a6`、CI run `48955165146`）で不要な範囲条件を Rust の出力から削除。U22 の比較対象 197 集合（`partial` なし）のうち 90 集合は出力がバイト単位で一致し、107 集合は縮小。全 197 集合と U24 の 9 集合をローカルで再証明した | `freshAt` が変わると複数出力の呼び出しなどが拒否されるため、必要な変数を逆向きに伝播する。整除条件は別の変数の証人を探すときに使うので残す。[実装結果](docs/rv32/u24-kernel-speed-design.md) |
| 2026-12-12 | U24c の実証 | 比較用の `nc_sum` と追加 8 集合をリポジトリ内の ELF と注釈から再証明。U23 で時間切れだった PVT・PLL は `proved_may_loop`、PMU の 2 関数は `proved_may_stop`、`psa_free_key_slot` と TIMG0・TIMG1 の 2 通りの契約は `proved`。模型の候補は 302 / 851 のまま | [再実行の手順](docs/rv32/coverage.md#u24c-の再実行)。追加 8 集合のうち 5 集合は通常の CI で証明し、残り 3 集合は `--include-ignored` で 16 GiB 上限の証明を実行する |
| 2026-12-12 | U24 の完了 | U24c（`327153c8`、`a50a99cf`）の [CI run 48958171442](https://github.com/selphie-til/NoCompiler-rv32/actions/runs/48958171442) が成功。RV32 CLI は CI で 49 件成功、16 GiB の 1 件は対象外。Windows で `--include-ignored` を指定し 50 件すべて成功 | PSA は 22 を含む契約、PMU HP は各要素の大きさに合わせた借用で証明した。U24a〜c で信頼の根拠と共有の Typed は不変 |
| 2026-12-12 | U25 の受理範囲 | [案 A](docs/rv32/u25-indirect-design.md) を承認。入口契約から行き先が 1 個に決まる通常・末尾呼び出しを閉じた集合で扱う | 既存の Lean 規則で検査する。複数候補、関数内ジャンプ、大域の不変性は別に判断する |
| 2026-12-12 | U25a の完了 | `b077adc9` の [CI run 48964078943](https://github.com/selphie-til/NoCompiler-rv32/actions/runs/48964078943) で全 11 チェック成功。既存の割り込み処理の証明がメモリ不足と報告されたため、同じコミットで core を再実行した | `target` が指定する辺を集合構築に加え、レジスタ型から得る行き先と照合する。Lean の規則は不変。検証用に選んだ呼び出し先はファームウェアの実証件数に含めない |
| 2026-12-13 | U25b・U25c の完了 | C のコールバックと TLS を使う lseek の閉集合を証明。最終 `b1b194b0` で全 11 チェック成功 | [実証と限界](docs/rv32/u25-indirect-design.md) |
| 2026-12-13 | U27 の受理範囲 | 固定 ROM の保存・復元ヘルパーだけを対象に、実バイトを Lean で検査できる場合に限り承認。共有 Typed と信頼境界を維持 | [U26 の調査](docs/rv32/u26-rom-links.md)から [U27 の USB 問い合わせ](docs/rv32/u27-rom-frame.md)を選定。一般の `jal t0` は拒否を続ける |
| 2026-12-13 | U26〜U30 の完了 | `7858717c` で全 11 チェック成功。U30 の 252 集合の判定は `proved` 199、停止先あり 27、ループの可能性あり 25、仮定あり 1 | [再実行手順](docs/rv32/coverage.md) |
| 2026-12-13 | U31 の実証 | 承認済みの固定 ROM ヘルパーと同じ組を使う UART 送信・待ちを追加。本体と両断片の全バイトを照合する。一般の間接呼び出し・共有断片を持つ関数間の呼び出しは拡張していない | [U31 の契約と制限](docs/rv32/u31-rom-uart.md)。番号 2 は MSPI0 を指すため書き込みを拒否 |
| 2026-12-13 | U31 の CI | `bf3f8ea3` の全 11 検査が成功 | |
| 2026-12-13 | U32〜U36 の実証 | 固定 ROM の同じ保存・復元の組を使う 3 本体を追加。受信・周辺読み出し・送信チャネル切り替えの 12 集合を加え、270 集合を再証明した | [契約と再実行](docs/rv32/u32-u36-rom.md)。共有断片を持つ関数間の呼び出しは引き続き拒否する |
| 2026-12-13 | U35 追補（人間の承認） | 固定 ROM の `save_0` と `restore_0` だけ共有を許し、復帰先が呼び出し先の領域外であることを Lean が再検査する。U31〜U36 の一律拒否に例外を追加 | [対象は uart_tx_flush から uart_serial_tx_flush への呼び出し](docs/rv32/u32-u36-rom.md)。共有 Typed と信頼境界は維持 |
| 2026-12-13 | U45（人間の承認） | 型で一意に決まる間接呼び出し先を自動検出し、既存の閉集合と Lean 規則で再検査する | 大域の初期値は仮定しない。共有 Typed と信頼境界は維持 |
| 2026-12-13 | U37〜U47 一括証明 | 851 入口のうち自動推論で 175、既存注釈と ROM を併用して 287 を証明。フィールド経由の借用の推論は要確認に分ける | [再実行・契約・内訳](docs/rv32/u37-u47-batch.md)。直前の U35 追補 `7afc574` は CI 11 件成功 |
| 2026-12-13 | U48〜U60 の計測 | 851 入口中、自動推論のみで 188、既存注釈と ROM 併用で 288。U53〜55 と U57 の受理拡大は未実施 | [実測と検査範囲](docs/rv32/u48-u60-batch.md)。U47 の `5c6340a4` は CI 11 件成功 |
| 2026-12-14 | U53〜55 の受理拡大 | 固定 ROM の実バイトが一致する共有断片と、Lean が行き先を全件検査する関数内ジャンプを承認 | [追補](docs/rv32/u48-u60-batch.md#追補)。共有 Typed と信頼境界を維持 |
| 2026-12-14 | U57 の相互再帰 | 明示的な partial 契約の閉集合で有限スタックの安全性を Lean が示せる場合だけ承認。隣接するスタック消費 0 の末尾循環を実装 | 循環を仮定に置かず入口ごとに検査 |
| 2026-12-14 | U66〜80 | 承認済みの固定 ROM 断片の実バイト照合を 4 組に拡張。通常呼び出しの事前条件に、既存の入口条件から Lean が導いたスタックの整列と上下限を使うことを承認。共有 Typed、機械モデル、信頼の根拠は維持 | [ヒープの出力ポインタと循環の再検査](docs/rv32/u66-u80.md) |
| 2026-12-14 | U87 可変シフト | 既存の RV32 意味論から表の添字の上限を Lean が証明する場合に限り承認。比較命令とシフト量の関係を検査し、共有 Typed と信頼の根拠は維持 | [U81〜89](docs/rv32/u81-u89.md) |
| 2026-12-14 | U90〜95 周辺レジスタへの書き込み | 現行の禁止範囲を維持。既存規則で検査できた入口だけを数え、目標に届かない場合も実数を示す | [U90〜95](docs/rv32/u90-u95.md) |

## U96〜100 の集計判断（2026-12-14）

人間の判断により、APIが明示的に扱うNULL、長さ0、エラー復帰の経路を従来どおり数え、制限と契約を明示する。同じファームウェア入口は番地ごとに1件とし、ROMは別に扱う。[累計401入口と新規71入口の内訳](docs/rv32/u96-u100.md)。

U101〜106 も同じ基準で [10入口を追加し、累計411入口](docs/rv32/u101-u106.md)。要素サイズ0のキューセットは参考扱いとして除外した。

## U107〜113 の判断（2026-12-14）

既存の RV32 意味論から Lean で健全性を示せる算術・分岐・スタックの規則と、定数の4バイト不変フィールド内での1・2バイト読み出しを人間が承認した。可変大域の値を固定せず、共有 Typed、信頼境界、MMIO 禁止範囲を維持する。今回は定数演算と符号なし部分読み出しを実装し、[19入口を追加して累計430入口](docs/rv32/u107-u113.md)。

## U114〜118 の実施（2026-12-14）

U107〜113 で承認された範囲で、定数演算と通常呼び出しのスタック分離を既存の RV32 意味論から証明した。後方分岐の候補生成も改善した。[U116 で11入口](docs/rv32/u114-u116.md)、[U118 で5入口](docs/rv32/u117-u118.md)を加え、累計446入口。可変大域の値、共有 Typed、MMIO の禁止範囲と信頼条件は変更していない。

### U119〜U123（2026-12-14）

人間の承認により、排他的な rw 借用に限り、更新後に古いフィールド値を再利用せず、出口契約を Lean で証明できる場合だけ書き換えを許す。可変大域、共有 Typed、信頼境界は維持。[リストなど7入口を追加し、累計453入口](docs/rv32/u119-u123.md)。

### U124〜U125（2026-12-14）

人間の承認により、排他的な rw 借用で直前に書いた値と、その後の非干渉を Lean で証明できる場合に限り、再読み出しと呼び出し先への引き渡しを許す。可変大域、共有 Typed、信頼境界は維持。[空リストへの挿入と通常・末尾呼び出し](docs/rv32/u124-u125.md)。

U126　承認済みの算術規則の範囲で符号付き除算と剰余の定数評価を追加。ファームウェアの累計は458 / 851入口。[4入口の契約と再現手順](docs/rv32/u126.md)。

U127　人間の承認により、通常呼び出し先に排他的な rw 借用のフィールドを書き換えさせる場合、復帰後は古い値を忘却し、出口契約と安全性を Lean で証明できるときだけ受理する。全出口フィールドが空の場合に限定。末尾呼び出し、可変大域、共有 Typed、信頼境界は維持。累計460 / 851入口。[規則と限定経路](docs/rv32/u127.md)。

U128　可変大域の読み出しに新しい環境条件を置かず、従来の前提と集計を維持する。固定 ROM の整列付き確保を追加し、長さゼロ2入口と TLSF の終端マーカー2入口を証明。累計464 / 851入口。[契約と再現](docs/rv32/u128.md)。

U129〜130　既存の入口条件からスタックと引数の貸し出しの分離を導き、入口状態の証人探索を補強。通常・再帰ロックの待ち時間ゼロの取得5入口を加え、累計469 / 851。解放済み mutex への再度の解放はメモリ不足で除外。[契約と再現](docs/rv32/u129-u130.md)。

U131　排他的な rw 借用の入口ワードを通常・末尾呼び出しに渡し、重なり得る更新後は古いフィールドを忘却して出口を Lean で検査する方針を承認。再帰回数2の解放を加えて470 / 851入口。[契約と再現](docs/rv32/u131.md)。

U132　[通常ロックの再解放](docs/rv32/u132.md)を追加し、累計471 / 851入口。既存の分離条件を少数の前提から先に検査する。キューへの4バイトコピーは計上済み入口の別契約。

U133　LEND-1 で保存され得る引数を区別し、貸し出したスタック由来のアドレスが残る可能性を除外できる場合に限って例外を認める方針を承認。Lean での貸し出しと呼び出しの検査は維持する。 [キューセット通知](docs/rv32/u133.md)を加えて472 / 851入口。

U134　排他的な借用の更新後に古い値を忘れる既承認の方針に沿い、入口フィールド値を要求しないバイト範囲を通常・末尾呼び出しに渡す。[空の鍵スロットの処理](docs/rv32/u134.md)で473 / 851入口。

U135　`__dtoa_engine` と `__dtox_engine` の特殊値経路は、整数レジスタを指定した機械語のメモリ安全性として計上することを承認。浮動小数点 ABI と変換結果の正しさは対象外のまま。 [契約と再現手順](docs/rv32/u135.md)

U136　既承認の算術規則の範囲で、1 の可変左シフトと正の語 d に対する (d − 1) / d の性質を Lean で証明。[長さゼロの MMU 解除](docs/rv32/u136.md)を加えて476 / 851入口。MMIO 禁止範囲は維持。

U137　可変長引数の関数で、引数を退避しても取り出さずに復帰する整数命令の経路に限り、メモリ安全性の計上を承認。可変長引数 ABI と通常経路は対象外のまま。[ログ無効時と NULL リンク](docs/rv32/u137.md)を加えて478 / 851入口。
U138　[同名関数の番地指定](docs/rv32/u138.md)で遅延処理の2入口を区別し、累計480 / 851入口。どちらも終了は保証しない。
U139　実バイトを保持し、Lean が到達不能と証明できる 0x0000 だけを埋め草として許可。到達時は拒否。[長さゼロの MMU マップ要求](docs/rv32/u139.md)を加えて481 / 851入口。

U140　[タスク初期化用の TLS コピー](docs/rv32/u140.md)を既存の規則で証明。既存入口の別契約のため累計は481 / 851。

U141　承認に従い、固定 ROM の実バイトに限り、内部呼び出し先、復帰先、元の ra の保存と復元を Lean が検査できる場合だけ許可。[タスクのスタック初期化](docs/rv32/u141.md)で2入口を追加し、累計483 / 851。

U142　[書き込み不可のストリームでの vfprintf](docs/rv32/u142.md) のエラー復帰を1入口として計上。型の再検索を省き、既存の到達不能判定を先に試す。累計484 / 851。
