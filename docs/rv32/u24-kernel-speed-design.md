# U24 の設計案：大きい関数の Lean カーネル検査の高速化

2026-12-11。作業ブランチ `feat/rv32-esp32c61`（基準コミット `c5324c4d`、Windows 向け未コミット差分 5 ファイルあり）上で実施した実測・試作・独立監査の記録と、設計の選択肢・推奨案をまとめる。

## 採用した方式と実装結果（2026-12-12）

採用したのは A2 と B1（a1、b1、p0、c0、d0）。以下の「目的」以降は決定前の試作記録である。実装後の対象別の判定は [到達範囲の計測](coverage.md#u24-の後) に記す。

- U24a（`a1e6f2db`、[CI 48900243108](https://github.com/selphie-til/NoCompiler-rv32/actions/runs/48900243108)）で RV32 の Lean 検査器に区間・整除判定と、メモリアクセスや辺の検査を短縮する規則を入れ、その健全性を証明した。
- U24b（`c354f886`、`3b3895a6`、[CI 48955165146](https://github.com/selphie-til/NoCompiler-rv32/actions/runs/48955165146)）で Rust が出力する各命令点の型から、不要な単一変数の範囲条件を取り除いた。共有の `Typed`、機械モデル、定理の文面、公理監査は変えていない。

本番の B1 は試作より削除対象を絞った。変数に 0 を代入すれば成り立つ不等式とその連言だけを候補にする。署名やループ、レジスタ、スタックスロット、残す事実に必要な変数を保護し、必要な変数を制御フローの辺に沿って逆向きに伝播する。結果を捨てる命令を挟んでも、後続の呼び出しが複数の出力に割り当てる `freshAt` の番号を保つためである。

整除条件は残す。`andi` の結果を上書きしても、その結果についての `4 ∣ v` を `STy.factCands` が別の存在変数の証人を探すために使うことがある。戻り値の条件、合流点、ループ不変条件でこの事例を回帰テストにした。

U24b では U22 の比較対象 197 集合を Windows 上で `safe prove --mem 16G` にかけた。この集合には U23 で導入した `partial` の関数は含まれない。先頭関数の判定は `proved` 171 件、`proved_may_stop` 25 件、`proved_assuming` 1 件。U24a と比べて `safe check --export-lean` の出力は 90 集合でバイト単位で一致し、107 集合で縮小した。

U24c では試作時の契約を 2 件広げ、全 9 集合で判定、定理名、公理一覧を再確認した。`psa_free_key_slot` は 0 を返す `n = 22` も含めたため、Rust の問い合わせは試作時の 223 件から 220 件になった。`pmu_hp_system_init` は 5 個の借用を一律 16 バイトから各要素の大きさに合わせた。以下の試作値は変更前の契約による。

## 目的

Rust の RV32 型検査器が受理するにもかかわらず、Lean カーネルの検査（`nocompiler safe prove` の `decide +kernel`）が時間切れ・メモリ上限・エラボレーション上限で通らないファームウェア関数群を、信頼の根拠（`Isa`、`Machine`、`Step`、`Spec`、`Sem`、`Partial`、`Stop`、`ioDeny`、`Meets*`、許可公理 3 種）を一切変えずに証明できるようにする。

対象は以下の 8 つの問題事例と対照 1 件（計 9 負荷）である。

- `pvt_func_enable`（4 関数、126 命令、本体 105 命令。U23c）
- `pvt_auto_dbias_init`（4 関数、194 命令、本体 173 命令。U23c）
- `rtc_clk_cpu_freq_to_pll_160_mhz`（10 関数、421 命令。上の 2 つを含む。U23c）
- `pmu_lp_system_init`（1 関数、118 命令。U22d）
- `pmu_hp_system_init`（1 関数、256 命令。U22d）
- `psa_free_key_slot`（1 関数、39 命令。U15 の記述から 223 問い合わせの `.ann` を再構成）
- `timg1_range`（`esp_task_wdt_impl_timer_feed` の 7 関数、50 命令。`4: int(d)`、`0x60008000 ≤ d ≤ 0x60009000 ∧ 0x1000 ∣ d`。U22b）
- `timg1_disj`（同 7 関数。`d = 0x60008000 ∨ d = 0x60009000`。U22b）
- 対照：`control_nc_sum`（1 関数、11 命令）

## 要点

1. **128 GB Windows 環境（Lean 4.35.0 固定版）での再実測**：メモリ不足によるスワップが消えたことで `pvt_func_enable`（54.7〜58.2 秒 / 8.8〜9.3 GiB）と TIMG1 範囲版（79.2〜82.8 秒 / 8.2〜8.5 GiB）は 16 GiB で通るようになったが、4 GiB（CI 既定上限）では対照以外すべて失敗する。16 GiB でも `pvt_auto_dbias_init`・`rtc_clk_cpu_freq_to_pll_160_mhz`・`pmu_lp_system_init`・`psa_free_key_slot`・TIMG1 選言版（CLI 120 秒枠）はメモリ上限か時間切れ、`pmu_hp_system_init` は `decide +kernel` に届く前に `def types` のエラボレーションで 200,000 heartbeats に達して落ちる（すべて測定）。
2. **律速の特定**：単一コアのカーネル簡約が律速であり、全 8 事例の原因は 4 つに整理できた（測定）。
   - **原因 1（検査器内部の失敗・反復 Presburger 探索）**：MMIO ストアの `ioDeny` 29 領域に対する毎回の Presburger 探索（`pmu_lp_system_init` で 1 命令 51 秒）、ロードでの不一致 borrow 探索と不要な `mod 2^32` の `fieldTy` 探索（`pmu_lp` で 1 命令 16.8 秒、`psa_free_key_slot` の真因は U15 が推定した `0xba2e8ba3` 乗算ではなく `lw` の失敗 borrow 探索 73.4 秒）、および直線辺 `edge` の `O(|facts|²)` 再検査。
   - **原因 2（死変数事実の蓄積による `Export.lean` 肥大）**：上書き済み一時変数の範囲事実が後続点に残り続け、`pmu_hp_system_init` が 862 KB に膨らんで `def types` のエラボレーションが落ちる。
   - **原因 3（単一 `decide +kernel` のメモリ保持と公理監査のオーバーヘッド）**：10 関数集合や 256 命令の単一関数では 4 GiB に収まらず、本番 CLI が末尾に付ける `Lean.collectAxioms` 監査コードのメモリ分で境界事例が 4 GiB を超える。
   - **原因 4（残余 Presburger 探索）**：原因 1 を直すと 9 負荷中 8 負荷で残余探索は 0〜6 件まで減り（TIMG1 のみ 33〜36 件・約 3 秒）、証明書再生（`CertMode.table`）の全体効果は小さい。
3. **推奨案**：共有 `Typed` と信頼の根拠を一切変えず、段階的に入れる。
   - **第 1 段（U24a）：案 A2（`RV32/Check.lean` と `RV32/Sound/` 内部の高速化のみ）**。既存モジュールの出力・`audit`・定理文面を 1 バイトも変えず、本番 CLI（`safe prove`）で **4 GiB で 6/9、16 GiB で 8/9** を証明可能にする（`pvt_func_enable` 58.2 秒 → 14.0 秒 / 4 GiB、`pmu_lp` OOM → 14.7 秒 / 4 GiB、`psa_free_key_slot` OOM → 7.5 秒 / 4 GiB、`timg1_disj` 103 秒 → 6.4 秒 / 4 GiB）。
   - **第 2 段（U24b）：案 B1（Rust 側での死変数事実の剪定）**。`audit` と定理文面を変えず、`pmu_hp_system_init` のエラボレーション失敗を解消し **16 GiB で全 9/9** を証明可能にする（`pmu_hp` 59.8 秒、`dbias` は 4 GiB で 26.6 秒）。死変数のない既存関数はバイト同一のまま。
   - **保留／選択**：`B2`（関数分割 `(p1)`、`audit` 変更あり）は 4 GiB で 10 関数の `rtc_clk` を通す要件があるときだけ採る。`B4`（疎なカットポイントと基本ブロック実行）は `types` を最大 95.9% 縮め 1.04〜2.05 倍速くなるが、全関数の出力が変わり Rust 側のカットポイント生成と密フォールバック設計が要るため U24 の次単位に分離する。`B3`（`CertMode.table`）と共有 `Typed` 変更（`C`）は今回は見送る。

## 現状の再実測（Windows 128 GB・Lean 4.35.0）

測定環境：Windows 11 Pro、AMD Ryzen 7 9800X3D（8 コア / 16 スレッド）、RAM 128 GB、リポジトリ固定の Lean 4.35.0（`lean/lean-toolchain`、`eb6cafb7290e`）、ビルド済み `target/release/nocompiler.exe`。比較用プロファイルの一部は Lean 4.36.0 でも取得したが、本節と試作比較の基準はすべて本番と同じ Lean 4.35.0 である。Windows ページファイルは有効であり（計測中に 17 → 167 MiB の増加を観測）、完全な無スワップ環境ではない。

### 本番 CLI（`safe check` / `safe prove`）と裸エクスポートのベースライン

すべての負荷で `safe check` は受理（0.01〜1.41 秒）した。`safe prove` は 120 秒上限・単発（`n=1`）、裸エクスポート（`Export.lean` を本番と同一フラグ `--root` なしで `lake env lean` 実行）は 180 秒上限（対照のみ `n=5` 中央値、他は `n=1`）。メモリは `lean.exe` の Windows ピーク作業セット。

| 負荷 | `safe check` | CLI `safe prove` 16 GiB（120 秒枠） | 裸エクスポート 4 GiB | 裸エクスポート 16 GiB |
| --- | --- | --- | --- | --- |
| `control_nc_sum` | 0.02 s | `proved`, 4.07 s, 1.18 GiB | pass, 2.79 s, 0.62 GiB (`n=5`) | pass, 2.83 s, 0.62 GiB (`n=5`) |
| `pvt_func_enable`（4 関数） | 0.19 s | `proved_may_loop`, 54.67 s, 9.30 GiB | OOM, 27.90 s, 4.00 GiB | pass, 58.20 s, 8.75 GiB |
| `pvt_auto_dbias_init`（4 関数） | 0.84 s | OOM, 101.39 s, 16.00 GiB（32 GiB も 120 秒時間切れ） | OOM, 35.02 s, 4.00 GiB | OOM, 110.30 s, 16.00 GiB |
| `rtc_clk_cpu_freq_to_pll_160_mhz`（10 関数） | 1.22 s | OOM, 93.12 s, 16.00 GiB（32 GiB も 120 秒時間切れ） | OOM, 44.83 s, 4.00 GiB | OOM, 118.42 s, 16.00 GiB |
| `pmu_lp_system_init`（1 関数） | 0.17 s | OOM, 99.30 s, 16.00 GiB（32 GiB も 120 秒時間切れ） | OOM, 26.78 s, 4.00 GiB | OOM, 110.81 s, 16.00 GiB |
| `pmu_hp_system_init`（1 関数） | 0.90 s | heartbeats, 24.69 s, 2.84 GiB（`types` の `isDefEq`） | heartbeats, 24.40 s, 2.29 GiB | heartbeats, 24.68 s, 2.29 GiB |
| `psa_free_key_slot`（1 関数、223 件） | 0.01 s | 時間切れ, 120.13 s, 16.00 GiB | OOM, 28.46 s, 4.00 GiB | OOM, 118.30 s, 16.00 GiB |
| `timg1_range`（7 関数、`0x1000 ∣ d`） | < 0.05 s | `proved`, 82.76 s, 8.54 GiB（`4 ∣ d` は 79.19 s, 8.16 GiB） | OOM, 25.93 s, 4.08 GiB | pass, 52.57 s, 7.98 GiB |
| `timg1_disj`（7 関数、`d = ... ∨ ...`） | < 0.05 s | 時間切れ, 120.13 s, 16.00 GiB | OOM, 25.91 s, 4.00 GiB | pass, 103.03 s, 15.85 GiB |

（注：`timg1_disj` の裸エクスポート 16 GiB は 103.03 秒で通過したが、CLI 実行は 120 秒上限＋監査コード分のため時間切れになった。32 GiB の 3 件は Lean 4.36.0 の探索実行で 120 秒時間切れ・ピーク 19.5〜22.7 GiB。）

### コンパイル済み評価（`#eval`）とカーネル簡約の比較

同じ `Fn.check` / `Prog.ok` をコンパイル済み評価（5 回中央値）とカーネル簡約（単発、Lean 4.35.0 / 4.36.0）で比べた結果（測定）。

| 対象 | コンパイル済み評価（`n=5` 中央値） | カーネル簡約（単発） |
| --- | --- | --- |
| `pvt_func_enable`（`Fn.check` / `Prog.ok`） | 0.294 s / 0.302 s（両方 `true`） | 49.37 s / 52.17 s（4.35.0）、51.56 s / 54.58 s（4.36.0） |
| `pmu_lp_system_init`（`Fn.check` / `Prog.ok`） | 2.661 s / 2.584 s（両方 `true`） | 52.21 s で診断 heartbeat 上限（全 150 parcel 合計 729.8 s） |
| `psa_free_key_slot`（`Fn.check`） | 0.564 s（`true`） | 120.13 s / 16 GiB で時間切れ |
| `pvt_auto_dbias_init`（`Fn.check`） | 0.902 s（`true`） | 103.26 s で 16 GiB 上限 |
| `rtc_clk_cpu_freq_to_pll_160_mhz` 本体 | 0.351 s（`true`） | 26.28 s（10 関数の `Prog.ok` は 88.1 s で上限） |

同じ検査器でもカーネル簡約はコンパイル済み評価の約 150〜300 倍の時間を要する。また、`structOk`・`fieldsOk`・`pointsOk`・入口 `edge` の合計は `pvt_func_enable` で 0.62 秒、`pmu_lp_system_init` で 0.77 秒、`psa_free_key_slot` で 0.27 秒にすぎず（4.35.0 測定）、時間の大部分は命令ごとの `Fn.instr` にある。

## 原因の切り分け（実測）

### 原因 1：検査器内部（`RV32/Check.lean`）の失敗探索・反復探索・直線辺再検査

命令ごとのプロファイル（`points.csv`、`kernel-probes.csv`、`presburger.csv`、`stages.csv`）により、4 つの具体的なホットスポットを特定した。

1. **MMIO ストアの 29 連 `ioDeny` 探索と失敗 `storeOk`/`stackOk`**
   - `pmu_lp_system_init` の `sw a5, 28(a1)`（parcel 119、`0x420031f8`。他にも parcel 20, 23, 108, 130, 138, 146 の計 7 命令が同型）は単体で **61.80 秒**（3.07 億割当 heartbeats）を要し、そのうち **`ioDeny` 29 領域の検査だけで 51.04 秒**（2.65 億 heartbeats）を占めた（測定）。アドレス式は `0x600B0020 + 24*m`（`0 ≤ m ≤ 1`）という単純な 1 変数アフィン式だが、29 領域すべてに対して 24 仮定・6 変数・89 ステップ証明書の Presburger 探索（`Search.prove` 0.90 秒＋再生 0.45 秒＝約 1.35〜1.8 秒）を毎回やり直していた。
   - `timg1_range` / `timg1_disj` でも `wdt_hal_*` の 3 つの MMIO ストア（`d + 96`、`d + 100`）が各 **14.9〜16.8 秒**（範囲版）・**33.9〜34.1 秒**（選言版）を占めた（測定）。なお、`ioDeny` の定義（`Step.lean:99-100`）では `[0x60004000, 0x60010000)` が丸ごと許可区間であり、TIMG0（`0x60008000`）と TIMG1（`0x60009000`）を 1 区間で覆える。
   - 定数番地の MMIO ストア（`pvt_func_enable` parcel 132、`sw a4, 0(a5)`、全体 2.64 秒）でも、`succs` が先に `storeOk`（**1.05 秒**、失敗）と `stackOk`（**0.23 秒**、失敗）を試し、さらに `ioStoreOk`（**0.62 秒**）が定数真の 29 領域すべてで `S.facts.contains`＋`coversS 8`（45 事実を走査）を `fold` の前に実行していた。特に `storeOk` の失敗問い合わせ（定数偽、0 変数）は `fold` が 0.7 ms で `.ff` を返すにもかかわらず、`Typed/CheckBase.lean` の `entCaseN 2` が 45 事実全体の 2 段ケース分割を実行して **0.89 秒**を消費していた（測定）。
2. **ロードでの失敗 borrow 探索と無駄な `fieldTy` 探索**
   - `pmu_lp_system_init` の `lw a0, 0(a3)`（parcel 38、`0x42003156`。全体 **16.79 秒**）では、`loadOk` が 5 つの borrow を先頭から試し、不一致の 4 件で各 1.8 秒の失敗 Presburger 探索（計 **7.41 秒**）をした後、5 番目で 0.02 秒で一致した。続く `fieldTy` が全 4 フィールドに対して `mod 2^32` 等式（係数 `2^32` を含む Presburger 探索、各 2.2 秒）を実行して計 **8.82 秒**を費やし、結果 `none` を返した（測定）。実質的な検証（借用一致＋`edge`）は 0.27 秒であり、**98.4% が失敗探索**だった。
   - **`psa_free_key_slot`（U15 仮説の反証）**：U15（`docs/rv32/u15-globals-design.md:762`）は `mul a5, a5, a3`（`a3 = 0xba2e8ba3`）の巨大係数が 1200 秒時間切れの原因と推定していた。実測したところ、その `mul` 命令（`0x42008cb4`）は **0.13 秒・Presburger 問い合わせ 0 件**だった。真の原因は `lw a3, 12(a3)`（`0x42008cbe`）がグローバル借用（`0x40808eb0`）より先に引数借用を試し、75 DNF 分岐に展開される偽の問い合わせで単体 **73.43 秒・8 GiB 上限**に達していたことだった（測定）。グローバル借用を先に置くだけで 219 問い合わせ・CLI 13.58 秒で通ることを確認した。
   - `pvt_auto_dbias_init`（`0x408032d6` の MMIO ロード 13.82 秒中 10.30 秒が失敗 borrow 探索）と `rtc_clk_cpu_freq_to_pll_160_mhz`（`0x40803632` 等）も同一機構だった（測定）。
3. **直線辺 `edge` の `O(|facts|²)` 再検査と変数リネーム漏れ**
   - `pvt_func_enable`（後半で 45 事実）、`pvt_auto_dbias_init`（分岐辺 `0x408032e2` で 128 事実・8.45 秒、`sub` 3.2 秒 → 9 事実へ絞ると 0.31 秒）、`pmu_lp_system_init`（parcel 66 で `edge` 0.30 秒）では、直線コードの隣接点間でほぼ同一の `facts` を `S.facts.contains` で毎回 `O(|facts|²)` 再検査していた（測定）。
   - さらに、`x + 1 ≤ 2^32` と `0 ≤ 2^32 - 1 - x` のような正規化差や、`lw` / `.any` が作る新鮮変数 `freshAt S` の 1 変数リネーム差で単純な構造一致が外れ、`edgeSubst` と `STy.ent` へ落ちていた（測定）。

### 原因 2：死変数事実の蓄積による `Export.lean` 肥大とエラボレーション失敗

Rust の推論は命令ごとに新鮮変数 `v_k` の範囲事実（`0 ≤ v_k`、`v_k ≤ 2^32 - 1` 等）を `facts` へ追加し、レジスタ上書き後も削除しない。そのため関数長 `N` に対して出力が `O(N²)` で膨らむ（測定）。

- `pmu_hp_system_init`（256 命令）：**862,074 バイト**（13,168 件の死変数事実を含む）。`decide +kernel` に入る前に、単一の `def types` の型検査（`isDefEq`）で既定の 200,000 heartbeats を超過して 24.7 秒で終了する。`noncomputable def types` にしても 16.55 秒で同じ `isDefEq` 上限に達するため、コンパイラではなくリストリテラル自体のサイズ削減が要る（測定）。
- `pvt_auto_dbias_init`（194 命令）：**474,724 バイト**（5,488 件の死変数事実）。
- `rtc_clk_cpu_freq_to_pll_160_mhz`（421 命令）：**766,702 バイト**（6,795 件の死変数事実）。

### 原因 3：単一 `decide +kernel` のメモリ保持と公理監査のオーバーヘッド

- 10 関数の `rtc_clk_cpu_freq_to_pll_160_mhz` や 7 関数の `timg1_disj` では、1 つの `theorem chk : Prog.ok ... := by decide +kernel` の中で簡約状態が解放されず、ピークメモリが増える（`timg1_range` ベースラインで 8.1〜8.5 GiB → 関数分割で 3.2 GiB；`timg1_disj` ベースラインで 16 GiB 超過 → 関数分割で 5.89 GiB、測定）。
- **本番ドライバの公理監査（独立監査で発見）**：`crates/nocompiler-typed/src/prove.rs` の `Evidence::module` は `import Lean` と `Lean.collectAxioms` 実行コマンドを同一 `.lean` ファイルに付加する。裸エクスポートで 3.78〜3.98 GiB だった 3 つの境界事例（A2 の `dbias`、A2+B4 の `rtc_clk`、4 チャンク `pmu_hp`）は、本番の監査コード付き 1 プロセス実行では 4 GiB 上限を僅かに超過した（測定）。

### 原因 4：残余 Presburger 探索（`CertMode.table` の位置づけ）

原因 1 を解消（案 A2）した後の残余 `Query.decide` 呼び出し回数は、`control_nc_sum` 5、`pvt_func_enable` 2、`pvt_auto_dbias_init` 2、`rtc_clk` 2、`pmu_lp_system_init` **0**、`pmu_hp_system_init` 3、`psa_free_key_slot` 6、`timg1_range` 33、`timg1_disj` 36 だった（コンパイル済み計数、測定）。

`pmu_hp_system_init` の最も重い残余点（parcel 234）で `CertMode.table` 証明書再生を試したところ、単一クエリは **12.67 秒 → 0.018 秒**、単一命令は **14.63 秒 → 1.63 秒**（`n=5` 中央値）に縮んだが、Round 1 のモジュール全体では **83.40 秒 → 82.71 秒**（単発、差はノイズ内、ピーク 15.54 → 13.36 GiB）にとどまった。全体ではデコード検証・レコード処理・`edge` 簡約が支配的であり（`pmu_hp` 疎版 47.04 秒中 45.1 秒が `chk` の型検査、クエリは 3 件）、U24 対象群では `CertMode.table` の費用対効果が小さい。

## 試作した対策と変更範囲の分類

競合する対策案を Lean 4.35.0 上で試作・健全性証明し、全 9 負荷で計測した（合計 308 回の本計測＋独立監査による CLI 再実行）。

| 案 | 内容 | 生成モジュール文面 | `audit` 定理列 | 共有 `Typed` | 信頼の根拠 |
| --- | --- | --- | --- | --- | --- |
| **A2** | `RV32/Check.lean` + `RV32/Sound/` 内部の高速化（健全な区間・整除評価、2 パスアクセス判定、遅延 `fieldTy`、1 変数リネーム＋正規化一致の高速 `edge`、`fold`-first `ent`） | **不変**（バイト同一） | **不変** | **不変** | **不変** |
| **B1** | Rust 側での死変数事実の剪定（0 で充足可能な単一変数範囲／整除事実のうち死変数のものを除去） | 死変数がある関数の `facts` のみ縮小（ない関数はバイト同一） | **不変** | **不変** | **不変** |
| **B4** | 合流点・分岐先・ループ頭・call 継続点のみの疎な `types` と、基本ブロックの直接ステップ実行（密な `types` と後方互換） | `types` が縮小（29.7〜95.9% 減） | **不変** | **不変** | **不変** |
| **B2** | 集合モジュールの `chk` を関数単位 `chk_0..chk_n`＋`links`＋`Prog.okAS_of` に分割（U23 質問 10 の `(p1)`） | 集合モジュールの証明部を変更 | **変更**（`audit_set`） | **不変** | **不変** |
| **B2c** | 単一巨大関数の `chk` を parcel 範囲チャンクに分割（U23 質問 10 の `(p2)` 相当） | 単一関数モジュールの証明部を変更 | **変更**（`audit`） | **不変** | **不変** |
| **B3** | 残余 Presburger 問い合わせに `CertMode.table` 証明書を書き出す | `Ty.certs` / `Fn.entryCerts` を追加 | **不変** | **不変** | **不変** |
| **C** | 共有 `Typed/CheckBase.lean` や `Typed/Lin.lean` の最適化 | **不変** | **不変** | **変更**（RV64/AArch64 影響） | **不変** |
| **D2** | ドライバ案：`decide +kernel` を `.olean` 出力で終え、第 2 プロセス（別 `-M4096`）で `Lean.collectAxioms` 監査 | **不変** | **不変**（成果物紐付け設計が要る） | **不変** | **不変** |

### 案 A2 の仕組み（すべて `RV32/Check.lean` と `RV32/Sound/` 内に閉じる）

1. **軽量区間・整除評価（`boundsOf` / `interval` / `dvdFast`）**：`S.facts ++ f.globFacts` から 1 回の線形走査で変数の下限・上限・倍数を抽出し、命令内で使い回す。選言 `.or p q` は両枝の共通変数について `min` 下限・`max` 上限・`gcd` 倍数を導出し、定数等式 `x = c` からは `|c|` の約数を導出する。これにより `pmu_lp` の `0x600B0020 + 24*m` と `timg1_disj` の `d = 0x60008000 ∨ d = 0x60009000` の両方が Presburger 呼び出し 0 回で区間判定を通る。
   - **実装時の必須修正（独立監査の指摘）**：試作の選言結合は枝の直積を作るため、入れ子選言（8 枝 × 2 等価下限）で 256 要素に膨らむことを確認した。本番統合時は変数ごとの最良下限・最良上限・倍数へ逐次縮約する実装にする。
2. **メモリアクセスの 2 パス化**：`load` / `store` で最初に区間・構文パス（`borrowFast` → `stackFast` → `ioFast`）をすべて試し、失敗したときだけ既存の Presburger パスへ落とす。`ioFast` は区間 `[lo, hi + 4)` が `[0x60000000, 0x600D0000)` に入り 4 整除され、かつ `ioDeny` の 29 領域すべてと整数比較で交わらないことを 0 クエリで確認する。
3. **遅延 `fieldTy`**：借用からの `lw` について、まず構文一致／区間差 `[0, 0]` の `fieldTyFast` を試し、該当すればその型で `edge` を 1 回だけ確認する。該当しなければ `.any` で `edge` を 1 回だけ試し、失敗したときだけ既存の Presburger `fieldTy` へ落とす。
4. **高速 `edge` と `fold`-first `ent`**：同一状態（空置換）およびレジスタ対応から直接決まる 1 変数リネームについて、`protectedVars`・`inLoop` の測度変数保護・`tailsClosed`・後ろ向き辺規則を既存の検査と同じ条件で検証し、正規化線形不等式の一致（`factSame`）で `facts` の包含を確認する。`entOpt` では `p.fold == .tt` を `STy.ent` より先に確認する。

### 全 9 負荷の計測結果（Lean 4.35.0、`--root` なし）

#### 1. 裸エクスポートでの案別比較（4 GiB）

各セルは「中央値 wall 秒 [最小–最大] / Lean CPU 秒 / ピーク作業セット GiB / 結果 (`n`)」。失敗時は上限到達までの時間。`—` は単一関数のため `B2` 対象外。

| 負荷 | ベースライン | **A2** | **A2+B1** | **A2+B1+B2** | **A2+B4** | **A2+B4+B2** |
| --- | --- | --- | --- | --- | --- | --- |
| `control_nc_sum` | 2.79 [2.78–2.99] / 2.73 / 0.62 / pass (`n=5`) | 2.45 [2.39–2.57] / 2.39 / 0.55 / pass (`n=5`) | 2.41 [2.35–2.55] / 2.41 / 0.55 / pass (`n=5`) | — | 2.31 [2.24–2.37] / 2.22 / 0.53 / pass (`n=5`) | — |
| `pvt_func_enable` | 27.90 / 28.44 / 4.00 / OOM (`n=1`) | **10.59** [10.46–11.32] / 11.36 / 1.35 / pass (`n=5`) | **9.39** [9.13–12.26] / 9.89 / 1.30 / pass (`n=5`) | 9.57 [9.18–9.91] / 10.02 / 1.11 / pass (`n=5`) | **4.59** [4.45–4.89] / 4.75 / 0.93 / pass (`n=5`) | 4.25 [4.10–4.75] / 4.36 / 0.75 / pass (`n=5`) |
| `pvt_auto_dbias_init` | 35.02 / 36.83 / 4.00 / OOM (`n=1`) | 33.68 / 35.66 / 3.98 / pass (`n=1`)※ | **22.13** / 22.11 / 2.69 / pass (`n=1`) | 21.39 / 22.39 / 2.50 / pass (`n=1`) | **16.68** [16.03–18.32] / 16.42 / 2.88 / pass (`n=5`) | 15.33 [12.89–21.85] / 14.31 / 2.67 / pass (`n=5`) |
| `rtc_clk_cpu_freq_to_pll_160_mhz` | 44.83 / 47.92 / 4.00 / OOM (`n=1`) | 43.10 / 46.62 / 4.00 / OOM (`n=1`) | 38.78 / 40.73 / 4.00 / OOM (`n=1`) | **44.07** / 42.64 / 2.71 / pass (`n=1`) | 24.96 / 25.03 / 3.78 / pass (`n=1`)※ | **25.01** / 25.05 / 2.77 / pass (`n=1`) |
| `pmu_lp_system_init` | 26.78 / 26.70 / 4.00 / OOM (`n=1`) | **10.11** [10.07–10.74] / 10.69 / 1.33 / pass (`n=5`) | **7.98** [7.54–10.55] / 8.23 / 1.21 / pass (`n=5`) | — | **4.25** [4.21–4.51] / 4.16 / 0.88 / pass (`n=5`) | — |
| `pmu_hp_system_init` | 24.40 / 25.23 / 2.29 / heartbeats (`n=1`) | 28.63 / 29.27 / 2.29 / heartbeats (`n=1`) | 40.51 / 37.84 / 4.00 / OOM (`n=1`) | — | 23.83 / 23.39 / 4.00 / OOM (`n=1`) | — |
| `psa_free_key_slot` | 28.46 / 27.77 / 4.00 / OOM (`n=1`) | **4.58** [4.53–4.92] / 4.62 / 0.80 / pass (`n=5`) | 4.57 [4.42–4.82] / 4.56 / 0.80 / pass (`n=5`) | — | **3.68** [3.48–3.81] / 3.55 / 0.75 / pass (`n=5`) | — |
| `timg1_range` | 25.93 / 25.69 / 4.08 / OOM (`n=1`) | **3.26** [3.12–4.05] / 3.53 / 0.61 / pass (`n=5`) | 3.05 [2.95–4.08] / 3.25 / 0.61 / pass (`n=5`) | 4.14 [3.88–5.10] / 4.25 / 0.46 / pass (`n=5`) | **2.73** [2.66–3.25] / 2.88 / 0.59 / pass (`n=5`) | 3.78 [3.52–4.81] / 4.06 / 0.44 / pass (`n=5`) |
| `timg1_disj` | 25.91 / 25.55 / 4.00 / OOM (`n=1`) | **3.48** [3.29–3.91] / 3.73 / 0.65 / pass (`n=5`) | 3.31 [3.14–3.62] / 3.52 / 0.65 / pass (`n=5`) | 4.74 [4.52–5.64] / 4.97 / 0.52 / pass (`n=5`) | **3.14** [2.77–3.43] / 3.14 / 0.64 / pass (`n=5`) | 4.54 [4.18–5.45] / 4.62 / 0.50 / pass (`n=5`) |

※印の 2 セル（A2 の `pvt_auto_dbias_init` 3.98 GiB、A2+B4 の `rtc_clk` 3.78 GiB）および 4 チャンク `pmu_hp`（47.31 秒 / 3.91 GiB）は裸エクスポートでは 4 GiB を通ったが、下の本番監査コード込み実行では 4 GiB を超過した。

#### 2. 裸エクスポートでの案別比較（16 GiB）

| 負荷 | ベースライン | **A2** | **A2+B1** | **A2+B1+B2** | **A2+B4** | **A2+B4+B2** |
| --- | --- | --- | --- | --- | --- | --- |
| `control_nc_sum` | 2.83 / 2.78 / 0.62 / pass (`n=5`) | 2.47 / 2.44 / 0.55 / pass (`n=5`) | 2.45 / 2.31 / 0.55 / pass (`n=5`) | — | 2.40 / 2.20 / 0.53 / pass (`n=5`) | — |
| `pvt_func_enable` | 58.20 / 57.52 / 8.75 / pass (`n=1`) | **10.69** / 11.27 / 1.35 / pass (`n=5`) | **8.98** / 9.53 / 1.29 / pass (`n=5`) | 8.96 / 9.41 / 1.11 / pass (`n=5`) | **4.56** / 4.59 / 0.93 / pass (`n=5`) | 4.47 / 4.50 / 0.76 / pass (`n=5`) |
| `pvt_auto_dbias_init` | 110.30 / 109.28 / 16.00 / OOM (`n=1`) | **38.74** / 39.72 / 3.98 / pass (`n=1`) | **23.41** / 23.80 / 2.69 / pass (`n=1`) | 23.72 / 24.17 / 2.50 / pass (`n=1`) | **16.71** / 16.77 / 2.88 / pass (`n=5`) | 15.68 / 15.78 / 2.67 / pass (`n=5`) |
| `rtc_clk_cpu_freq_to_pll_160_mhz` | 118.42 / 119.56 / 16.00 / OOM (`n=1`) | **55.92** / 58.41 / 5.34 / pass (`n=1`) | **35.43** / 37.52 / 4.08 / pass (`n=1`) | 35.06 / 37.17 / 2.72 / pass (`n=1`) | **21.33** / 21.89 / 3.78 / pass (`n=1`) | 21.46 / 22.02 / 2.77 / pass (`n=1`) |
| `pmu_lp_system_init` | 110.81 / 109.14 / 16.00 / OOM (`n=1`) | **10.49** / 11.17 / 1.33 / pass (`n=5`) | **7.77** / 8.03 / 1.21 / pass (`n=5`) | — | **4.20** / 4.14 / 0.88 / pass (`n=5`) | — |
| `pmu_hp_system_init` | 24.68 / 25.52 / 2.29 / heartbeats (`n=1`) | 29.66 / 29.66 / 2.29 / heartbeats (`n=1`) | **52.42** / 53.48 / 7.10 / pass (`n=1`) | — | **48.88** / 48.39 / 8.17 / pass (`n=1`) | — |
| `psa_free_key_slot` | 118.30 / 115.33 / 16.00 / OOM (`n=1`) | **4.53** / 4.55 / 0.80 / pass (`n=5`) | 4.45 / 4.42 / 0.79 / pass (`n=5`) | — | **3.64** / 3.56 / 0.75 / pass (`n=5`) | — |
| `timg1_range` | 52.57 / 51.56 / 7.98 / pass (`n=1`) | **3.16** / 3.41 / 0.61 / pass (`n=5`) | 2.96 / 3.28 / 0.61 / pass (`n=5`) | 4.38 / 4.58 / 0.48 / pass (`n=5`) | **2.94** / 3.14 / 0.59 / pass (`n=5`) | 3.91 / 4.05 / 0.44 / pass (`n=5`) |
| `timg1_disj` | 103.03 / 101.36 / 15.85 / pass (`n=1`) | **3.30** / 3.47 / 0.65 / pass (`n=5`) | 3.48 / 3.58 / 0.65 / pass (`n=5`) | 5.20 / 5.34 / 0.51 / pass (`n=5`) | **2.84** / 3.12 / 0.64 / pass (`n=5`) | 4.33 / 4.52 / 0.49 / pass (`n=5`) |

#### 3. 本番 CLI（`safe prove`）および本番 `Evidence::module` 込みの検証結果（独立監査、単発 `n=1`）

| 負荷 | **CLI + A2 (4 GiB)** | **CLI + A2 (16 GiB)** | **監査込み A2+B1** | **監査込み A2+B4 (4 GiB / 16 GiB)** |
| --- | --- | --- | --- | --- |
| `control_nc_sum` | `proved`, 4.38 s | `proved`, 4.82 s | — | pass 4.93 s / pass 4.31 s |
| `pvt_func_enable` | `proved_may_loop`, 14.01 s | `proved_may_loop`, 15.54 s | — | pass 8.00 s / pass 7.18 s |
| `pvt_auto_dbias_init` | OOM, 38.33 s | `proved_may_loop`, 47.86 s | **4 GiB pass**, 26.64 s | pass 21.20 s / pass 20.66 s |
| `rtc_clk_cpu_freq_to_pll_160_mhz` | OOM, 55.63 s | `proved_may_loop`, 70.91 s | **4 GiB (+B2) pass**, 44.49 s | OOM 26.14 s / pass 28.43 s |
| `pmu_lp_system_init` | `proved_may_stop`, 14.68 s | `proved_may_stop`, 15.56 s | — | pass 7.12 s / pass 6.60 s |
| `pmu_hp_system_init` | heartbeats, 35.07 s | heartbeats, 37.36 s | **16 GiB pass**, 59.82 s（4 GiB は 4 チャンクでも OOM） | OOM 23.58 s / pass 58.77 s |
| `psa_free_key_slot` | `proved`, 7.46 s | `proved`, 7.67 s | — | pass 5.76 s / pass 6.13 s |
| `timg1_range` | `proved`, 6.01 s | `proved`, 6.35 s | — | pass 4.88 s / pass 5.23 s |
| `timg1_disj` | `proved`, 6.41 s | `proved`, 6.83 s | — | pass 5.02 s / pass 5.16 s |
| **通過数** | **6 / 9** | **8 / 9** | **16 GiB で全 9 / 9** | **7 / 9（4 GiB）・9 / 9（16 GiB）** |

（注：A2+B1 の 16 GiB 全 9/9 は、A2 が CLI で通る 8/9 に対し B1 が単調にメモリ・サイズを減らし、かつ残る `pmu_hp` が監査込み 59.82 秒・`dbias` が 4 GiB 監査込み 26.64 秒で通った実測による。なお、第 2 プロセス監査 `D2` を試すと、`dbias` A2（41.40+2.38 秒）・`rtc_clk` A2+B4（25.10+2.59 秒）・4 チャンク `pmu_hp` A2+B1+B2c（55.52+2.40 秒）の境界 3 事例がいずれも 4 GiB 上限で標準 3 公理の監査まで通過した。）

#### 4. 累積アブレーション（案 A の各要素の寄与、Round 1・16 GiB・検査定理のみ・`n=1`）

| 対象 | ベースライン | + 高速メモリ (`A.mem`) | + 遅延 `fieldTy` (`A.field`) | + 高速 `edge` (`A.edge`) | + `fold` 先行 (`A.fold`) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `pvt_func_enable` | 64.24 s (8.74 GiB) | 37.57 s (5.17 GiB) | 34.80 s (5.17 GiB) | 21.26 s (3.00 GiB) | 21.86 s (3.05 GiB) |
| `pmu_lp_system_init` | OOM (16.00 GiB) | OOM (16.11 GiB) | 47.82 s (8.19 GiB) | 31.88 s (5.35 GiB) | 33.35 s (5.43 GiB) |

（Round 2 の `A2` ではさらに `bounds` キャッシュ・二重 `edgeOpt` 解消・1 変数リネーム＋正規化不等式一致・選言区間結合を加え、上記から `pvt` 10.69 秒 / 1.35 GiB、`pmu_lp` 10.49 秒 / 1.33 GiB まで短縮した。）

#### 5. 出力サイズ比較（元・B1・B4）

| 負荷 | 元（バイト） | B1（バイト / 削減率） | B4（バイト / 削減率） | `types` 要素数（元 → B4） |
| --- | ---: | ---: | ---: | ---: |
| `control_nc_sum` | 10,321 | 10,321 (0.0%) | 5,488 (-46.8%) | 11 → 4 |
| `pvt_func_enable` | 186,843 | 139,542 (-25.3%) | 25,666 (-86.3%) | 126 → 14 |
| `pvt_auto_dbias_init` | 474,724 | 261,109 (-45.0%) | 53,003 (-88.8%) | 194 → 18 |
| `rtc_clk_cpu_freq_to_pll_160_mhz` | 766,702 | 502,349 (-34.5%) | 100,561 (-86.9%) | 421 → 54 |
| `pmu_lp_system_init` | 163,251 | 94,825 (-41.9%) | 15,189 (-90.7%) | 118 → 8 |
| `pmu_hp_system_init` | 862,074 | 349,197 (-59.5%) | 35,254 (-95.9%) | 256 → 7 |
| `psa_free_key_slot` | 40,196 | 40,196 (0.0%) | 12,428 (-69.1%) | 39 → 10 |
| `timg1_range` | 47,393 | 47,393 (0.0%) | 33,297 (-29.7%) | 50 → 18 |
| `timg1_disj` | 47,148 | 47,148 (0.0%) | 33,052 (-29.9%) | 50 → 18 |

（両方が通る 4 GiB セルでの A2+B1 対 A2+B4 の実測速度比は **1.04〜2.05 倍**、`pvt_func_enable` 2.05 倍、`pmu_lp_system_init` 1.88 倍。16 GiB の `pmu_hp` ピーク作業セットは B1 が 7.10 GiB、B4 が 8.17 GiB で B1 の方が小さかった。）

### 健全性・公理・回帰の独立監査結果

Astra 6.2 による独立監査で次を確認した。

- **定理型の定義的等値**：本番の定理型 20 種（単一関数・集合・`--assume`・`Meets`・`MeetsStop`・`MeetsP`・`pre_sat`）と A2・B4 の結論計 40 件を Lean で直接比較し、全 40 件が定義的等値で一致。
- **公理監査と禁止構文**：試作の健全性ライブラリ 118 定理（A2/B1 84 件、B4 34 件）のすべてが `{propext, Classical.choice, Quot.sound}` の部分集合のみに依存し、`sorry`・`admit`・`axiom`・`native_decide` は 0 件。
- **回帰と負例**：既存フィクスチャ 49 集合（105 関数）で、A2 と密な B4 は元検査器と **105/105 一致**。静的疎化 B4 は **103/105 一致**し、残り 2 件（B1 剪定済み `dbias` 本体の parcel 148→150 の call 辺）は直線再生時の一時変数 ID のずれで不一致（ブロック復元でカーネル通過）。意図的な負例 3 件（借用削除等）はいずれもカーネルが拒否した。
- **独立再実行（4 GiB、アイドル状態、Lean 4.35.0）**：`pvt_func_enable` A2（バイト同一）7.08 秒 / 1.35 GiB、`pmu_lp_system_init` A2+B4 2.92 秒 / 0.88 GiB、`timg1_disj` A2（バイト同一）2.30 秒 / 0.65 GiB、借用削除の負例は `exit 1`（1.07 秒）。
- **本番統合時の必須注意点（監査指摘）**：
  1. `A2` は `NoCompiler.RV32.Check` 元の公開定義（`Fn.check`、`Prog.ok*`）の位置へ直接統合し、`import NoCompiler.RV32.Check` 単独の呼び出し元を壊さないようにする。
  2. `A2` の選言区間結合は、入れ子選言での重複膨張を防ぐため変数単位で最良値へ縮約する。
  3. `B1` は Python のテキスト変換ではなく Rust の構造化型（`Constr` / `Ty`）上で実装し、パラメータ・レジスタ・スロット・ループ／測度変数・未対応事実の依存変数を確実に保護する。また `Ty.maxVar` の変化に伴う `freshAt` の影響は全フィクスチャ回帰で検証する。
  4. `B2` を採る場合でも、`set_option maxRecDepth` のような `audit` 禁止オプションは不要（既定値で `rtc_clk` の通過を確認済み）。

## 選択肢

### 質問 1：RV32 検査器内部の高速化（案 A2）を入れるか

- **(a1) 案 A2 を入れる（推奨）**：`lean/NoCompiler/RV32/Check.lean` と `RV32/Sound/` だけを変更する（見積もり：検査器 200〜350 行、健全性証明 300〜500 行、Rust 0 行）。生成モジュール・`audit`・共有 `Typed`・信頼の根拠は一切変わらない。本番 CLI で 4 GiB 6/9、16 GiB 8/9 が通る。
- **(a0) 入れない**：`pvt_auto_dbias_init`、`rtc_clk`、`pmu_lp`、`psa_free_key_slot`、`timg1_disj` が 16 GiB でも通らないまま残る。

### 質問 2：出力肥大と `pmu_hp_system_init` のエラボレーション失敗への対策

- **(b1) まず B1（Rust 側での死変数事実の剪定）を入れる（推奨）**：Rust 側 100〜160 行。`pmu_hp` が 862 KB → 349 KB に縮んでエラボレーションが通り、**16 GiB で全 9/9 が証明可能**になる（`dbias` も 4 GiB 監査込みで通過）。定理文面・`audit`・共有 `Typed`・信頼の根拠は不変で、死変数のない既存関数（`nc_sum`、`psa`、`timg1` 等）はバイト同一のまま。
- **(b4) B4（疎な `types` と基本ブロック実行、密フォールバック付き）を U24 で同時に入れる**：出力が最大 95.9% 縮み `pvt`・`pmu_lp` はさらに約 1.9〜2.0 倍速くなるが、全関数の `types` が変わり、Rust 側で本番デコーダと整合したカットポイント生成および失敗時の密フォールバック実装が必要になる（追加見積もり：Lean 160〜290 行、Rust 60〜120 行）。U24 では B1 にとどめ、B4 は必要なら次単位で opt-in／閾値導入する方が安全。
- **(b0) 出力を変えない**：`pmu_hp_system_init` は 16 GiB でも `isDefEq` heartbeats 上限で落ちたままになる。

### 質問 3：定理の分割（B2 関数単位 `(p1)`・B2c チャンク単位 `(p2)`）

- **(p0) U24 では入れない（推奨、16 GiB 運用を前提とする場合）**：`A2+B1` だけで 16 GiB で全 9/9 が通るため、既存すべての集合モジュールの証明宣言と `audit_set` を変えずに済む。
- **(p1) 集合の `chk` を関数単位 `chk_0..chk_n` に分ける（B2）**：4 GiB 枠で 10 関数の `rtc_clk`（44.5 秒 / 2.71 GiB）を通したい場合に採る。見積もり：Lean 35〜70 行、Rust 50〜90 行。すべての集合モジュールの証明部と `audit_set` の定理列が変わる（`Meets*` と公理は不変）。
- **(p2) 単一関数のチャンク分割（B2c）も入れる**：`pmu_hp` 単体を 4 GiB へ近づける案だが、本番の 1 プロセス公理監査込みでは 4 チャンク・5 チャンクとも 4 GiB を超過したため、単独では 4 GiB 問題を解決せず質問 5 の `(d1)` と組む必要がある。

### 質問 4：証明書テーブル（B3 / `CertMode.table`）と共有 `Typed`（C）

- **(c0) どちらも U24 では見送る（推奨）**：A2 後に残る Presburger 探索は 0〜6 件（TIMG1 のみ 33〜36 件・約 3 秒）で、`pmu_hp` 全体でも効果は誤差範囲だった。共有 `Typed` に触れずに済むため RV64 / AArch64 への波及がない。
- **(c1) `CertMode.table`（B3）を入れる**：将来の複雑なループ不変条件等で残余 Presburger 探索が再び律速になったときに改めて設計する方が最小変更になる。

### 質問 5（4 GiB 上限を厳守する場合のみ）：公理監査の 2 プロセス分離（D2）

- **(d0) 変えない（推奨）**：`KERNEL_MEM=16G`（開発機 128 GB・CI 16 GB 枠）で全 9/9 が通るため、ドライバの成果物紐付け（1 段目 `.olean` と 2 段目 `Lean.collectAxioms` の完全一致保証・単一タイムアウト管理）という新しい複雑さを持ち込まない。
- **(d1) 2 プロセス分離を別単位で設計する**：4 GiB 枠で `dbias`（A2 のみ）・`rtc_clk`（A2+B4）・`pmu_hp`（A2+B1+B2c）まで通す要件がある場合にのみ検討する。

## 推奨と作業単位の案

推奨の組み合わせ：**`(a1)` + `(b1)` + `(p0)` + `(c0)` + `(d0)`**。

- **U24a（A2：`RV32/Check.lean` と `RV32/Sound/` の高速化）**
  - 既存モジュールの出力が `export_all.py` で 100% バイト同一であることを確認する。
  - 共有 `Typed`・信頼の根拠・`audit` には触れない。
  - `lake build`・`cargo test`・`sorry|admit|axiom|native_decide` 4 件維持・CI 通過後に次へ進む。
- **U24b（B1：Rust での死変数事実の剪定）**
  - `crates/nocompiler-typed/src/rv32/` の構造化型上で安全な死変数剪定を実装する。
  - 既存フィクスチャ全数の `safe prove` 回帰と、死変数のない関数でのバイト同一性を確認し、`pmu_hp_system_init` を含め 9/9 が 16 GiB で通ることを確認する。
- **U24c（対象関数の実証・回帰登録・文書更新）**
  - `pvt_func_enable`、`pvt_auto_dbias_init`、`rtc_clk_cpu_freq_to_pll_160_mhz`、`pmu_lp_system_init`、`pmu_hp_system_init`、`psa_free_key_slot`、TIMG1 をフィクスチャ／CLI テストへ追加する（CI 時間の上限内に収まる範囲を選定）。
  - `docs/rv32/coverage.md` と `AGENTS.md` を更新する。
- （任意・別単位）4 GiB で 10 関数集合を通したい場合は `(p1)`（B2）、出力サイズと速度をさらに約 2 倍改善したい場合は `(b4)`（B4、opt-in／密フォールバック付き）を U24 の後に独立単位として実施する。

## 人間が決めること

1. **案 A2（`(a1)`）の採否**：既存出力・`audit`・共有 `Typed`・信頼の根拠すべて不変。
2. **案 B1（`(b1)`）の採否**：`pmu_hp_system_init` を通すため、死変数事実を持つ関数の `Export.lean` の `facts` を剪定してよいか（定理文面・`audit` は不変）。また、B4（`(b4)`）を今入れるか後に回すか。
3. **案 B2（`(p1)`）の採否**：4 GiB 枠での `rtc_clk` 通過を優先して集合モジュールの `chk` 分割と `audit_set` 変更を U24 に含めるか、16 GiB 前提で `(p0)` とするか。
4. **案 B3 / C（`(c0)`）と D2（`(d0)`）の見送り**に異議がないか。
5. （作業前提の確認）リポジトリに既に存在する Windows 向け未コミット差分 5 ファイル（`AGENTS.md`、`crates/nocompiler-cli/tests/rv32.rs`、`crates/nocompiler-rel/src/{cli,kernel,prove}.rs`）は、U24a の前に別コミットとして分離するか、そのまま保持して U24a のみステージするか。

## 分からないこと・注意点

- **単発計測と並行ノイズ**：本計測 92 セルのうち 38 セル（主にベースラインの失敗・20 秒超の実行）とチャンク分割 4 セル、本番 CLI 再実行は `n=1` である。また、Round 2 の本計測は最大 4 負荷ストリームを並行実行したため、アイドル時の独立監査再実行より壁時計時間がやや長めに出ている（例：`pvt_func_enable` A2 は並行時 10.59 秒、単独時 7.08 秒）。
- **ハードウェア差（macOS 8 GB / Linux CI との対応）**：今回の数値はすべて Ryzen 7 9800X3D・RAM 128 GB の Windows 機で取得した。CI の Ubuntu ランナー（コア速度・メモリ上限が異なる）での所要時間は U24a 実装後の CI 実行で確定する。
- **B4 静的疎化の 2/105 事例**：既存の B1 剪定済み `dbias` を静的に疎化したとき、parcel 148→150 の call 辺で一時変数 ID のずれにより 2/105 が拒否された（ブロック復元でカーネル通過）。B4 を採用する場合は、Python による後処理ではなく Rust 側がカットポイント型を直接生成する設計と密フォールバックが不可欠である。
- **`psa_free_key_slot` の `.ann`**：U15 時点の元ファイルが未保存のため、`docs/rv32/u15-globals-design.md:729` の記述と逆アセンブルから 223 問い合わせ一致の `.ann` を再構成して計測した。U15 当時の文面と 1 字単位で同一とは限らないが、同規模の負荷と失敗機構（`0x42008cbe` の借用探索）を再現している。
- **A2+B4 後の次の律速**：`pmu_lp_system_init`（クエリ 0 件、全体 4.54 秒）ではブロック検査 1.94 秒・デコード点検査 0.83 秒・その他ロード処理が残る。`pmu_hp_system_init`（クエリ 3 件、全体 47.04 秒）では `chk` 型のカーネル簡約 45.1 秒が支配的である。これ以上 2 倍速くするには、デコード結果の重複走査削減とカーネル割当の削減が要る。

## 出典

- 調査・プロファイル・試作・独立監査の再現スクリプト、全 CSV・生ログ・118 定理の健全性ソースは、セッションの作業用ディレクトリ（リポジトリ外）に保存している：
  - 初期プロファイル：`scratch/u24_profile/{REPRO.md,baseline.csv,points.csv,kernel-probes.csv,presburger.csv}`
  - 追加対象（PSA・TIMG1・Dbias・PLL）：`scratch/u24_extra/{README.md,psa-223.ann,stages.csv,gates.csv,functions.csv}`
  - Round 1 試作・アブレーション：`scratch/u24_proto/{REPORT.md,REPRO.md,results.csv,axioms.csv}`
  - Round 2 試作（A2・B1・B2・B4・B2c）：`scratch/u24_proto2/{REPORT.md,REPRO.md,results.csv,axioms.csv,sizes.csv,U24Interval.lean,U24OptA.lean,U24OptASound.lean,U24Block.lean,U24BlockSound.lean,U24PruneSound.lean,prune_dead_facts.py}`
  - Astra 6.2 独立監査：`scratch/u24_audit/{AUDIT.md,production-comparison.csv,production-variants.csv,b4-16g.csv,commands.csv,Contracts.lean,Boundaries.lean,two_phase.py}`
- 既存の設計・基準文書：`docs/rv32/u23-may-loop-design.md`、`docs/rv32/u22-callee-cap-design.md`、`docs/rv32/u15-globals-design.md`、`docs/isa/trust.md`、`AGENTS.md`。
