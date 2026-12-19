# U37〜U47　RV32 ファームウェアの一括証明

`safe batch` は、リンク済みの ELF32 から関数を選び、依存先と一緒に検査する。
既定の対象はファームウェアの全入口で、同じ番地の別名をまとめる。
`--prove` を付けた実行で、Lean が検査した集合のメンバーにだけ証明結果を付ける。
ファームウェア全体を一つの入口から実行したときの安全性、関数の計算結果、実機の動作は別の問題である。

## 再実行

リポジトリ直下で実行する。Windows では PowerShell の改行継続を使うか、コマンドを 1 行にする。
出力先には新しいファイル名を指定する。

```sh
cargo build --locked --release -p nocompiler-cli
(cd lean && lake build)
fx=tests/rv32/fixtures
nc=target/release/nocompiler
"$nc" safe batch "$fx/esp32c61.elf" --infer --function nc_sum --prove
"$nc" safe batch "$fx/esp32c61.elf" --infer --ann-dir "$fx" \
  --rom "$fx/esp32c61_rev100_rom.elf" \
  --variant esp_panic_handler_disable_timg_wdts=timg \
  --prove --batch-size 6 --jobs 6 --mem 16G --timeout 300 \
  --report target/u47-proof.json --html target/u47-report.html
```

最後の例は 128 GiB 機での設定。各 Lean プロセスの上限が 16 GiB で、同時に最大 6 本起動する。
既定は 1 並列、4 GiB、180 秒、1 組の目安は 10 関数。
`--function` は繰り返せる。ROM 実装を指定するなら `--rom` と `--function rom:uart_tx_flush` を使う。
`--ann-dir` は `NAME.ann` を読み、ROM では先に `NAME.rom.ann` を探す。
`--variant ROOT=SUFFIX` は指定した起点の集合で `NAME.SUFFIX.ann` を優先する。
上の例はパニック処理から呼ぶ 3 関数だけに TIMG 用の契約を使う。
`--infer` は契約がない関数の候補を生成する。両方を指定した場合も手書きの署名は維持する。

## ESP32-C61 での測定

対象は `esp32c61.elf`（SHA-256 `57c76abcf3a7f76a58390dbda6ad3fbc49d237c30089b088701d87a1b4f0bdfe`）。
同じ入口に別名がある 31 件をまとめて、882 シンボルから 851 入口を数えた。

| 条件 | proved | proved_may_stop | proved_may_loop | 要確認 | 検査で停止 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 手書き注釈も ROM も使わない | 162 | 13 | 0 | 15 | 661 |
| 既存注釈、推論、ROM、TIMG 用の契約を併用 | 242 | 27 | 18 | 2 | 562 |

1 行目の再実行には `"$nc" safe batch "$fx/esp32c61.elf" --infer --prove --jobs 3 --batch-size 8 --mem 4G` を使う。
1 行目は 175 入口（20.6%）、2 行目は 287 入口（33.7%）。従来の 211 入口のうち、仮定付きだった `rtc_time_us_to_slowclk` は
この実行では証明できない。残る 210 入口に新規 77 入口が加わった。新規のうち
[55 入口](../../scripts/rv32/batch-leaves.txt) は空の署名と `stack 0` で通り、うち 51 入口は 2 命令以下である。
一方、`nc_sum` は手書き注釈がなくても配列の借用と停止性測度を推論して証明できた。
コードのバイト数、実行頻度、実機の処理時間で重み付けした割合は測っていない。

## 判定の読み方

| 結果 | 証明の有無 |
| --- | --- |
| `blocked` | 依存関係、注釈、Rust 検査のいずれかで止まった。理由は `reason` に記録する |
| `needs_review` | 推論したフィールドの借用が周辺レジスタを除外する。RAM を指すことを確認し、明示した契約を渡すまで証明しない |
| `checked` | Rust のみ。入口状態の存在も未確認 |
| `not_proved` | Rust は受理したが、入口状態、Lean 実行、台帳の照合などに失敗 |
| `skipped_unchanged` | 差分実行で Lean を省略した。今回の証明には含めない |
| `proved` | 指定した契約の下でメモリ安全性と復帰を証明 |
| `proved_may_stop` | 指定した停止先も許す |
| `proved_may_loop` | 安全性を証明。停止性は保証しない |

終了コード 0 は全起点が指定した検査を通ったか、差分実行で省略された場合。1 は未達の起点がある場合で、部分結果も出力する。
3 は入力や出力先などの誤り。CLI の引数エラーは 2。
`--report` を省くと JSON を標準出力に書く。`.html` を指定すると検索可能な HTML を出力する。
JSON も残すときは `--report FILE.json --html FILE.html` とする。

## 探索、契約、証明

- **U37・U40**　[呼び出しグラフ](../../crates/nocompiler-cli/src/batch/graph.rs) は
  入口ごとに直接呼び出し、末尾呼び出し、ROM のジャンプ表の先をたどる。停止先は通常の依存先から外す。
  循環や不明な辺は理由を記録する。型の上で到達不能な呼び出しを含む場合、単独でも検査器が受理すれば
  その単独の契約を改めて証明できる。別名に手書きの契約があるときは番地とバイト列の一致を確かめる。
- **U38・U39・U43・U44**　[候補生成](../../crates/nocompiler-typed/src/rv32/batch_infer.rs) は
  `#: fn NAME [] stack 0` から始め、スタック、名前のある大域、引数からの借用、整列条件、
  合流点、単純なカウントアップの不変条件と測度、1 段のポインタフィールドを提案する。
  一般のループ、任意の構造体、割り込みによって変わる大域の値は推測しない。推論で勝手に
  `partial` にはしない。入口の存在証明が通っても、すべての実際の呼び出しがその契約を満たすとは限らない。
  生成した借用と入力制約を `annotations` で確認する。`sources` には各契約の出所、修復の有無と自動補完の情報を記録する。
  例えば `pau_hal_set_regdma_entry_link_addr` のフィールドを RAM として借用すると、PAU を指す実際の入力を除外してしまう。
  フィールド経由の借用は確認に回し、周辺窓や ELF 内の番地に当たる定数オフセットからは借用を作らない。
- **U41・U42**　[一括実行](../../crates/nocompiler-cli/src/batch/proofs.rs) は契約が一致する
  閉集合をまとめ、同じ集合の証明を複数の起点で使う。大きな閉集合は単独で実行する。
  失敗した組は起点で二分し、各起点の依存先を保ったまま再試行する。各回の入力ファイルと台帳は独立する。
  `safe prove` の成功、全メンバーの名前・集合・対象 ISA・公理と仮定の有無、ROM の識別を照合する。
  同じ起点でも同じ組の他の関数が異なることがある。実際の組の契約は `proof_annotations` にある。
- **U45**　[間接辺の検出](../../crates/nocompiler-typed/src/rv32/batch_target.rs) は、
  レジスタ型で一意になった生きた命令点の行き先を `#: target` として補い、行き先を集合に加えて
  再検査する。ROM スタブならスタブ番地を保持し、実装を集合に加える。大域の初期値や
  未検証の callee 契約は仮定しない。複数候補や関数内の計算ジャンプを許す規則は追加していない。
- **U47**　[レポート](../../crates/nocompiler-cli/src/batch/report.rs) は起点ごとの集計で、
  同じ依存先を繰り返し加算しない。未証明は反例の発見を意味しない。従来の
  [sweep](../../scripts/rv32/sweep.txt) は契約別の起点を数え、ROM 単体や仮定付きの例も含む。

### 差分と再利用

`--previous OLD.json` は前回と今回の判定、入口番地、契約の変化を表示する。
`--prove --previous OLD.json --changed-only` は CLI、ELF、ROM の識別値と起点・依存先の契約が一致し、
前回の結果が証明済みのとき、Rust を再実行して Lean を省く。過去の JSON は編集可能なので、
省いた行を `proved` として数えない。`prior_proof` に以前の判定を残し、差分実行を繰り返せる。Lean のライブラリや環境だけを変更した場合やリリース前は
必ず `--changed-only` を外す。実行間でコンパイル済みの証明を信頼するキャッシュは設けていない。

## U46　注釈修復

`--repairs proposals.json` は関数名から注釈全文への JSON オブジェクトを受け取る。
パーサーで読んだ署名と既存の `target` を維持する。自動補完後の注釈も再利用できるよう、
新たな `target` は許し、型と閉集合の検査を再度行う。
変更の対象は `inv` と `join` などのブロックである。署名の弱化、仮定の追加、停止性の変更を
AI に委ねない。カーネルの検査には `--prove` を指定する。

[batch-repair.py](../../scripts/rv32/batch-repair.py) は選択した関数を検査し、診断が示す起点または依存先の
注釈を得られた場合に、指定したモデルアダプターに既定で 1 回修復を依頼して再証明する。[U58 の反復設定](u48-u60-batch.md) も参照。

```sh
python3 scripts/rv32/batch-repair.py tests/rv32/fixtures/esp32c61.elf \
  --function nc_sum --ann-dir my-annotations --report repaired.json \
  --model /path/to/local-adapter
```

`--model` 以降は利用者が選んだ信頼できるプログラムと引数。モデルは同梱しない。
標準入力の JSON に指示、関数名、注釈、診断、逆アセンブルを渡す。
標準出力は `{"annotation":"..."}` または `null`。アダプターにシェル権限や外部送信を許すかは
その実装による。CLI 本体はモデルやネットワークを呼び出さない。
