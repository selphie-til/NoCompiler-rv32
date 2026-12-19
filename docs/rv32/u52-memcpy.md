# U52 — ファームウェアの `memcpy`

対象は [`esp32c61.elf`](../../tests/rv32/fixtures/esp32c61.elf) の
`memcpy`（`0x408040ec`、210 バイト）。
[`memcpy.variant.ann`](../../tests/rv32/fixtures/memcpy.variant.ann) の入口契約の下で、
メモリ安全性、停止、戻り値 `a0 = d` を証明した。
コピー前後のバイト列の一致はこの契約に含まれない。

## 契約と適用範囲

- コピー先 `d` とコピー元 `s` に長さ `n` の書き込み可能範囲と
  読み出し可能範囲をそれぞれ借用する。スタック使用量は 0。
- 両方の番地が 4 バイト境界にあり、`0 ≤ n < 2^31`、
  `d + n < 2^32`、`s + n < 2^32` を満たすことを要求する。

たとえば長さ 4 で、コピー先が 4 バイト境界、コピー元がその境界から 1 バイト
ずれた入力では、`0x40804112` の `lw` が非整列になる。
現行の [RV32 機械モデル](../../lean/NoCompiler/RV32/Machine.lean) では
このロードに後続状態がないため、通常の `memcpy` の全入力には適用できない。

## ループ

入口でコピー先が整列しているため、先頭バイトをコピーするループへの分岐は
到達不能になる。残る 3 つのループの不変条件は、両カーソルが同じバイト数
`i` だけ進んだことを保持する。ワードを処理する 2 つのループでは
`d + n` を切り下げた 4 バイト境界まで、それぞれ 36 バイトまたは 4 バイトの
余裕を保持する。末尾のバイトループは `i < n` のときだけ読み書きする。
測度はいずれも `n − i`。

## 広い契約の試行

コピー先を 4 バイト境界まで進める先頭バイト数を `k = (−d) mod 4` とする。
`n ≤ k + 3` ならワードを読まない。それ以外ではコピー元も同時に
4 バイト境界に達するよう `d ≡ s (mod 4)` が必要になる。
この条件と `0 ≤ n < 2^32`、`d + n < 2^32`、`s + n ≤ 2^32` を使い、
先頭バイトループの不変条件を追加した試行（`cf54fb3b` の `memcpy.variant.ann`）は Rust で `checked`（942 クエリ）。
`safe prove` は 32 GiB でメモリ上限、64 GiB でカーネルの決定的タイムアウトに達した。
ワード側の不変条件にコピー元の整列を明記した試行でも、64 GiB の
`safe prove` は決定的タイムアウトに達した。その生成モジュールを
`lake env lean -M65536 -DmaxHeartbeats=0 -DmaxRecDepth=100000` で検査すると、
カーネルのメモリ上限に達したため、広い契約の証明は得られなかった。

## 再現

リポジトリ直下で release ビルドと `lean` ディレクトリでの `lake build` を済ませる。
一覧の `memcpy.variant` は ELF の `memcpy` に対応する。通常の CI では Rust 検査を行う。
`python3 scripts/rv32/sweep.py --prove --mem 16G memcpy.variant` で判定と公理も照合できる。

```powershell
target/release/nocompiler.exe safe check tests/rv32/fixtures/esp32c61.elf --function memcpy --ann tests/rv32/fixtures/memcpy.variant.ann
target/release/nocompiler.exe safe prove tests/rv32/fixtures/esp32c61.elf --function memcpy --ann tests/rv32/fixtures/memcpy.variant.ann --mem 16G --timeout 600
```

Rust の検査は `checked`（802 クエリ）。Lean は `RV32Prove.fn_memcpy.proved`
を検査し、`proved` を返した（再実行で 60.5 秒）。公理監査の結果は
`propext`、`Classical.choice`、`Quot.sound` の 3 つ。

一時ファイルで以下の負例を確認した。

| 注釈の変更 | 結果 |
| --- | --- |
| 広い契約の整列条件を除去 | 終了コード 1。4 バイトと 36 バイトのループで `[load]` |
| 広い契約の整列条件を `n = 4`、`4 ∣ d`、`4 ∣ s − 1` に置換 | `safe prove` が終了コード 1。`+0x26` の `lw` を Rust が `[load]` で拒否し、Lean の実行前に終了 |
| コピー先を `rw` から `ro` に変更 | 終了コード 1。ワードおよびバイトの書き込みで `[store]` |
