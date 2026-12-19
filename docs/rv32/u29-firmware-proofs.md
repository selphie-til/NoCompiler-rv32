# U29 ファームウェアの証明

対象は ESP-IDF v6.1.1 でビルドした [`esp32c61.elf`](../../tests/rv32/fixtures/esp32c61.elf)。
[カバレッジ調査](coverage.md)から、フラッシュ暗号化を調べる閉集合と、フラッシュ HAL・
チップドライバの葉関数を選んだ。7 関数は ELF 上で異なる入口を持つ。
証明はファームウェア ELF と既存の検査規則だけで行った。
U16 では [`esp_mspi_get_alignment` の証明](u16-back-tail.md)で
`efuse_hal_flash_encryption_enabled` の契約を仮定していた。今回は eFuse の読み出しと
ループを含め、実際に呼び出す関数を同じ集合で検査した。
U16 が仮定した契約には停止性が含まれる。U29 はこの仮定を外し、4 関数に対して
停止性を要求しない `proved_may_loop` を得た。周辺レジスタの読み出しには
[IO-1、IO-2](../isa/trust.md#trusted-rv32) が必要である。
eFuse の 2 関数、`is_partition_encrypted`、`spi_flash_chip_winbond_get_caps` は
戻り値に任意の語を許す。実装の計算内容までは保証しない。

## 契約と判定

| 関数 | ELF 入口 | 入口契約と戻り値 | 判定 |
| --- | --- | --- | --- |
| `esp_mspi_get_alignment` | `0x408030fa` | 任意のアドレス値、スタック 16 バイト。戻れば 1 または 16。 | `proved_may_loop` |
| `is_partition_encrypted` | `0x42006684` | フラグ、種別、サブタイプを任意の 3 語として受け取る。スタック 32 バイト。 | `proved_may_loop` |
| `esp_ptr_external_ram` | `0x408030f6` | 任意のアドレス値。この ELF の関数は常に 0 を返す。 | `proved` |
| `esp_efuse_is_flash_encryption_enabled` | `0x408018a2` | 引数なし。eFuse HAL へ末尾呼び出し。 | `proved_may_loop` |
| `efuse_hal_flash_encryption_enabled` | `0x408006ea` | 引数なし。EFUSE0 の `0x600b4830` を読み、ビット 25:23 のパリティを求める。 | `proved_may_loop` |
| `spi_flash_encryption_hal_check` | `0x40801ede` | アドレスとアラインメントを任意の 2 語として受け取る。戻り値は 0 または 1。 | `proved` |
| `spi_flash_chip_winbond_get_caps` | `0x40806dbc` | 記述子の `p + 24` から 1 バイトを読み出せること。任意のバイト値とアラインメントを許す。 | `proved` |

集合の呼び出し元は `esp_mspi_get_alignment` と `is_partition_encrypted`。
前者は `esp_ptr_external_ram` と暗号化判定を呼び、後者は暗号化判定を呼ぶ。
両者が呼ぶ `esp_efuse_is_flash_encryption_enabled` は `jal x0` で eFuse HAL へ移る。
eFuse HAL の後退辺では `srli` の結果に上限が付く。現行の規則ではシフト前との大小関係を
導けないため、HAL とその呼び出し元に `partial` を使った。該当する 4 関数の定理は
[実行の各接頭辞の安全性](u23-may-loop-design.md)を扱う。

## 再実行

リポジトリのルートから実行する。Windows では `nc=target/release/nocompiler.exe` とする。

```sh
nc=target/release/nocompiler
f=tests/rv32/fixtures

"$nc" safe prove "$f/esp32c61.elf" --mem 4G \
  --function esp_mspi_get_alignment --ann "$f/esp_mspi_get_alignment.ann" \
  --function is_partition_encrypted --ann "$f/is_partition_encrypted.ann" \
  --function esp_ptr_external_ram --ann "$f/esp_ptr_external_ram.ann" \
  --function esp_efuse_is_flash_encryption_enabled --ann "$f/esp_efuse_is_flash_encryption_enabled.ann" \
  --function efuse_hal_flash_encryption_enabled --ann "$f/efuse_hal_flash_encryption_enabled.ann"

"$nc" safe prove "$f/esp32c61.elf" --mem 4G \
  --function spi_flash_encryption_hal_check --ann "$f/spi_flash_encryption_hal_check.ann"

"$nc" safe prove "$f/esp32c61.elf" --mem 4G \
  --function spi_flash_chip_winbond_get_caps --ann "$f/spi_flash_chip_winbond_get_caps.ann"
```

3 コマンドとも終了コード 0。Lean が検査した定理は
`RV32Prove.set_esp_mspi_get_alignment.proved`、
`RV32Prove.fn_spi_flash_encryption_hal_check.proved`、
`RV32Prove.fn_spi_flash_chip_winbond_get_caps.proved`。
集合の 5 入口と各単独関数について、生成モジュールの `pre_sat` が入口状態の存在を示す。
各コマンドの公理監査の出力は `propext`、`Classical.choice`、`Quot.sound`。

## 負例

同じ ELF と `safe prove --mem 4G` を使い、変更する注釈は一時ファイルに置いた。

| 入力 | 結果 |
| --- | --- |
| `esp_efuse_is_flash_encryption_enabled` だけを `--function` と `--ann` で指定 | 終了コード 1、`[call]`。オフセット `0x0` の末尾呼び出し先が閉集合にない。 |
| `efuse_hal_flash_encryption_enabled` だけを指定し、`partial` を外してループの注釈を `inv [bits] a5: int(bits), a0: int where 0 ≤ bits < 2147483648 decreases bits` に差し替え | 終了コード 1、`[rank]`。オフセット `0x1c` の後退辺が測度を下げると示せない。 |
| `spi_flash_chip_winbond_get_caps` の借用を `p + 23 ↦ bytes[1] ro` に差し替え | 終了コード 1、`[load]`。実際の読み出し `p + 24` は借用の範囲外。 |

アプリの入口 `app_main` も調べた。`sum_fn`、`qmul_fn`、`pixel_fn` は
[アプリの C ソース](../../examples/rv32/esp-idf/main/main.c)で `volatile` の関数ポインタとして
宣言されている。各間接呼び出しの `target` と `nc_*` の既存契約を付けても、
`safe check` は最初の `jalr`（`0x42006214`）で `[call]`、終了コード 1 だった。
大域から読み出した `a5` の値が `nc_sum` の入口 `0x42006254` だと示すには、
大域の値について現行モデルが持たない情報が要る。
