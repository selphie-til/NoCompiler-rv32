# U31　ROM の UART 送信と FIFO 待ち

ESP32-C61 rev 1.0 の ROM では、次の 2 関数が [U27](u27-rom-frame.md) と
同じ `__riscv_save_0` と `__riscv_restore_0` を使う。どちらも周辺の状態を
読み直すため、FIFO の状態が変化しない実行も許す。保証はメモリ安全性と、
復帰した場合の契約である。文字が端末まで届くことや待ち時間の上限は扱わない。

| 関数 | 本体 | 必要なスタック | 判定とループ先頭 |
| --- | --- | ---: | --- |
| `uart_serial_tx_one_char` | `0x40025340` から 40 バイト | 32 バイト | `proved_may_loop`、`+0xc` |
| `uart_serial_tx_flush` | `0x40025368` から 18 バイト | 16 バイト | `proved_may_loop`、`+0x6` |

送信関数の 32 バイトは保存用の 16 バイトと本体の 16 バイトである。
送信データには任意の語を許す。復帰する場合、送信関数は 0 を返す。

## ポートとアクセス先

ROM の HAL は入力を `n` として `0x60000000 + 4096 * n` を基点にする。
[周辺の表](u14-periph-design.md) で UART0、UART1、UART2 に対応する番号は
0、1、6 である。送信と待ちの両方でこの 3 値を許す。
実際の ROM の呼び出し元が保証するのは 0〜2 である。6 は番地計算上 UART2 を指す値である。
`uart_serial_tx_flush` は読み出すだけなので 2 も許す。`uart_serial_tx_one_char` に
2 を渡すと `+0x1c` の書き込み関数への呼び出しで契約を満たせない。
入口の存在証明には、それぞれの実際の戻り先 `0x4002552e` と `0x400254a6` を使う。

| 関数 | 判定 | 検査したアクセス |
| --- | --- | --- |
| `uart_hal_get_txfifo_count` | `proved` | 基点 + 28 の読み出し。番号 2 の MSPI0 の読み出しも許す |
| `uart_hal_write_fifo` | `proved` | 基点への書き込み。番号 2 では MSPI0 に入るため `+0x8` の `[store]` で拒否 |
| `ets_get_printf_channel` | `proved` | 大域 `ets_printf_uart` から 1 バイト読み出す。値の範囲は仮定しない |
| `usb_serial_device_tx_flush` | `proved` | USB_SERIAL_JTAG の `0x6000f004` に 1 を書く |

## 実バイトと適用範囲

U31 時点では USB の問い合わせと上の UART 2 関数が対象である。
[U33 と U35](u32-u36-rom.md) で受信と送信チャネル切り替えも加えた。Rust と Lean は、入口番地と
本体の全パーセル、保存・復元の全パーセルを照合する。Lean は本体を先頭から
復号して命令開始点を求める。各関数の領域はその本体と 2 断片の 3 区間である。
複数の本体を一緒に検査するとき、画像には同じ ROM の保存・復元を一度だけ入れる。
各本体からの辺、t0 の値、復帰先は個別に検査する。

同じ断片を共有する関数間の通常呼び出しは、[U35 追補](u32-u36-rom.md) の `uart_tx_flush` から
`uart_serial_tx_flush` への呼び出しに限り許す。
`uart_tx_one_char` と `uart_tx_one_char3` はどちらも USB の問い合わせを呼び、
この問題が残る。さらに両者が呼ぶ `usb_serial_device_tx_one_char` には、
`+0x40` で別の保存ヘルパーに入る経路と、可変の大域を経由して得た番地への
`+0x2c` の間接呼び出しがある。これら 3 関数は未証明である。

## 再実行

[U30 の準備](coverage.md) の後、次のコマンドで各集合を検査する。
CLI テストは 6 関数をまとめ、ループの番地と書き込み先も照合する。

```sh
python3 scripts/rv32/sweep.py --prove rom:uart_serial_tx_one_char rom:uart_serial_tx_flush \
  rom:uart_hal_get_txfifo_count rom:uart_hal_write_fifo rom:ets_get_printf_channel rom:usb_serial_device_tx_flush
NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --locked --release -p nocompiler-cli --test rv32 u31
```
