# U32〜U36　ESP32-C61 rev 1.0 の受信と送信チャネル切り替え

## U32　固定した本体の照合

[frame-bodies.py](../../scripts/rv32/frame-bodies.py) は ROM の SHA-256 を確認し、
`safe disasm --lean` で取り出した 6 本体の入口と全パーセルを Rust と Lean の表に照合する。
表の更新には `--write` を使う。CI は照合だけを行う。
[U27](u27-rom-frame.md) と [U31](u31-rom-uart.md) の 3 本体に次の 3 本体を加えた。

| 関数 | 入口 | 本体のバイト数 | 入口状態の証人に使う実際の戻り番地 |
| --- | --- | ---: | --- |
| `uart_serial_rx_one_char_block` | 0x40025394 | 24 | 0x40025576 |
| `uart_serial_rx_one_char` | 0x400253ac | 34 | 0x4002559a |
| `uart_tx_switch` | 0x4002542c | 12 | 0x4001cf32 |

いずれもスタック 16 バイトを要求する。Lean が本体と `__riscv_save_0`、`__riscv_restore_0` の
3 区間の実バイトと制御の移動を検査する。独立した根はヘルパーを共有できる。
同じヘルパーを使う関数間の通常呼び出しは、領域の分離条件を満たさない。

## U33　UART 受信

`uart_hal_get_rxfifo_count` と `uart_hal_read_fifo` の戻り値は 0〜255。
待たずに読む関数は a1 が指す 1 バイトの書き込み権限を要求し、0 または 1 を返す。
読み取り専用にすると +0x14 のストアで拒否される。待つ関数は +0x6 に戻る経路があり、
`proved_may_loop` である。復帰した場合の値は 0〜255。データの到着や待ちの終了は保証しない。

**実際の呼び出し元には追加の条件が要る。** U33 と U34 の UART 契約は番号 0、1、2、6 に限る。
番地は順に UART0、UART1、MSPI0、UART2 の窓に入る。2 で許すのは読み出しだけである。
`uart_rx_one_char` と `uart_rx_one_char_block` は `UartDev+24` のバイトから 4 だけを除いて渡す。
`uart_buff_switch` が 3 を書けば MSPI1 の番地になる。送信側の上限検査を受信側には適用できず、
両呼び出し元は未証明である。実機への適用には [ROM-1 と IO の仮定](../isa/trust.md) も要る。

## U34　USB 受信と UART の読み出し

`usb_serial_device_rx_one_char` は a0 が指す 1 バイトを読み書きできれば 0 または 1 を返す。
格納する値は保証しない。読み取り専用または長さ 0 なら +0xc で拒否される。
以下の 5 関数は番号 208 に変えると +0x8 で周辺窓外のロードを拒否する。

| 関数 | 証明した戻り値 |
| --- | --- |
| `uart_hal_get_rxd_edge_cnt` | 0〜1023 |
| `uart_hal_get_autobaud_sts` | 0〜524288。両端だけを取ることは未証明 |
| `uart_hal_get_low_pulse_cnt`、`uart_hal_get_high_pulse_cnt` | 0〜4095 |
| `uart_hal_get_intsts_mask` | 任意の 32 ビット語 |

## U35　送信チャネルの切り替え

`uart_tx_switch` と `ets_set_printf_channel` を一緒に証明した。
両者は `ets_printf_uart` の書き込み権限を要求する。呼び出し元の権限を読み取りだけにすると
+0x4 の呼び出しで拒否される。書き込んだ値が保持されるとは仮定しない。
この大域は受信の `UartDev+24` とは別である。

## U36　再実行

リポジトリ直下で次を実行する。最後の行は 1 集合あたり最大 16 GiB を使う。

```sh
cargo build --locked --release -p nocompiler-cli
(cd lean && lake build)
python3 scripts/rv32/frame-bodies.py
python3 -m unittest discover -s scripts/rv32 -p test_sweep.py
python3 scripts/rv32/sweep.py --prove --jobs 6
```

[一覧](../../scripts/rv32/sweep.txt) の 270 集合で、起点は `proved` 214、
`proved_may_stop` 27、`proved_may_loop` 28、`proved_assuming` 1 だった。
追加した 12 集合のうち待つ受信だけが `proved_may_loop`、残り 11 集合は `proved`。
各行で関数集合、判定、仮定、公理、対象 ISA を照合し、ROM を使う場合はその名前と SHA-256 も照合する。
ファームウェアの SHA-256 は実行時に表示する。各行のファイル名や周辺アクセス先は一括照合の対象外である。
`--prove` を省くと Rust の受理と関数名だけを調べ、入口状態の存在や証明結果は検査しない。
