# U32〜U36　ESP32-C61 rev 1.0 の受信と送信チャネル切り替え

## U32　固定した本体の照合

[frame-bodies.py](../../scripts/rv32/frame-bodies.py) は ROM の SHA-256 を確認し、
`safe disasm --lean` で取り出した 7 本体の入口と全パーセルを Rust と Lean の表に照合する。
表の更新には `--write` を使う。CI は照合だけを行う。
[U27](u27-rom-frame.md) と [U31](u31-rom-uart.md) の 3 本体に次の 4 本体を加えた（U35 追補を含む）。

| 関数 | 入口 | 本体のバイト数 | 入口状態の証人に使う実際の戻り番地 |
| --- | --- | ---: | --- |
| `uart_serial_rx_one_char_block` | 0x40025394 | 24 | 0x40025576 |
| `uart_serial_rx_one_char` | 0x400253ac | 34 | 0x4002559a |
| `uart_tx_switch` | 0x4002542c | 12 | 0x4001cf32 |
| `uart_tx_flush` | 0x40025512 | 30 | 0x4001d2b8 |

各本体のフレームは 16 バイトである。最後の関数だけは呼び出し先を含めて 32 バイトを要求する。Lean が本体と `__riscv_save_0`、`__riscv_restore_0` の
3 区間の実バイトと制御の移動を検査する。独立した根はヘルパーを共有できる。
同じヘルパーを使う関数間の通常呼び出しには、以下の U35 追補で 1 件だけ例外を設けた。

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

## U35 追補　同じヘルパーを使う呼び出し

[注釈](../../tests/rv32/fixtures/uart_tx_flush.ann) は a0 の符号なし 32 ビット値をすべて許す。
4 は USB、0〜2 はシリアルの経路に入る。2 では MSPI0 を読む。残る値はどちらも呼ばずに戻る。
シリアル側の待ちが続きうるため、定理は送信完了も復帰も保証しない。

`uart_tx_flush` の 0x4002552a から `uart_serial_tx_flush`（0x40025368）を呼ぶときに限り、
[Fn.callDomOk](../../lean/NoCompiler/RV32/Check.lean) は 0x40034f22 と 0x40034f46 からの
各 12 バイトの完全一致を許す。本体との重なり、断片の部分一致、別の呼び出し先には適用できない。
USB 側は通常の分離検査を通る。

呼び出し規則には命令幅が渡らないので、Rust と Lean は PC + 2 と PC + 4 の両方が
呼び出し先の推移的なコード領域の外にあることを調べる。
[callDomOk_sound](../../lean/NoCompiler/RV32/Sound/Call.lean) は実際の命令幅から復帰先の条件を導く。
この 4 バイトの JAL は 0x4002552e に戻る。外側の入口状態には ROM の main からの戻り番地
0x4001d2b8 を使った。main 自体の証明は含まない。

次のコマンドで USB 側とシリアル側の依存先を含む 4 関数だけを再検査できる。

```sh
python3 scripts/rv32/sweep.py --prove rom:uart_tx_flush
```

## U36　再実行

リポジトリ直下で次を実行する。最後の行は 1 集合あたり最大 16 GiB を使う。

```sh
cargo build --locked --release -p nocompiler-cli
(cd lean && lake build)
python3 scripts/rv32/frame-bodies.py
python3 -m unittest discover -s scripts/rv32 -p test_sweep.py
python3 scripts/rv32/sweep.py --prove --jobs 6
```

[一覧](../../scripts/rv32/sweep.txt) の 271 集合で、起点は `proved` 214、
`proved_may_stop` 27、`proved_may_loop` 29、`proved_assuming` 1 だった。
追補を含めて追加した 13 集合のうち待つ受信と `uart_tx_flush` が `proved_may_loop`、残り 11 集合は `proved`。
各行で関数集合、判定、仮定、公理、対象 ISA を照合し、ROM を使う場合はその名前と SHA-256 も照合する。
ファームウェアの SHA-256 は実行時に表示する。各行のファイル名や周辺アクセス先は一括照合の対象外である。
`--prove` を省くと Rust の受理と関数名だけを調べ、入口状態の存在や証明結果は検査しない。
