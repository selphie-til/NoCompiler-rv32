# U27　ROM の保存・復元を通る USB の問い合わせ

[U26 の調査](u26-rom-links.md)で見つかった呼び出しのうち、ESP32-C61 rev 1.0 の
`usb_serial_device_print_is_enabled` を対象にした。次のコマンドは ROM の
`ets_efuse_usb_print_is_disabled` も同じ集合で検査する。両方とも入口に引数の制限はない。
証明するのはメモリ安全性と復帰で、USB の有効状態や eFuse の値は契約に含めない。

```sh
f=tests/rv32/fixtures
target/release/nocompiler safe prove "$f/esp32c61.elf" --rom "$f/esp32c61_rev100_rom.elf" \
  --function rom:usb_serial_device_print_is_enabled --ann "$f/usb_serial_device_print_is_enabled.ann" \
  --function rom:ets_efuse_usb_print_is_disabled --ann "$f/ets_efuse_usb_print_is_disabled.ann"
```

| 番地 | 実行と検査 |
| --- | --- |
| `0x400250d6` | `jal t0` が `0x400250da` を書き、保存コードに飛ぶ。 |
| `0x40034f22` | `__riscv_save_0` が sp を 16 下げ、s2、s1、s0、ra を保存する。末尾で t0 の型が戻り番地と一致するときだけ本体の第 2 命令へ戻る。 |
| `0x400250da` | `jal ra` で `0x4001f51a` の eFuse 関数を呼ぶ。復帰後に `sltiu` と復元コードへのジャンプが続く。 |
| `0x40034f46` | `__riscv_restore_0` が 4 レジスタを復元し、sp を 16 上げて ra に戻る。 |

## 証明の範囲

Rust はハッシュを検査した ROM から 4 セグメントを切り出す。保存と復元は呼び出し元の
内部の命令として扱う。Lean の [pointsOk](../../lean/NoCompiler/RV32/Check.lean) は
本体と両断片について番地、全パーセル、16 個の命令開始点を固定値と照合する。
`Code.Disjoint` で重複を排除し、各点を実際の `Code.fetch` から再検査する。
保存からの後退辺には [U16](u16-back-tail.md) の閉じた末尾を使う。
保存中のストア、復元時のロード、sp、通常呼び出し、復帰には既存規則が適用される。
新しい 2 辺の健全性は [Rules.lean](../../lean/NoCompiler/RV32/Sound/Rules.lean) で
既存の機械意味論に対して証明する。共有 Typed、機械意味論、環境の仮定は変えていない。

命令位置の計算には先頭から復元コードの終端までの距離を使うが、領域は本体 16 バイト、
保存 12 バイト、復元 12 バイトの 3 区間に限る。全域にはさらに eFuse 関数 26 バイトが入る。
当初の 1 区間では、実際の呼び出し元 `uart_tx_one_char` と `uart_tx_one_char3` の
戻り番地 `0x40025474` と `0x400254f6` が両方とも領域内に入り、定理の入口条件を満たせなかった。
3 区間ではどちらも外にある。前者を入口状態の存在証明の証人に使う。
両呼び出し元自体は未証明で、同じヘルパーを共有する関数どうしの合成は今回の対象外である。
`Fn.check` は記録された点を走査する。型のない点は `Fn.instr` が常に真を返すため、
[check_start](../../lean/NoCompiler/RV32/Sound/Main.lean) では従来どおり全点の判定を導ける。

[U31](u31-rom-uart.md) で UART の 2 本体を追加し、独立した根の間で断片を共有できるようにした。
[U33 と U35](u32-u36-rom.md) で受信 2 本体と送信チャネル切り替えを追加した。
一般の `jal t0`、未登録の本体（`uart_tx_one_char` を含む）、他の保存・復元の組には
この規則を使えない。4 組の具体実行は [U26](u26-rom-links.md) のテストに限る。
