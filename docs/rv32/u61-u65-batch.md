# U61〜65　停止経路とバッファ処理の一括証明

[前回](u48-u60-batch.md) と同じ 851 入口を、以前の証明を流用せずに再検査した。
入口番地と名前で照合すると、前回証明できた全入口が同じ判定を維持した。
証明済み合計は、通常復帰・停止先あり・ループ可の合計。

| 設定 | 前回 | 証明済み合計 | 通常復帰 | 停止先あり | ループ可 | 要確認 | 未証明・検査で停止 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 推論のみ | 188 | 193 | 173 | 20 | 0 | 17 | 641 |
| 既存注釈・推論・ROM | 288 | 294 | 243 | 31 | 20 | 4 | 553 |

併用時の増分は通常復帰 1、停止先あり 4、ループ可 1。
別に行った `sweep.py` の 277 集合は Rust のみの検査で、入口数には加算しない。

## U61　前回との照合と停止経路

`safe batch --previous` は同名の関数を番地で区別する。今回の ELF では
`delay_us` が 0x40807148 と 0x40807286 にある。両方とも未証明で、前回も同じ。
名前が一意なら、リンク後の番地変更を `entry_changed` として記録できる。
`--changed-only` で証明を省く場合は常に番地の一致が必要。

`--infer` は分岐や呼び出しのない命令列の末尾で、既知の停止先に
直接、または `auipc` と `jalr` で到達するときに `ensures false` を提案する。
これは通常復帰がないという事後条件。入口の引数には条件を加えない。
従来どおり Rust が閉集合を検査し、Lean が入口の存在と停止先に至るまでの安全性を検査する。
停止先の実装は保証の対象外。

| 停止先 | 推論で新たに証明した関数 |
| --- | --- |
| `abort` 0x40803fc0 | `spi_timing_get_flash_timing_param` |
| `__assert_func` 0x40804036 | `intr_get_item.part.0`、`memspi_host_erase_block.part.0`、`regdma_find_module_link_head.part.0`、`prvDeleteTCB.part.0` |

`prvDeleteTCB.part.0` は以前から手書き注釈で証明できていた。

## U62〜63　入口契約と残る制限

- [memcmp](../../tests/rv32/fixtures/memcmp.ann) は 2 本の長さ n の読み取り専用範囲を借りる。
  n が 4 以上ならモデルが両方の先頭に 4 バイト整列を要求する。機械語に整列チェックはなく、呼び出し側がこの条件を満たすかは未確認。バイトループの合流点で
  前の反復の添字を保持できず、停止性は未証明。比較結果の正しさも主張しない。
- [module_runtime_attach](../../tests/rv32/fixtures/module_runtime_attach.ann) は
  NULL を許す。非 NULL の場合は先頭から 20 バイト先の 4 バイトを読み取れることを要求する。
  復帰し、戻り値が 0 または 1 であることを証明した。
- [mbedtls_platform_zeroize](../../tests/rv32/negative/mbedtls_platform_zeroize.ann) の
  `memset_func` は可変の大域なので、初期値を呼び出し先とは仮定できない。
  `spi_flash_encryption_hal_done` には禁止領域への書き込みがあり、
  `regdma_link_get_next` では複数の行き先、`esp_mmu_paddr_find_caps` では
  重なるループ区間とポインタの型が未解決。

## U64　回帰テスト

`cargo test --locked --release -p nocompiler-cli --test rv32 u64` で
停止経路 5 件の判定と番地、追加した 2 契約の証明、公理を検査する。
負例は `memcmp+0x6` の整列不足、`module_runtime_attach+0x2` の借用不足、
`mbedtls_platform_zeroize+0x16` の行き先不明。

`intr_handler_get` と `intr_handler_set` は、添字 0〜31 の契約で
`intr_get_item.part.0` に到達しない。停止先を持つ閉集合が通った場合でも、
同じ契約で起点だけを再検査し、停止先なしで通ればその証明を別に作る。
他の起点とまとめる際にも、除いた依存を戻さない。
これで両関数の `proved` を維持し、アサート側の関数だけに停止先が残る。

## U65　再現手順

`cargo build --locked --release -p nocompiler-cli` と `lean` ディレクトリでの
`lake build` を済ませ、リポジトリ直下で実行する。出力先は未使用の名前を指定する。
未証明の起点が残るため、一括証明はどちらも終了コード 1。
前回の JSON がある場合は `--previous FILE` を加えて比較できる。
全件の再証明には `--changed-only` を付けない。

```sh
fx=tests/rv32/fixtures
nc=target/release/nocompiler
"$nc" safe batch "$fx/esp32c61.elf" --infer --prove --jobs 3 --batch-size 6 \
  --mem 16G --timeout 300 --report target/auto.json
"$nc" safe batch "$fx/esp32c61.elf" --infer --ann-dir "$fx" \
  --rom "$fx/esp32c61_rev100_rom.elf" --variant esp_panic_handler_disable_timg_wdts=timg \
  --prove --mem 16G --timeout 300 --jobs 5 --batch-size 6 --report target/combined.json
python3 scripts/rv32/sweep.py --jobs 5
```
