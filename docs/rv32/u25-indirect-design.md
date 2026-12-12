# U25　レジスタ経由の呼び出しとジャンプ

2026-12-12。基準は U24c（`a50a99cf`）。最初に拒否の診断を修正した。受理する範囲については同日に案 A の承認を得た。

## 26 関数という見積もり

[U23 の計測](coverage.md#u23-の後) の 302 → 328 は、`--rom` で `CALL:reg` と `JUMP:*` を阻害要因から外した場合の模型の値である。[coverage.py](../../scripts/rv32/coverage.py) は行き先不明の呼び出しに対して実際の callee を探索しない。行き先を決めると、その関数の検査、呼び出し規約、借用、スタック、停止先、再帰の有無も問われる。

### 再計測

リポジトリ直下で次を実行する。Windows の PowerShell では先に `$env:TMPDIR = $env:TEMP` を設定し、`python3` を `py -3` に置き換える。

```sh
python3 -I scripts/rv32/coverage.py --rom tests/rv32/fixtures/esp32c61_rev100_rom.elf --indirect
```

増分 26 入口のうち、21 入口に該当命令がある。残り 5 入口は `__bufio_flush`、`__bufio_setdir_locked`、`mbedtls_zeroize_and_free`、`psa_initialize_key_slots`、`psa_remove_key_data_from_memory`。この 5 入口は呼び出し先が候補に加わることで増える。`__bufio_seek` は自分にも呼び出し先にも阻害要因があるので、21 入口の側で一度だけ数えた。

| 飛び先の由来 | リンクあり（call） | リンクなし（jump） | 合計 |
| --- | ---: | ---: | ---: |
| 引数からたどるフィールド | 11 | 7 | 18 |
| 大域からのロード | 6 | 6 | 12 |
| 引数の値 | 0 | 1 | 1 |
| 合計 | 17 | 14 | 31 |

全 31 箇所の命令語は ELF の `c.jalr` または `c.jr` と照合した。由来は命令点での模型の推定である。リンクなしの 14 箇所は末尾呼び出しの形をしている。関数内の表に飛ぶと特定できた箇所はない。実行時の飛び先が必ず外部だとは証明していない。ROM の `memset` には関数内の計算ジャンプがあるが、この 26 入口には含まれない。

### 行き先を戻すと何が変わるか

大域の初期値から番地を読めた 9 箇所について、その値が変わらないと仮定して模型の呼び出し辺を補い、貸し出しと呼び出しの閉包を計算し直した。すると `app_main` と mbed TLS 関連の 8 入口が候補から外れた。たとえば `app_main` の最初の呼び出しで `nc_sum` に配列を貸すには、大域の範囲についても検査が必要になる。残り 17 入口にも未解決の辺がある。この試算で使った仮定は検査器には入れていない。

## U24c でどこで止まるか

1. [Rust の集合構築](../../crates/nocompiler-typed/src/rv32/mod.rs) の `call_sites` は、型推論に先立って命令列を走査する。`jalr` は基底レジスタに追跡中の `auipc` の値がある場合だけ行き先を登録する。`call_targets` から ROM の入口、集合の辺、仮定する callee を求め、callee を先に検査する。単に関数を 2 個指定しても両者の間に辺はできない。
2. [Rust の call_target](../../crates/nocompiler-typed/src/rv32/check.rs) と [Lean の Fn.callTarget](../../lean/NoCompiler/RV32/Check.lean) は命令点のレジスタ型を使う。線形式の変数項が空なら即値を加算し、32 ビットで折り返して下位 1 ビットを落とす。型が変数で、別の事実から値が一意に決まるだけでは定数として扱わない。
3. 生きた経路の通常・末尾呼び出しでは、型から決まった番地が callee の表に必要になる。停止先には別の規則がある。下の例で +24 の値を `abort`（`0x40803fc0`）にして `ensures false` を書くと、表になくても `checked` で `stops abort` となる。`jalr x0` のうち戻り命令以外を末尾呼び出しとして検査する規則は、関数内ジャンプの証明には使えない。

### 対照実験

`spi_flash_chip_generic_read_reg`（`0x40806392`）は `a0` からポインタを 2 回たどり、表の +24 のワードを `a5` に読み、+8 の `jalr zero, 0(a5)` で飛ぶ。次は検査器の機能を切り分けるための人工的な契約である。

```text
#: fn spi_flash_chip_generic_read_reg [c,h,t,x]
#:   in a0: int(c), a2: int(x)
#:   borrow c ↦ bytes[4] ro {0: int(h)}
#:   borrow h ↦ bytes[4] ro {0: int(t)}
#:   borrow t ↦ bytes[28] ro {24: int(0x4200626e)}
#:   where 4 ∣ c ∧ 4 ∣ h ∧ 4 ∣ t
#:   stack 64
```

実験では `nc_qmul` の入口を選んだ。両関数のバイト列は `esp32c61.elf` のものを使った。通常の `safe check` で両方を指定しても呼び出し元は `[call]` で拒否された。リポジトリ外で `nc_qmul` の検査済みレコードから `Callee` を作り、`infer::build_in` に渡すと、呼び出し元の Rust 検査も通った。呼び出し元を先に並べて `witness::find_in`、`lean::set_module`、`lean::audit_set` を実行し、生成した `U25Control.proved` を `lake env lean -M4096` で検査した。依存公理は `propext`、`Classical.choice`、`Quot.sound`。この実験は現行の定理を使えることだけを示す。実際のファームウェアが `nc_qmul` を呼ぶ根拠はなく、証明済み関数の集計には入れない。

### U25a の回帰試験

[CLI のテスト](../../crates/nocompiler-cli/tests/rv32.rs) では、上の末尾呼び出しでフィールドを奇数 `0x4200626f` に変え、次の指定を加える。`jalr` が下位 1 ビットを落とした後の番地と照合する。

```text
[at .Lspi_flash_chip_generic_read_reg_8]
#: target 0x4200626e
```

通常呼び出しには `spiflash_end_default`（`0x40805d4c`）の +0x14 を使う。引数の +8 からたどる表の +4 を `esp_system_get_time_resolution`（`0x408002c4`）とする。これも人工的な契約である。ELF の `esp_flash_spi1_default_os_functions` と `esp_flash_noos_functions` の初期値はそれぞれ `spi1_end`（`0x40800320`）と `end`（`0x40800362`）である。後者には未対応の CSR 書き込みがある。どちらの表を実行時に使うかは仮定しない。

通常呼び出しも上の対照実験と同じ方法で callee を渡し、`U25Normal.proved` を Lean カーネルで検査した。依存公理は同じ 3 個だった。

両試験で呼び出し元と呼び出し先がともに `proved` となり、依存公理が標準の 3 個だけであることを確認した。次に指定と集合を保ったままフィールドを `0x42000000` に変更すると、両試験とも `safe check` が拒否した。

```sh
NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --locked --release -p nocompiler-cli --test rv32 safe_prove_checks_single_indirect_targets -- --exact
```

### 引数から決まる末尾呼び出し

`modem_clock_configure_impl`（`0x408013be`）でも次の注釈と既存の `nc_qmul.ann` を使い、4 GiB 上限の `safe prove` で 2 関数とも `proved` を確認した。依存公理は同じ 3 個である。分岐後の合流点で `a6` の型を保ち、+0x50 の飛び先を検査する。実際に渡される `a3` は確認できていない。この例も検査用の契約である。

```text
#: fn modem_clock_configure_impl [c,i,x]
#:   in a0: int(c), a1: int(i), a2: int(x), a3: int(0x4200626f)
#:   borrow c ↦ bytes[16] ro
#:   where 4 ∣ c ∧ 0 ≤ i ∧ i ≤ 13
#:   stack 16
[at .Lmodem_clock_configure_impl_42]
#: join a2: int, a6: int(0x4200626f), a7: int(x)
[at .Lmodem_clock_configure_impl_50]
#: target 0x4200626e
```

### 実物の表を使う場合

`esp32c61.elf` の `esp_flash_default_host`（同名のうち `0x40807704`、88 バイト）には +24 に `memspi_host_read_status_hs`（`0x40805e20`）、+64 に `spi_flash_hal_poll_cmd_done`（`0x408024d2`）の番地が入っている。前者はさらに +0x32（`0x40805e52`）でレジスタ経由の呼び出しを持つ。後者を `spi_flash_hal_resume` の表の +64 に指定し、既存の `spi_flash_hal_poll_cmd_done.ann` と同じ MSPI1 の基底を与えると、呼び出しに先立つ +0xa のストアが `[store]` で拒否された。書き込み先 `0x6000309c` は禁止範囲内にある。

ELF の初期値だけで実行中の表が不変とは言えない。引数からたどるフィールドは入口契約と FIELD-1 が必要である。割り込みなどが変更しうる大域の読み出しに、初期値をそのまま使う規則は入れない。

## U25a の集合構築

[注釈の読み込み](../../crates/nocompiler-typed/src/rv32/ann.rs) は `target` をバイトオフセットごとに記録する。[行き先の解決](../../crates/nocompiler-typed/src/rv32/targets.rs) は命令走査で行き先が分からなかった点だけを対象にし、重複や停止先を拒否する。集合構築では通常の走査結果にこの辺を足す。推論では指定のある点に生きた辺が入り、型から得た番地が一致することを検査する。注釈そのものは Lean には渡さない。生成したレコードの各呼び出しを既存の Lean 検査器が判定する。

## 拒否の診断

命令走査で検出した辺には従来どおり、追加すべき関数を案内する。型だけで判明する行き先に指定がない場合は、命令点のラベルと `target` に指定する番地を示す。ROM の入口スタブに対応する実装が集合にない場合は、`--function` に渡す実装名を示す。`--assume` の未使用判定も走査の結果である。ROM の `memset` では +0x36 の間接ジャンプのために +0x3a への辺を作れない。ここで `join` を足しても行き先は決まらない。さらに +0x96 にはリンクを伴う関数内の `jalr ra, -88(a3)` があり、案 C でジャンプ表だけを扱っても足りない。

## U25b　関数ポインタを設定する側も証明する

[C の例と再実行手順](../../examples/rv32/callbacks/README.md) では、呼び出し元が 2 つの番地を作るところから末尾呼び出し、通常呼び出し、最後のワード読み出しまでを同じ集合に入れた。4 GiB 上限で全 4 関数が `proved` になった。借用の不足と再リンクによる番地の不一致は別々に拒否された。U25a の対照実験で入口契約に置いた関数ポインタの値を、この例では外側の関数が満たす。既存の ESP32-C61 ファームウェアで同じ値が渡ることは主張しない。

### 既存ファームウェアでの拒否例

[検査テスト](../../crates/nocompiler-typed/tests/rv32_check.rs) の `an_indirect_poll_target_does_not_authorize_the_preceding_mspi_store` は、上記の `spi_flash_hal_resume` に +0x12 で `target spi_flash_hal_poll_cmd_done` を指定する。両方を `partial` とし、表の +64 の値と MSPI1 の基底を入口で要求した。呼び出し先は Rust 検査を通り、呼び出し元の +0x12 でも末尾呼び出し規則は成立する。一方、+0xa の MSPI1 への書き込みは引き続き拒否される。集合全体は証明されていない。

## U25c　標準ストリームのコールバック

`esp32c61.elf` の `__stdin`（`0x4080751c`）、`__stdout`（`0x408074cc`）、`__stderr`（`0x4080747c`）の初期値を照合した。各表の +0x44 に `write`（`0x42005df2`）、+0x48 に `lseek`（`0x42005dfc`）がある。これは実行時の不変性を示さない。

証明した集合の入口は [lseek](../../tests/rv32/fixtures/lseek.ann) である。ファイル記述子や位置の値には制約を置かない。`tp` の指す整列済み 4 バイトを排他的に読み書きでき、48 バイトのスタックを使えると仮定する。末尾呼び出し先の [_lseek_r](../../tests/rv32/fixtures/_lseek_r.ann) は [__errno](../../tests/rv32/fixtures/__errno.ann) が返す `tp` に 88 を書き、−1 を返す。書き込み値は命令列から読んだ。出口契約に含めたのは戻り値である。借用を読み取り専用にすると +0x1a の `sw` が拒否される。

```sh
d=tests/rv32/fixtures
target/release/nocompiler safe prove "$d/esp32c61.elf" --mem 4G \
  --function lseek --ann "$d/lseek.ann" \
  --function _lseek_r --ann "$d/_lseek_r.ann" \
  --function __errno --ann "$d/__errno.ann"
```

`_lseek_r` はこの ELF の `syscall_not_implemented` の弱い別名である。入口 `0x42005e1a` は `_open_r` や `_close_r` とも共通で、ここでは固定引数の `lseek` が使う契約だけを検査した。可変長引数の ABI 全般や他の別名の契約は対象外である。集合に呼び出し先がないときは同じ入口の名前を列挙する。上の手順では注釈の関数名に合わせて `_lseek_r` を選ぶ。

3 関数は閉じた集合で `proved`。この集合内の辺は直接呼び出しであり、26 候補の間接呼び出し元は含まない。調査で残った制約は次のとおり。

- `__bufio_seek` は +0x58 で表の `lseek` を呼ぶ前に `__bufio_setdir_locked` を呼ぶ。モード変更時の `__bufio_flush_locked` から `write` 経由で ROM の `uart_tx_one_char` に至る。先頭の `jal t0, 0x40034f22` はリンクレジスタが `ra` でないため未対応。ここで後続への `join` を案内していた診断を修正した。`_write_r_console` 単独でも、試した注釈では +0x32 の読み出しに必要な `s0` の型を得られなかった。
- `dev.1`（`0x408078c0`）の +0x38 は `modem_clock_configure_impl` 自身の入口を指す。同関数が +0x50 で使うコールバックの引数 `a3` の供給元は未確認である。

## 選択肢

| 案 | 扱える範囲 | 変更と限界 |
| --- | --- | --- |
| A　命令点と callee を明示 | 入口のレジスタや借用フィールドから、型で 1 個の定数に決まる通常・末尾呼び出し | RV32 の注釈と Rust の集合構築を変更。既存の Lean 規則で各辺を再検査する。候補が複数ある点は拒否 |
| B　複数の候補を列挙 | 事実と型から有限集合への所属を証明できる呼び出し | Rust と Lean の検査規則と健全性補題を追加。全候補の入口を満たし、各復帰状態から後続の型を導く必要がある |
| C　関数内のジャンプ表 | 飛び先が同じ関数の命令点になる間接ジャンプ | 辺の網羅性、命令境界、合流、後ろ向きの辺と測度を検査。呼び出しとは別の設計が要る |

案 A では注釈を表の構築にだけ使う。注釈が指す番地と命令点の型から計算した番地が一致しなければ拒否する。既存の ROM 解決、循環拒否、借用の保持判定、停止先の伝播に同じ辺を渡す。存在しない命令点、戻り命令、重複、未使用の指定を拒否する。最初は閉じた集合に限り、`--assume` の発見法を緩めない。指定のない既存の証明はそのまま残す。

案 A の指定には番地か、一意に引ける名前（ROM なら `rom:` 付き）を使う。既存の停止先と到達不能点への指定は拒否する。指定は `Ann` の合流点を表す `blocks` とは別に保持し、ROM の入口スタブに実装の注釈を複製するときは両方を空にする。

案 A で表の値を固定した証明を使えるのは、その値を保証できる呼び出し元に限られる。定数範囲の借用にフィールドは書けないので、大域由来の 12 箇所（例は `mbedtls_free_func`）はこの方法では扱えない。FIELD-1 が破れると未検証コードに飛ぶ恐れがある。MSPI1 の例も示すように、26 は模型上の上限である。

**採用したのは案 A。** まず引数そのものを使う `modem_clock_configure_impl` の末尾呼び出しと、引数のフィールドを使う `__bufio_flush_locked`、`__bufio_seek` の通常呼び出しを調べる。前者の `a3` の実際の供給元、後者のコールバックとバッファの借用契約は未確認である。実物の呼び出し元に適合する契約を示せるまでは、人工的な飛び先による実験と実際のファームウェアでの実証を分けて報告する。案 B・C と大域の不変性の扱いは別に判断する。
