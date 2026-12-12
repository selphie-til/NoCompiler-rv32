# U28　ROM の文字列・メモリ関数の証明

ESP32-C61 rev v1.0 のマスク ROM から、文字列とバイト列を有界に走査する 6 関数を選んだ。証明の入力は Espressif が公開した ELF の各シンボルのバイト列。すべて異なる入口を持ち、スタックを使わず、他の関数を呼ばない。[ROM ELF の出所と SHA-256](../../tests/rv32/fixtures/esp32c61_rev100_rom.txt)

| ROM 関数と注釈 | 入口 · 長さ | 借用 | 戻り値の契約 |
| --- | --- | --- | --- |
| [`strnlen`](../../tests/rv32/fixtures/strnlen.ann) | `0x40037a9e` · 24 B | `p` から `n` バイトを読み取り | `0 ≤ r ≤ n` |
| [`memchr`](../../tests/rv32/fixtures/memchr.ann) | `0x40036600` · 26 B | `p` から `n` バイトを読み取り | 0 または `[p, p+n)` 内の番地 |
| [`strncmp`](../../tests/rv32/fixtures/strncmp.ann) | `0x400379e6` · 44 B | 両方のポインタから各 `n` バイトを読み取り | 任意の 32 ビット語 |
| [`strncpy`](../../tests/rv32/fixtures/strncpy.ann) | `0x40037a12` · 36 B | `s` から `n` バイトを読み取り、`d` から `n` バイトを読み書き | 元の宛先 `d` |
| [`memccpy`](../../tests/rv32/fixtures/memccpy.ann) | `0x400365e0` · 32 B | `s` から `n` バイトを読み取り、`d` から `n` バイトを読み書き | 0 または `(d, d+n]` 内の番地を表す語 |
| [`memrchr`](../../tests/rv32/fixtures/memrchr.ann) | `0x4003676a` · 36 B | `p` から `n` バイトを読み取り | 0 または `[p, p+n)` 内の番地 |

長さは `0 ≤ n < 2^32` の範囲で可変。各借用には `0 ≤ base` と `base + n ≤ 2^32` が成り立つ。バイトアクセスなのでアラインメント条件はなく、データの内容や比較する語 `c` に条件を置かない。`strncmp` の読み取り範囲は重なってよく、コピー関数の読み取り元と書き込み先は借用規則に従って分離する。文字列関数の契約には、途中に NUL がある場合も上限の `n` バイトが読み取り可能であることを要求する。

前向きの走査では未処理のバイト数を、`memrchr` では先頭側に残っているバイト数を減少測度にした。`strncpy` はコピーとゼロ埋めにそれぞれ測度を持つ。定理は入口契約の下でのメモリ安全性、復帰、表の戻り値条件を保証する。最初または最後の一致を指すこと、文字列の比較順、書き込んだバイトの内容は定理の対象外。`strncmp` では、現在の検査器が `lbu` の結果を未知の語として扱うため、差の範囲も契約に含めていない。実機への適用には [ROM-1 と RV32 の入口条件](../isa/trust.md#trusted-rv32) が必要。

## 再実行

リポジトリ直下で、既存のリリースバイナリとビルド済みの Lean モジュールを使う。次は Windows PowerShell 用。

```powershell
$fixture = 'tests/rv32/fixtures'
$names = 'strnlen', 'memchr', 'strncmp', 'strncpy', 'memccpy', 'memrchr'
$proofArgs = @('safe', 'prove', "$fixture/esp32c61.elf",
    '--rom', "$fixture/esp32c61_rev100_rom.elf", '--mem', '4G', '--timeout', '120')
foreach ($name in $names) {
    $proofArgs += @('--function', "rom:$name", '--ann', "$fixture/$name.ann")
}
& ./target/release/nocompiler.exe @proofArgs
```

終了コードは 0。各行は `rom:<関数名>: proved` で始まり、集合の定理名 `RV32Prove.set_rom_strnlen.proved` と公理 `propext, Classical.choice, Quot.sound` が出る。Windows での検査は 15.8 秒だった。各関数を個別に指定した場合も `proved` で、定理名は `RV32Prove.fn_rom_<関数名>.proved` になる。

Lean は各関数の契約が成り立つことに加え、入口状態が存在することも検査する。`where 1 ≤ n < 4294967296` に変えた一時コピーでも、同じ 6 関数の証明を実行して正の長さを持つ入口状態を確認した。

既定の証人では長さ 0 でもよい。上のコマンドに続けて次を実行すると、各関数に対し正の長さでの入口の存在も検査できる。

```powershell
$tmp = New-Item -ItemType Directory -Path (Join-Path $env:TEMP ([guid]::NewGuid().ToString()))
$positive = $proofArgs[0..8]
foreach ($name in $names) {
    $src = Get-Content -Raw -Encoding UTF8 "$fixture/$name.ann"
    $ann = $src.Replace('where n < 4294967296', 'where 1 ≤ n < 4294967296')
    if ($ann -eq $src) { throw "missing length constraint in $name" }
    $path = Join-Path $tmp.FullName "$name.ann"
    [IO.File]::WriteAllText($path, $ann)
    $positive += @('--function', "rom:$name", '--ann', $path)
}
& ./target/release/nocompiler.exe @positive
```

## 負例

上の証明コマンドで `--function` と `--ann` を対象の 1 組だけにする。`.ann` を変更する行では、元のファイルの代わりに変更を加えた一時コピーを指定する。

| 対象 | 変更 | 確認した判定 |
| --- | --- | --- |
| `rom:strnlen` | 読み取り借用を `bytes[n − 1]` に縮める | 終了コード 1、`+0x8` の `[load]` |
| `rom:strncpy` | 宛先の借用を `rw` から `ro` にする | 終了コード 1、`+0xe` と `+0x1e` の `[store]` |
| `rom:strnlen` | 入口条件を `where n < 0` にする | 終了コード 1、`[sig] the precondition has no satisfying assignment found` |
| `rom:memchr` | `--rom` とその引数を外す | 終了コード 3、`give the ROM image` |
