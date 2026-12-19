# RV32 検査器の到達範囲の計測

**U60 の実測**　[一括証明](u48-u60-batch.md) ではファームウェア 851 入口のうち、
注釈の自動生成だけで 188 入口、既存注釈と ROM も使って 288 入口を証明した。
下記の候補数は規則の模型による推定である。契約を変えた同一入口と ROM の依存先は、この 288 に重複加算しない。

2026-12-04 時点。対象は `tests/rv32/fixtures/esp32c61.elf`（ESP-IDF v6.1.1、GCC 15.2.0、`-Os`）。計測は 2 回ある。最初は U9c の完了後（`da0975da`）のチェッカーで、規則表に穴がありチェッカーも Lean も変えていない。次に U10（算術の規則表、[`u10-arith.md`](u10-arith.md)）の後で、同じ ELF を `scripts/rv32/coverage.py` の更新した模型で数え直した。**U10 の後の数は「U10 の後」の節にあり、それより前の節の表は U10 の前の状態である**（2026-12-05 に U11 の後の数を「U11 の後」の節に足した）（`RULE` の行と「今の状態から 1 つ」の表。「規則表を完全にしたうえで」の表は U10 の後の状態に等しい）。AGENTS.md の「U9 の後の方向」（2026-12-04）の最初の段階にあたる。

目的は、実際のファームウェアの関数のうち今のチェッカーが受理しうるものがどれだけあるか、残りを何が止めているか、次にどの規則を足すと関数が最も増えるかを、機械的に数えることである。

`候補` は「このチェッカーが受理しうる形」であって、証明できるという意味ではない。`.ann` を書き、ループに不変条件を足し、チェッカーの型付けが通って初めて `proved` になる。

## 方法と再実行

```sh
python3 -I scripts/rv32/coverage.py [ELF] [--rom ROM.elf] [--no-build] [--dump FILE] [--json OUT] [--n1-branches eq|all]
python3 -I scripts/rv32/coverage.py --list 'RULE:*' [--only 'RULE:*']   # 阻害要因で関数を引く
python3 -I scripts/rv32/coverage.py --show NAME ...                      # 1 関数の分類と理由
```

全体で約 3 秒（`--no-build` なら 1 秒）。出力は 2 つの模型で別に取れる（`--rules strict|lenient`）。標準出力が本書の表の元である。フィクスチャの ELF を渡したときは、末尾で自己検査（`proved` の 8 関数が候補になること、既知の拒否理由を持つ 6 関数が持つこと）を行い、食い違えば終了コード 1 を返す。`--rom tests/rv32/fixtures/esp32c61_rev100_rom.elf`（U17d）を付けると ROM の ELF も読み（約 4 秒）、自己検査に U17a と U17b で証明した集合と ROM に関わる拒否理由が加わる（「U17 の後」）。

- `crates/nocompiler-rv/examples/rv32_dump.rs`：ELF の関数シンボルごとに、チェッカーと Lean モデルが使うデコーダ（`nocompiler_rv::rv32::decode_at`）で命令を読み、タブ区切りで出す。逆アセンブラの文字列は使わない。デコードできない parcel は `X` 行で出る。CSR 命令は U19a から復号でき、U19d から `I` 行（種類 `csr`）で出る。
- `scripts/rv32/coverage.py`：その出力を読み、関数ごとに阻害要因の集合を作る。`Instr.effect`（`crates/nocompiler-typed/src/rv32/check.rs`）の規則表、`rv32::assume::screen`、U9b/U9c の呼び出しの規則を、Python に書き写した「チェッカーの模型」である。値の流れ（引数のポインタ、定数、sp からのオフセット、メモリから読んだ値）は命令の前向きのデータフロー解析で追う。
- 数える単位は、関数シンボルの別名をまとめた**入口の番地**である。
- 命令の結果の型は、チェッカーの `Form.tyx`（U10）に従う（`--rules strict`、既定）。線形式（`lui`、`sub`、`xori -1`、定数との `sll`/`mul`）、有界の語（下位マスク、比較、定数での `remu`）、ポインタの切り下げ（上位マスク）以外は、オペランドと無関係な新しい変数として扱う。U10 の前は規則表にない命令を `Form.any` として扱い、`lui` と `sub` だけを仮定で線形式にしていた。`--rules lenient` は、どの演算もオペランドの出所を保ち、定数がどの命令でも畳み込まれる上限である。

### 阻害要因

| 族 | 内容 |
| --- | --- |
| `PROFILE` | RV32IMC と Zicsr にデコードできない parcel。`ecall`/`mret`/`wfi`/`ebreak`、`fence`、`unimp`（`0x0000`）、A、Zcb/Zcmp、Zb、浮動小数点を分けて数える。U19d より前は CSR 命令も `PROFILE:Zicsr` として数えた |
| `CSR` | 生きた経路の CSR 命令のうち、`csrRead` にない CSR を読むか `csrWrite` にない CSR に書くもの（U19d、`CSR:<名前>`。表は `RV32/Step.lean` から読む）。読むか書くかは符号化で決める（`CsrOp.reads`、`CsrOp.writes`）。PMP と PMA の CSR はそれぞれ 1 つの名前（`CSR:pmp`、`CSR:pma`）にまとめる |
| `SELECT` | `--function` で選べない（大きさ 0、同名のシンボルが複数） |
| `RULE` | デコードできるが規則表 `Instr.effect` に規則がない命令（`lui`、`andi`、`or`、`sub` など。チェッカーの文面は `[profile]`） |
| `PERIPH` | 周辺レジスタの窓 `0x60000000..0x600cffff` へのアクセスのうち、検査器が拒否するもの。`ioDeny` のブロックに書く `sw`（`PERIPH:store-deny`。MODEM_SYSCON、MODEM_LPCON、I2C_ANA_MST（`0x600a9c00..0x600affff`）の禁止の語へのストアは `PERIPH:store-deny-modem`、CPU_APM の 4 KB と MODEM_SYSCON の間の予約の番地（`0x6009b000..0x600a9bff`）は `PERIPH:store-deny-gap`。U18c の前は、`PERIPH:store-deny-modem` は CPU_APM の禁止範囲のうち MODEM_SYSCON と MODEM_LPCON の部分すべてへのストアだった。U18c でクロックのレジスタの 24 バイトが書けるようになり、8 関数から 3 関数に減った）、4 バイト境界の窓の中の語でないか添字のあるストア（`PERIPH:store`）とロード（`PERIPH:load`）。U14c より前は窓へのストアをすべて `PERIPH:store` とした（「U14c の後」）。U14b より前は、`0x60000000..0x7fffffff` の番地を `lui`/`auipc` で作るか、その番地を基にロード・ストアすることだった（「U14b の後」） |
| `GLOBAL` | 基底が定数番地か `gp` のロード・ストア（チェッカーに大域の能力がない）。フラッシュ、SRAM、ROM、`gp` に分ける |
| `MEM` | 基底が呼び出しの返したポインタ（`returned-ptr`）、出所不明（`unknown-base`）、語のフィールドが型を与えられない読み出したポインタ。最後のものは U18d から 4 つに分ける：定数の番地から読んだもの（`loaded-ptr-global`、大域のフィールドで、設計の (d)）、根が引数でないもの（`loaded-ptr-other`）、フィールドの語にストアが届くもの（`loaded-ptr-store`、変わるフィールドで、(a2)）、フィールドを持つ関数の呼び出し、末尾呼び出し、レジスタ越しのジャンプ（`loaded-ptr-call`、`fieldless`）。U18d より前は、読み出したポインタを基底にしたアクセスをすべて `loaded-ptr` とした（「U18 の後」） |
| `CALL` | ROM（`0x40000000..0x407fffff`）、レジスタ越し、行き先不明、自分自身、終わらない関数への呼び出し |
| `TAIL` | リンクせずに自分のシンボルの外へ飛ぶ（`jal x0`、定数に解けた `jalr x0`）。ELF の関数へ（`direct`）と ROM へ（`rom`） |
| `JUMP` | `ret` でないレジスタ越しの `jalr x0`（ジャンプ表か、レジスタの末尾呼び出し） |
| `CTRL` | シンボルの外への分岐、末尾から外へ落ちる制御 |
| `FRAME` | スタックの番地が呼び出しに渡る・ストアされる（`addr-escape`）、sp を `addi sp, sp, imm` 以外で書く（`variable`）、sp が入口からの既知のオフセットでない、呼び出し元のフレームや現在の sp より下へのアクセス（`inconsistent`） |
| `LOOP` | 呼び出しのないループで、すべての分岐が同じ周回で定数の番地（窓か大域）から読んだ語を、定数とのマスクとシフトを通して比べるもの（`LOOP:poll`、U17d）。状態のビットか旗を待つループで、読んだ語は毎回任意なので測度がない（チェッカーの `[rank]`）。同じ待ちを、ループが書かない読み出したポインタを通して読む語で行うもの（`LOOP:poll-loaded`、U18d）。ループが運ぶポインタをそれ自身を通して読み（`p = p->next`）、そのポインタかそれを通して読んだ語で分岐するもの（`LOOP:list`、U18d）。長さはメモリの性質で、点の変数の測度では書けない。生きた後ろ向きの辺（U16 の戻り処理への辺を除く）とその行き先の間に、CSR を読む命令があるもの（`LOOP:counter`、U19d）。CSR は各ステップの後に任意なので、カウンタを待つループ（`ets_delay_us` の `mcycle`）は測度を持たない。`--assume` の発見法（U19b）と同じく、分岐がその値を見るかは問わない。U21d から、`LOOP:poll` の分岐で比べる相手が分岐の点で定数なら（ループの頭より前の `li a3, 1`）読み出しを求めない。保存レジスタ（s0〜s11）を進め（本体の中のそのレジスタへの書き込みがすべて自分に足すもの、`addi s0, s0, 1`）、ループの頭での値を、ループを出る分岐で比べるか、ロードとストアの基底に使うもの（`LOOP:kept`、U21d）。`inv` は保存レジスタに型を書かせず、ループが書くレジスタは頭で任意の語になるので、数には上限も測度もない。U23d から、`LOOP:kept` 以外の 4 つ（`LOOP:poll`、`LOOP:poll-loaded`、`LOOP:list`、`LOOP:counter`）は阻害要因ではなくループの頭ごとの印で、印を持つ関数とその呼び出し元は部分正当性の結果（`proved_may_loop`）になる（「U23 の後」） |
| `CALLEE`（導出） | 直接の callee が受理されない（`blocked`）、callee が引数のポインタを通して読み書きする（`cap`。`calleeSigOk` は能力のある署名を拒否する） |

「候補」は、阻害要因が空で、直接の callee がすべて（再帰的に）候補で、callee に能力が要らない関数である。末尾呼び出し先と呼び出し先は同じ扱いで、閉じた集合に入れる。`--assume` で仮定する callee を許した場合の数も別に出す（下記）。

「最初の阻害要因」は順序に依る。表には 2 つ出す。「チェッカーの順」は `PROFILE > SELECT > RULE > PERIPH > ...` で、デコード、規則表、領域の順に並べたものである（実際に先に拒否される層とは限らない）。「難しいものを先」は `RULE` を最後にして、算術規則を足したあとに残る壁を見せる。

### 終わらない関数の見つけ方

- 名前：`abort`、`__assert_func`、`__assert`、`esp_system_abort`、`panic_abort`、`_exit`、`exit`、`esp_restart`、`esp_restart_noos`、`esp_restart_noos_dig`、`__stack_chk_fail`、`xt_unhandled_exception`、`panic_restart`、`esp_panic_handler`、`panicHandler`、`_panic_handler`。`panic` や `abort` を部分一致で拾うと `panic_print_str` のように戻る関数まで入るので、完全一致だけにした。ROM のシンボルも同じ名前で見る。
- 構造：入口から `ret` にも「戻りうる出口」（レジスタ越しのジャンプ、終わらない関数以外への末尾呼び出し、デコードできない parcel）にも着けない関数。終わらない関数を呼んだ点は後続を持たないものとして、不動点まで繰り返す。結果は 26 関数（名前 11、構造 15。`_vector_table` のようにシンボルがテーブルのものも含む）。

## 結果

### 件数

| 項目 | 数 |
| --- | --- |
| 関数シンボル（`STT_FUNC`、セクションに定義） | 882 |
| 入口の番地（別名をまとめる） | 851（別名 31） |
| バイト列のある入口 | 848（大きさ 0 が 3） |
| デコードした命令 | 29,398（デコードできない parcel 214、すべて 30 関数） |
| ROM の絶対シンボル | 867 |

phase5-widening-design.md の「現状」の 861 は、`llvm-objdump -d` の `<名前>:` の見出しの数に一致した（`STT_FUNC` でないラベルを含む）。以下は `STT_FUNC` の入口の番地 851 を分母にする。別名のあるものは、`--function` で選べる名前を先に出す。

### 受理されうる関数

| | 関数 |
| --- | --- |
| 候補（今のチェッカー、閉じた呼び出しの集合） | **77**（9%） |
| うち、命令が 2 つ以下でメモリにも呼び出しにも触れない（`ret`、`li a0, N; ret`） | 60 |
| 残り | **17** |
| 規則表がすべての命令を持つとしたとき | 106 |
| `--assume` の callee（検問を通る葉）も許したとき | 77（増えない） |

すでに `proved` の 8 関数（`nc_sum`、`nc_qmul`、`nc_pixel_index`、`vListInitialise`、`vListInitialiseItem`、`realtime_getres`、`monotonic_getres`、`esp_system_get_time_resolution`）はすべて候補に入っている（自己検査）。`esp_system_get_time_resolution` は命令が 2 つなので 60 の側にあり、残りの 7 が 17 に入る。17 のうち新しい候補は 10 で、`regdma_link_{get_next,update_branch}_{continuous,addr_map,write_wait}_*wrapper` の 6、`systimer_{ticks_to_us,us_to_ticks}`、`spi_flash_chip_winbond_probe`、`__esp_sys_init_fn_init_libc_stdio`（`esp_libc_init_global_stdio` を呼ぶ）。引数のポインタを通すもの 11、呼び出しを持つもの 3、フレームを持つもの 3、ループを持つものは `nc_sum` だけである。

最小の候補（ストア・ロードを含む上位）は次のとおり（全表は `coverage.py` の出力）。

| 関数 | 番地 | バイト | メモリ | callee |
| --- | --- | --- | --- | --- |
| `regdma_link_get_next_{continuous,addr_map,write_wait}_wrapper` | `0x42004474` ほか | 4 | 引数のポインタ | |
| `vListInitialiseItem` | `0x4200b28c` | 6 | 引数のポインタ | |
| `systimer_ticks_to_us`、`systimer_us_to_ticks` | `0x40803fa8`、`0x40803fb4` | 12 | なし | |
| `__esp_sys_init_fn_init_libc_stdio` | `0x42005818` | 16 | スタック | `esp_libc_init_global_stdio` |
| `spi_flash_chip_winbond_probe` | `0x40806daa` | 18 | なし | |
| `regdma_link_update_branch_{continuous,addr_map,write_wait}_next_wrapper` | `0x420044c8` ほか | 18 | 引数のポインタ | |

### 阻害要因（関数の数）

| 族 | 最初（チェッカーの順） | 最初（難しいものを先） | いずれか |
| --- | --- | --- | --- |
| PROFILE | 30 | 30 | 30 |
| SELECT | 5 | 5 | 5 |
| RULE | 524 | 29 | 551 |
| PERIPH | 0 | 119 | 124 |
| CTRL | 1 | 1 | 2 |
| JUMP | 7 | 27 | 28 |
| TAIL | 116 | 170 | 201 |
| CALL | 38 | 186 | 312 |
| FRAME | 13 | 43 | 139 |
| GLOBAL | 6 | 62 | 209 |
| MEM | 13 | 51 | 233 |
| CALLEE（導出） | 21 | 51 | 495 |

阻害要因なしが 77、あり 774。阻害要因の種類（`RULE:*` を 1 つと数える）が 1 つの関数は 80、2 つが 262、3 つが 156、4 つ以上が 276 で、1 つの壁だけを取り除いて増える関数は少ない。

名前別の上位（いずれか）：`RULE:lui` 436、`RULE:andi` 241、`CALL:noreturn` 175、`TAIL:direct` 181、`CALL:rom` 148、`MEM:loaded-ptr` 146、`RULE:or` 132、`FRAME:addr-escape` 131、`PERIPH` 124、`GLOBAL:sram-load` 118、`RULE:and` 103、`RULE:sub` 88、`GLOBAL:gp` 85、`GLOBAL:sram-store` 75、`CALL:reg` 68、`MEM:unknown-base` 66、`MEM:returned-ptr` 47、`JUMP:reg` 28、`PROFILE:Zicsr` 25。`PROFILE` は Zicsr 25、`ecall`/`mret` など 5、`unimp` 3 で、A、Zcb/Zcmp/Zcmt、Zb、浮動小数点の命令を持つ関数はこの ELF にない。

### 呼び出し、フレーム、メモリ

- 呼び出しか末尾呼び出しを持つ関数 623（持たない関数 228）。直接の呼び出しだけを持つものが 260。呼び出しの箇所は、直接 1,548、ROM 312、レジスタ越し 186、行き先不明 2、自分自身 3。末尾呼び出しは ELF の関数へ 190 箇所（181 関数）、ROM へ 21 箇所。
- フレーム：なし 319、標準（`addi sp, sp, ±n` だけ、sp が整合）521、不整合 8、sp の可変な更新 3。スタックの番地を非 sp のレジスタに取る関数は 139、そのうち呼び出しに渡す・ストアする（`addr-escape`）ものは 131。
- メモリ：スタックのスロット 531 関数、引数のポインタ 298（索引つき 15）、メモリから読んだポインタ 146、SRAM の大域 140、周辺レジスタ 100、`gp` 85、返されたポインタ 47、出所不明 66、フラッシュの定数表 15。メモリに触れない関数が 157、引数のポインタとスタックだけの関数が 259。
- ループ（同じかそれより前の番地への分岐）を持つ関数 350。中央値の大きさは 48 バイトで、16 バイト以下が 213、64 バイト以下が 498、256 バイト超が 66。

## U10 の後

`scripts/rv32/coverage.py` の模型を U10 の規則表に合わせた（`--rules strict`）：`lui` は定数、`sub`、`xori -1`、定数との `sll`/`mul` は線形式、下位マスクの `and`/`andi`、`slt` の族、定数での `remu` は有界の語、上位マスク `-2^k` の `and`/`andi` はポインタを保つ（同じポインタ、添字つき）、それ以外（`or`、`xor`、`srl*`、`sra*`、`div*`、`rem`、`mulh*`）は新しい変数。`RULE` の阻害要因と `rule_ok` の規則表の欠けはなくなった。

| 項目 | U10 の前 | U10 の後 |
| --- | --- | --- |
| 受理されうる関数（閉じた呼び出し集合、規則表の分も含む） | 77 | **106** |
| `RULE` を阻害要因に持つ関数 | 551 | 0 |
| `--rules lenient` での数 | 106 | 106 |
| 自己検査（`proved` の 8 関数が候補、既知の拒否理由を持つ 6 関数がそれを持つ） | 通る | 通る |

106 は、先に「規則表を完全にしたうえで」と予測した数と一致する。`strict` と `lenient`（演算がオペランドの出所をそのまま保つ上限）の数が同じなので、この ELF では、マスクが値の範囲を与える規則（U10）を入れても、模型の `strict` から増える関数はなかった。

候補 106 のうち、2 命令以下で何にも触れない関数（`ret`、`li a0, N; ret`）が 60、残り 46 のうち引数のポインタに触れるものが 29、呼び出しを持つものが 3、ループを持つものが 11、フレームを持つものが 4。

阻害要因（関数の数、「最初」はチェッカーの順）：`PROFILE` 30、`SELECT` 5、`RULE` 0、`PERIPH` 119、`CTRL` 1、`JUMP` 27、`TAIL` 170、`CALL` 186、`FRAME` 43、`GLOBAL` 62、`MEM` 50、`CALLEE` 52（合計 745。ほかに阻害要因なしが 106）。

U10 の後に 1 つ足すと増える数（受理されうる 106 から）は、「規則表を完全にしたうえで」の表（下）と同じである。周辺レジスタの模型 +39、読み出したポインタ +31、大域の能力 +22、終わらない callee +18、ROM の callee の契約 +13、末尾呼び出し +6、Zicsr/`fence`/`ecall` +5、出所不明のポインタ +5。

U10 が新しく通す関数のうち、実際に `.ann` を書いて `safe prove` で `proved` にしたもの：`esp_ptr_byte_accessible`、`__log10Pow2`、`s_compare_reserved_regions`、`systimer_us_to_ticks`、`spi_flash_chip_gd_get_caps`（[`u10-arith.md`](u10-arith.md) の「実際の関数」）。最初の 3 つは CI のテスト `safe_prove_proves_the_surveyed_firmware_functions` に入っている。

## U11 の後

2026-12-05。U11（到達しない点、n1、[`u11-noreturn.md`](u11-noreturn.md)）に合わせて、模型に `dead_points` を足した。出口に着けない点のうち、どの入り方も `beq`/`bne` の腕で、比べる 2 つのレジスタが引数、その線形式、定数、注釈された値のどれかであるものを、入口の制約しだいで死にうる点とし、その命令を阻害要因に数えない。模型は事実を知らないので上限であり、実際に受理されるのは `.ann` の入口の制約がその腕の事実と矛盾するときだけである。

| 項目 | U10 の後 | U11 の後 |
| --- | --- | --- |
| 受理されうる関数（閉じた呼び出し集合） | 106 | **109** |
| 死にうる経路を持つ関数（命令） | | 34（152） |
| `CALL:noreturn` を持つ関数 | 175 | 144 |
| `--n1-branches all`（比較の分岐も事実を与えるとした仮定）での受理されうる関数 | | 117 |
| 自己検査（`proved` の 11 関数が候補、既知の拒否理由を持つ 6 関数がそれを持つ） | 通る | 通る |

増えた 3 関数（`check_lock_nonzero`、`regdma_link_get_config_mode`、`esp_partition_get`）は、3 つとも `.ann` を書いて `safe prove` で `proved` にした（[`u11-noreturn.md`](u11-noreturn.md) の「実際の関数」）。先の表の「終わらない callee（n1）」の +18（規則表を完全にしたうえで 1 つ）は、`CALL:noreturn` をすべて取り除いた場合の上限で、n1 が実際に除けるのは `beq`/`bne` の腕の後ろだけなので +3 になった。`CALL:noreturn` が外れた 31 関数のうち 28 は、周辺レジスタ、ROM の呼び出し、大域の読み書き、callee の阻害要因などがほかに残る。

阻害要因（関数の数、「最初」はチェッカーの順）：`PROFILE` 30、`SELECT` 5、`RULE` 0、`PERIPH` 119、`CTRL` 1、`JUMP` 27、`TAIL` 170、`CALL` 172、`FRAME` 43、`GLOBAL` 66、`MEM` 51、`CALLEE` 58（合計 742。ほかに阻害要因なしが 109）。

U11 の後に 1 つ足すと増える数（受理されうる 109 から）：周辺レジスタの模型 +45、読み出したポインタ +31、大域の能力 +25、ROM の callee の契約 +16、生きた経路の終わらない callee（n2 か n3）+15、末尾呼び出し +6、Zicsr/`fence`/`ecall` +5、出所不明のポインタ +5。模型の群の名前「noreturn callees (n1)」は、U11 の後に残る `CALL:noreturn` を指すので「noreturn callees on a live path (n2 or n3)」に改めた。比較の分岐に事実を足す（`--n1-branches all`）と、さらに +8 になる。

## U12 の後

2026-12-05。U12（末尾呼び出し、[`u12-tail.md`](u12-tail.md)）に合わせて、ELF の関数への末尾呼び出し（`TAIL:direct`）を阻害要因から外し、飛び先を callee に加えた。末尾呼び出しの点で sp が入口の sp でなければ `FRAME:inconsistent` とする（`ret` と同じ）。`TAIL` に残るのは ROM（`TAIL:rom`）と、関数の先頭でない番地（`TAIL:unknown`）への末尾呼び出しである。

| 項目 | U11 の後 | U12 の後 |
| --- | --- | --- |
| 受理されうる関数（閉じた呼び出し集合） | 109 | **115** |
| `TAIL` を持つ関数（最初の阻害要因 / いずれか） | 170 / 201 | 12 / 20 |
| 自分の阻害要因が `CALLEE` だけの関数 | 58 | 158 |
| 自己検査 | 通る（`proved` の 11 関数が候補） | 通る（`proved` の 20 関数が候補） |

増えた 6 関数のうち 5 つ（`esp_efuse_check_errors`、`xPortCheckValidTCBMem`、`xPortcheckValidStackMem`、`xPortCheckValidListMem`、`flash_init_state`）は、飛び先とあわせて `.ann` を書き、`safe prove` で `proved` にした（[`u12-tail.md`](u12-tail.md) の「実際の関数」）。U11 の後の「1 つ足すと増える数」の末尾呼び出し +6 のとおりである。残る `vTaskGetSnapshot` は、後ろ向きの `j` で共有のエピローグへ戻る形が今の注釈で書けず、証明できていない（模型の誤りの側）。

阻害要因（関数の数、「最初」はチェッカーの順）：`PROFILE` 30、`SELECT` 5、`RULE` 0、`PERIPH` 119、`CTRL` 1、`JUMP` 27、`TAIL` 12、`CALL` 202、`FRAME` 45、`GLOBAL` 83、`MEM` 54、`CALLEE` 158（合計 736。ほかに阻害要因なしが 115）。`TAIL` が最初だった関数の多くは、`CALL`、`GLOBAL`、`CALLEE` が最初の阻害要因になった。

U12 の後に 1 つ足すと増える数（受理されうる 115 から）：周辺レジスタの模型 +50、読み出したポインタ +31、大域の能力 +29（SRAM、`gp` などの読み書きだけなら +27）、ROM の callee の契約 +19、生きた経路の終わらない callee（n2 か n3）+17、出所不明のポインタ +5、Zicsr/`fence`/`ecall` +5、呼び出しが返したポインタ +3。U11 の後より、周辺レジスタ（+45 → +50）、大域（+25 → +29）、ROM（+16 → +19）、終わらない callee（+15 → +17）が増えた。末尾呼び出しで飛び先が callee になり、その callee が受理されれば呼び出し元も受理されるようになったためである。模型の群から「tail calls (to a function of the ELF)」を外した。

## U13 の後

2026-12-05。U13（比較の分岐の事実、[`u13-branch-facts.md`](u13-branch-facts.md)）に合わせて、`dead_points` が死にうる点を探すときの分岐に `blt`、`bge`、`bltu`、`bgeu` を加えた（`--n1-branches all` を既定にし、`eq` を U13 より前の模型として残した）。比較の事実は、`.ann` がオペランドを窓（符号なしは `0 ≤ x < 2^32`、符号つきは `-2^31 ≤ x < 2^31`）に入れたときだけ成り立つが、模型はそれを見ない。上限であることは U11 と同じである。

| 項目 | U12 の後 | U13 の後 |
| --- | --- | --- |
| 受理されうる関数（閉じた呼び出し集合） | 115 | **123** |
| 死にうる経路を持つ関数（命令） | 34（152） | 71（336） |
| `CALL:noreturn` を持つ関数（最初の阻害要因 / いずれか） | 109 / 144 | 81 / 108 |
| 自己検査 | 通る（`proved` の 20 関数が候補） | 通る（`proved` の 28 関数が候補） |

増えた 8 関数（`esp_mspi_get_io` と 7 つの `pmu_*_param_default`）は、すべて `.ann` を書いて `safe prove` で `proved` にした（[`u13-branch-facts.md`](u13-branch-facts.md) の「実際の関数」）。U11 の後に見積もった「比較の分岐に事実を足すと +8」のとおりである。`CALL:noreturn` が外れた 36 関数のうち 28 は、ほかの阻害要因が残る。

添字を比べてから読む関数（範囲の検査）への効果は、模型の数には出ない。模型は範囲を見ず、引数のポインタに添字を足したアクセス（`arg_indexed`）を U13 より前から受理されうるものとして数えている（候補のうちそれを持つのは `nc_sum` だけ）。U13 で変わるのは、そうした関数の `.ann` を書いたときに検査器が範囲を示せるかどうかである。

阻害要因（関数の数、「最初」はチェッカーの順）：`PROFILE` 30、`SELECT` 5、`RULE` 0、`PERIPH` 119、`CTRL` 1、`JUMP` 27、`TAIL` 12、`CALL` 182、`FRAME` 46、`GLOBAL` 83、`MEM` 62、`CALLEE` 161（合計 728。ほかに阻害要因なしが 123）。

U13 の後に 1 つ足すと増える数（受理されうる 123 から）：周辺レジスタの模型 +51、読み出したポインタ +32、大域の能力 +29（SRAM、`gp` などの読み書きだけなら +27）、ROM の callee の契約 +20、生きた経路の終わらない callee（n2 か n3）+9、出所不明のポインタ +7、Zicsr/`fence`/`ecall` +5、呼び出しが返したポインタ +3。生きた経路の終わらない callee は +17 から +9 に減った。比較の分岐の後ろにあった呼び出しが、U13 で死にうる経路に入ったためである。

## U14b の後

2026-12-05。U14b（周辺レジスタの窓からのロード、[`u14-periph-design.md`](u14-periph-design.md) の「U14b の完了」）に合わせて、模型を 3 点変えた。

- 窓を TRM の `0x60000000..0x600cffff` に狭めた（人間の決定、質問 6）。`--assume` の発見法の模型（`screen_ok`）は、`rv32::assume::screen` が変わる U14d まで、もとの `0x60000000..0x7fffffff` のままである。
- 定数の番地で窓の中の 4 バイト境界の語を読む `lw` を、阻害要因に数えない（`ioLoadOk`）。`lui`/`auipc` が窓の定数を作ることも、阻害要因に数えない。検査器はそれを定数として型付けし、拒否するのはアクセスだけだからである（設計案が「模型の誤り」とした `spi_flash_hal_supports_direct_*` の 2 関数はこれで候補になる。`strcmp` のマスク `0x7f7f8000` は窓の外になった）。ストアは `PERIPH:store`、それ以外の窓のロードは `PERIPH:load` として残す。
- 型の付く新しい変数のうち、事実が入口の変数に触れないもの（`slt*`、下位ビット以外のマスク、検査器が型を知らない語の下位マスクと `remu`）を `TYF` として分け、それを比べる分岐を `dead_points` の事実の出所に数えない。窓から読んだ値で `__assert_func` への経路が決まる関数（設計案の 6 関数。`rtc_clk_xtal_freq_get` など）を、模型が死にうる経路とみなしていたのを直すためである。U14b より前の模型にこれだけを入れると、候補は 123 のまま変わらず、死にうる経路を持つ関数が 71 から 63 に減る（減った 8 関数はほかの阻害要因を持っていた）。代わりに、マスクした新しい語をマスクの範囲の外の定数と比べる分岐（検査器では事実がマスクの上限と矛盾して死ぬ）を、模型は生きているとみなす。この形では模型が少なく数えうるので、模型は厳密には上限でなくなった（そうした関数がいくつあるかは数えていない）。

| 項目 | U13 の後 | U14b の後 |
| --- | --- | --- |
| 受理されうる関数（閉じた呼び出し集合） | 123 | **150** |
| 死にうる経路を持つ関数（命令） | 71（336） | 63（291） |
| `PERIPH` を持つ関数（最初の阻害要因 / いずれか） | 119 / 124 | 71 / 72（`PERIPH:store` 70 / 72、`PERIPH:load` 0 / 1） |
| `CALL:noreturn` を持つ関数（最初の阻害要因 / いずれか） | 81 / 108 | 86 / 116 |
| 自己検査 | 通る（`proved` の 28 関数が候補） | 通る（`proved` の 47 関数が候補。`rtc_clk_xtal_freq_get` は `CALL:noreturn`、`rtc_time_get` は `PERIPH:store` を持つ） |

増えた 27 関数は、設計案の「ロードだけ」の上限 24 に、設計案が基準に入れた「模型の誤り」3 関数を足した数と一致する（`strcmp` は窓の幅の変更で、残る 2 関数は `lui` を数えなくなったことで候補になった）。27 関数のうち 19 関数を、`.ann` を書いて `safe prove` で `proved` にした（手元、macOS arm64）。

| 関数 | 形 | 主張 | 時間 |
| --- | --- | --- | --- |
| `esp_hw_stack_guard_get_pc` | `lui`、`lw`（BUS_MONITOR） | 安全のみ | 1.7 s |
| `efuse_hal_get_minor_chip_version` | `lui`、`addi`、`lw`、`andi 15` | `0 ≤ r < 16` | 1.8 s |
| `get_act_lp_dbias` + `efuse_hal_blk_version` | 閉じた集合。callee は同じレジスタを 2 回読む | `20 ≤ r ≤ 31`、`0 ≤ r ≤ 307` | 4.6〜5.9 s |
| `rv_utils_dbgr_is_attached` | `lw`、`srli`、`andi 1` | `0 ≤ r ≤ 1` | 12.3 s（冷えた状態） |
| `efuse_hal_get_major_chip_version` | `lw`、`srli`、`andi 3` | `0 ≤ r < 4` | 1.7 s |
| `efuse_hal_get_disable_wafer_version_major` | `lw`、`srli`、`andi 1` | `0 ≤ r ≤ 1` | 1.8 s |
| `esp_hw_stack_guard_get_fired_cpu` | `lw`、`andi`、`sltiu`、`sub` | 安全のみ | 1.8 s |
| `esp_cache_err_has_active_err` | `lw`（CACHE）、`andi 31`、`sltu` | `0 ≤ r ≤ 1` | 1.8 s |
| `esp_reset_reason_get_hint` | `lw`、`and`、`bne`、`blt`、2 つの合流 | `0 ≤ r < 32768` | 2.1 s |
| `rtc_clk_slow_src_get` | `lw`、`andi 3`、`beq` 2 つ、合流 | `0 ≤ r ≤ 4` | 2.1 s |
| `spimem_flash_ll_get_source_freq_mhz` | `lw` 3 つ（同じレジスタを 2 回）、`div`、`andi 255` | `0 ≤ r ≤ 255` | 2.9 s |
| `mmu_ll_check_valid_paddr_region.isra.0` | 同じ MSPI0 のレジスタを 3 回読み、そのたびに頁の大きさを選び直す | `0 ≤ r ≤ 1` | 5.1 s |
| `esp_hw_stack_guard_get_bounds` | 2 つの出力ポインタへ `lw` の値をストア | 安全のみ（2 つの 4 バイトの `rw` 借用） | 10.8 s（冷えた状態） |
| `esp_cache_err_get_panic_info` | 出力ポインタへストア | 安全のみ（4 バイトの `rw` 借用） | 8.8 s（冷えた状態） |
| `efuse_hal_chip_revision` + major + minor | 閉じた集合（`jal ra` 2 つ） | `0 ≤ r ≤ 315` | 3.0 s |
| `rtc_clk_slow_freq_get_hz` + `rtc_clk_slow_src_get` | 閉じた集合 | 安全のみ | 2.9 s |
| `get_act_hp_dbias` + `efuse_hal_blk_version` | 閉じた集合。`or` が値を未知の語にする | 安全のみ | 4.3 s |
| `panic_soc_check_pseudo_cause` + `esp_cache_err_has_active_err` | 閉じた集合。引数の構造体を読み書きする | 安全のみ（140 バイトの `rw` 借用） | 3.1 s |

時間は `safe prove` が出す Lean の時間である。しばらく間を置いた後の最初の実行は 9〜12 s かかった（「冷えた状態」。OS のファイルキャッシュに Lean の `.olean` がないためと推定）。それ以外は温まった状態の値である。CI の `safe_prove_proves_the_surveyed_firmware_functions` には、設計案の対象の 4 関数だけを U12 の集合に足した。その集合の `safe prove` は、5 関数で 2.0〜2.7 s、9 関数で 6.0〜9.8 s だった（手元、ばらつきが大きい。1 回だけ 5 関数で 38.7 s の外れ値があった）。

証明していない 8 関数：

- `efuse_hal_flash_encryption_enabled`：`srli` でビットを数えるループ。`srli` の結果はオペランドと無関係な新しい語なので（U10 の「足さなかったもの」）、ループの測度が減ることを示せない（推定。`.ann` は書いていない）。これを末尾呼び出しで呼ぶ `esp_efuse_is_flash_encryption_enabled`、呼び出す `esp_mspi_get_alignment` と `is_partition_encrypted` も当時は未証明だった。[U29](u29-firmware-proofs.md) で 4 関数とも停止性を要求せずに証明した。
- `panic_soc_fill_info`、`strcmp`：ループを持つ。試していない。
- `spi_flash_hal_supports_direct_read`、`spi_flash_hal_supports_direct_write`：周辺レジスタに触れない。後者は U14a の前に `proved` を確かめた（設計案の「実際の関数」）。U14b とは関係がないので、`.ann` は置いていない。

阻害要因（関数の数、「最初」はチェッカーの順）：`PROFILE` 30、`SELECT` 5、`RULE` 0、`PERIPH` 71、`CTRL` 1、`JUMP` 27、`TAIL` 12、`CALL` 203、`FRAME` 46、`GLOBAL` 87、`MEM` 62、`CALLEE` 157（合計 701。ほかに阻害要因なしが 150）。

U14b の後に 1 つ足すと増える数（受理されうる 150 から）：読み出したポインタ +32、大域の能力 +31（SRAM、`gp` などの読み書きだけなら +29）、ROM の callee の契約 +20、周辺レジスタのストア（U14c）+18、生きた経路の終わらない callee（n2 か n3）+13、出所不明のポインタ +7、Zicsr/`fence`/`ecall` +6、呼び出しが返したポインタ +3。周辺レジスタのストアの +18 は、設計案の「ストアも認める」42 から「ロードだけ」24 を引いた差と同じ大きさで、書き込みを拒むブロックの表（`ioDeny`）を模型が見ていないので上限である（設計案の見積もりでは表で 42 が 32 になる）。

## U14c の後

2026-12-05。U14c（周辺レジスタの窓へのストア、[`u14-periph-design.md`](u14-periph-design.md) の「U14c の完了」）に合わせて、模型を変えた。

- 拒否の表は `lean/NoCompiler/RV32/Step.lean` の `def ioDeny` を読んで使う（定理が述べる表と同じ）。
- 定数の番地で窓の中の 4 バイト境界の語を書く `sw` のうち、どのブロックとも交わらないものを阻害要因に数えない（`ioStoreOk`）。交わるものは `PERIPH:store-deny` とする。CPU_APM のブロック（`0x6009A000..0x600AFFFF`）のうち、MODEM_SYSCON と MODEM_LPCON（`0x600A9C00..0x600AFFFF`）は `PERIPH:store-deny-modem`、`0x6009B000..0x600A9BFF` は `PERIPH:store-deny-gap` として分ける。どちらも測るための分け方で、表そのものは変えていない。
- 自己検査の拒否の例を `rtc_time_get`（`PERIPH:store`、今は候補）から `esp_cache_err_clear_active_err`（`PERIPH:store-deny`）に替え、U14c の後に `proved` にした 8 関数を候補の例に足した。

| 項目 | U14b の後 | U14c の後 |
| --- | --- | --- |
| 受理されうる関数（閉じた呼び出し集合） | 150 | **158** |
| 死にうる経路を持つ関数（命令） | 63（291） | 63（291） |
| `PERIPH` を持つ関数（最初の阻害要因 / いずれか） | 71 / 72 | 33 / 34（`PERIPH:store-deny` 24 / 25、`PERIPH:store-deny-modem` 8 / 8、`PERIPH:store-deny-gap` 0 / 0、`PERIPH:store` 0 / 1、`PERIPH:load` 1 / 1） |
| 自己検査 | 通る（`proved` の 47 関数が候補） | 通る（`proved` の 55 関数が候補。`esp_cache_err_clear_active_err` は `PERIPH:store-deny` を持つ） |

増えた 8 関数は、U14b の後の見積もり +18（`ioDeny` を見ない上限）より少なく、設計案の見積もり（拒否の表で 32、ロードだけで 24、差は 8）と一致する。8 関数すべてを、`.ann` を書いて `safe prove` で `proved` にした（手元、macOS arm64）。

| 関数 | 書く番地 | 主張 | 時間 |
| --- | --- | --- | --- |
| `spi_flash_encryption_hal_disable` | HP_SYSTEM | 安全のみ | 1.8 s |
| `esp_reset_reason_set_hint` | LP_AON（`assert` は `where 0 ≤ p ∧ p < 32768` で死ぬ） | 安全のみ | 2.2〜2.4 s |
| `rtc_clk_32k_enable.part.0` | LP_CLKRST、PMU（ストア 5 つ） | 安全のみ | 3.9〜4.1 s |
| `rtc_clk_32k_enable` + `rtc_clk_32k_enable.part.0` | 閉じた集合（末尾呼び出し）、PMU | 安全のみ | 4.7 s |
| `rtc_clk_32k_disable_external` | IO_MUX、LP_AON、PMU | 安全のみ | 2.8 s |
| `rtc_time_get` | LP_TIMER、16 バイトのフレーム | `0 ≤ h < 65536` | 2.9 s |
| `esp_crypto_dpa_protection_startup` | HP_SYSTEM | 安全のみ | 2.2 s |
| `__esp_sys_init_fn_esp_security_init` + `esp_crypto_dpa_protection_startup` | 閉じた集合（`jal ra`）、PCR | `a0 = 0` | 3.0 s |

CI のテストには、設計案の対象の 2 関数だけを足した。

`ioDeny` のブロックへのストアだけが自分の阻害要因の関数は 14 ある（`apm_hal_enable_ctrl_filter_all`、`bootloader_flash_reset_chip`、`esp_cache_err_clear_active_err`、`spi_flash_encryption_hal_*` の 4 つ、`spi_flash_hal_*_suspend*` の 3 つ、MODEM の部分の 4 つ）。拒否の表をすべて外すと +10 になる。MODEM_SYSCON と MODEM_LPCON の部分へのストアを持つ関数は 8、そのうち自分の阻害要因がそれだけの関数は 4 で、その部分への書き込みを許しても今は 1 つも増えない（callee が `gp` や SRAM の大域を読み書きするため）。名前のない部分へのストアを持つ関数はない。

阻害要因（関数の数、「最初」はチェッカーの順）：`PROFILE` 30、`SELECT` 5、`RULE` 0、`PERIPH` 33、`CTRL` 1、`JUMP` 27、`TAIL` 20、`CALL` 216、`FRAME` 47、`GLOBAL` 91、`MEM` 62、`CALLEE` 161（合計 693。ほかに阻害要因なしが 158）。`PERIPH:store` が最初だった関数の多くは、`CALL`、`TAIL`、`GLOBAL`、`CALLEE` が最初の阻害要因になった。

U14c の後に 1 つ足すと増える数（受理されうる 158 から）：大域の能力 +34（SRAM、`gp` などの読み書きだけなら +32）、読み出したポインタ +32、ROM の callee の契約 +27、生きた経路の終わらない callee（n2 か n3）+13、`ioDeny` へのストア（表を外す）+10、出所不明のポインタ +7、Zicsr/`fence`/`ecall` +6、呼び出しが返したポインタ +3。

## U14 の後

2026-12-05。U14d（`--assume` の発見法、[`u14-periph-design.md`](u14-periph-design.md) の「U14d の完了」）に合わせて、発見法の模型 `screen_ok` を変えた。

- `lui` / `auipc` が `0x60000000..0x7fffffff` の定数を作ることで落とすのをやめた。
- 定数の番地（添字なし）で窓に触れるアクセスのうち、モデルが詰まるもの（`PERIPH:load`、`PERIPH:store`、`PERIPH:store-deny*`）を持つ関数を落とす。
- 窓の語を読む `lw` が、後ろ向きの分岐かジャンプとその行き先の間にある関数を落とす。
- `--assume` の callee の条件「スタック以外のメモリに触れない」で、モデルに 1 歩がある窓の語のアクセス（`ioLoadOk`、`ioStoreOk` の形）をスタック以外のメモリに数えない。

| 項目 | U14c の後 | U14 の後 |
| --- | --- | --- |
| 受理されうる関数（閉じた呼び出し集合） | 158 | 158 |
| `--assume` の callee も許したとき | 158 | 158 |
| 発見法を通る関数 | 171 | 196 |
| 自己検査 | 通る | 通る |

発見法を通る関数が 25 増えた（`efuse_hal_*`、`esp_hw_stack_guard_*`、`rtc_time_get` など、U14b と U14c で候補になった関数のほとんどと、`strcmp`、`spi_flash_hal_supports_direct_*`）。定数の番地で窓に触れる 100 関数のうち、モデルが詰まるアクセスを持つのは 33、発見法を通るのは 22、そのうちスタックと窓の語のほかにメモリに触れない（仮定できる）のは 18 で、18 はすべて閉じた集合ですでに候補である。だから `--assume` を許しても受理されうる関数は増えない。

阻害要因の数は U14c の後と同じである（`PERIPH` 33 / 34 など）。U14 全体では、受理されうる関数は U13 の後の 123 から 158 になった（U14b で +27、U14c で +8）。設計案の見積もり（拒否の表で 32、模型の誤りの 3 を足して 35）と一致する。増えた 35 関数のうち 27 を `.ann` を書いて `proved` にした（U14b の 19、U14c の 8）。

U14 の後に 1 つ足すと増える数は、U14c の後と同じである（大域の能力 +34、読み出したポインタ +32、ROM の callee の契約 +27、生きた経路の終わらない callee +13、`ioDeny` へのストア +10 など）。

## U15 の後

2026-12-05。U15a〜c（大域、[`u15-globals-design.md`](u15-globals-design.md)）と U15d の発見法に合わせて、`coverage.py` の模型を変えた（U15d の `scripts(rv32/U15d)` のコミット）。

- 窓の外の定数の番地へのロードとストアは、ELF のデータのオブジェクト（`STT_OBJECT`、大きさが 0 でない）がそのバイトを含めば阻害要因にしない（`global` の行で書ける）。ストアは書き込み可能な区画のオブジェクトに限る（`rv32_dump` が `O` 行に `SHF_WRITE` を出すようにした）。
- 残る `GLOBAL:*` を 4 つに分けた。`GLOBAL:outside`（どのオブジェクトにも入らない番地。ROM が使う SRAM の語、ROM、名前のないバイト）、`GLOBAL:ro-store`、`GLOBAL:misaligned`、`GLOBAL:value`（添字付きの大域のアクセスが、メモリから読んだ値と比べて抜けるループの中にある。大域の値についての不変条件が要る形）。U15 の前の `GLOBAL:sram-load`、`sram-store`、`gp`、`flash-load`、`rom` はなくなった。
- `gp` は `__global_pointer$` の定数（`in gp`）。`gp` を書く命令は `GP:write`。
- 大域だけを能力に持つ callee は `CALLEE` の阻害要因にしない（U15b）。
- 番地の定数に数（引数か型付きの数、添字）を足したものは、添字付きの大域（`CONSTX`）として扱う。U15 の前は出所不明のポインタ（`MEM:unknown-base`）に落ちていた。
- 発見法の模型 `screen_ok` は、大域に入らない定数の番地、ループの中の定数の番地のロード（窓と大域）、`gp` への書き込みで落とす（U15d の `rv32::assume::screen`）。
- `CTRL:back-tail` を足した。U15d で `.ann` を書いて分かった模型の穴で、U15 とは関係ない。後ろ向きの分岐かジャンプのうち、行き先から元の命令に戻れないもの（前に置かれた共有の末尾への飛び込み）は、ループではない。チェッカーは後ろ向きの辺をすべてループの辺と見なし、行き先に `inv .. decreases ..` を求め、辺が測度を下げることを確かめる（`[rank]`）。ループの外から来た辺では測度の変数が束縛されておらず、パラメータは束縛し直せないので、どの `.ann` でも通らないと推論した（試したのは `inv` と `join` の 1 つの形）。`charge_pump_enable` と `s_update_cache_state`（U15 で候補になると予測した 2 つ）で確かめた。比べるために、U15 の前の模型にも同じ規則を足して数え直した。

| 項目 | U15 の前（U14 の後の模型に `CTRL:back-tail` を足したもの） | U15 の後 |
| --- | --- | --- |
| 受理されうる関数（閉じた呼び出し集合） | 146 | 181 |
| `--assume` の callee も許したとき | 146 | 181 |
| 発見法を通る関数 | 196 | 194 |
| 自己検査 | 通る | 通る |

`CTRL:back-tail` がないときの数は、U15 の前が 158、後が 195 だった。

増えた 35 関数のうち、31 は U15 の前の模型で大域だけに止められていた関数とその呼び出し元で、4 は `CONSTX` の修正で増えた（`esp_app_format_init_elf_sha256.part.0`、`intr_handler_get`、`intr_handler_set`、`psa_free_key_slot`）。U15 の前の「大域の能力（全部）」の増分は 32 で、そのうち `fix_cache_generation_overflow` は `GLOBAL:value` で候補にならない。減った関数はない。発見法を通る関数が 2 減ったのは、大域を読むループを持つ `prvResetNextTaskUnblockTime` と、ROM が使う SRAM の語（`0x4084ffec`）を読む `spi_flash_needs_reset_check` で、どちらも仮定する callee の候補ではない。発見法を通り、スタックのほかは窓の語と署名の大域にしか触れない（仮定できる）関数は 94 から 116 になった。それでも `--assume` を許して増える関数はない。

### 実測：増えた 35 関数

35 関数すべてに `.ann` を書き、34 を `safe prove` で `proved` にした（手元、macOS arm64。公理はすべて `propext`、`Classical.choice`、`Quot.sound`）。残る `psa_free_key_slot` は `safe check` で `checked` になるが、`safe prove` は Lean のカーネルの検査が 1200 秒で終わらず `NOT PROVED (timeout)` だった（どこが重いかは調べていない。44 での割り算の逆数 `0xba2e8ba3` との `mul` が大きな係数を生むと推定）。

- 23 はフィクスチャにある。U15a〜c で置いた 15 と、U15d で置いた 8（`mmu_hal_ctx_init`、`spi_flash_brownout_need_reset`、`vTaskInternalSetTimeOutState`、`xTaskGetCurrentTaskHandleForCore`、`xTaskGetSchedulerState`、`intr_handler_get`、`intr_handler_set`、`esp_app_format_init_elf_sha256.part.0`）。
- 11 は U15a の測定の作業用の `.ann` を `global` の行に書き換えたもので、U15d で HEAD のチェッカーで証明し直した（フィクスチャには置いていない）：`esp_log_util_set_cache_enabled_cb`、`esp_reset_reason`、`rtc_clk_bbpll_disable`、`rtos_current_tcb`、`s_cache_hal_init_ctx`、`soc_get_available_memory_region_max_count`、`uxTaskGetNumberOfTasks`、`vTaskMissedYield`、`xPortInIsrContext`、`xTaskGetCurrentTaskHandle`、`xTaskGetTickCountFromISR`（1.7〜3.3 秒）。

`.ann` に要ったもの：合流点の `join` が 4 関数（`spi_flash_brownout_need_reset`、`xTaskGetSchedulerState` は `join a0: int`、`psa_free_key_slot` は 4 つ）、ループの `inv` が 1 関数（`esp_app_format_init_elf_sha256.part.0`、`inv [i] ... decreases 5 − i` と、ループの中の 2 つの `join` に `where 0 ≤ i ∧ i ≤ 4`）、`psa_free_key_slot` は大域 `global_data` が同名の 2 つのオブジェクト（12 バイトと 184 バイト）なので `global` の行が使えず、数の借用 `borrow 1082166960 ↦ bytes[184] rw` で書いた。

模型が候補と予測して実際に拒否されたのは、`CTRL:back-tail` の 2 関数だけで、それを模型に入れた後は、予測した 35 関数がすべて `checked` になり、34 が `proved` になった。

### 阻害要因（U15 の後）

| 阻害要因 | 最初 | いずれか |
| --- | --- | --- |
| `GLOBAL:outside` | 4 | 17 |
| `GLOBAL:value` | 2 | 5 |
| `GP:write` | 0 | 2 |
| `GLOBAL:ro-store`、`GLOBAL:misaligned` | 0 | 0 |

U15 の前の `GLOBAL` は 64 / 209（最初 / いずれか）だった。後は 6 / 22。窓の外の定数の番地にアクセスする 222 関数のうち、200 はすべてのアクセスがデータのオブジェクトに入る。

- `GLOBAL:outside` の 17：ROM が使う SRAM の語（`0x4084ffec` などを読む `spi_flash_check_and_flush_cache`、`esp_flash_init_main` など 8 関数）、ROM の語（`0x4003fffc`、2 関数）、名前のない SRAM（`rv_core_critical_regs_save` と `restore`、`esp_cpu_intr_get_desc`）、フラッシュの名前のない定数（`div10`、`__dtoa_engine` の `0x42012b10`、`__libc_init_array` の初期化の表、`system_early_init.isra.0`）。どれも数の借用（`borrow N ↦ bytes[K] ro`）なら書ける。決定 6 (a) は `global` の行だけを制限するので、道具が拒否するわけではないが、名前を持たない番地をどう書くかは決めていない。
- `GLOBAL:value` の 5：`fix_cache_generation_overflow`、`esp_mmu_paddr_find_caps`、`esp_log_cache_get_level`、`retention_entries_join`、`esp_mmu_map_virt`。大域の値についての不変条件が要る。
- `GP:write` の 2：`call_start_cpu0`（`gp` を設定する）と `rv_core_critical_regs_restore`（退避した `gp` を戻す）。人間の決定（2026-12-05）でどちらも対象外。

`PERIPH:load` と `PERIPH:store` が 1 から 8 に増えたのは、`gp` と添字付きの番地が数になり、窓の中の添字付きのアクセスが見えるようになったためである。

### 次に 1 つ足すと増える数（U15 の後、181 から）

| 規則 | 増分 | 唯一の阻害要因 | いずれか |
| --- | --- | --- | --- |
| 読み出したポインタ（フィールド、Q8） | 33 | 34 | 146 |
| ROM の callee の契約 | 25 | 35 | 163 |
| 前に置かれた共有の末尾への後ろ向きの飛び込み（`CTRL:back-tail`） | 14 | 30 | 180 |
| 生きた経路の終わらない callee（n2 か n3） | 13 | 22 | 116 |
| レジスタ越しの呼び出し、ジャンプ表 | 13 | 11 | 86 |
| Zicsr、`fence`、`ecall` | 12 | 10 | 28 |
| 周辺レジスタ（全部）、`ioDeny` へのストア | 10 | 15 | 41、33 |
| 出所不明のポインタの推論 | 4 | 8 | 40 |
| 呼び出しが返したポインタ | 3 | 1 | 47 |
| 大域の残り（全部） | 2 | 2 | 22 |
| 区画の外の大域、値に依る大域 | 1、1 | 1、1 | 17、5 |
| callee に能力を渡す、スタックの番地を渡す | 1 | 50、80 | 205、262 |

貪欲な順序では、読み出したポインタ（+33、累計 214）、ROM の callee の契約（+26、240）、`CTRL:back-tail`（+35、275）、レジスタ越しの呼び出し（+35、310）、生きた経路の終わらない callee（+34、344）、Zicsr など（+56、400）と続く。

`CTRL:back-tail` は、阻害要因を持つ関数が 180 と多く、そのうち 166 で最初の阻害要因である。チェッカーの規則（`Fn.edgeOk` の後ろ向きの辺）だけの問題で、信頼の根拠には触れない見込み（設計していない）。コンパイラ（`-Os`）が戻りの命令列を共有して前に置くたびに現れる。単独の増分 14 は「読み出したポインタ」と「ROM の callee の契約」に次ぐ。

## U16 の後

2026-12-06。U16（前に置かれた共有の末尾への後ろ向きの辺、[`u16-back-tail.md`](u16-back-tail.md)）で、行き先から元に戻れない後ろ向きの辺はループの測度を求めなくなった。`coverage.py` では `CTRL:back-tail` を阻害要因から外し、辺の数（`back_tails`）として数えるだけにした。判定は `infer.rs` が末尾を作る条件と同じである。

| 項目 | U16 の前 | U16 の後 |
| --- | --- | --- |
| 受理されうる関数（閉じた呼び出し集合） | 181 | 195 |
| `--assume` の callee も許したとき | 181 | 195 |
| 自己検査 | 通る | 通る |

増えたのは予測どおりの 14 関数で、減った関数はない。共有の末尾への後ろ向きの辺は 180 関数に 1078 本ある。U16 の前に `CTRL:back-tail` が最初の阻害要因だった 166 関数の、今の最初の阻害要因は `CALL` 74（`CALL:noreturn` 34、`CALL:rom` 21、`CALL:reg` 19）、`CALLEE` 28、`MEM` 25（`MEM:loaded-ptr` 15）、`FRAME` 13、`JUMP` 10、`TAIL` 2、なし 14 である。

### 実測：増えた 14 関数

10 関数を `proved`、1 関数を `proved_assuming` にした（手元、macOS arm64。公理はすべて `propext`、`Classical.choice`、`Quot.sound`）。表は [`u16-back-tail.md`](u16-back-tail.md) の「実関数」。

- `proved`：`charge_pump_enable`、`s_update_cache_state`、`spi_flash_chip_gd_detect_size`、`spi_flash_chip_generic_detect_size`、`esp_ptr_executable`、`memspi_host_read_data_slicer`、`memspi_host_write_data_slicer`、`__bufio_setvbuf`、`vTaskGetSnapshot`、`panic_soc_fill_info`（2.0〜42.9 秒）。callee の `.ann` とあわせてフィクスチャに置いた（自己検査の `FIXTURE_PROVED` にも加えた）。
- `proved_assuming`：`esp_mspi_get_alignment`。callee の callee `efuse_hal_flash_encryption_enabled` のループは `srli` で回り、`srli` の規則が結果に上限しか与えないので、測度が下がることを示せない。模型は測度を調べないので、候補と予測した。
- 試していない：`memcpy`、`strcmp`、`skip_to_arg`。ループの不変条件が要る。`strcmp` と `skip_to_arg` はメモリの中身（NUL のバイト）で止まるループで、今の測度では書けないと推論した。

### 次に 1 つ足すと増える数（U16 の後、195 から）

| 規則 | 増分 | 唯一の阻害要因 | いずれか |
| --- | --- | --- | --- |
| ROM の callee の契約 | 42 | 49 | 163 |
| 読み出したポインタ（フィールド、Q8） | 37 | 39 | 146 |
| 生きた経路の終わらない callee（n2 か n3） | 15 | 24 | 116 |
| レジスタ越しの呼び出し、ジャンプ表 | 15 | 13 | 86 |
| Zicsr、`fence`、`ecall` | 12 | 10 | 28 |
| 周辺レジスタ（全部）、`ioDeny` へのストア | 10、10 | 16、16 | 41、33 |

U15 の後と比べて、ROM の callee の契約が 25 から 42 に、読み出したポインタが 33 から 37 に増えた。どちらも、共有の末尾に止められていた関数が、次にこれらで止まるためである。貪欲な順序は、ROM の callee の契約（+42、累計 237）、読み出したポインタ（+38、275）、レジスタ越しの呼び出し（+35、310）、生きた経路の終わらない callee（+34、344）、Zicsr など（+56、400）。

## U17 の後

2026-12-06。U17a〜c（ROM の関数を呼ぶ関数、[`u17-rom-design.md`](u17-rom-design.md)）に合わせて、`coverage.py` に 2 つを足した（U17d）。

- `--rom ROM.elf`：ROM の ELF の関数と表の項（`rv32_dump` が `rv32_elf::stub` で読んで `S` 行に出す。表の項は `NOTYPE` で大きさ 0 なので `F` 行に出ない）を、ファームウェアの関数と同じ規則で分類する。表の項は実装への末尾呼び出し（U12）である。ROM の大域は `rom::Rom::global` と同じく番地で決める（ROM のデータは `dram0_rtos_reserved_start` 以上なら書き込み可、mask ROM の実行可能でない区画は読み取りだけ）。ROM の callee の阻害要因と能力（引数のポインタを通したアクセス、`CALLEE:cap`）は、ELF の中の callee と同じく呼び出し元に伝わる。表の項でも ROM の関数でもない ROM の番地への呼び出しだけが `CALL:rom` に残る（この ELF では 0）。数はファームウェアの関数のもので、ROM の関数は別に数える。`--rom` を足しただけのコミットでは、`--rom` なしの出力は U17d の前と同じだった（確かめた）。次の `LOOP:poll` は `--rom` なしでも順位の表を動かす（ROM の callee の契約の増分が 42 から 40、唯一の阻害要因が 48 から 46 になり、`LOOP` の行が増える）が、候補の集合（195）は変えない。
- `LOOP:poll`：呼び出しのないループで、すべての分岐が同じ周回で定数の番地から読んだ語だけを比べるもの。U17b で `rtc_clk_cpu_freq_to_xtal` が `[rank]` で拒否されたのに、模型はループの測度を見ないので候補と数えていた。ファームウェアの 8 関数が持つ（`rtc_clk_cpu_freq_to_xtal`、`rtc_clk_cpu_freq_to_rc_fast`、`rtc_clk_cpu_freq_to_pll_160_mhz`、`rtc_clk_cpu_freq_set_config`、`rtc_clk_cal`、`vPortYield`、`bootloader_flash_execute_command_common`、`system_early_init.isra.0`）。`--rom` なしでは 8 つとも別の阻害要因も持ち、候補の集合は変わらない（195 の集合が同じことを確かめた）。最初の版は本体に呼び出しのあるループを持つ 10 関数も拾った。調べた 2 つ（`xTaskGetIdleTaskHandleForCore`、`xQueueGenericCreateStatic`）は、`__assert_func` を呼ぶ点へ後ろ向きに飛ぶ形で、待ちのループではなかったので、呼び出しのあるループを外した（残る 8 つは調べていない）。

| 項目 | U17 の前（`--rom` なし、`LOOP:poll` あり） | U17 の後（`--rom`） |
| --- | --- | --- |
| 受理されうる関数（閉じた呼び出し集合） | 195 | 203 |
| `--assume` の callee も許したとき | 195 | 203 |
| ROM の行き先の呼び出し・末尾呼び出し（`CALL:rom`、`TAIL:rom`） | 310、21 | 0、0（すべて表の項へ） |
| 自己検査 | 通る | 通る |

ROM の ELF の関数は 1659 で、そのうち 283 が ROM の中の閉じた集合で候補になる。表の項は 1362、`global` の行で名指せるオブジェクトは 329（書き込み可は 193）。

### 増えた 8 関数と、設計の 42 の内訳の再現

ROM の関数をすべて受理されるものとみなす（ROM の callee の能力も問わない）と、受理されうる関数は 235 になる。U16 の後の「ROM の callee の契約」の増分 42 から、`LOOP:poll` の 2 関数を引いた 40 である。そのうち今 8 が候補で、32 が ROM の callee に止められる。

- 候補になった 8：`cache_hal_get_cache_line_size`、`__shiftright128`、`esp_reset_reason_init`（U17a）、`esp_clk_cpu_freq`、`esp_rom_get_bootloader_offset`、`multi_heap_in_rom_init`、`__esp_sys_init_fn_init_bootloader_offset`（U17b）、`__dtox_engine`。初めの 7 つは `safe prove --rom` で `proved`（測定、U17a と U17b）。`__dtox_engine`（358 バイト、ループと引数のバッファを持ち、`__ashldi3` と `__ashrdi3` を呼ぶ）は `.ann` を書いていない。
- 設計の「42 の内訳」で受理されうるとした 10 のうち、残る 2 つ（`rtc_clk_cpu_freq_to_xtal`、`rtc_clk_cpu_freq_to_rc_fast`）は `LOOP:poll` で止まる。前者は U17b で `[rank]` と測定し、後者は同じ PCR の待ちのループを持つ（逆アセンブルからの推定）。

止められる 32 を、ROM の callee の最初の阻害要因で分けた（模型。`coverage.py --rom` の出力の表と同じ）。設計の表と、行ごとの数がすべて一致した。

| ROM の callee の阻害要因 | 関数 | ROM の callee | 設計の表の行 |
| --- | --- | --- | --- |
| `PERIPH:store-deny`（CACHE に書く） | 14 | `Cache_Enable_Cache`、`Cache_Freeze_Disable`、`Cache_Freeze_Enable`、`Cache_Suspend_Cache` | キャッシュ（15）のうち 14 |
| `RULE:jal-link`（`jal t0` の補助関数を呼ぶ） | 2 | `Cache_Invalidate_Addr`、`uart_tx_one_char`、`uart_tx_one_char3` | キャッシュの残り 1（`cache_hal_invalidate_addr`）と UART（1） |
| `PROFILE:Zicsr` | 6 | `ets_delay_us` | `ets_delay_us`（6） |
| `MEM:loaded-ptr` と `CALLEE:cap` | 5 | `wdt_hal_*` の 6 つ | ウォッチドッグ（5） |
| `MEM:unknown-base` | 2 | `__udivdi3`、`__umoddi3` | libgcc の除算（2） |
| `JUMP:reg`、`CALLEE:cap` | 1、1 | `memset`（`strncpy`）、`systimer_hal_init`（`systimer_hal_init`） | 呼び出し元のバッファ（2） |
| `CALL:reg` と `CALLEE:cap` | 1 | `multi_heap_aligned_alloc_impl_offs` | ROM のヒープ（1） |

- 除算の 2 関数のうち `rtc_time_us_to_slowclk` は、2 つの除算を `--assume` で仮定して `proved_assuming` にした（U17c、測定）。模型は `__clz_tab` を添字で読むアクセスを出所不明のポインタ（`MEM:unknown-base`）と数え、そのような callee を仮定できるものとも数えないので、`--assume` を許した数（203）にも入っていない。実際の発見法は添字付きのアクセスを見ないので通る。`__ultoa_invert` は仮定しても通らない（U17c）。
- `ets_delay_us` の阻害要因は模型では `PROFILE:Zicsr` だが、Zicsr の規則を足しても `mcycle` の差を待つループは測度を持たない（設計の要点 3）。下の表の Zicsr の増分は、その 6 関数を含む上限である。

### 次に 1 つ足すと増える数（U17 の後、203 から）

| 規則 | 増分 | 唯一の阻害要因 | いずれか |
| --- | --- | --- | --- |
| 読み出したポインタ（フィールド、Q8） | 38 | 42 | 146 |
| Zicsr、`fence`、`ecall` | 20 | 14 | 28 |
| 生きた経路の終わらない callee（n2 か n3） | 15 | 28 | 119 |
| レジスタ越しの呼び出し、ジャンプ表 | 15 | 14 | 86 |
| 周辺レジスタ（全部）、`ioDeny` へのストア | 10、10 | 27、20 | 41、33 |
| 出所不明のポインタの推論 | 6 | 9 | 40 |
| callee に能力を渡す（スタックの番地を渡すことも含めると） | 3（5） | 67（114） | 205（262） |
| 呼び出しが返したポインタ | 3 | 11 | 47 |
| 定数の番地の語を待つループ（`LOOP:poll`） | 2 | 3 | 8 |
| 大域の残り（全部） | 2 | 2 | 12 |
| ROM の callee の契約（`CALL:rom`、`TAIL:rom`） | 0 | 0 | 0 |

U16 の後（`LOOP:poll` を入れた模型では、ROM の callee の契約が 40、読み出したポインタが 37、Zicsr が 12）と比べると、Zicsr が 12 から 20 に増えた（`ets_delay_us` の 6 とその呼び出し元）。読み出したポインタの 38 にウォッチドッグの 5 は入らない。ROM の `wdt_hal_*` は引数の構造体も読むので、呼び出し元は `CALLEE:cap` も持つ（書く先が `ioDeny` の LP_WDT でありうることは別の問題として残る。設計の「42 の内訳」）。`ioDeny` へのストアの 10 にも、ROM の CACHE の関数を呼ぶ 15 は入らない。ROM の CACHE の関数は CACHE の状態の語を待つループ（`LOOP:poll`、例：`Cache_Freeze_Enable`）や `RULE:jal-link`、`CALL:reg` も持つためである。貪欲な順序は、読み出したポインタ（+38、累計 241）、レジスタ越しの呼び出し（+29、270）、callee に能力を渡す（+21、291）、Zicsr など（+23、314）、生きた経路の終わらない callee（+44、358）と続く。

## U18 の後

2026-12-06。U18a〜c（語のフィールド、[`u18-loaded-ptr-design.md`](u18-loaded-ptr-design.md)）に合わせて、`coverage.py` の模型を変えた（U18d の `scripts(rv32/U18d)` のコミット）。

- メモリから読んだ語に、その語を読んだ番地の根を持たせた。根は、引数から定数のオフセットの語をたどる道（引数 `i` の `+off1` の語、その語の `+off2` の語、…。深さ 3 まで）、定数の番地（大域、ROM、`gp`）、その他（模型が見失ったスタックのスロット、呼び出しの戻り値、添字のある番地）、合流で根が違うもの（`mixed`）のどれかである。根を持たせただけの段階で、`--rom` の有無とも標準出力と `--json` が前と同じであることを確かめた。
- 引数を根とする道を基底にしたアクセスは、阻害要因にしない（凍ったフィールドが型を与える、U18a、U18b）。ただし次の 2 つは残す。
  - `MEM:loaded-ptr-store`：その関数がたどった語（フィールド）にストアが届く。容器は道からオフセットを 1 つ除いたもの（引数そのものも容器）で、フィールドは容器の中の 4 バイトである。フィールドを書くには変わるフィールド（(a2)、保留）が要る。
  - `MEM:loaded-ptr-call`：フィールドを持つ関数が、生きた経路で呼び出し、末尾呼び出し、レジスタ越しのジャンプをする（`fieldless`）。模型はレジスタ越しのジャンプをジャンプ表と見分けられないので、すべて末尾呼び出しとして数える。レジスタ越しの呼び出しの規則を足すと候補になる、フィールドを持つ 6 関数（`spi_flash_hal_resume` など）は、どれも `lw a5, 0(a0); lw a5, k(a5); jr a5` で文脈の関数ポインタへ飛ぶ末尾呼び出しだった。
- 定数の番地から読んだ語を基底にしたアクセスは `MEM:loaded-ptr-global`（大域のフィールド、(d)、保留）、ほかの根は `MEM:loaded-ptr-other` とした。U18 の前の `MEM:loaded-ptr` は、この 2 つと上の 2 つに分かれた。
- `LOOP:poll-loaded` と `LOOP:list` を足した（上の「阻害要因」の表）。`LOOP:list` のループは、後ろ向きの辺の行き先から行けて、その辺へ戻れる命令の集合とした。ループの途中に入る `vListInsert` で、入口の命令をループに含めないためである。運ばれるポインタは、ループの中で自分を通したロードのほかに書かれないものに限る（`lw a5, 4(a0); lw a5, 0(a5)` を毎周行う関数はリストをたどらない）。
- 報告に「フィールドなしの候補」（U18 の前の数）を出す。フィールドが受理するアクセスを持つ関数に阻害要因を 1 つ足した閉包で、同じ実行で前後を比べられる。
- 自己検査に、U18b と U18c で `proved` にした 24 関数が候補であること、設計の「38 の分類」の 6 関数が新しい阻害要因を持つこと、`FIXTURE_MODEL_ONLY`（模型は候補と数えるが検査器が拒否する 4 関数）が候補であることを足した。

| 項目 | U18 の前（同じ模型でフィールドなし） | U18 の後 |
| --- | --- | --- |
| 受理されうる関数（`--rom` なし） | 195 | 223 |
| 受理されうる関数（`--rom`） | 203 | 231 |
| `--assume` の callee も許したとき（`--rom` なし、`--rom`） | 195、203 | 223、231 |
| 自己検査 | 通る | 通る（`--rom` の有無とも） |

U18 の前の数と候補の集合は、U17 の後の模型と同じである（`--json` で比べた）。増えた関数は `--rom` の有無とも同じ 28 で、減った関数はない。読み出したポインタを基底にしたアクセスを持つ関数は 146 で（U17 の後と同じ）、そのうちフィールドが受理するアクセスを持つのが 98、すべてのアクセスをフィールドが受理するのが 30（増えた 28 と、`LOOP:poll-loaded` で止まる 2）である。

`--rules lenient` と `--n1-branches eq` の自己検査は、U18d の前から通らない（6 件と 11 件）。U18d の後は 6 件と 12 件である。増えた 1 件は `--n1-branches eq` の `pau_hal_set_regdma_wait_timeout`（`FIXTURE_MODEL_ONLY`）で、`abort` への経路を殺す事実が符号つきの比較の分岐（U13）から来るので、U13 の前の模型では候補にならない。予期どおりである。

### 増えた 28 関数と、設計の 38 の内訳の再現

- 24 は `proved`（測定、U18b と U18c）：U18b の 8（`pmu_hal_hp_set_*` の 6、`spi_flash_hal_check_status`、`spi_flash_hal_gpspi_check_status`）と U18c の 16（`modem_clock_*` の 1 段 5 と 2 段 11）。
- 4 は模型だけの候補（`FIXTURE_MODEL_ONLY`）。模型はフィールドの値（ポインタの先の番地）も添字の上限も見ない。
  - `pau_hal_set_regdma_entry_link_addr`、`pau_hal_set_regdma_wait_timeout`：PAU（`ioDeny`）へのストアで `[store]`（測定、U18c）。
  - `spi_flash_hal_gpspi_device_config`：SPI2（`ioDeny`）へのストアで `[store]`（測定、U18d）。作業用の `.ann`（`borrow p ↦ bytes[64] ro {4: int(0x60081000)}`、`where 4 ∣ p`、`+0x96` と `+0xc0` の `join`）で `safe check` を走らせた。`+0xbe` と `+0xca` のストアが SPI2 から離れると示せなかった。フィールドの値を MSPI1（`0x60003000`）にしても、同じストアが MSPI1 から離れると示せずに拒否される。使ったバイナリは、U18c の `modem_clock_coex_configure` を `checked` にすることで、U18c の検査器であることを確かめた。
  - `uart_hal_write_txfifo`：長さを `slli 16` と `srli 16` で 16 ビットにする経路で、`srli` の結果が上限しか持たず、`lbu` の添字の上限が出ない（設計の推定。走らせていない）。

`MEM:loaded-ptr-*` と新しい 2 つの `LOOP` を取り除くと、フィールドなしの 203 から 241 になる（`--rom`）。設計の 38 と同じ数で、内訳も設計の表と一致した。24 と 4 のほかの 10 は次のとおりである。

| 阻害要因 | 関数 | 設計の表の行 |
| --- | --- | --- |
| `MEM:loaded-ptr-global` | 6：`pvTaskIncrementMutexHeldCount`、`prvResetNextTaskUnblockTime`、`spi_flash_needs_reset_check`、`find_desc_for_int.constprop.0`、`find_entry_and_check_all_reset`、`find_entry_from_task_handle_and_check_all_reset`（後の 3 つは `LOOP:list` も持つ） | G |
| `MEM:loaded-ptr-store` | 2：`uxListRemove`（項の `pvContainer`、`+0x10` に書く）、`vListInsertEnd`（読んだ `pxIndex` の `pxPrevious` に書く） | L |
| `LOOP:poll-loaded` | 2：`spi_flash_hal_poll_cmd_done`、`spi_flash_hal_gpspi_poll_cmd_done` | H1 の待ちのループ |

### 新しい阻害要因

ファームウェアの関数の数（`--rom` の有無とも同じ）：

| 阻害要因 | 関数 |
| --- | --- |
| `MEM:loaded-ptr-*`（どれか） | 116 |
| `MEM:loaded-ptr-call` | 65 |
| `MEM:loaded-ptr-global` | 48 |
| `MEM:loaded-ptr-other` | 18 |
| `MEM:loaded-ptr-store` | 6 |
| `LOOP:list` | 17 |
| `LOOP:poll-loaded` | 4 |
| `LOOP:poll` | 8（関数の集合は U17 の後と同じ） |

逆アセンブル（`llvm-objdump`）で確かめたものは次のとおりである。

- `LOOP:list`：設計の 3 つ（`find_desc_for_int.constprop.0` は `lw a4, 0x10(a4)` と `bnez a4`、`find_entry_and_check_all_reset` は `lw a4, 0(a4)` と `bnez a4`）に加え、設計の 38 の外の `task_wdt_timer_feed`（`lw a5, 0(a5)` と `bnez a5`）、`vListInsert`（`lw a5, 4(a5)` で進み、`pxNext->xItemValue` で分岐する）、`heap_caps_enable_nonos_stack_heaps`（`lw s0, 0x20(s0)` と `bnez s0`）。どれもリストをたどるループだった。最初の版（ループを番地の範囲とし、運ばれる条件なし）はファームウェアの 30 関数に付けた。外れた 13 のうち 2 つを読むと、`SysTickIsrHandler` は毎周 `lw a5, 0(s1); lw a5, 0x70(a5)` で文脈から読み直す待ちで、`heap_bubble_down` は配列の要素を読む `lw a3, 4(a3)` で、どちらもリストではなかった。
- `LOOP:poll-loaded`：設計の 2 つに加え、`spi_flash_hal_gpspi_read`（`s0` が `host->spi` で、`lw a5, 0(s0)`、`slli a4, a5, 8`、`bltz`）。SPI2 の状態のビットを待つループだった。4 つ目の `spi_flash_hal_gpspi_common_command` は読んでいない。
- `MEM:loaded-ptr-store`：`uxListRemove` の `sw zero, 0x10(a0)`（設計の「L のリスト」と同じ）。

模型が拾わない形もある。待ちのループの中でポインタを文脈から読み直すもの（`SysTickIsrHandler`、ROM の `spi_flash_hal_poll_cmd_done`）は、`LOOP:poll-loaded` にも `LOOP:list` にもならない。どちらも呼び出しなどの別の阻害要因を持つ。引数の `addi` の定数を模型は捨てる（`ARG` の種類はオフセットを持たない）ので、`addi s0, a0, 8` の後の `s0` を通したストアがフィールドに届くかは、`addi` を除いたオフセットで判定する。届くストアを見落とせば、模型は上限のまま多く数える。

### 次に 1 つ足すと増える数（U18 の後、`--rom`、231 から）

| 規則 | 増分 | 唯一の阻害要因 | いずれか |
| --- | --- | --- | --- |
| Zicsr、`fence`、`ecall` | 20 | 14 | 28 |
| 生きた経路の終わらない callee（n2 か n3） | 15 | 28 | 119 |
| レジスタ越しの呼び出し、ジャンプ表 | 15 | 14 | 86 |
| callee に能力を渡す（スタックの番地を渡すことも含めると） | 10（15） | 67（115） | 205（262） |
| 周辺レジスタ（全部）、`ioDeny` へのストア | 10、10 | 23、16 | 36、28 |
| 出所不明のポインタの推論 | 6 | 9 | 40 |
| 読み出したポインタの残り（`MEM:loaded-ptr-*` 全部） | 5 | 8 | 116 |
| 大域のフィールド（(d)、`MEM:loaded-ptr-global`） | 3 | 5 | 48 |
| 呼び出しが返したポインタ | 3 | 11 | 47 |
| 大域の残り（全部） | 2 | 2 | 12 |
| 定数の番地の語を待つループ（`LOOP:poll`） | 2 | 3 | 8 |
| 変わるフィールド（(a2)、`MEM:loaded-ptr-store`） | 2 | 2 | 6 |
| 読み出したポインタを通して語を待つループ（`LOOP:poll-loaded`） | 2 | 2 | 4 |
| フィールドを持つ関数の呼び出し（`MEM:loaded-ptr-call`） | 0 | 1 | 65 |
| 根が引数でない読み出したポインタ（`MEM:loaded-ptr-other`） | 0 | 0 | 18 |
| リストをたどるループ（`LOOP:list`） | 0 | 0 | 17 |

`--rom` なし（223 から）では、ROM の callee の契約が 40 で最も大きく、生きた経路の終わらない callee 15、レジスタ越しの呼び出し 15、Zicsr など 12、周辺レジスタ 10 と続く。読み出したポインタの残りは 4、大域のフィールドは 2 である。

U17 の後（203 から）と比べる。

- 読み出したポインタ（38）は、残り 5（大域のフィールド 3 と変わるフィールド 2）になった。リストをたどる 3 つと、読み出したポインタを通した待ちの 2 つは、どれを足しても増えない。
- Zicsr の 20 は同じで、`ets_delay_us` の 6 とその呼び出し元を含む上限である。`mcycle` の差を待つループは測度を持たない（「U17 の後」）。
- callee に能力を渡す規則は 3 から 10 になった。増えた 7 のうち 2 つ（`modem_clock_modem_adc_common_fe_configure`、`modem_clock_modem_private_fe_configure`）は U18c の関数を呼ぶ。実際には大域の HAL のコンテキスト（`modem_clock_hal.1`）を渡すので、大域のフィールド（(d)）も要る（設計の要点 4）。模型はこれを見ない。残る 5 は ROM の `wdt_hal_*` を呼ぶ関数（`esp_task_wdt_impl_*` の 3 つ、`reconfigure_ticks`）と、その呼び出し元の `tick_hook` である。`wdt_hal_*` は、フィールドで候補になった ROM の 28 関数（ほかに `systimer_hal_*` など）に入る。`wdt_hal_*` の書く先はフィールドの値で決まり、LP_WDT（`ioDeny`）でありうる（「U17 の後」の「別の問題」）。
- 周辺レジスタの「いずれか」は 41 と 33 から 36 と 28 になった。U18c でモデムのクロックのレジスタが書けるようになり、`PERIPH:store-deny-modem` が 8 関数から 3 関数に減ったためである。

### 貪欲な順序（U18 の後、`--rom`）

`MEM:loaded-ptr-*` は 4 つに分けて候補にした。`LOOP` は U17 の後と同じく入れない。

| 足すもの | 増える数 | 累計 |
| --- | --- | --- |
| Zicsr、`fence`、`ecall` | 20 | 251 |
| 生きた経路の終わらない callee（n2 か n3） | 32 | 283 |
| レジスタ越しの呼び出し、ジャンプ表 | 17 | 300 |
| callee に能力を渡す | 27 | 327 |
| 周辺レジスタ（全部） | 17 | 344 |
| 出所不明のポインタの推論 | 22 | 366 |
| スタックの番地を渡す | 18 | 384 |
| フィールドを持つ関数の呼び出し（`MEM:loaded-ptr-call`） | 50 | 434 |
| 大域のフィールド（(d)） | 25 | 459 |
| 呼び出しが返したポインタ | 18 | 477 |
| 大域の残り | 9 | 486 |
| 根が引数でない読み出したポインタ | 7 | 493 |
| 変わるフィールド（(a2)） | 11 | 504 |
| sp の可変な更新 | 2 | 506 |

フィールドを持つ関数の呼び出しは、単独では 0 で、8 段目で 50 を動かす。callee に能力を渡す規則とスタックの番地を渡す規則が先に要る。フィールドを持つ関数の多くは、callee にバッファか文脈を渡して呼ぶ HAL とドライバの関数である。

## U19 の後

2026-12-07。U19a〜c（Zicsr、[`u19-zicsr-design.md`](u19-zicsr-design.md)）に合わせて、模型を変えた（U19d の `rust(rv32/U19d)` と `scripts(rv32/U19d)` のコミット）。

- `rv32_dump` は CSR 命令を `I` 行で出す。種類は `csr`、命令名は `csrrw`、`csrrs`、`csrrc` と即値の形（末尾に `i`）、`rs1` の欄は源のレジスタか `uimm`、`imm` の欄は CSR の番号である。U19a からこの単位までは、模型の数を変えないために `X` 行のままにしていた。ファームウェアに 168、ROM に 38 ある（別名を除く。設計の「実際の CSR アクセス」と同じ数）。
- `coverage.py` は CSR 命令をデータフローの命令として扱う。読み出しは `rd` に新しい語を入れる（検査器の `.write rd .any`）。模型の種類は `TYF`（型はあるが、入口の変数と関係しない語）とした。`UNK`（出所不明）にしても、`--rom` の有無とも全関数の阻害要因、候補、発見法の判定が同じだった（測定）。
- 生きた経路の CSR 命令のうち、`csrRead` にない CSR を読むものと `csrWrite` にない CSR に書くものを `CSR:<名前>` とした。表は `lean/NoCompiler/RV32/Step.lean` の定義を読む（`ioDeny` と同じ）。読むか書くかは符号化で決める。U19a から検査器は到達する命令だけを拒否するので、模型も生きた点だけを見る。
- 生きた後ろ向きの辺（U16 の戻り処理への辺を除く）とその行き先の間に CSR を読む命令があれば `LOOP:counter` とした。`--assume` の発見法（U19b）と同じ規則で、分岐がその値を見るかは問わない。付くのは ROM の `ets_delay_us` だけで（`--rom`）、ファームウェアには 0 である。
- 発見法の模型は `rv32::assume::screen` に合わせた。到達するかに依らずすべての CSR 命令が表に収まり、ループの中（後ろ向きの辺とその行き先の番地の間）に CSR の読み出しがないこと。
- `ets_delay_us` は `CSR:mcycle` と `LOOP:counter` の 2 つを持つ。`mcycle` を後で読み出しの表に足しても、模型は候補と数えない。
- 自己検査に、U19b と U19c で `proved` にした関数（`--rom` なしで 12、`--rom` で 4。U19b の閉じた集合の callee の `xPortInIsrContext`、`xTaskGetTickCountFromISR`、`__call_ets_get_cpu_frequency` を含む）、`ets_delay_us` が 2 つの阻害要因を持つこと、`rv_core_critical_regs_save` が `CSR:mscratch` を持つこと（U19c で測定した `[profile]`）を足した。

| 項目 | U19 の前（U19c の模型） | U19 の後 |
| --- | --- | --- |
| 受理されうる関数（`--rom` なし） | 223 | 233 |
| 受理されうる関数（`--rom`） | 231 | 243 |
| `--assume` の callee も許したとき（`--rom` なし、`--rom`） | 223、231 | 233、243 |
| ROM の関数のうち候補 | 311 | 312（`esprv_intc_int_set_threshold`） |
| 自己検査 | 通る | 通る（`--rom` の有無とも） |

設計の推定（231 から 243）と同じである。増えた関数は、`--rom` なしで 10（`panic_prepare_frame_from_ctx` と `mintthresh` を書く 9 関数）、`--rom` で 12（さらに `esp_log_early_timestamp`、`esp_log_timestamp`）で、すべて U19b か U19c で `proved` にした（測定）。減った関数はなく、構造から終わらないと判定する関数の集合も変わらない（`--json` で比べた）。`--rules lenient` と `--n1-branches eq` の自己検査は U18d と同じ 6 件と 12 件の食い違いで、食い違う関数も同じである。

設計の表も再現した（`--rom`、243 から）。

| 取り除く阻害要因 | 増分 | 設計の表 |
| --- | --- | --- |
| `CSR:*`、`LOOP:counter`、`PROFILE:fence`、`PROFILE:ecall-priv` | 8（累計 251） | U18 の後の Zicsr、`fence`、`ecall` の +20 から推奨案の 12 を引いた残り |
| `CSR:mcycle`、`LOOP:counter` | 6 | 「`mcycle` の読み出しだけ」の 6（`pvt_auto_dbias_init`、`pvt_func_enable`、`rtc_clk_8m_enable`、`rtc_clk_fast_src_set`、`rtc_dig_clk8m_enable`、`rtc_dig_clk8m_disable`） |
| `PROFILE:fence`、`PROFILE:ecall-priv` | 2 | `esp_cpu_wait_for_intr`（`wfi`）、`semihosting_call_noerrno`（`ebreak`） |
| `CSR:*` だけ | 0 | `mstatus`、`mhcr` などの書き込みは単独で 0 |

### CSR 命令と阻害要因

ファームウェアの 25 関数が CSR 命令を持つ。そのうち候補は 5（`--rom` なしで 4）、`CSR:*` を持つのは 18 である。ROM では 13 関数が CSR 命令を持ち、候補は `esprv_intc_int_set_threshold` だけである。

| 阻害要因 | 関数 |
| --- | --- |
| `CSR:mstatus` | 8 |
| `CSR:mhcr` | 5 |
| `CSR:mcause`、`CSR:mepc` | 4、4 |
| `CSR:mtval` | 3 |
| `CSR:mie`、`CSR:mip`、`CSR:mtvec` | 2 ずつ |
| `CSR:mcycle`、`CSR:mexstatus`、`CSR:mscratch`、`CSR:mtvt`、`CSR:pma`、`CSR:pmp`、`CSR:tselect`、`CSR:tdata1`、`CSR:tdata2`、`CSR:tcontrol` | 1 ずつ |

`CSR:*` だけを阻害要因に持つファームウェアの関数は 7 で（`start`、`end`、`spi_flash_{disable,enable}_interrupts_caches_and_other_cpu` の `mhcr`、`esp_intr_{enable,disable}_source`、`xPortStartScheduler` の `mstatus`）、どれも callee が止まる（`CALLEE:blocked`）。`CSR:mcycle` の 1 は `esp_clk_init` の `mcycle` への書き込みである（表はファームウェアの関数を数え、ROM の `ets_delay_us` を含まない）。

逆アセンブル（`llvm-objdump -d --mattr=+c,+m,+a,+zicsr`、LLVM 23.1.7）で次を確かめた。

- `ets_delay_us`（ROM、`0x4001bf70`）：`csrr a4, mcycle` の後、`+0x10` の `csrr a5, mcycle; sub a5, a5, a4; bltu a5, a0, +0x10` が戻るループである。`CSR:mcycle` と、`+0x16` の辺の `LOOP:counter` が付く。
- `esp_intr_enable_source`（`0x40800aa8`）：`csrrci s0, mstatus, 8` と `csrrs s0, mstatus, s0` が `mstatus` に書く（`CSR:mstatus`）。
- `start`（`0x40800380`）：`csrrc a5, 0x7c1, a5` が `mhcr` に書く（`CSR:mhcr`）。
- `rv_core_critical_regs_save`：U19c の CLI のテストで、検査器が命令 0 の `csrw mscratch, t0` を `[profile]` で拒否することを測定済みで、模型も `CSR:mscratch` を付ける。

CSR 命令を `X` 行として飛ばしていた模型は、その番地へ飛ぶ分岐の後続を見落としていた。`lock_release_generic` は `bnez a0, +0x24` の行き先が CSR 命令（`csrr a4, 0x347`）で、前の模型は後続のない分岐として扱い、`+0x24` 以降を到達しない点にしていた（`+0x20` の `__assert_func` の呼び出しは戻らない）。今の模型は残りを見て、`xQueueGiveFromISR` へスタックの番地を渡す呼び出し（`FRAME:addr-escape`、`CALLEE:cap`）を見つける。前から `CALL:noreturn` で止まる関数なので、数は変わらない。

### 次に 1 つ足すと増える数（U19 の後、`--rom`、243 から）

| 規則 | 増分 | 唯一の阻害要因 | いずれか |
| --- | --- | --- | --- |
| 生きた経路の終わらない callee（n2 か n3） | 31 | 28 | 119 |
| レジスタ越しの呼び出し、ジャンプ表 | 15 | 14 | 86 |
| callee に能力を渡す（スタックの番地を渡すことも含めると） | 12（17） | 67（115） | 206（263） |
| 周辺レジスタ（全部）、`ioDeny` へのストア | 10、10 | 23、16 | 36、28 |
| CSR、そのループ、`fence` と SYSTEM の残り（U18 の行） | 8 | 9 | 21 |
| 出所不明のポインタの推論 | 6 | 9 | 40 |
| `mcycle` の待ち（`mcycle` を読み出しの表に入れ、カウンタの測度を示す） | 6 | 0 | 1 |
| 読み出したポインタの残り（`MEM:loaded-ptr-*` 全部） | 5 | 8 | 116 |
| 大域のフィールド（(d)）、呼び出しが返したポインタ | 3、3 | 5、11 | 48、47 |
| 大域の残り、`LOOP:poll`、変わるフィールド（(a2)）、`LOOP:poll-loaded` | 2 ずつ | 2、3、2、2 | 12、8、6、4 |
| `fence`、`ecall`、`wfi`、`ebreak`、`mret` | 2 | 2 | 5 |
| 表の外の CSR（`CSR:*`） | 0 | 7 | 18 |
| CSR を読むループ（`LOOP:counter`）だけ | 0 | 0 | 0（ファームウェアの関数に付かない） |

「唯一の阻害要因」と「いずれか」はファームウェアの関数の数で、ROM の `ets_delay_us` を数えない。

U18 の後（231 から）と比べる。

- 生きた経路の終わらない callee は 15 から 31 になった。増えた 16 は `vPortExitCritical` と、それを直接か callee を通して呼ぶ 15 関数（`periph_rcc_{,acquire_,release_}exit`、`esp_cache_sync_ops_exit_critical_section`、`_multi_heap_unlock`、`prvIsQueueEmpty`、`xQueueGetMutexHolder`、`esp_register_freertos_{idle,tick}_hook_for_cpu` など）である（`vPortExitCritical` を止めたままにすると増分は 15 に戻る。測定）。`vPortExitCritical` は、大域 `port_uxCriticalNesting` が 0 なら `__assert_func` を呼び、残りの経路で `vPortClearInterruptMaskFromISR` へ末尾呼び出しする。U19c でその callee が候補になり、残る阻害要因が `__assert_func` の 1 つになった。この assert は大域の値で決まり、入口の事実では除けない（U15 の (h1) で大域は各ステップの後に任意）。n2 か n3、または大域の値の不変条件が要る。
- callee に能力を渡す規則は 10 から 12 になった。増えたのは `esp_gpio_reserve` と `esp_mspi_pin_reserve` である。
- Zicsr の行（U18 の後の +20）は、推奨案の 12 を受理した残りの 8 になった。そのうち 6 は `mcycle` の待ち、2 は `wfi` と `ebreak` である。
- ROM の callee だけが止める関数（`CALL:rom` と `TAIL:rom` を取り除けば受理される関数のうち、今は受理されないもの）は 32 から 36 になった。加わったのは、`--rom` の候補になった `esp_log_timestamp` を呼び、ROM の `ets_printf`（`CALL:reg`）だけが止めるようになった 4 関数（`__esp_sys_init_fn_init_efuse_show_app_info`、`spi_flash_chip_list_check`、`__esp_sys_init_fn_init_show_cpu_freq`、`esp_perip_clk_init`）である。

`--rom` なし（233 から）では、ROM の callee の契約が 46 で最も大きく、生きた経路の終わらない callee 31、レジスタ越しの呼び出し 15、周辺レジスタ 10、callee に能力を渡す 5 と続く。CSR などの U18 の行は 2（`wfi` と `ebreak`）である。

### 貪欲な順序（U19 の後、`--rom`）

U18 の後と同じく、`LOOP` は候補に入れない。CSR は「表の外の CSR」と「`fence`、`ecall`、`wfi`、`ebreak`、`mret`」に分けた。

| 足すもの | 増える数 | 累計 |
| --- | --- | --- |
| 生きた経路の終わらない callee（n2 か n3） | 31 | 274 |
| 周辺レジスタ（全部） | 16 | 290 |
| レジスタ越しの呼び出し、ジャンプ表 | 16 | 306 |
| callee に能力を渡す | 26 | 332 |
| 出所不明のポインタの推論 | 22 | 354 |
| 呼び出しが返したポインタ | 18 | 372 |
| フィールドを持つ関数の呼び出し（`MEM:loaded-ptr-call`） | 15 | 387 |
| スタックの番地を渡す | 49 | 436 |
| 大域のフィールド（(d)） | 13 | 449 |
| 大域の残り | 8 | 457 |
| 根が引数でない読み出したポインタ | 7 | 464 |
| 変わるフィールド（(a2)） | 11 | 475 |
| `fence`、`ecall`、`wfi`、`ebreak`、`mret` | 3 | 478 |
| 表の外の CSR | 3 | 481 |
| sp の可変な更新 | 2 | 483 |

累計 483 は U18 の後の貪欲な順序の累計 506 より 23 少ない。18 は `mcycle` の待ちを `LOOP:counter` として `LOOP` に数え、貪欲な順序の候補から外したためで、`LOOP:counter` を候補に加えると、表の外の CSR の後に +18 で累計 499、sp の可変な更新で 501 になる（測定）。残る 5 は `lock_release_generic` とその呼び出し元 4 つ（`_lock_release`、`_lock_release_recursive`、`__retarget_lock_release`、`__retarget_lock_release_recursive`）である。前の模型は `lock_release_generic` の CSR 命令より後を見ていなかった（上の「CSR 命令と阻害要因」）。今の模型が見つけた callee（`xQueueGiveFromISR`、`xQueueGiveMutexRecursive`、`xQueueGenericSend` など）は、貪欲な順序のすべての規則を足しても止まる（測定）。

## U20 の後

2026-12-08。U20a〜c（生きた経路にある終わらない callee、[`u20-noreturn-design.md`](u20-noreturn-design.md)）に合わせて、模型を変えた（`scripts(rv32/U20d)` のコミット。設計の質問 10 の (a)）。

- 停止の表を番地で持つ（`STOP_NAMES`）。ファームウェアの関数のうち、名前が `abort` か `__assert_func` のものがそれぞれ 1 つだけあれば、その番地が停止になる（`abort@0x40803fc0`、`__assert_func@0x40804036`）。ROM の同じ名前の関数（`abort@0x40025e38`、`__assert_func@0x40026004`）は停止に入れない。検査器の `rv32::STOPS` と同じ決め方である。
- 生きた点で停止の番地へ行く呼び出しと末尾の `jal x0`（定数に解けた `jalr` も含む）を `CALL:stop` とし、阻害要因（`own`）とは別に持つ（`Unit.own_stops`）。ほかの終わらない callee への呼び出しは今までどおり `CALL:noreturn` である。U11 の死んだ点にある停止の呼び出しは数えない（検査器と同じく、停止の列に入らない）。
- 停止は、値の流れの上では今までどおり終わらない関数である。停止を呼んだ点は後続を持たないので、U11 の死んだ点、構造から終わらないと判定する関数の集合、`may_return` は変わらない（26 関数、名前 11、構造 15。`--json` の `noreturn` が全関数で同じ）。
- 関数の停止の列は、自分の `CALL:stop` と、すべての直接の callee の列の和である（U20c の `with_callee_stops`。模型の callee は生きた点のものだけで、死んだ点の呼び出しの callee を数えない点が検査器と違う）。
- すべての経路が停止で終わる関数（構造から終わらない関数のうち、阻害要因のないもの）は候補として数え、`.ann` に `ensures false` が要る（設計の質問 7 の (a)）。その関数を呼ぶ関数は `CALL:noreturn` のままである（検査器は `ensures false` の callee の呼び出しを拒否する）。
- 発見法の模型は `rv32::assume::screen` に合わせた。停止への `jal`（`rd` が `x0` か `ra`）と、直前の `auipc` が設定したレジスタを通る `jalr`（`rd` が `x0` か `ra`、その `jalr` に来る辺が `auipc` からの 1 本だけ）を経路の終わりとし、各命令から `ret` に行けるかの判定では停止も出口に数える。入口から `ret` に行けることは今までどおり求める。
- 出力に、停止の表、`CALL:stop` の関数と箇所の数、停止しうる候補とそのうち戻らないもの（`ensures false` が要る）の一覧を足した。`--show` は停止の列、`--json` は `stops` と `may_return` を出す。ランキングの「生きた経路の終わらない callee（n2 か n3）」は「停止でない終わらない callee（ROM、`esp_restart`、パニックの経路、必ず停止する callee）」に名前を変えた（阻害要因は同じ `CALL:noreturn`）。
- 自己検査に次を足した。停止の表が上の 2 つの番地であること。`proved_may_stop` の 23 関数（U20b の 6、U20c の 17）が候補で、停止の列（`mmu_hal_pages_to_bytes` は `abort`、ほかは `__assert_func`）と戻りうるか（`prvDeleteTCB.part.0` だけ戻らない）が合うこと。今の `proved` の関数（`FIXTURE_PROVED` と `--rom` の `FIXTURE_PROVED_ROM`）の停止の列が空であること。必ず停止する残りの 4 関数が候補で戻らないこと。`esp_system_abort`、`panic_restart`、`_vector_table`、`prvDeleteTCB`、`--rom` の `__addvsi3` が `CALL:noreturn` を持つこと。U20 の前に `CALL:noreturn` と `CALLEE:blocked` を期待していた `rtc_clk_xtal_freq_get` と `esp_clk_xtal_freq` は外した。

| 項目 | U20 の前（U19d の模型） | U20 の後 |
| --- | --- | --- |
| 受理されうる関数（`--rom` なし） | 233 | 260 |
| 受理されうる関数（`--rom`） | 243 | 270 |
| `--assume` の callee も許したとき（`--rom` なし、`--rom`） | 233、243 | 260、270 |
| ROM の関数のうち候補 | 312 | 312 |
| `CALL:noreturn` を持つファームウェアの関数（U20 の前は停止の呼び出しも含み、U20 の後は停止を除く） | 119 | 26 |
| 生きた経路で停止を呼ぶ関数（`CALL:stop`）、停止の列を持つ関数 | | 96（104 箇所）、355 |
| 自己検査 | 通る | 通る（`--rom` の有無とも） |

設計の推定（243 から 270、`--rom` なしで 233 から 260）と同じである。増えた 27 関数は設計の「増える関数」の表と同じで、減った関数はない（`--json` で比べた、測定）。増えた 27 関数の停止の列は空でなく、U20 の前から候補だった関数の列はすべて空である（前の候補は停止を呼べなかったので、そうなるはずである）。停止の表を `__assert_func` だけにすると 233 から 258（+25）で、設計の表と同じだった（作業用に表を書き換えて数えた、測定）。

| 群 | 関数 | 結果 |
| --- | --- | --- |
| 戻りうる 22 | `vPortExitCritical` の 16、`rtc_clk_xtal_freq_get`、`esp_clk_xtal_freq`、`rtc_clk_cpu_freq_mhz_to_config`、`mmu_hal_pages_to_bytes`、`pcTaskGetName`、`xTaskGetIdleTaskHandleForCore` | すべて `proved_may_stop`（U20b、U20c。フィクスチャの `.ann`） |
| 必ず停止する 5 | `prvDeleteTCB.part.0` | `proved_may_stop`（U20b、`ensures false`） |
| | `intr_get_item.part.0`、`memspi_host_erase_block.part.0`、`regdma_find_module_link_head.part.0`（`__assert_func`）、`spi_timing_get_flash_timing_param`（`abort`） | `ensures false`、`stack 16` の `.ann` で `safe check` が `checked`（停止の列も模型と同じ）。`ensures false` を外すと `[ret]`（測定。`.ann` はコミットしていない。`safe prove` は走らせていない） |

逆アセンブル（`llvm-objdump -d --mattr=+c,+m,+a,+zicsr`、LLVM 23.1.7）で次を確かめた。

- `intr_get_item.part.0`（`0x408059b2`）：`addi sp, sp, -0x10`、`a0`〜`a3` に 0、`sw ra, 0xc(sp)`、`jal __assert_func`。`spi_timing_get_flash_timing_param`（`0x40803130`）は同じ形で `jal abort`、`regdma_find_module_link_head.part.0` は `auipc ra` と `jalr` で `__assert_func` を呼ぶ。入口から停止まで一本道で、模型が見落とした阻害要因はない。
- ROM の `__addvsi3`（`0x4002f268`）：符号つきの加算が溢れると `jal 0x40025e38`（ROM の `abort`）を呼ぶ。ROM の `abort` は停止でないので `CALL:noreturn` のままで、`safe check --rom`（`+0x10` に `join` を書いた `.ann`）も `[call] the call goes to abort (0x40025e38), which is not in the closed set` で拒否した（測定）。設計の要点 4 の、名前で引くと候補になる ROM の 12 関数の 1 つである。
- `esp_system_abort` と `panic_restart` は、`safe check` が `panic_abort` と `esp_restart_noos` への呼び出しを `[call]` で拒否した（測定）。

### 残る `CALL:noreturn`（26 関数）

| 行き先 | 関数 |
| --- | --- |
| ROM の表の項 `__call_software_reset`、`__call_software_reset_cpu` | `rtc_brownout_isr_handler`、`mmu_hal_map_region`、`esp_cpu_configure_region_protection`、`esp_restart_noos_inner` |
| 必ず停止する関数（`ensures false` の callee） | `prvDeleteTCB`、`regdma_link_get_stats`、`esp_flash_init_default_chip` |
| `esp_restart` | `__esp_sys_init_fn_init_efuse_check` |
| パニックとリセットの経路（`esp_system_abort`、`panic_abort`、`esp_restart_noos`、`panic_handler`、`xt_unhandled_exception` など） | `abort`、`__assert_func`、`esp_system_abort`、`esp_restart`、`esp_restart_noos`、`panic_restart`、`panic_handler`、`panicHandler`、`_panic_handler`、`_vector_table`、`xt_unhandled_exception`、`esp_panic_handler`、`esp_panic_handler_increment_entry_count`、`task_wdt_timeout_abort`、`task_wdt_isr`、`esp_crosscore_isr`、`vTaskSwitchContext`、`vApplicationStackOverflowHook` |

ファームウェアの関数で ROM の `abort` と `__assert_func` を呼ぶものはない。それを呼ぶのは ROM の関数（`__addvsi3` などの算術、`tlsf_*`、`check_condCOUNTER.*` など）で、ROM の候補は 312 のまま変わらない。

この 26 の阻害要因を取り除いて増えるのは 4 関数（`_vector_table`、`esp_system_abort`、`panic_restart`、`__esp_sys_init_fn_init_efuse_check`）で、U19 の後の 31 から停止の 27 を引いた残りに合う。

**模型の数え落とし（測定）。** `__esp_sys_init_fn_init_efuse_check` は、引数のない `.ann`（`stack 16`）で、callee の `esp_efuse_check_errors` と `esp_efuse_utility_check_errors`（フィクスチャの `.ann`、`out a0: int(0)`）と閉じた集合にすると、`safe check` が 3 関数とも `checked` にした。callee の事後条件で戻り値が 0 になり、`beqz a0` の後の `esp_restart` の呼び出しが U11 の死んだ点になるためである。模型は callee の事後条件を知らないので、この呼び出しを生きた経路の `CALL:noreturn` と数える。設計の「`esp_restart` を停止に入れたときだけ増える」は、この関数については当たらない（停止を足さなくても受理される）。U20 で変わったことではなく、前からの模型の数え落としである。`safe prove` は走らせていない。

ほかの模型での自己検査は次のとおり。`--rules lenient` は 227 から 251 で、食い違いは 6 から 10 になった。増えた 4 は、新しく期待に入れた `esp_register_freertos_{idle,tick}_hook_for_cpu` と `.part.0`（緩い模型では `MEM:unknown-base` と `CALLEE:blocked`）である。`--n1-branches eq` は 221 から 257 で、食い違いは 12 のまま、食い違う関数も同じである。比較の分岐（U13）で死んだ点にしていた 9 関数（`esp_mspi_get_io`、`pmu_*_param_default` の 7 つ、`esp_reset_reason_set_hint`）は、前は「候補でない」、今は「停止の列を持つ候補」として食い違う（比較の分岐を事実としない模型では、`__assert_func` の呼び出しが生きた点になる）。

### 次に 1 つ足すと増える数（U20 の後、`--rom`、270 から）

| 規則 | 増分 | 唯一の阻害要因 | いずれか |
| --- | --- | --- | --- |
| callee に能力を渡す（スタックの番地を渡すことも含めると） | 13（20） | 76（133） | 206（263） |
| 周辺レジスタ（全部）、`ioDeny` へのストア | 16、16 | 27、20 | 36、28 |
| レジスタ越しの呼び出し、ジャンプ表 | 15 | 16 | 86 |
| 読み出したポインタの残り（`MEM:loaded-ptr-*` 全部） | 9 | 13 | 116 |
| CSR、そのループ、`fence` と SYSTEM の残り（U18 の行） | 8 | 10 | 21 |
| 出所不明のポインタの推論 | 7 | 10 | 40 |
| `mcycle` の待ち（`mcycle` を読み出しの表に入れ、カウンタの測度を示す） | 6 | 0 | 1 |
| フィールドを持つ関数の呼び出し（`MEM:loaded-ptr-call`） | 4 | 6 | 65 |
| 停止でない終わらない callee | 4 | 7 | 26 |
| `LOOP:poll` | 4 | 5 | 8 |
| 大域のフィールド（(d)）、呼び出しが返したポインタ | 3、3 | 5、12 | 48、47 |
| 大域の残り、変わるフィールド（(a2)）、`fence`・`ecall`・`wfi`・`ebreak`・`mret`、`LOOP:poll-loaded` | 2 ずつ | 2 ずつ | 12、6、5、4 |
| スタックの番地を渡す、表の外の CSR | 0、0 | 19、8 | 132、18 |

U19 の後（243 から）と比べると、停止と一緒に止めていた阻害要因の増分が大きくなった（測定）。

- 周辺レジスタは 10 から 16。増えたのは `esp_crosscore_int_send`、`esp_crosscore_int_send_yield`、`mmu_hal_paddr_to_vaddr`、`mmu_hal_unmap_region`、`mmu_hal_vaddr_to_paddr`、`regi2c_enable_block` である（`ioDeny` へのストアと停止の呼び出しを持っていた）。
- フィールドを持つ関数の呼び出しは 0 から 4（`pmu_hp_system_init`、`pmu_lp_system_init`、`spi_flash_hal_configure_host_io_mode`、`spi_flash_hal_gpspi_configure_host_io_mode`）、読み出したポインタの残りは 5 から 9（同じ 4 つ）。
- `LOOP:poll` は 2 から 4（`rtc_clk_cpu_freq_set_xtal`、`rtc_clk_cpu_set_to_default_config`）。
- callee に能力を渡す規則は 12 から 13（`PAU_instance`）、スタックの番地も含めると 17 から 20（さらに `esp_mmu_map_init`、`esp_timer_impl_early_init`）。出所不明のポインタは 6 から 7（`regdma_link_get_instance`）。
- ROM の callee だけが止める関数は 36 から 42 になった。加わった 6 は `esp_clk_apb_freq`、`rtc_clk_apb_freq_get`、`rtc_clk_cpu_freq_get_config`（ROM の `ets_printf`、`CALL:reg`）、`esp_int_wdt_init`、`register_heap`、`s_do_cache_invalidate` である。

`--rom` なし（260 から）では、ROM の callee の契約が 52（U19 の後は 46）で最も大きく、周辺レジスタ 16、レジスタ越しの呼び出し 15、callee に能力を渡す 6（スタックの番地も含めて 8）、停止でない終わらない callee 4 と続く。

### 貪欲な順序（U20 の後、`--rom`）

| 足すもの | 増える数 | 累計 |
| --- | --- | --- |
| 周辺レジスタ（全部） | 16 | 286 |
| レジスタ越しの呼び出し、ジャンプ表 | 15 | 301 |
| callee に能力を渡す | 26 | 327 |
| 出所不明のポインタの推論 | 21 | 348 |
| フィールドを持つ関数の呼び出し（`MEM:loaded-ptr-call`） | 15 | 363 |
| スタックの番地を渡す | 47 | 410 |
| 大域のフィールド（(d)） | 13 | 423 |
| 呼び出しが返したポインタ | 11 | 434 |
| 停止でない終わらない callee | 15 | 449 |
| 大域の残り | 8 | 457 |
| 根が引数でない読み出したポインタ | 7 | 464 |
| 変わるフィールド（(a2)） | 11 | 475 |
| `fence`、`ecall`、`wfi`、`ebreak`、`mret` | 3 | 478 |
| 表の外の CSR | 3 | 481 |
| sp の可変な更新 | 2 | 483 |

累計は U19 の後と同じ 483 である。U19 の後の先頭の「生きた経路の終わらない callee」+31 のうち 27 が受理済みになり、残りの `CALL:noreturn` は、ほかの規則を足した後の 9 番目に +15 で入る。`--rom` なしの貪欲な順序は、ROM の callee の契約 +52（312）、レジスタ越しの呼び出し +26、周辺レジスタ +19、callee に能力を渡す +15 と続き、累計 569 で止まる。

## U21 の後

2026-12-08。U21a〜c（周辺レジスタの残り、[`u21-periph-rest-design.md`](u21-periph-rest-design.md)）で `ioDeny` の 5 語を開けたので、模型の表の要素数の確認を 29 にし、自己検査の表に証明した 7 関数を足した（U21a〜c のコミット）。U21d では模型の 2 つの欠陥を直した（設計の質問 6 の (a)、`scripts(rv32/U21d)` の 2 コミット）。検査器と Lean は変えていない。

- 修正 1（`LOOP:poll`）：分岐で比べる相手が分岐の点で定数なら、同じ周回での読み出しを求めない。前の `polled()` はループの本体の中だけで定義を探したので、ループの頭より前の `li a3, 1` と比べる待ち（`spi_flash_encryption_hal_done`）を見落とした。
- 修正 2（`LOOP:kept`、新しい阻害要因）：ループが保存レジスタ（s0〜s11）を進め、ループの頭での値を、ループを出る分岐で比べるか、ロードとストアの基底に使う関数。「進める」は、本体の中のそのレジスタへの書き込みがすべて自分に足すもの（`addi s0, s0, 1`、`add s3, s3, a5`）であることをいう。本体は検査器の `infer.rs` の `writes` と同じ自然なループ（頭から最後の後ろ向きの辺までの点のうち、頭への後ろ向きの辺に届くもの）である。`inv` は保存レジスタに型を書かせず、ループが書くレジスタは頭で任意の語になる。前の模型は、ループの頭で数の値を `TY`（注釈で型を書けるループの数）としたので、保存レジスタの数にも型を書けると数えていた。自分に足す以外の書き込みを受ける保存レジスタ（`srli s2, s2, 4` で送るもの、周回ごとに `li s0, 0x68` で置き直すもの）は数えない。線形の測度や範囲の上限が型を要るのは、足して進めるレジスタだからである。これは発見的な規則で、ほかのレジスタが測度を担うループの出口で進めるレジスタを比べる関数を多めに数え、頭での値が測度に要る送りのレジスタを数え落とす。`__dtox_engine` の `s2` は送りで周回をまたいで運ばれるが、`inv` を 1 つにした `.ann` の拒否（`[edge]`、`[store]`、`[rank]`）のどれも `s2` に関わらなかった（測定）。

| 項目 | U21 の前（U20d の模型） | U21a〜c の後 | 修正 1 の後 | 修正 2 の後 |
| --- | --- | --- | --- | --- |
| 受理されうる関数（`--rom` なし） | 260 | 267 | 267 | 267 |
| 受理されうる関数（`--rom`） | 270 | 277 | 277 | 277 |
| `--assume` の callee も許したとき（`--rom` なし、`--rom`） | 260、270 | 267、277 | 267、277 | 267、277 |
| ROM の関数のうち候補 | 312 | 314 | 313 | 313 |
| `LOOP:poll` を持つファームウェアの関数 | 8 | 8 | 9 | 9 |
| `LOOP:kept` を持つ関数（ファームウェア、ROM） | | | | 55、100 |
| 自己検査 | 通る | 通る | 通る | 通る（`--rom` の有無とも） |

**U21a〜c で増えた 7 関数（測定）。** U21a の前の模型（`626ee1a3` の親の `coverage.py` と `Step.lean`）と U21c の後の模型の `--json` を比べると、増えたのは `esp_cache_err_clear_active_err`、`panic_clear_active_interrupts`、`spi_flash_encryption_hal_enable`、`spi_flash_encryption_hal_destroy`、`spi_flash_encryption_hal_enable_pseudo_rounds`（U21b）、`esp_crosscore_int_send`、`esp_crosscore_int_send_yield`（U21c）で、U21b と U21c で証明した集合と同じである。減った関数はない（`--rom` の有無とも）。ROM の候補の +2 は ROM の `spi_flash_encryption_hal_enable` と `spi_flash_encryption_hal_destroy` である（表の項 `__call_*` も同じく増えた）。

**修正で候補は変わらなかった（測定）。** 修正 1 で `LOOP:poll` が付いたのは、ファームウェアの `spi_flash_encryption_hal_done`、ROM の `spi_flash_encryption_hal_done`、`phy_pwdet_wait_idle`、`phy_pwdet_tone_start`、`jd_decomp` である。このうち候補だったのは ROM の `phy_pwdet_wait_idle`（`li a4, 7` と比べて `0x600A080C` のビット 14〜16 を待つ）だけで、ROM の候補が 314 から 313 に減った（表の項 `__call_phy_pwdet_wait_idle` も減った）。修正 2 で `LOOP:kept` が付いた 55 関数は、すべてほかの阻害要因も持っていた。

### 検査器での確かめ（`safe check`）

作業用の `.ann` で次を走らせた（2026-12-08。`target/release/nocompiler` は、それより新しいソースの変更がない U21c の後のビルド）。`.ann` はコミットしていない。`safe prove` は走らせていない。

| 関数 | 模型 | 検査器 |
| --- | --- | --- |
| `spi_flash_encryption_hal_done`（ファームウェア） | `LOOP:poll`（修正 1）、`PERIPH:store-deny` | 2 つのループの頭に `inv [i] where 0 ≤ i decreases i` を書いた `.ann` で、`+0xe` と `+0x30` が `[rank]`（測度が下がらない）、`+0x22` の XTS_RELEASE へのストアが `[store]` |
| `phy_pwdet_wait_idle`（ROM、`--rom`） | `LOOP:poll`（修正 1） | 同じ形の `.ann` で `+0xe` が `[rank]` |
| `mmu_hal_paddr_to_vaddr` | `LOOP:kept`（修正 2）、`PERIPH:store-deny` | フィクスチャの `mmu_hal_pages_to_bytes`、`mmu_ll_check_valid_paddr_region.isra.0` と閉じた集合にし、`+0x64` に `inv [i] ... where 0 ≤ i ∧ i ≤ 511 decreases 512 − i`、`+0x6e` に `join` を書くと、入口の辺と `+0x70` の後ろ向きの辺が `[edge] the target's fact i >= 0 does not follow`（`i` を `s0` に結べない）。`+0x6e` にも `inv` を書くと `[struct] the loops at offsets 0x64 and 0x6e are neither nested nor apart` |
| `esp_mspi_pin_reserve` | `LOOP:kept`（修正 2） | `esp_mspi_get_io` と `__ashldi3`（`--rom`）のフィクスチャの `.ann` と閉じた集合にし、`+0x1a` に `inv [i] a0: int where 0 ≤ i ∧ i ≤ 5 decreases 6 − i` を書くと、入口と `+0x38` の辺が `[edge] ... i >= 0 does not follow`、`+0x1c` の `esp_mspi_get_io` の呼び出しが入口の条件（`0 ≤ x ≤ 5`）を示せず `[call]` |
| `__ultoa_invert` | `LOOP:kept`（修正 2） | U17c の測定（[`u17-rom-design.md`](u17-rom-design.md)）：数字を書く位置 `s3` に型を書けず `[store]` |
| `mmu_hal_vaddr_to_paddr` | `PERIPH:store-deny` だけ（`LOOP:kept` なし） | 下の段落 |

**`mmu_hal_vaddr_to_paddr` の後ろ向きの辺は拒否の理由でない（測定）。** 設計案は、`s0` を書き換えた後に `abort` の呼び出し（`+0x24`）へ戻る辺を `[edge] ... rebind s00` の拒否として挙げた。同じ `.ann` に `+0x24` の `join` を足すと、この拒否は消え、残る拒否は MMU_ITEM_INDEX（`+0x62`、`+0xba`）への 2 つの `[store]` だけだった（`mmu_hal_pages_to_bytes` はフィクスチャ、`mmu_hal_check_valid_ext_vaddr_region` は `out a0: int` の契約を `--assume`）。停止の呼び出しは辺が 1 本でも `join` を書けるので、この辺は `.ann` の書き方の問題で、模型の欠陥ではない。初めに戻り処理への後ろ向きの辺を数える規則を試したが、`__dtox_engine` の `+0x136` から共通の戻り処理（`+0x54`）への辺も同じく `join` で通ったので、規則は入れなかった。

**模型が見ない拒否（測定）。** `__dtox_engine`（`--rom` で候補）は、2 つのループ（`+0x11a` と `+0x130`）が入れ子でも離れてもいないので、`inv` を 2 つ書くと `[struct]` で拒否される。`mmu_hal_paddr_to_vaddr` も同じ形である。模型はループの入れ子を見ないので、`__dtox_engine` を候補に数える。U21d では直していない。

**検査器が受理する関数は減っていない（測定）。** 自己検査で、`proved` の関数（`FIXTURE_PROVED`、`--rom` の `FIXTURE_PROVED_ROM`）、`proved_may_stop` の 25 関数、`ensures false` で `checked` の 4 関数がすべて候補のままである。`tests/rv32/fixtures/` の `.ann` の関数も、ROM の関数（自己検査の ROM の表にある）、`--assume` だけで使う `__umoddi3`、その名前の関数がない `nc_sum_contradiction`、自己検査が拒否を確かめる `rtc_time_us_to_slowclk` を除いて、すべて候補である。自己検査に `spi_flash_encryption_hal_done`、`phy_pwdet_wait_idle`（`--rom`）の `LOOP:poll` と、`mmu_hal_paddr_to_vaddr`、`esp_mspi_pin_reserve`、`__ultoa_invert` の `LOOP:kept` を足した。`--rules lenient`（256）と `--n1-branches eq`（264）は、修正の前後で候補の数も自己検査の 12 の食い違いも変わらない。

### 欠陥がほかの規則の増分をどれだけ多く見せていたか

規則ごとに増える関数の名前を、修正の前、修正 1 の後、修正 2 の後で比べた（`coverage.py` をモジュールとして読み込む作業用のスクリプト、測定）。

| 規則（`--rom`、277 から） | 修正の前 | 修正 1 の後 | 修正 2 の後 | 外れた関数 |
| --- | --- | --- | --- | --- |
| 周辺レジスタ（全部）、`ioDeny` へのストア | 9、9 | 8、8 | 7、7 | `spi_flash_encryption_hal_done`（修正 1）、`mmu_hal_paddr_to_vaddr`（修正 2） |
| レジスタ越しの呼び出し、ジャンプ表 | 15 | 15 | 14 | `esp_vApplicationTickHook` |
| callee に能力を渡す（スタックの番地を渡すことも含めると） | 13（20） | 13（20） | 12（18） | `esp_mspi_pin_reserve`（と `gpspi_flash_ll_get_buffer_data`） |
| 出所不明のポインタの推論 | 7 | 7 | 6 | `__ultoa_invert` |

`--rom` なし（267 から）では、ROM の callee の契約が 52 から 51（`__ultoa_invert`）、レジスタ越しの呼び出しが 15 から 14、周辺レジスタが 9 から 7、スタックの番地を渡すことを含めた callee に能力を渡す規則が 8 から 7（`gpspi_flash_ll_get_buffer_data`）になった。どの規則でも、欠陥による水増しは 1 か 2 だった。貪欲な順序の累計は、`--rom` で 483 から 482、`--rom` なしで 569 から 568 になった。1 減ったのは `spi_flash_encryption_hal_done` で、`LOOP:poll` は貪欲な順序の規則に入れていない。

### 次に 1 つ足すと増える数（U21 の後、`--rom`、277 から）

| 規則 | 増分 | 唯一の阻害要因 | いずれか |
| --- | --- | --- | --- |
| callee に能力を渡す（スタックの番地を渡すことも含めると） | 12（18） | 75（128） | 206（263） |
| レジスタ越しの呼び出し、ジャンプ表 | 14 | 13 | 86 |
| 読み出したポインタの残り（`MEM:loaded-ptr-*` 全部） | 9 | 12 | 116 |
| CSR、そのループ、`fence` と SYSTEM の残り（U18 の行） | 8 | 10 | 21 |
| 周辺レジスタ（全部）、`ioDeny` へのストア | 7、7 | 20、13 | 30、22 |
| 出所不明のポインタの推論 | 6 | 10 | 40 |
| `mcycle` の待ち（`mcycle` を読み出しの表に入れ、カウンタの測度を示す） | 6 | 0 | 1 |
| `LOOP:poll` | 5 | 5 | 9 |
| フィールドを持つ関数の呼び出し（`MEM:loaded-ptr-call`） | 4 | 5 | 65 |
| 停止でない終わらない callee | 4 | 8 | 26 |
| 大域のフィールド（(d)）、呼び出しが返したポインタ | 3、3 | 5、10 | 48、47 |
| 大域の残り、変わるフィールド（(a2)）、`fence`・`ecall`・`wfi`・`ebreak`・`mret`、`LOOP:poll-loaded` | 2 ずつ | 2 ずつ | 12、6、5、4 |
| 保存レジスタを進めるループ（`LOOP:kept`、`inv` に s0〜s11 を書けるようにする） | 0 | 9 | 55 |
| スタックの番地を渡す、表の外の CSR | 0、0 | 18、8 | 132、18 |

U20 の後（270 から）と比べると、周辺レジスタは 16 から 7 になった。U21b と U21c で 7 関数を受理し、模型の欠陥で 2 関数（`spi_flash_encryption_hal_done`、`mmu_hal_paddr_to_vaddr`）が外れた。残る 7 は、U21 で開けないと決めた語に書く関数である。`apm_hal_enable_ctrl_filter_all`（APM の `FUNC_CTRL`）、`regi2c_enable_block`（I2C_ANA_MST の `ANA_CONF1`）、`spi_flash_hal_setup_read_suspend`、`spi_flash_hal_setup_auto_suspend_mode`、`spi_flash_hal_disable_auto_suspend_mode`（MSPI1 のサスペンドの設定）、`mmu_hal_unmap_region`（MMU_ITEM_INDEX と MMU_ITEM_CONTENT）、`mmu_hal_vaddr_to_paddr`（MMU_ITEM_INDEX だけ）の 7 つである。設計の質問 3 で後回しにした MMU_ITEM_INDEX は、上の測定によれば `mmu_hal_vaddr_to_paddr` の 1 関数を増やしうる（設計案は 0 と見積もった）。

`LOOP:kept` だけで増える関数はない。ほかの規則と組むと増える（下の貪欲な順序で 7 番目に +11）。`LOOP:kept` を唯一の阻害要因にする 9 関数（`get_buffer_malloc`、`esp_mspi_pin_reserve`、`select_rtc_slow_clk`、`esp_sleep_config_gpio_isolate`、`esp_sleep_enable_gpio_switch`、`entries_stats`、`__ultoa_invert`、`panic_print_str`、`panic_print_hex`）は、どれも callee が拒否される。

`--rom` なし（267 から）では、ROM の callee の契約が 51 で最も大きく、レジスタ越しの呼び出し 14、読み出したポインタの残り 8、周辺レジスタ 7、スタックの番地を渡すことを含めた callee に能力を渡す規則 7 と続く。

### 貪欲な順序（U21 の後、`--rom`）

| 足すもの | 増える数 | 累計 |
| --- | --- | --- |
| レジスタ越しの呼び出し、ジャンプ表 | 14 | 291 |
| callee に能力を渡す | 24 | 315 |
| フィールドを持つ関数の呼び出し（`MEM:loaded-ptr-call`） | 13 | 328 |
| スタックの番地を渡す | 14 | 342 |
| 出所不明のポインタの推論 | 40 | 382 |
| 周辺レジスタ（全部） | 16 | 398 |
| 保存レジスタを進めるループ（`LOOP:kept`） | 11 | 409 |
| 大域のフィールド（(d)） | 13 | 422 |
| 呼び出しが返したポインタ | 11 | 433 |
| 停止でない終わらない callee | 15 | 448 |
| 大域の残り | 8 | 456 |
| 根が引数でない読み出したポインタ | 7 | 463 |
| 変わるフィールド（(a2)） | 11 | 474 |
| `fence`、`ecall`、`wfi`、`ebreak`、`mret` | 3 | 477 |
| 表の外の CSR | 3 | 480 |
| sp の可変な更新 | 2 | 482 |

`LOOP:kept` で増える 11 は、`__ultoa_invert`、`esp_mspi_pin_reserve`、`esp_vApplicationTickHook`、`gpspi_flash_ll_get_buffer_data`、`mmu_hal_paddr_to_vaddr`、`spi_flash_chip_generic_wait_idle`、`spi_flash_chip_generic_write`、`spi_flash_chip_generic_write_encrypted`、`spi_flash_hal_common_command`、`spi_flash_hal_program_page`、`spi_flash_hal_read` である。`mmu_hal_paddr_to_vaddr` には上の `[struct]` も要る。`--rom` なしの貪欲な順序は、ROM の callee の契約 +51（318）、レジスタ越しの呼び出し +24、callee に能力を渡す +13、フィールドを持つ関数の呼び出し +13、スタックの番地を渡す +38、出所不明のポインタ +14、周辺レジスタ +19、表の外の CSR +16、`LOOP:kept` +12 と続き、累計 568 で止まる。

## U22 の後

2026-12-09。U22a〜c（callee に能力を渡す、[`u22-callee-cap-design.md`](u22-callee-cap-design.md)）に合わせて、模型を 4 か所直した（設計の質問 8 の (a)、`scripts(rv32/U22d)` の 4 コミット）。検査器と Lean は変えていない。直しは下の順に入れ、数はその順に積み上げたものである。

- 修正 1（`CALLEE:cap` を渡すものの種類で分ける）：関数が借りる引数を、自分がロードかストアの基底に使う引数と、callee に渡す引数のうち callee が借りるものの和とする（不動点。ROM の表の項 `__call_X` は実装の借りる引数を借りる）。ストアに使う引数は `rw` とする。呼び出しと末尾呼び出しの点ごとに、callee が借りる引数レジスタの値の種類を見る。自分の引数（U22a）と、引数を根とするフィールドから読んだポインタ（U22b）は阻害要因でない。スタックの番地は修正 2 に回す。それ以外は阻害要因で、大域の番地か gp（`CALLEE:cap-global`、L4）、callee の戻り値（`CALLEE:cap-returned`）、定数の番地から読んだか根が引数でないポインタ（`CALLEE:cap-loaded`）、それ以外の語（`CALLEE:cap-unknown`）に分ける。フィールドを持つ引数を通してストアする callee は、何を渡しても貸せない（`lendCap` は `rw` の範囲にフィールドを許さない）ので `CALLEE:cap-rw-fields` とする。前の模型は、callee 自身が引数を基底に使えば、渡すものによらず `CALLEE:cap` とし、callee の callee を見なかった。
- 修正 2（`FRAME:addr-escape` の条件）：スタックの番地を、それを借りる callee に渡すときだけ見る。阻害要因になるのは、末尾呼び出し、添字つきの番地（`SPX`）、呼び出しの点の sp から入口の sp までのフレームの外、callee（かその callee）が借りたポインタを自分のスタックの外に書く関数のとき（`Fn::keeps_borrow` の模型、LEND-1）である。それ以外は L3（U22c）で貸せる。スタックの番地をメモリに書くことは阻害要因から外した（ストアは番地を確かめ、書く語の型を見ない。設計の「現状」の記述で、検査器では確かめていない。`proved` の関数にスタックの番地を書くものはない）。能力のない callee にスタックの番地を渡すことは、設計の要点 4 で検査器が受理すると測った。模型に見えない callee（レジスタ越し、`--rom` なしの ROM）に渡すものは阻害要因のままにした。
- 修正 3（`MEM:loaded-ptr-call` をなくす）：U22b が検査器から `fieldless`（U18a、フィールドを持つ関数は呼び出しをしない）を消したので、模型からも消した。設計は停止の呼び出しだけを外す案だったが、設計の後に U22b が規則ごと消したので、模型も規則ごと外した。残る条件（`rw` で貸す範囲がフィールドの語と交わらない、`missesFields`）は模型に見えない。
- 修正 4（`JOIN:kept`、新しい阻害要因）：前向きの合流点に入る辺が保存レジスタ（s0〜s11）に違う型を与え、その後で関数がそのレジスタ、またはそこから算術で作った語に型を要るとき（基底に使う、呼び出しか外への飛び越しの引数レジスタに置く）。合流点ではそのレジスタは任意の語になり、`join` は保存レジスタに型を書けない（`infer.rs`）。設計の質問 9 の (a) のとおり検査器は変えず、模型に記録しただけである。ストアの値、分岐、戻り値に使うだけなら型は要らないので数えない。型のない語の辺が混じる合流点も、合流の前から型がないので数えない。発見的な規則で、callee がその引数を読まない場合も数える。

| 項目 | U22 の前（U21d の模型） | 修正 1 の後 | 修正 2 の後 | 修正 3 の後 | 修正 4 の後 |
| --- | --- | --- | --- | --- | --- |
| 受理されうる関数（`--rom`） | 277 | 283 | 286 | 290 | 288 |
| 受理されうる関数（`--rom` なし） | 267 | 269 | 269 | 273 | 273 |
| `--assume` の callee も許したとき（`--rom`、`--rom` なし） | 277、267 | 283、269 | 286、269 | 290、273 | 288、273 |
| ROM の関数のうち候補 | 313 | 315 | 316 | 318 | 318 |
| `CALLEE:cap*` を持つファームウェアの関数（`--rom`） | 206 | 175 | 175 | 175 | 175 |
| `FRAME:addr-escape` を持つファームウェアの関数（`--rom`） | 132 | 132 | 71 | 71 | 71 |
| `MEM:loaded-ptr-call`、`JOIN:kept` を持つ関数（`--rom`） | 65、— | 65、— | 65、— | 0、— | 0、8 |
| 自己検査 | 通る | 通る | 通る | 通る | 通る（`--rom` の有無とも） |

修正 1 の後の `CALLEE:cap-*` の内訳（ファームウェアの関数、重なりあり）は、`global` 114、`loaded` 42、`unknown` 37、`returned` 22、`rw-fields` 19 である。修正 2 で、スタックの番地をメモリに書くことを外しただけの効果は 75 から 71 で、候補は変わらなかった（作業用にその行だけ戻して数えた、測定）。残る 71 の理由（関数ごとの最初の 3 件）は、callee が借りたポインタを書く 35、模型に見えない callee に渡す 40（重なりあり）、フレームの外 1 である。callee が借りたポインタを書く理由の大部分は `xTaskRemoveFromEventList`（リストの項目の番地を書く）を経由したもので、キューの関数を通して広く伝わる。

`--rules lenient`（260）と `--n1-branches eq`（271）は、修正 4 の前後で候補の数も自己検査の食い違い（12 と 11）も変わらない。

### 増えた関数と、検査器での確かめ

U22 の前の模型と修正 4 の後の模型の `--json` を比べた（測定）。`--rom` で増えたのは 12、減ったのは 1（277 から 288）。`--rom` なしでは 6 増え、減ったものはない（267 から 273）。

| 関数 | 修正 | 結果 |
| --- | --- | --- |
| `systimer_hal_init` | 1 | `proved`（U22a。ROM の `systimer_hal_init` と表の項と） |
| `esp_task_wdt_impl_timer_feed`、`esp_task_wdt_impl_timer_restart`、`esp_task_wdt_impl_timeout_triggered` | 1 | `proved`（U22b。ROM の `wdt_hal_*` と表の項と） |
| `modem_clock_modem_adc_common_fe_configure`、`modem_clock_modem_private_fe_configure` | 1 | `proved`（U22b。`--rom` なしでも増える） |
| `esp_panic_handler_disable_timg_wdts` | 2 | `proved`（U22c） |
| `__esp_sys_init_fn_init_disable_rtc_wdt` | 2 | 検査器は拒否する。フレームの `{inst, &LP_WDT}` を貸した ROM の `wdt_hal_write_protect_disable` が LP_WDT（`ioDeny`）にストアする（U22b の `a_call_lends_word_fields` で測定した `[store]`） |
| `pmu_lp_system_init` | 3 | 作業用の `.ann` で `checked`（2026-12-09、測定。`borrow c ↦ bytes[4] ro {0: int(h)}`、`borrow h ↦ bytes[4] ro {0: int(0x600B0000)}`、引数の構造体のフィールド 2 つとその先の 12 バイトずつ、`0 ≤ m ≤ 1`、`join` 2 つ）。`safe prove --timeout 600` は時間切れ（`NOT PROVED (timeout)`、途中で見た Lean の常駐は 0.4GB 前後。U22b の TIMG の集合の時間切れと似ているが、原因は調べていない） |
| `pmu_hp_system_init` | 3 | 同じ形の `.ann`（フィールド 5 つ、`0 ≤ m ≤ 2`）で `checked`（20375 問い合わせ、測定）。744 バイトと大きいので `safe prove` は走らせていない |
| `spi_flash_hal_configure_host_io_mode` | 3 | 検査器は拒否する。文脈の `+4` のフィールド（MSPI1）を通したストアが `[store]`（`+0x3e`、MSPI1 は `ioDeny`、測定） |
| `spi_flash_hal_gpspi_configure_host_io_mode` | 3 | 検査器は拒否する。同じく SPI2 へのストアが `[store]`（`+0x1e`、測定） |
| `mulShiftAll64`（修正 2 で増え、修正 4 で減った） | 2、4 | 検査器は拒否する。`__umul128`、`__shiftright128`、ROM の `__lshrdi3`、`__ashldi3` と閉じた集合にし、`join` を 19 個書いた `.ann` で、`+0x14e` の `__shiftright128` の呼び出しが `[call] a0 carries the callee's parameter `a` and has no type here`（`+0x124` の合流点で s4 が `sh` か 0、測定）。修正 4 の `JOIN:kept` はこの点を指す |
| `__dtox_engine`（減った） | 4 | U21d の測定では、入れ子でも離れてもいない 2 つのループで `[struct]` になる模型だけの候補だった。修正 4 は、`+0x7c` の合流点で s2 の型が辺ごとに違い、それが `+0xec` の呼び出しの引数レジスタに届くことで外した。この拒否は検査器で確かめていない |

設計の見込み（277 から 284）との違いは、PMU の 2 関数が受理されること（+2）、模型だけの候補が 3 つ増えたこと（+3）、`__dtox_engine` が外れたこと（−1）、設計が貸す規則で受理できるとした 7 関数がすべて候補になったこと（設計どおり）で説明できる。`--rom` なしの 267 から 273 のうち、設計の見込み（+2、modem の 2 つ）を超える 4 は修正 3 の 4 関数である。

`__retarget_lock_close` は、U21 まで `FRAME:addr-escape` を持つ例として自己検査に入れていた。フレームの語（`sw a0, 12(sp)`、`addi a0, sp, 12`）を `_lock_close` に貸し、`_lock_close` はそこに 0 を書くだけでポインタを書かないので、修正 2 の後は L3 で貸せる。`_lock_close` が `vQueueDelete` を通して拒否されるので、自己検査の期待は `CALLEE:blocked` に替えた。この呼び出しを検査器で確かめる閉じた集合は作れない（模型）。

自己検査に次を足した。`proved` の表に U22a〜c の集合（`modem_clock_modem_*_fe_configure`、`--rom` で `systimer_hal_init`、`rom:systimer_hal_init`、`__call_systimer_hal_init`、`esp_task_wdt_impl_*`、ROM の `wdt_hal_*` の 6 つ、`esp_panic_handler_disable_timg_wdts`）。`rom:NAME` は ROM の関数を引く（U22a の `--function rom:NAME` と同じ）。模型だけの候補に SPI の 2 関数と、`--rom` だけの表（`FIXTURE_MODEL_ONLY_ROM`）に `__esp_sys_init_fn_init_disable_rtc_wdt`。拒否の表に `mulShiftAll64` の `JOIN:kept`。`--json` は阻害要因ごとの理由（最初の 3 件）も出す。

### 停止の経路（n4）

U22 の後も届かない（模型）。ファームウェアの `abort` は `LOOP:kept`、`esp_system_abort` への `CALL:noreturn`、ROM の `strcat` に `CALLEE:cap-loaded`（`a1` は読んだポインタ）を持つ。`__assert_func` は `FRAME:inconsistent`（揃っていないスタックのアクセス）、`esp_system_abort` への `CALL:noreturn`、`memcpy` に `CALLEE:cap-global`（`a1` は文字列の定数）を持つ。`esp_system_abort` は `panic_abort` への `CALL:noreturn`、`panic_abort` は `PROFILE:illegal`（`unimp`）である。設計の要点 7 と同じで、スタックを貸す規則（L3）では足りない。

### 次に 1 つ足すと増える数（U22 の後、`--rom`、288 から）

| 規則 | 増分 | 唯一の阻害要因 | いずれか |
| --- | --- | --- | --- |
| レジスタ越しの呼び出し、ジャンプ表 | 26 | 24 | 86 |
| callee に貸す規則の残り（`CALLEE:cap-*` 全部。スタックの番地も含めると） | 9（9） | 70（98） | 175（226） |
| CSR、そのループ、`fence` と SYSTEM の残り（U18 の行） | 9 | 12 | 21 |
| 出所不明のポインタの推論 | 8 | 11 | 40 |
| 周辺レジスタ（全部）、`ioDeny` へのストア | 8、8 | 14、14 | 30、22 |
| 大域を callee に貸す（L4、`CALLEE:cap-global`） | 7 | 41 | 114 |
| 読み出したポインタの残り（`MEM:loaded-ptr-*` 全部） | 6 | 8 | 61 |
| `mcycle` の待ち | 6 | 1 | 1 |
| `LOOP:poll` | 5 | 5 | 9 |
| 大域のフィールド（(d)）、停止でない終わらない callee、大域の残り | 4 ずつ | 5、10、3 | 48、26、12 |
| 呼び出しが返したポインタ | 3 | 11 | 47 |
| 保存レジスタ（`inv` と `join`。`JOIN:kept` だけでは） | 2（2） | 8（2） | 58（8） |
| 読んだポインタを callee に貸す（`CALLEE:cap-loaded`） | 2 | 5 | 42 |
| スタックの番地の残り（`FRAME:addr-escape`）、`LOOP:kept` だけ | 0、0 | 21、6 | 71、55 |
| 出所不明の語、戻り値、フィールドを持つ `rw` の範囲を callee に貸す | 0 ずつ | 8、2、5 | 37、22、19 |

U21 の後と比べると、callee に能力を渡す規則は 12（18）から 9（9）になった。U22 で 7 関数を受理し、残る `CALLEE:cap-*` は U22 で決めなかった貸し方（大域、読んだポインタ、戻り値、出所不明の語）である。最も大きいのはレジスタ越しの呼び出しで、修正 1 で 14 から 17、修正 3 で 26 になった。レジスタ越しの呼び出しだけを阻害要因に持つ 24 関数のうち 9 は、修正 3 の前は `MEM:loaded-ptr-call` も持っていた（`spi_flash_hal_erase_chip`、`spi_flash_hal_resume` など、フィールドを持ち文脈の関数ポインタを呼ぶ関数。測定）。

`--rom` なし（273 から）では、ROM の callee の契約が 50 で最も大きく、レジスタ越しの呼び出し 26、周辺レジスタ 8、callee に貸す規則の残り 5 と続く。

### 貪欲な順序（U22 の後、`--rom`）

| 足すもの | 増える数 | 累計 |
| --- | --- | --- |
| レジスタ越しの呼び出し、ジャンプ表 | 26 | 314 |
| 大域を callee に貸す（L4） | 16 | 330 |
| 出所不明のポインタの推論 | 15 | 345 |
| スタックの番地の残り | 32 | 377 |
| 周辺レジスタ（全部） | 16 | 393 |
| 大域のフィールド（(d)） | 9 | 402 |
| 大域の残り | 6 | 408 |
| 保存レジスタを進めるループ（`LOOP:kept`） | 6 | 414 |
| 停止でない終わらない callee | 6 | 420 |
| 読んだポインタを callee に貸す | 7 | 427 |
| 呼び出しが返したポインタ | 12 | 439 |
| 出所不明の語を callee に貸す | 11 | 450 |
| 根が引数でない読み出したポインタ | 7 | 457 |
| 変わるフィールド（(a2)） | 4 | 461 |
| フィールドを持つ `rw` の範囲を callee に貸す | 7 | 468 |
| 合流点の保存レジスタ（`JOIN:kept`） | 4 | 472 |
| `fence`、`ecall`、`wfi`、`ebreak`、`mret` | 3 | 475 |
| 表の外の CSR | 3 | 478 |
| 戻り値を callee に貸す | 2 | 480 |
| sp の可変な更新 | 2 | 482 |

累計は U21 の後と同じ 482（57%）である。U22 で受理した関数と模型の直しで族の分け方は変わったが、既知の規則をすべて足したときに届く関数の集合の大きさは変わらなかった。`--rom` なしの累計も 568 のままである（ROM の callee の契約 +50 から始まる）。

### 既知の規則の族の外で止まる関数（`--rom`、369）

模型は 369 関数のすべてに理由を名指せる。どれも、貪欲な順序の規則（`GREEDY` の族）をすべて取り除いても候補にならず、その族の外の阻害要因（自分のものか、callee の連鎖の先のもの）で止まる。AGENTS.md の「模型が分類していない理由で止まっている」は、今の模型には当たらない。ファームウェアの 851 関数（別名を除いた入口の番地）のうち 369 で、`--rom` なしでは 283 である。一覧は `scripts/rv32/coverage.py` をモジュールとして読み込む作業用のスクリプトで出した（関数、番地、大きさ、残る最初の阻害要因。コミットしていない）。

| 理由 | 関数 |
| --- | --- |
| 自分の阻害要因はすべて既知の規則で、callee の連鎖が止まる（`CALLEE:blocked`） | 323 |
| リストをたどるループ（`LOOP:list`） | 17 |
| 定数の番地の語を待つループ（`LOOP:poll`）、読んだポインタを通して待つループ（`LOOP:poll-loaded`） | 9、4 |
| 選べないシンボル（大きさ 0 が 3、名前の重複が 2） | 5 |
| 復号できない語（`PROFILE:illegal`。`panic_abort` などの `unimp`） | 3 |
| シンボルの外への分岐、gp を書く、再帰、行き先の分からない呼び出し | 2 ずつ |

323 の `CALLEE:blocked` は呼び出しの循環ではなく（根のない関数は 0）、callee をたどると自分の阻害要因が既知の規則の外にある関数に着く。着く先の理由で数えると（1 関数が複数に着く）、`LOOP:list` が 211、`LOOP:poll` が 184、ROM の `RULE:jal-link`（`jal t0` で呼ぶ ROM のレジスタ退避の共通処理）が 105、`LOOP:counter`（ROM の `ets_delay_us`）が 27、再帰が 8 である。86 関数は ROM の関数だけで止まる。多くの関数が着く先は次のとおりである（着く関数の数）。

- `heap_caps_aligned_alloc_base`（164、`LOOP:list` ほか）、`vListInsert`（142、`LOOP:list`）、`heap_caps_free`（41）、`esp_log_linked_list_get_level`（60）：リストをたどるループ。
- `vPortYield`（153、`LOOP:poll`）：割り込みが効くまで待つループ。
- ROM の `ets_vprintf`（45）、`esprv_intc_int_enable` と `esprv_intc_int_disable`（21 ずつ）、`Cache_Freeze_Enable` と `Cache_Freeze_Disable`（15 ずつ）：`RULE:jal-link`。
- ROM の `ets_delay_us`（27）：`mcycle` の待ち。

したがって、分類していない 369 の大部分は、少数の共通の callee（リスト、`vPortYield` の待ち、ROM のレジスタ退避の共通処理、`ets_delay_us`）で止まっている。`RULE:jal-link` と `LOOP:list`、`LOOP:poll` は模型が理由を名指せる阻害要因だが、貪欲な順序の族に入れていない（規則として扱う方法を決めていない）。次の段階でこの 369 を分類するときは、関数ごとより先に、これらの着く先を 1 つずつ分類すると数が大きく動く。貪欲な順序の族に加えて `LOOP:list` を取り除くと 493、`LOOP:poll` と `LOOP:poll-loaded` も取り除くと 536、`LOOP:counter` と `RULE:jal-link` も取り除くと 649 になる（模型、上限）。

ループの族を部分正当性の結果で扱う設計案は [`u23-may-loop-design.md`](u23-may-loop-design.md) にある（実装の後の数は「U23 の後」）。今の状態から 4 つのループの族を取り除くと 288 から 295、`mcycle` の読み出しも許すと 302 になり、増える関数はすべて部分正当性の結果になる（模型）。

## U23 の後

2026-12-09。U23a〜c（終わらないかもしれない関数の結果、[`u23-may-loop-design.md`](u23-may-loop-design.md)）に合わせて、模型を 3 か所直した（設計の U23d、`scripts(rv32/U23d)` の 3 コミット）。検査器と Lean は変えていない。数は下の順に積み上げたものである。

- 修正 1（ループの印と `partial` の広がり）：`LOOP:poll`、`LOOP:poll-loaded`、`LOOP:list`、`LOOP:counter` を阻害要因から外し、ループの頭の番地ごとの印（`Unit.own_loops`）にした。`partial` の関数は `decreases` のない `inv` でこれらのループを持てる（U23b）。`LOOP:counter` の `mcycle` の待ちは、U23c で `mcycle` が `csrRead` に入ったので印だけが残っていた。印を持つ関数と、`partial` の callee（末尾呼び出しを含む）を持つ関数を `partial`（`proved_may_loop`）とし、U20 の停止の列と同じく不動点で呼び出し元へ広げる。callee へは広げない。`proved_may_stop` の数は `partial` でない関数だけを数える（状態の優先順位は `proved_may_loop` が先）。順位の表から 4 つのループの行と「`mcycle` の待ち」の行を除き、`RULE:jal-link` の行を足した（貪欲な順序の族には入れない。設計の質問 9）。
- 修正 2（`partial` の署名の `--assume` の発見法）：仮定する callee の署名が `partial` なら、発見法はループの中の定数の番地のロードと CSR の読み出しを拒否しない（U23c、`screen_partial`）。ほかの項目（到達可能な各命令から `ret` に着くことなど）はそのまま求め、その callee の呼び出し元は `partial` になる。
- 修正 3（(v1) の発見法）：`partial` の関数は、生きた各点から `ret`、末尾呼び出し、停止のどれかに着けることを求められる（U23b の `exits_ok`、`ensures false` の署名は除く）。模型は着けない最初の点（`no_exit`）を記録し、`partial` の候補のうちそれを持つものを並べる。

| 項目 | U23 の前（U22d の模型） | 修正 1 の後 | 修正 2 の後 | 修正 3 の後 |
| --- | --- | --- | --- | --- |
| 受理されうる関数（`--rom`） | 288 | 302 | 302 | 302 |
| 受理されうる関数（`--rom` なし） | 273 | 276 | 276 | 276 |
| そのうち `partial`（`--rom`、`--rom` なし） | — | 14、3 | 14、3 | 14、3 |
| `--assume` の callee も許したとき（`--rom`、`--rom` なし） | 288、273 | 302、276 | 302、276 | 302、276 |
| そのうち `partial` の仮定の callee を通して `partial` | — | — | 0、0 | 0、0 |
| ROM の関数のうち候補 | 318 | 325 | 325 | 325 |
| `partial` の候補で (v1) に当たるもの | — | — | — | 0 |
| 自己検査 | 通る | 通る | 通る | 通る（`--rom` の有無とも） |

`--rules lenient` は 275 から 288（`--rom`）、260 から 262（`--rom` なし）、`--n1-branches eq` は 286 から 300、271 から 274 になった。自己検査の食い違いは、`--rules lenient` で 12 から 13（`vPortYield` が、前から食い違う `esp_crosscore_int_send_yield` を通して候補にならない）、`--n1-branches eq` で 11 と 12 のまま。

修正 2 で増える関数はない。`partial` の発見法だけを通す単位（`--rom` で 25）は、すでに候補か、発見法が拒否するメモリ（読み出したポインタなど、`nonstack`）に触れる。修正 3 の `no_exit` は、ファームウェアの 47 関数に見つかる（うち 17 は戻らない関数）が、候補は 1 つもない。

`partial` の印を `LOOP:kept` にも広げる案（保存レジスタの数を出口の分岐で比べるだけのループを印にし、基底に使うものだけを阻害要因に残す。設計の質問 4 の (s1)）も数えた。候補は増えず（302 のまま）、貪欲な順序の上限も 557 のままで、`LOOP:kept` を持つ関数が 55 から 22 になるだけだった。U21d で測った 2 つの例は、どちらも測度のほかの理由で拒否される（`mmu_hal_paddr_to_vaddr` は入れ子でも離れてもいない 2 つのループの頭で `[struct]` か `[rank]`、`esp_mspi_pin_reserve` は数を callee の入口の条件 `0 ≤ x ≤ 5` に渡すので `[call]`）。印にしてよいことを検査器で確かめられないので、入れていない（`mmu_hal_paddr_to_vaddr` は、`partial` の `.ann` で `safe check` して確かめた。測定）。

### 増えた関数と、検査器での確かめ

U22d の模型と修正 1 の後の `--json` を比べた（測定）。`--rom` で増えたのは 14、減ったものはない。`--rom` なしでは 3 増え、減ったものはない。今まで total だった 288（273）のうち `partial` になった関数はない（設計の要点 5）。

| 関数 | 印（ループの頭）、`partial` の callee | 結果 |
| --- | --- | --- |
| `spi_flash_hal_poll_cmd_done`、`spi_flash_hal_gpspi_poll_cmd_done` | `LOOP:poll-loaded`（`0x408024d4`、`0x40801fa2`） | `proved_may_loop`（U23b。`--rom` なしでも増える） |
| `vPortYield` | `LOOP:poll`（`0x4080482e`） | `proved_may_loop`（U23b、7 関数の閉じた集合。`--rom` なしでも増える） |
| `rtc_clk_cpu_freq_to_xtal`、`rtc_clk_cpu_freq_to_rc_fast` | `LOOP:poll`（`0x40800d56`、`0x40803586`） | `proved_may_loop`（U23b、ROM の `ets_update_cpu_frequency` と） |
| `rtc_dig_clk8m_enable`、`rtc_dig_clk8m_disable`、`rtc_clk_8m_enable`、`rtc_clk_fast_src_set` | `via __call_ets_delay_us` | `proved_may_loop`（U23c、ROM の `ets_delay_us`（`LOOP:counter`、`0x4001bf80`）と表の項と） |
| `rtc_clk_cpu_set_to_default_config` | `via rtc_clk_cpu_freq_to_xtal` | `proved_may_loop`（U23c） |
| `rtc_clk_cpu_freq_set_xtal` | `via rtc_clk_cpu_set_to_default_config` | `proved_may_loop`（U23c） |
| `pvt_func_enable`、`pvt_auto_dbias_init` | `via __call_ets_delay_us` | `checked`。Lean のカーネル検査が 600 秒で終わらない（U23c） |
| `rtc_clk_cpu_freq_to_pll_160_mhz` | `LOOP:poll`（`0x4080363a`）、`via pvt_auto_dbias_init`、`via pvt_func_enable` | `checked`。同じく時間切れ（U23c） |

模型が新しく数え、だれも確かめていない候補はない。14 のうち 11 が `proved_may_loop`、3 が `checked` で時間切れである。設計の見込み（288 から 302、`partial` が 14。`--rom` なしで 273 から 276）と同じである。ROM の関数で増えた 7 は `ets_delay_us`、`ets_efuse_read`、`ets_sha_enable`、`phy_pwdet_wait_idle`、`phy_wait_freq_set_busy`、`uart_hal_init_reset`、`usb_serial_device_rx_one_char_block` である。`ets_delay_us` のほかの 6 も、U23d で `.ann`（`tests/rv32/fixtures/`）を書いて `safe prove --rom` で `proved_may_loop` にした。どれも周辺レジスタのビットを待つ葉で、Lean の検査は 1.7〜8.8 秒だった。自己検査の `FIXTURE_PROVED_LOOP_ROM` に足した。

模型の停止の列は、測った停止の列と同じか、その一部である。`rtc_clk_cpu_freq_to_xtal` と `rtc_clk_fast_src_set` は、引数の分岐の先の `abort` を模型が死んだ点（n1、U11）と見るので停止を持たないが、フィクスチャの `.ann` はその分岐を前提で除かないので `stops abort` になる。自己検査は、ループの頭と `partial` の callee が測ったとおりで、模型の停止が測った停止に含まれることを確かめる。

自己検査に次を足した。`proved_may_loop` の表（`--rom` なしで U23b の 3 関数、`--rom` で U23b の残りと U23c の 9 関数。ループの頭、`partial` の callee、停止）。`checked` で Lean が時間切れになる 3 関数の表（`--rom`）。`partial` の発見法だけを通る ROM の `ets_delay_us`。`FIXTURE_PROVED` と `FIXTURE_PROVED_STOP` の関数が `partial` でないこと。拒否の表は、`spi_flash_hal_poll_cmd_done` などを `proved_may_loop` の表へ移し、`find_desc_for_int.constprop.0` を `MEM:loaded-ptr-global`、`spi_flash_encryption_hal_done` を `PERIPH:store-deny`、`delay_us`（`--rom`）を `SELECT:duplicate-name` に替えた（どれも印になったループのほかに持っていた理由）。`--json` は `partial`、`loops`、`partial_callees`、`no_exit`、`screen_partial` を出す。

### 次に 1 つ足すと増える数（U23 の後、`--rom`、302 から）

| 規則 | 増分 | 唯一の阻害要因 | いずれか |
| --- | --- | --- | --- |
| レジスタ越しの呼び出し、ジャンプ表 | 26 | 25 | 86 |
| 周辺レジスタ（全部）、`ioDeny` へのストア | 13、13 | 16、16 | 30、22 |
| callee に貸す規則の残り（`CALLEE:cap-*` 全部。スタックの番地も含めると） | 9（9） | 70（98） | 175（226） |
| 読み出したポインタの残り（`MEM:loaded-ptr-*` 全部） | 9 | 12 | 61 |
| 出所不明のポインタの推論 | 9 | 11 | 40 |
| 大域を callee に貸す（L4） | 7 | 41 | 114 |
| 大域のフィールド（(d)） | 7 | 8 | 48 |
| 停止でない終わらない callee、大域の残り | 4 ずつ | 10、3 | 26、12 |
| 呼び出しが返したポインタ、CSR と `fence` と SYSTEM の残り | 3 ずつ | 11、12 | 47、21 |
| 保存レジスタ（`inv` と `join`）、読んだポインタを callee に貸す | 2 ずつ | 8、5 | 58、42 |
| ROM のレジスタ退避の共通処理（`RULE:jal-link`） | 0 | 0 | 0（ファームウェア） |

U22 の後と比べると、周辺レジスタが 8 から 13、読み出したポインタの残りが 6 から 9、大域のフィールドが 4 から 7、出所不明のポインタが 8 から 9 になった。増えた分はどれも `partial` の関数で、待つループのほかに周辺レジスタか読み出したポインタを持っていた関数である（周辺レジスタでは `cache_hal_freeze`、`cache_hal_unfreeze`、`esp_cache_freeze_ext_mem_cache`、`esp_cache_unfreeze_ext_mem_cache`、`spi_flash_encryption_hal_done`、大域のフィールドでは `find_desc_for_int.constprop.0`、`find_entry_and_check_all_reset`、`find_entry_from_task_handle_and_check_all_reset`。測定）。`mcycle` の待ちと `LOOP:poll` の行はなくなった。

`--rom` なし（276 から）では、ROM の callee の契約が 56（U22 の後は 50）、レジスタ越しの呼び出し 26、周辺レジスタ 9、読み出したポインタの残り 8 と続く。

### 貪欲な順序（U23 の後、`--rom`）

| 足すもの | 増える数 | 累計 |
| --- | --- | --- |
| レジスタ越しの呼び出し、ジャンプ表 | 26 | 328 |
| 大域を callee に貸す（L4） | 16 | 344 |
| 出所不明のポインタの推論 | 16 | 360 |
| スタックの番地の残り | 32 | 392 |
| 周辺レジスタ（全部） | 22 | 414 |
| 大域のフィールド（(d)） | 14 | 428 |
| 保存レジスタを進めるループ（`LOOP:kept`） | 8 | 436 |
| 出所不明の語を callee に貸す | 14 | 450 |
| 読んだポインタを callee に貸す | 12 | 462 |
| 根が引数でない読み出したポインタ | 11 | 473 |
| 呼び出しが返したポインタ | 11 | 484 |
| 停止でない終わらない callee | 15 | 499 |
| 大域の残り | 9 | 508 |
| 変わるフィールド（(a2)） | 7 | 515 |
| フィールドを持つ `rw` の範囲を callee に貸す | 24 | 539 |
| 戻り値を callee に貸す | 5 | 544 |
| 合流点の保存レジスタ（`JOIN:kept`） | 4 | 548 |
| `fence`、`ecall`、`wfi`、`ebreak`、`mret` | 3 | 551 |
| 表の外の CSR | 4 | 555 |
| sp の可変な更新 | 2 | 557 |

累計は 482 から 557（65%）になった。設計の見込み（482 に 4 つのループの族を足して 557）と同じである。557 のうち `partial` は 75、total（`proved`、`proved_may_stop`）は 482 で、total の数は U22 の後の上限と同じである。`--rom` なしの累計は 568 から 652 で、そのうち `partial` が 84、total が 568 である。

貪欲な順序の族に `RULE:jal-link` を足すと 649（`partial` 121、total 528）、さらに自分を呼ぶ再帰（`CALL:recursive`）も足すと 654 になる（設計の表と同じ）。`RULE:jal-link` 単独では増えない（302 のまま）。

### 既知の規則の族の外で止まる関数（`--rom`、294）

貪欲な順序の族をすべて取り除いても候補にならないファームウェアの関数は 369 から 294 になった（`--rom` なしでは 283 から 199）。数え方は U22 の後と同じで、`scripts/rv32/coverage.py` をモジュールとして読み込む作業用のスクリプトで出した（コミットしていない）。

| 理由 | 関数 |
| --- | --- |
| 自分の阻害要因はすべて既知の規則で、callee の連鎖が止まる（`CALLEE:blocked`） | 278 |
| 選べないシンボル（大きさ 0 が 3、名前の重複が 2） | 5 |
| 復号できない語（`PROFILE:illegal`） | 3 |
| シンボルの外への分岐、gp を書く、再帰、行き先の分からない呼び出し | 2 ずつ |

278 の着く先（1 関数が複数に着く）は、ROM の `RULE:jal-link` が 276、`PROFILE:illegal` が 13、再帰が 8、行き先の分からない呼び出しが 1 である。ループの族はなくなった。多くの関数が着く ROM の関数は、`multi_heap_malloc_impl`（181）、`multi_heap_aligned_alloc_impl_offs`（180）、`multi_heap_free_impl`（57）、`ets_vprintf`（47）、`esprv_intc_int_disable`（42）、`esprv_intc_int_enable`（41）、`Cache_Invalidate_Addr`（15）、`Cache_Enable_Cache`（13）で、どれも `RULE:jal-link` を持つ。

`RULE:jal-link` も取り除いた 649 の外には 202 が残り、そのうち 164 は 14 関数の呼び出しの循環に着く。`esp_log`、`esp_log_impl_lock`、`esp_log_impl_lock_timeout`、`esp_log_is_tag_loggable`、`esp_log_level_get_timeout`、`log_level_get`、`xQueueCreateMutex`、`xQueueGenericCreate`、`pvPortMalloc`、`heap_caps_malloc`、`heap_caps_malloc_base`、`heap_caps_aligned_alloc_base`、`esp_heap_adjust_alignment_to_hw`、`esp_cache_get_alignment` が互いを呼ぶ（ログの錠を作る経路がヒープを呼び、ヒープの失敗の経路がログを呼ぶ）。循環の関数は自分の阻害要因を持たない。検査器は互いを呼ぶ関数の集合を `REJECTED [set]` で拒否し、模型も循環を受理しない（最小不動点）。`--rom` なしの 199 のうち 164 も同じ循環に着く。U22 の後の記述（「根のない関数は 0」）は `--rom` で `RULE:jal-link` を残したときの数で、`RULE:jal-link` を取り除くと循環が次の壁として現れる。残りの 38 は、自分の阻害要因が族の外にある 16 関数（上の表の 2 行目から 4 行目）と、それに着く関数である。着く先は `PROFILE:illegal`（13。そのうち 11 は、`unimp` を持つ `mmu_hal_map_region` を通る）、自分を呼ぶ再帰（8、`regdma_link_recursive_impl` と ROM の `qsort`）、行き先の分からない呼び出し（1）である。

## U24 の後

2026-12-12。U24b（`3b3895a6`）で `scripts/rv32/coverage.py --rom tests/rv32/fixtures/esp32c61_rev100_rom.elf` を再実行した。ファームウェアの異なる入口 851 件のうち、模型の候補は U23 と同じ 302 件だった。[U24](u24-kernel-speed-design.md) は、既に Rust が受理できた関数の Lean による検査を短縮した。

次の 9 集合は Windows 上の `safe prove --mem 16G` で検証した。判定は各行の先頭関数について、対応する `.ann` の入口契約の下で成り立つ。関数数には ROM の関数とジャンプ表の入口も含む。集合間の重複がある。

| 先頭関数 | 集合内の関数数 | 判定 |
| --- | ---: | --- |
| `nc_sum`（比較用） | 1 | `proved` |
| `pvt_func_enable` | 4 | `proved_may_loop` |
| `pvt_auto_dbias_init` | 4 | `proved_may_loop` |
| `rtc_clk_cpu_freq_to_pll_160_mhz` | 10 | `proved_may_loop` |
| `pmu_lp_system_init` | 1 | `proved_may_stop` |
| `pmu_hp_system_init` | 1 | `proved_may_stop` |
| `psa_free_key_slot` | 1 | `proved` |
| `esp_task_wdt_impl_timer_feed`（範囲と整除） | 7 | `proved` |
| `esp_task_wdt_impl_timer_feed`（選言） | 7 | `proved` |

`proved_may_loop` は終了を保証しない。`proved_may_stop` は指定した停止先への到達を許す。PMU の 2 関数と `rtc_clk_cpu_freq_to_pll_160_mhz` の停止先は `abort` と `__assert_func` である。後者の表示は `proved_may_loop` が優先される。いずれの集合も `--assume` は使っていない。

`psa_free_key_slot` の入口は `0 ≤ n ≤ 22` とした。22 は直接 0 を返す。23 以上のエラー経路は対象外である。`pmu_hp_system_init` が借りる `q0`〜`q4` は順に 12、16、4、12、8 バイトで、ELF の `hp_power.6`、`hp_clock.5`、`hp_digital.4`、`hp_analog.3`、`hp_retention.2` の各サイズを 3 モードで割った値に合う。

最後の 2 行は同じ 7 関数に対する別々の契約である。タイマーの基底番地 `d` を、一方は `0x60008000 ≤ d ∧ d ≤ 0x60009000 ∧ 0x1000 ∣ d`、他方は `d = 0x60008000 ∨ d = 0x60009000` と書いた。どちらも TIMG0 と TIMG1 の両方を含む。

### U24c の再実行

リポジトリのルートから実行する。入力は [フィクスチャ](../../tests/rv32/fixtures/) の `esp32c61.elf`、`esp32c61_rev100_rom.elf` と関数ごとの `.ann`。タイマーの 2 組には `.timg1-range.ann` と `.timg1-disj.ann` を使う。`psa_free_key_slot.ann` は U15 の記録と逆アセンブルから再構成した契約である。

```sh
(cd lean && lake build NoCompiler)
export NOCOMPILER_REQUIRE_RV32_ORACLES=1
cargo test --locked --release -p nocompiler-cli --test rv32 safe_prove_proves_firmware_functions -- --exact
cargo test --locked --release -p nocompiler-cli --test rv32 u24 -- --include-ignored --test-threads=1
```

PowerShell では最初の 2 行を `Push-Location lean; lake build NoCompiler; Pop-Location` と `$env:NOCOMPILER_REQUIRE_RV32_ORACLES = '1'` に置き換える。Windows で上の模型も再計測するときは `$env:TMPDIR = $env:TEMP` を設定する。

[CLI テスト](../../crates/nocompiler-cli/tests/rv32.rs) の既存の比較用関数は `nc_sum`。追加の 8 集合はすべて通常の `safe check` で検査する。うち 5 集合は CI の `core` でも `safe prove --mem 4G` を実行する。`pmu_hp_system_init`、`pvt_auto_dbias_init`、`rtc_clk_cpu_freq_to_pll_160_mhz` の 3 集合は上の `--include-ignored` で 16 GiB 上限の証明も実行する。各集合の全関数について判定と公理の一覧を照合する。

### U25 の間接呼び出し

[U25 の計測と実証](u25-indirect-design.md) では `--rom` と `--indirect` を指定すると、模型で 26 入口が増える内訳を再現できる。単一の `target` 指定を実装しただけでこの 26 関数が証明できるわけではない。[C の例](../../examples/rv32/callbacks/README.md) は別の ELF である。既存のファームウェアでは標準ストリームの表にある `lseek` と、その呼び出し先 `_lseek_r`、`__errno` を閉じた集合で証明した。間接呼び出し元の `__bufio_seek` と `__bufio_flush_locked` は未証明である。

### U26〜U36 の実証と再実行

[U26](u26-rom-links.md) で ROM の保存・復元を調べ、[U27](u27-rom-frame.md) で USB の問い合わせから使う
1 組を本体の一部として検査した。[U28](u28-rom-proofs.md) は ROM の文字列・メモリ操作 6 関数、
[U29](u29-firmware-proofs.md) はファームウェアの 7 関数を扱う。

[U31](u31-rom-uart.md) で ROM の 6 関数を追加した。送信と送信待ちは `proved_may_loop`、
残る 4 関数は `proved` である。U30 の 252 集合から 258 集合に増えた。
[U32〜U36](u32-u36-rom.md) で受信・周辺読み出し・送信チャネル切り替えの 12 集合を加えた。
U35 追補で同じ保存・復元を使う `uart_tx_flush` を起点とする 1 集合を加えた。

U30 の [一覧](../../scripts/rv32/sweep.txt) は、各行の先頭の注釈を起点にして
必要な関数を一緒に検査する。2 列目がその起点の期待判定、残りは依存先である。
`rom:` は ROM を明示し、`.rom` は同名のファームウェア関数と区別する注釈、
`.timg*` は契約の別版を表す。`__call_*` は自動追加される ROM の表の項、
`?` は契約を仮定する関数を表す。後者は `rtc_time_us_to_slowclk` の
`__udivdi3` と `__umoddi3` に限る。負例の `nc_sum_contradiction` も起点に含めない。

| 起点の判定 | 集合数 |
| --- | ---: |
| `proved` | 214 |
| `proved_may_stop` | 27 |
| `proved_may_loop` | 29 |
| `proved_assuming` | 1 |

合計 271 は注釈ごとの集合数で、同じ関数の別契約を含む。上の模型が数える入口数と直接比較できない。
停止先とループの両方がある場合は `proved_may_loop` に数えた。

リポジトリ直下で release バイナリを作る。証明にはさらに `lean/` での `lake build NoCompiler` が必要。

```sh
cargo build --locked --release -p nocompiler-cli
python3 scripts/rv32/sweep.py
python3 scripts/rv32/sweep.py --prove --mem 16G --timeout 600
python3 scripts/rv32/sweep.py --prove rom:usb_serial_device_print_is_enabled lseek
```

既定は直列。並列数は `--jobs` で指定し、メモリ上限は 1 証明ごとに適用される。
CI の `core` では全行の `safe check` で集合の構成を照合し、CLI テストで代表例を証明する。
`safe check` は入口契約の充足可能性や期待する証明判定を確認しない。全行をカーネルで再検査するには `--prove` を付ける。判定、公理、仮定した呼び出し先を
JSON 出力で確認し、不一致があると終了コード 1 を返す。出力の先頭に実行ファイルの
SHA-256、証明時には `lean/NoCompiler` 以下の Lean ソースをパス順に連結した SHA-256 も記録する。
ビルド済みのモジュールがソースと一致することは実行前の Lake ビルドで確認する。

## 規則を 1 つ足すと何が増えるか

「増分」は、その族の阻害要因をすべて取り除いたとき（callee も同じ条件で再帰的に）新しく候補になる関数の数。「唯一の阻害要因」は、自分の阻害要因がその族だけの関数の数で、callee が受理されなければ増分にならない。「いずれか」は阻害要因を持つ関数の数（上限）。

### 今の状態から 1 つ

| 規則 | 増分 | 唯一の阻害要因 | いずれか |
| --- | --- | --- | --- |
| 規則表のすべての命令 | 29 | 57 | 551 |
| 終わらない callee（n1） | 9 | 12 | 175 |
| `andi`/`ori`/`xori`/`and`/`or`/`xor` | 8 | 20 | 321 |
| ROM の callee の契約 | 6 | 7 | 163 |
| 読み出したポインタ（フィールド、Q8） | 5 | 5 | 146 |
| 大域の能力（全部） | 3 | 4 | 209 |
| `lui` | 3 | 10 | 436 |
| ELF の関数への末尾呼び出し | 2 | 67 | 181 |
| 出所不明のポインタの推論 | 1 | 1 | 66 |
| 呼び出しが返したポインタ | 1 | 3 | 47 |
| 周辺レジスタの模型 | 0 | 0 | 124 |
| スタックの番地を渡す（`Frame.addr`）、callee に借用を渡す | 0 | 2、5 | 131、207 |
| レジスタ越しの呼び出し、ジャンプ表 | 0 | 0 | 86 |

規則表の穴埋め全体（29）を除くと、1 つの規則で 9 を超えて増えるものはない。増分が小さいのは、規則表の欠けがほとんどの関数に重なっていて（551 関数が `RULE` を持つ）、ほかの壁と一緒に立っているからである。

### 規則表を完全にしたうえで 1 つ（受理されうる 106 から）

| 規則 | 増分 |
| --- | --- |
| 周辺レジスタの模型 | 39 |
| 読み出したポインタ（フィールド、Q8） | 31 |
| 大域の能力（全部。読み取りだけの定数表は 1、SRAM と `gp` は 20） | 22 |
| 終わらない callee（n1） | 18 |
| ROM の callee の契約 | 13 |
| ELF の関数への末尾呼び出し | 6 |
| Zicsr、`fence`、`ecall` | 5 |
| 出所不明のポインタの推論 | 5 |
| レジスタ越しの呼び出し、ジャンプ表 | 1 |
| スタックの番地を渡す、callee に借用を渡す | 0 |

### 貪欲な順序

最も増える規則を選んで足し、その上でまた最も増える規則を選ぶ（累計は上限で、`.ann` と型付けが通るとは限らない）。

| 足すもの | 増える数 | 累計 |
| --- | --- | --- |
| 規則表のすべての命令 | 29 | 106 |
| 周辺レジスタの模型 | 39 | 145 |
| 読み出したポインタ（フィールド、Q8） | 31 | 176 |
| 大域の能力 | 33 | 209 |
| 終わらない callee（n1） | 37 | 246 |
| ROM の callee の契約 | 38 | 284 |
| ELF の関数への末尾呼び出し | 39 | 323 |
| Zicsr、`fence`、`ecall` | 47 | 370 |
| レジスタ越しの呼び出し、ジャンプ表 | 46 | 416 |
| 出所不明のポインタの推論 | 44 | 460 |
| callee に能力を渡す | 45 | 505 |
| スタックの番地を渡す | 114 | 619 |
| 返されたポインタ | 28 | 647 |
| sp の可変な更新 | 6 | 653 |

`callee に能力を渡す`（+45）と `スタックの番地を渡す`（+114）は、単独でも、規則表のあとの 1 つとしても 0 である。ほかの壁がすべて取り除かれたあとの 11 段目と 12 段目で初めて合計 159 関数を動かす。実態は「呼び出しにバッファの借用を貸す」という 1 つの機能で（`calleeSigOk` の能力なし制限の解除と、スタックの範囲を貸す `Frame.addr` に当たる規則）、最も重く、効くのは最後である。

## 所見

1. 次の 1 つは**規則表の穴埋め**である。`lui`、`andi`、`or`、`and`、`sub`、`sltu`、`ori`、`srai` などを `srli` と同じ `Form.any`（結果はオペランドと無関係な新しい変数）で足す。`lui` は `auipc` と同じ定数、`sub` は `add` と同じ線形式を与える形を仮定した（前提を変えて数え直しても 106 の関数の集合は同じだった）。1 つの規則は小さい見込み（Lean の健全性の分岐は読んでいない）。これを済ませないと、ほかのどの規則も効かない。ただし単独の効果は 29 関数（受理されうる 77 が 106）にとどまり、`lui` だけでは 3 である。`andi`/`ori`/`xori`/`and`/`or`/`xor` の組が 8 を担う。
2. そのあとの候補は、増分が同じくらいで、規則の重さが大きく違う。周辺レジスタの模型（+39）は信頼の根拠に新しい種類の仮定を入れる（U9 の (iii)）。読み出したポインタ（+31）は質問 8（語のフィールドの幅）が先で、`Typed` の共有部分に及ぶ。大域の能力（+22〜33）は SRAM の大域と `gp`（85 関数）を含み、書き込み可能な大域は排他性の仮定が要る。終わらない callee（n1、+18〜37。上限で、実際に受理されるのは `.ann` の前提が到達不能を示せる経路だけ）は設計がすでにあり、到達不能な経路を型の事実で受理する規則で、RV32 の `Spec` を変えない。ROM の callee の契約（+13〜38）は、ROM のバイトと大きさがないので契約の仮定だけになる。
3. 末尾呼び出し（181 関数が持つ）は、単独の増分が 2 と小さい。その 181 のうち、唯一の阻害要因が末尾呼び出しなのは 67 ある。そのうち 65 は行き先の関数が受理されない。行き先（延べ）の最初の阻害要因は、さらに末尾呼び出しを重ねるもの（導出の `CALLEE`）18、終わらない callee 12、周辺レジスタ 9、Zicsr 7、ROM への末尾呼び出し 7、SRAM の読み出し 7、ROM の呼び出し 3、`gp` 3、レジスタ越しの呼び出し 3 などである。末尾呼び出しの規則は、これらの規則と一緒でなければ効かない。
4. スタックの番地を渡す規則と、callee に借用を渡す規則は、単独では効かないが、132 と 210 関数が持つ。バッファを渡して呼ぶ関数は多く、最後に残る大きな塊だが、最も重い。

## 検算：新しい候補の `.ann`

分類の確からしさを確かめるため、新しい候補のうち 5 つに `.ann` を書いて `safe prove` を試した（手元、macOS arm64）。すべて `proved`（公理は `propext`、`Classical.choice`、`Quot.sound`）。callee を含めて 6 関数になる。

| 関数 | 結果 | 時間 |
| --- | --- | --- |
| `regdma_link_get_next_continuous_wrapper` | `proved` | 1.6 s |
| `regdma_link_update_branch_continuous_next_wrapper`（`rw` と `ro` の 2 つの借用） | `proved` | 2.2 s |
| `systimer_ticks_to_us` | `proved` | 1.7 s |
| `spi_flash_chip_winbond_probe`（`join a0: int` が 1 つ要った） | `proved` | 1.7 s |
| `__esp_sys_init_fn_init_libc_stdio` と `esp_libc_init_global_stdio`（閉じた 2 関数） | `proved` | 13.0 s（初回） |

`.ann` は `tests/rv32/fixtures/` に置いた。CI のテストには結びつけていない（CI の時間を増やさないため。`safe prove` は 1 関数 2 秒前後、閉じた集合は初回で 13 秒）。結びつけるなら `crates/nocompiler-cli/tests/rv32.rs` の `safe_prove_proves_firmware_functions` に足す。

分類のうち逆向き（拒否されると予測した関数が実際に拒否されるか）も、1 つずつ確かめた：`module_runtime_attach`（`andi`）は `[profile]`、`instance`（`gp` 相対のロード）は `[load]`、`cache_disable.constprop.0`（末尾呼び出し）は `[target]`、`esp_restart_noos_inner`（ROM への呼び出し）は `[call]`、`spi_flash_hal_poll_cmd_done`（読み出したポインタ）は `[load]`、`__log10Pow2`（`lui`）は `REJECTED`（`lui` の後ろが到達できない点として拒否）。予測した理由とチェッカーの文面が合った。

## 分からないこと、発見的な部分

- 分類はチェッカーの模型であり、チェッカーそのものではない。`proved` の 8 関数が候補で、既知の拒否理由を持つ 6 関数がそれを持ち、新しい候補 5 つが `proved` になり、拒否と予測した 6 関数が拒否された。ただし 851 関数を `safe check` にかけた突き合わせはしていない（関数ごとに `.ann` が要るため）。
- 候補は「型付けが通りうる形」である。ループの不変条件、`join`、事実（`where`）、借用の大きさは `.ann` で人が与える。ループを持つ候補は `nc_sum` だけで、複数のループや入れ子の関数が通るかは分からない。
- 規則表にない命令の結果の型は、まだ決まっていない設計の仮定である。`Form.any`（新しい変数）なら、`andi a1, a1, 7` の結果で添字を付けた引数のポインタへのアクセスは範囲を示せず拒否される。マスクが値の範囲（`0 ≤ x ≤ 7`）を与える規則にすれば、その種のアクセスが通る。この ELF では、候補の集合（106）は 2 つの模型（`strict`、`lenient`）で変わらなかったが、マスクで範囲を作る関数が 1 つの族として増えるかは、その規則を入れてみないと分からない。
- 引数のポインタの判定：`a0`〜`a7` から `addi`/`add` で作った値を「引数のポインタ」とし、メモリから読んだ値は「読み出したポインタ」とする。スタックのスロットに退避した値は、同じスロットから `lw` で戻したときに元の分類を戻す（スロットの追跡、`join` では一致しないものを捨てる）。追跡が外れた経路（分岐の合流、スロットの重なり、あとで上書き）で引数のポインタが `loaded-ptr` や `unknown-base` に落ちている可能性がある（141 と 62 は上限に近い）。
- 周辺レジスタ：定数の番地でのアクセスと、`lui`/`auipc` が作る番地だけを数える。HAL の関数は引数のポインタを通して周辺レジスタの構造体に書くものが多く、それは `引数のポインタ` として数え、周辺レジスタとは数えない（番地が引数から来るので、道具からは見えない）。124 は下限である。
- `CALLEE:cap` は、callee が引数のポインタを通してメモリに触れることを見る。callee の署名が借用を持つか（`calleeSigOk` が拒否するか）は、署名を作る前なので分からず、ポインタ引数の使い方からの推定である。
- （U11 の前の記述）`CALL:noreturn` の増分は上限である。`n1` が実際に受理するのは、その呼び出しへの経路が型の事実で到達不能な関数だけで、`.ann` の前提次第である。構造による終わらない関数の判定は、間接ジャンプとデコードできない parcel を「戻りうる」と見るので、終わらない関数を取りこぼしこそすれ、戻る関数を終わらないと誤ることはない見込み（未確認）。
- スタック：フレームの標準・不整合の判定は `addi sp, sp, imm` の追跡だけで、`stack N` の大きさの妥当性や、callee の `stack` が呼び出し元に収まることは見ない。`FRAME:inconsistent` の 10 関数のうち、確かめたのは 1 つ（`regdma_link_new_addr_map_default`）で、9 番目の引数をスタックから読む本物の拒否だった。
- 末尾呼び出しの行き先、ジャンプ表、`auipc` と `jalr` の組の解決は、基本ブロック内の定数追跡で、`call_targets` と同じ程度の粗さである。未解決は `CALL:reg`（186 箇所）と `JUMP:reg` に数える。
- ELF は 1 つで、ESP-IDF の小さなプロジェクトである（`tests/rv32/fixtures/esp32c61.txt`）。実機のファームウェアの分布とは異なりうる。
- `ET_EXEC` の関数の境界を ELF の関数シンボルとしている。コンパイラが分けたコード（`.part.0`、`.constprop.0`、`.cold`）は別の関数として数え、それらへの分岐は末尾呼び出しになる。

## U80 の一括証明

[U66〜80 の実測と再現手順](u66-u80.md)。同一 ELF の 851 入口のうち、
手書き注釈も ROM も使わない推論で 197 入口、注釈と固定 ROM を併用して 301 入口を Lean で検査した。
後者のうち 249 入口が復帰を保証し、31 入口は停止先への移行、21 入口は無限ループを許す。
入口条件は各契約に依存する。全呼び出し元が条件を満たすことは示していない。

## U81〜89　ROM とファームウェアの入口を分ける

[再現手順と入口条件](u81-u89.md)。ファームウェアは 851 入口中 321 件
（U80 比 +20）。内訳は復帰まで 267、停止先あり 32、ループを許す 22。
契約の異なる同一入口や ROM のジャンプ表を別の入口に数えない。
注釈一覧の 314 組は単独と閉集合、契約違いを含む。Rust 検査は全組を実行し、
新規 27 組と時計の閉集合で Lean の証明を確認した。

## U90〜95　契約付きの新規 83 入口

[再現手順と制限](u90-u95.md) ・ [入口別の結果](u95-entries.tsv)。
ファームウェアは 9 件増えて累計 330 / 851。ROM は新規 74 件と
既存 1 件の契約拡大。全 376 集合の `sweep.py` は Rust の検査で、
追加分は `safe batch --prove` で確認した。MMIO の禁止範囲は変更していない。

## U96〜100　ファームウェア401入口

同一ELFの851入口中、契約付きの累計は330から401に増えた。新規71入口にはNULL、長さ0、エラー復帰だけの契約が含まれる。[判定と制限](u96-u100.md)と[番地別の契約](u100-firmware.tsv)を参照。
