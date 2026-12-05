# Phase 4 の後の拡張の設計案：RV32 検査器のストア、スタックフレーム、呼び出し（U7〜U9）

2026-12-04 時点。対象はブランチ `feat/rv32-esp32c61` の `3c407a91`。これは設計案で、コードは変更していない。実装は人間の承認の後に始める（`AGENTS.md` の 2026-12-04「Phase 4 の後の方向」）。

ファイル名の `phase5` は、Phase 4 の次の作業という意味で付けた。`AGENTS.md` の進捗表の Phase 5（関係検査器、第一期の対象外）とは別のものである。

見積もりはすべて AArch64 と RV64 のコミットの行数からの外挿で、測ったものではない。ファームウェアの数字は、フィクスチャ `tests/rv32/fixtures/esp32c61.elf` を `llvm-objdump -d --no-show-raw-insn -M no-aliases`（LLVM 23.1.7）で逆アセンブルし、関数のラベルで区切って正規表現で分類した数え上げである。スクリプトはコミットしていない。分類の規則は各表の注に書く。シンボルの境界は llvm-objdump の選び方に従うので、数は目安にとどまる（`llvm-nm` が数えるテキストのシンボルは 873 個、分類した関数は 861 個）。

## 目的

Phase 4 の検査器は、葉関数で、ストアもスタックフレームも持たない関数だけを証明する。実機の関数のほとんどはフレームか呼び出しを持つ（フィクスチャの 861 関数のうち、フレームを持つものが 531、呼び出しを持つものが 527）。この文書は、検査器を 3 段階で広げる方式を比べ、推奨案と作業単位を示す。

- U7：`rw` のバイト列へのストア（`sb`、`sh`、`sw` と圧縮形）。
- U8：スタックフレーム（`addi sp, sp, -n`、退避スロット、`c.swsp`/`c.lwsp`、callee-saved レジスタの退避）。
- U9：関数呼び出し（`jal ra`、`auipc ra` + `jalr ra`）。

各単位で、何を定理として述べるかと、その定理が空虚にならないことを先に決める。Phase 4 の `pre_sat`（`docs/rv32/phase4-design.md` の「pre_sat の完了」）と同じ規律である。

## 現状

### RV32 の検査器（Phase 4 の到達点）

- 規則表 `Instr.effect`（`lean/NoCompiler/RV32/Check.lean:104-116`）は、ストアを `_ => .reject` で拒否する。`jal` は `rd = 0` だけ（`:113`）、`jalr` は `jalr x0, 0(ra)` の戻りだけ（`:114`）を受理する。`lui` と `auipc` は規則がない。
- `addi sp, sp, imm` は通常のレジスタ書き込みとして受理される（`:105`、`writeTy` `:286-289`）。戻りの検査 `retOk`（`:316-325`）が sp を入口の値と比べるので、下げて戻さない関数は拒否される。スタックへのロードとストアの規則はない（`loadOk` `:279-283` は借用のバイト列だけを見る）。`.ann` は `stack 0` 以外を拒否する（`phase4-design.md:491`）。
- 借用は、ガードなし、フィールドなし、ヒープでない `ro` のバイト列に限る（`borrowOk` `:350-355`）。
- 不変条件 `Holds`（`RV32/Sound/Basic.lean:22-27`）はレジスタ、事実、大域の事実、保護された変数だけを述べ、メモリに触れない。能力の妥当性がメモリの内容に依らないからである（`phase4-design.md:411`）。
- 署名の意味（`RV32/Sem.lean`）は、すでに書き込みを含めて定義されている。`rw` の能力の領域は `writeRegions`（`:128-129`）に入り、`Spec.perm` が書き込み可能な領域に足す（`RV32/Spec.lean:92-93`）。`Separated`（`Sem.lean:111-113`）は排他的な能力が他と交わらないことを要求する。`Pre` は能力がスタック領域と交わらないことと `stack ≤ sp` を要求する（`:138-139`）。語のフィールドは 4 バイトの語として読む（`:88-94`。暫定で、質問 8 は未決定。`docs/isa/trust.md:87`）。
- `Meets` はメモリのフレーム（書き込みを許されないバイトが変わらないこと）を述べない（`RV32/Spec.lean:26-28`、`trust.md:86`）。ただし 1 ステップのフレーム `Step.frame` は証明済み（`RV32/Adequacy.lean:129-132`）。
- コードイメージ `Code` は 1 つの番地から連続する parcel の配列で（`RV32/Step.lean:63-66`）、`Code.mem` はその連続した範囲である（`:77`）。`Protected c P` は、書き込み可能なバイトが `c.mem` に入らないことを言う（`Adequacy.lean:58`）。
- `pre_sat` の証拠の検査 `Fn.satOk`（`RV32/Sound/Sat.lean`）は、借用が読み取り専用なので `Separated` を自明として扱う（`phase4-design.md:583`）。

### RV64 と AArch64 の前例

| 機能 | RV64（`Typed/`） | AArch64（`A64/`） |
| --- | --- | --- |
| ストア | `store` と `storeFields`（`Typed/Check.lean:167-184`）。フィールドを持つ能力へのストアは、重なるフィールドを捨て、定数オフセットの 8 バイトのストアでフィールドを置き換える（8 バイトが固定）。健全性は `Sound/MemStore.lean`（209 行） | `strSuccs`（`A64/Check.lean:629-642`）。`capForW`（`:614-618`）で排他的な能力の範囲を確かめ、`fieldless`（`:622-625`）で全能力がフィールドなしであることを要求する。だから妥当性はメモリに依らない。健全性は `Sound/Store.lean`（現在 445 行） |
| フレーム | 宣言 `Frame`（大きさ、8 バイトの退避スロット、アドレスを取る範囲。`Typed/CheckBase.lean:741-747`）。型は `slots` と `depth`（0 か大きさ、`:156-159`）。`frameOk`（`Typed/Check.lean:320-333`）がプロローグとエピローグを 1 つの形に限り、`slotAt`（`:259-265`）はフレームを確保している間だけスロットを使う。`framePop`（`:313-318`）がスロットを捨てる。`frameDeclOk`（`:655-664`）がスロットの 8 バイト境界と重なりを検査する | 宣言なし。sp を入口の sp（`spVar`）の線形式で追い、スロットを入口の sp からのオフセットで持つ（`Ty.slots`、`slots4`、`A64/Check.lean:49-53`）。`stackFor`（`:560-564`）がアクセスを `[sp₀ − stack, sp₀)` に収め、`offOf`（`:567-569`）がオフセットを求め、`slotsAfter`（`:581-589`）が重なるスロットを捨てる。現在の sp との比較はない |
| 呼び出し | `Fn.callees`（`CheckBase.lean:777`）と `callAt`（`Typed/Check.lean:543-561`）。`auipcOk`（`:621-623`）、`callRegOk`（`:579-585`）、末尾呼び出し `tailAt`（`:590-612`）。`Fn.check_sound` の仮定 `hcall`（`Typed/Sound/Main.lean:607-611`）が、各 callee が同じイメージ `c` 上で自分の領域について `Meets` を満たすことを要求する。終わらない callee（`post = ff`）は、`Done` の終了の分岐（`Spec.lean:87`）で扱う（`Sound/CallStep.lean:107-117`） | `Lib`（`A64/Check.lean:1420`）と `callsOk`（`:1438`）。`Lib.Ok c T ext`（`A64/Sound/Prog.lean:28`）が外部の callee の契約を同じイメージ `c` 上で仮定する。`Prog.check_sound`（`Prog.lean:53-`）が関数の列を callee から順に検査する。大きさの分からない外部の callee を呼ぶ関数には定理を出さない（`trust.md:47`） |
| メモリのフレーム | `Meets` の外。`VerifiedImg.frame`（`Spec.lean:140-144`）が `Reach.frame`（`Lemmas.lean:186`）から導く。呼び出し規則 `VerifiedImg.call`（`Spec.lean:148-153`）がそれを使う | `MeetsF`（`A64/Sem.lean:52-55`、`Frame` は `A64/Spec.lean:85-87`）。書き込めないバイト、ページの権限、`lazyFree` を述べる |
| `safe prove` の外部 callee | 未定義の callee に `ret` だけのスタブをリンクする（`crates/nocompiler-rel/src/kernel.rs:9`、`prove.rs:692-693`）。台帳は `callees_assumed` にその名前を並べる（`kernel.rs:439`）。`proved_assuming` は `ledger.rs:72-77` | `prog_meets_rel` が外部の契約を仮定し、台帳が `proved_assuming` と言う（`docs/typed/checkers.md:169-173`） |

RV64 の `safe prove` では、仮定される callee の `Meets` はスタブのバイトについての命題になる。スタブは弱い署名なら実際に満たすので空虚ではないが、本物の callee についての定理でもない。

### 実際のコードの形（フィクスチャ ELF の計測）

| 分類 | 関数の数 |
| --- | --- |
| 全体 | 861 |
| フレームあり（`addi sp, sp, -n` か `c.addi16sp sp, -n` がある） | 531 |
| フレームあり、呼び出しなし | 6 |
| 呼び出しあり（`jal ra`、`c.jal`、`jalr ra`、`c.jalr` のどれか） | 527 |
| 葉、ストアなし、フレームなし（Phase 4 の形） | 224 |
| ストアあり、フレームなし、呼び出しと末尾呼び出しなし、CSR・アトミック・`fence` なし、`lui 0x600xx`（周辺レジスタの番地）なし | 73 |
| フレームのうち、スタックの番地を値として作るもの（`c.addi4spn`、`addi rd, sp, …`、`mv rd, sp`） | 126 |
| フレームのうち、s0〜s11 を `c.swsp` で退避するもの | 346 |

73 は上限である。HAL の関数の多くは、引数で受け取ったポインタを通して周辺レジスタの構造体に書き込む（`pmu_hal_*`、`regdma_*` など）。番地が引数から来るので、`lui` による除外では落ちない。

直接の呼び出し 1,870 箇所の、呼び出し元と callee の領域（`0x4000_0000`〜は ROM、`0x4080_0000`〜は IRAM、`0x4200_0000`〜はフラッシュ）：

| 呼び出し元 → callee | 命令 | 箇所 |
| --- | --- | --- |
| フラッシュ → フラッシュ | `jal ra` / `auipc`+`jalr` | 559 / 2 |
| IRAM → IRAM | `jal ra` | 368 |
| フラッシュ → IRAM | `auipc`+`jalr` | 597 |
| フラッシュ → ROM | `auipc`+`jalr` | 207 |
| IRAM → ROM | `auipc`+`jalr` | 106 |
| IRAM → フラッシュ | `auipc`+`jalr` | 31 |

領域をまたぐ呼び出しは 941 箇所（約 50%）、ROM への呼び出しは 313 箇所（約 17%）である。これとは別に、番地をレジスタから取る呼び出しが 188 箇所ある。ROM の関数は ELF のシンボル表に絶対シンボル（`A`）として 883 個あり、大きさは 0 である（例：`ets_delay_us` は `0x4000003c`、大きさ 0）。終わらない関数への呼び出しは 164 箇所（`__assert_func` 109、`abort` 51、`esp_system_abort` 3、`panic_abort` 1）。

代表的な関数（逆アセンブルは `nocompiler safe disasm` と llvm-objdump で確認）：

1. `vListInitialiseItem`（`0x4200b28c`、6 バイト）：`sw zero, 16(a0)`、`c.jr ra`。FreeRTOS の `ListItem_t` の `pvContainer` を消す。`vListInitialise`（`0x4200b278`、20 バイト）：`addi a5, a0, 8` の後、`c.sw` 4 回と `sw zero, 0(a0)` で `List_t` の 20 バイトを初期化する。どちらもストア以外の命令（`addi`、`c.li`＝`addi`、`c.jr ra`）は現在の規則表にある。必要なのは U7 だけで、署名は `borrow p ↦ bytes[20] rw where 4 ∣ p`（`vListInitialiseItem` が書くのは 16〜19 バイト目だけなので、`bytes[20]` がそのストアを覆う最小の範囲である）。構造体の大きさはオフセットからの推定で、FreeRTOS の設定（`configUSE_LIST_DATA_INTEGRITY_CHECK_BYTES`）は確かめていない。
2. `realtime_getres`（`0x4200589c`、38 バイト）と `monotonic_getres`（`0x42005a36`、38 バイト）：16 バイトのフレームで s0 と ra を退避し、`a0` の指す構造体の 0、4 バイト目に 0 を書き、`auipc ra` + `jalr ra` で IRAM の `esp_system_get_time_resolution`（`0x408002c4`、`addi a0, zero, 1000`、`c.jr ra`）を呼び、戻り値を 8 バイト目に書いて s0 と ra を戻す。callee は今の検査器で証明できる。U7（`bytes[12] rw`、`4 ∣ p`）、U8（s0 と ra のスロット）、U9（フラッシュから IRAM への呼び出し、`auipc`）がそろえば、閉じた 2 関数として `proved` にできる。
3. `esp_clk_xtal_freq`（`0x40800990`、24 バイト）：16 バイトのフレームで ra を退避し、`c.jal` で IRAM の `rtc_clk_xtal_freq_get` を呼び、`lui`/`addi`/`mul` で戻り値を変換する。callee は周辺レジスタ `0x600960e8` を読み、値が 40 でなければ `__assert_func` を呼ぶ。callee の契約は、どの署名でもモデルの中では成り立たない（下の「U9」の P4、P5）。
4. `delay_us`（`0x40807148`）：`auipc ra` + `jalr ra` で ROM の `ets_delay_us`（`0x4000003c`）を呼ぶ。callee のバイト、大きさ、スタックの使用量が ELF にない。
5. `check_lock_nonzero`（`0x408015c0`）：`a0 ≠ 0` なら何もせずに戻る。0 なら、その経路でだけフレームを作って ra を退避し、`__assert_func` を呼ぶ（shrink-wrapping）。宣言したプロローグを 1 つの形に限る規則（RV64 の `frameOk`）では扱えない。
6. `__retarget_lock_close`（`0x4080178c`）：引数をスロットに書き、そのスロットの番地（`c.addi4spn a0, sp, 12`）を callee に渡す。スタックの範囲を callee に貸す規則（RV64 の `Frame.addr`）が要る。

呼び出しのないフレームの 6 関数のうち、`rtc_time_get`、`rtc_clk_cpu_freq_to_rc_fast`、`spi_flash_hal_setup_read_suspend`、`spi_flash_hal_disable_auto_suspend_mode` は周辺レジスタの番地を `lui` で作り（`rtc_clk_cpu_freq_to_rc_fast` は ROM への末尾呼び出しも持つ）、`uart_hal_write_txfifo` は引数のポインタを通して UART の FIFO に書く。`skip_to_arg`（140 命令）は書式文字列を NUL まで走査するので、終了の証明に文字列の終端の仮定が要り、`ori`、`andi`、`srl` などの規則も足りない。

## U7：ストア

### 選択肢

- (a) フィールドなしの `rw` バイト列へのストア。A64 の `fieldless` の前例。能力の妥当性はメモリに依らないままなので、`Holds` にメモリの条件を足さなくてよい。U4 の記録（`phase4-design.md:411`、`450`）は U7 に `Holds.mem`、`cap_congr`、`field_holds_congr` が要ると書いたが、それはフィールドを入れる場合で、(a) では要らない。
- (b) フィールドありのストア。RV64 の `storeFields` の前例。質問 8（語のフィールドの幅）を決める必要がある。`Holds` にメモリの条件、`cap_congr` と `field_holds_congr` の RV32 版、`STy.hyps_holds` に代わるもの、`pre_sat` の証拠のメモリの中身（今は全部 0）が要る。RV64 の `storeFields` と Rust の `sig.rs:162` は 8 バイトを固定しているので、そのままは使えない。

推奨は **(a)**。フィールドは、読み込んだ値をポインタとして使う関数（例：`_lock_close_recursive` の `lw s0, 0(s1)` の後の呼び出し）を扱うときに U7b として改めて決める。

### 規則（推奨案）

- ストア `sb`/`sh`/`sw rs2, off(rs1)`：`rs1` に型 `a`（`x0` は 0）が要る。アドレスは `e = a + off`、幅は `w = 1, 2, 4`。ある借用 `base ↦ bytes[len] rw` について `Ψ ⊢ base ≤ e`、`Ψ ⊢ e + w ≤ base + len`、`w > 1` なら `Ψ ⊢ w ∣ e`（誤整列のストアは後続を持たない。`RV32/Machine.lean:164-168`）。型は変わらない。
- `borrowOk` は `mode = .rw` も受ける（ガードなし、フィールドなし、ヒープでない、`outFields` なし、のまま）。
- `pre_sat`：`rw` の借用は排他的なので、`Fn.satOk` が `Separated`（各 `rw` の範囲が他のどの借用の範囲とも交わらない）を検査する。加えて、`pre_sat` の主張に `Protected code ((Sig.spec σ T).perm a s)` を足すことを推奨する。そうしないと、`rw` の借用の番地をコードに重ねた `.ann`（`where p = 0x4200b278` など）でも `pre_sat` が通り、`VerifiedImg.hw` の仮定 `Protected` が成り立たない状態だけが証拠になる。
- メモリのフレーム：RV64 と同じく `Meets`（信頼の根拠）は変えず、`Reach.frame` と `VerifiedImg.frame` の RV32 版を信頼しないファイルで証明する（`Step.frame` は証明済み）。U9 の呼び出し規則がこれを使う。A64 の `MeetsF` の形は採らない。RV32 のメモリには権限や `lazyFree` がないので、書き込めないバイトの不変だけで足りる。

### 変更するファイル

- Lean：`RV32/Check.lean`（`Effect.store`、`storeOk`、`borrowOk`）、`RV32/Sound/Store.lean`（新規。`InstrOk` の `canWrite` を `writeRegions` から示す。ストアはレジスタを変えないので `Holds` はそのまま）、`RV32/Sound/Rules.lean`、`Main.lean`（規則の分岐）、`RV32/Sound/Sat.lean`（`Separated`、`Protected`）、`RV32/Frame.lean`（新規、`Reach.frame`、`VerifiedImg.frame`）、`TypedTests/RV32Store.lean`（新規）。
- Rust：`crates/nocompiler-typed/src/rv32/check.rs`（`effect`、`borrow_ok`）、`infer.rs`（`.ann` の `rw`）、`witness.rs`（`Separated`、`Protected`）、`lean.rs`（`pre_sat` の文面が変わる場合の `audit`）、テスト。
- 文書：`docs/isa/trust.md` の RV32 節（書き込み、`pre_sat` の主張）、`docs/typed/cli.md`。

### 既存の結果への影響

RV64、AArch64、共有の `Typed/`、`Core/` は変えない。RV32 の `nc_*` の 3 関数は、`pre_sat` に `Protected` を足すと定理の文面が変わるので、CI で `proved` のままであることを確かめ直す。

`Protected` の意味も変わる。今は借用が読み取り専用で `stack 0` なので、`Spec.perm` の書き込み可能な領域は空で、`nc_*` の 3 関数では `Protected c P` が何も仮定せずに成り立つ。U7 で `rw` の借用が入ると、`VerifiedImg.hw` の `Protected` は呼び出し元への本当の仮定（書き込み可能なバイトがコードに重ならない）になる。

### 作業単位

| 単位 | 内容 | 終わりの確認 |
| --- | --- | --- |
| U7-1 | ストアの規則と健全性。`TypedTests/RV32Store.lean` にフィクスチャの `vListInitialiseItem` と `vListInitialise` のバイト列と手書きの記録 | `lake build` が通り、両関数の `Meets` が得られる。負例（`ro` の借用、4 バイト短い範囲、`4 ∣ p` なし、関係のないレジスタ経由）が `check = false`。混入確認の件数が 4 のまま |
| U7-2 | `Reach.frame` と `VerifiedImg.frame` の RV32 版 | U7-1 の関数に当てはめた例がカーネルで通る |
| U7-3 | `pre_sat` の `Separated` と `Protected`（Lean の `Sat.lean` と Rust の `witness.rs`） | `rv32_lean` で、重なる `rw` の借用とコードに重なる `rw` の借用が拒否され、3 関数と U7-1 の 2 関数の証拠が通る |
| U7-4 | Rust の検査器、`.ann`、`safe prove` | CI の「RV32 CLI」で `vListInitialiseItem` と `vListInitialise` が `proved`。`nc_*` の 3 関数も `proved` のまま |
| U7-5 | `trust.md`、`cli.md` | 文書の差分のレビュー |

### 規模（外挿）

A64 のストア（4e8cc01d）は 585 行の追加で、Lean が約 380 行（`Sound/Store.lean` 232 行を含む）、Rust が約 100 行。RV32 の (a) は Lean 250〜450 行（規則と健全性 150〜250、フレームの系 50〜100、`Sat` 50〜100）、Rust 150〜300 行と見込む。

### 新しく証明できる実ファームウェアの関数

`vListInitialiseItem` と `vListInitialise`（どちらも FreeRTOS、フラッシュ）。`.ann` の例（未検査）：

```text
#: fn vListInitialise [p]
#:   in     a0: int(p)
#:   borrow p ↦ bytes[20] rw
#:   where  4 ∣ p
#:   stack  0
```

## U8：スタックフレーム

### 型の表し方の選択肢

- (a) RV64 の形：フレームを宣言し（大きさ、スロット、アドレスを取る範囲）、深さは 0 か大きさ。プロローグとエピローグを 1 つの形に限る。
- (b) A64 の形：sp を入口の sp の線形式 `sp₀ + d` で追い、スロットを `sp₀ + c` のオフセットで持つ。宣言はなく、スタック領域の中のアクセスなら位置を問わない。

推奨は **(b)**。`check_lock_nonzero` のように片方の経路だけでフレームを作る関数や、`rtc_time_get` のようにロードの後でフレームを作る関数を、プロローグの形を決めずに扱える。RV32 の型はすでに sp を線形式で追っている（`addi sp` は通常の書き込み）。スロットは 4 バイトの語だけにする（RV32 の語。A64 の `slots4` に当たる）。

### 割り込みと現在の sp より下

ESP-IDF の割り込みの入口は、割り込まれたタスクのスタックで sp を下げてレジスタを退避する（`docs/rv32/phase0.md:84-86`）。現在の sp より下のバイトは、いつ書き換わってもおかしくない。一方、`Meets` の権限は `[sp₀ − stack, sp₀)` 全体を許す（`RV32/Spec.lean:90-93`）。フレームを入れると、この差が効く。sp を戻した後にスロットを読む関数や、sp を下げる前にその下へ書く関数は、モデルでは安全でも実機では割り込みに壊される。

- (i) 定理で述べる：各ステップで、スタック領域へのアクセスを `[現在の sp, sp₀)` に限る。`Step`（信頼の根拠）の `InstrOk` か `Perm` の形を変える（案：`Perm` にスタック領域を別に持たせ、アクセス時の sp 以上に限る）。`HwStep` は権限を見ないので、妥当性定理の主張は変わらない。既存の健全性証明は、借用へのアクセスの補題に新しい連言が加わる分だけ直す。
- (ii) 検査器の規律にとどめる：Lean の検査器がスタックのアクセスを現在の sp 以上に限り、`trust.md` に書く（RV64 の `framePop` と同じ扱い）。定理は何も言わないので、割り込みの仮定が十分であることは、検査器を読んで確かめることになる。検査器は信頼しない部品なので、これは信頼の根拠の考え方と合わない。
- (iii) 割り込みをモデル化する：任意の時点で現在の sp より下を書き換える遷移を足す（`phase0.md:157`）。仮定は最も弱くなるが、すべての健全性証明に影響する。

推奨は **(i)**。定理が「現在の sp より下に触れない」と言えば、`trust.md` の仮定（割り込みは現在の sp より下と、関数が権限を持たないメモリにだけ書く）と合わせて、割り込みがあっても結果が成り立つと読める。ESP-IDF の GCC は red zone を使わないので、この制限で落ちる正しいコードはないと見込む（確かめていない）。

あわせて `trust.md` に次の仮定を足す。タスクのスタックには、署名の `stack n` に割り込みの退避領域を足しただけの余裕がある。足りなければ ESP-IDF のスタックガード（`esp_hw_stack_guard_*`）がパニックを起こすが、モデルはそれを含まない。

### 規則（推奨案）

- sp の書き込み：`addi sp, sp, imm` の後の型 `sp₀ + d` について `Ψ ⊢ −stack ≤ d ≤ 0`。sp を上げたら、新しい sp より下のスロットを捨てる。
- スタックへのストア：アドレス `e` が `sp₀ + c`（`offOf`。sp 以外のレジスタでもよい）で、`−stack ≤ c`、`c + w ≤ 0`、現在の sp を `sp₀ + d` として `d ≤ c`、`w ∣ c`（入口で `16 ∣ sp₀`）。重なるスロットを捨て、4 バイトなら `(c, rs2 の型)` を足す。オフセットが分からなければスロットを全部捨てる。
- スタックからのロード：同じ範囲の検査。`lw` がスロットに当たればその型、他は未知の語。
- `addi rd, sp, imm`（`c.addi4spn` を含む）：`rd` の型は線形式 `sp₀ + d + imm` で、ストアとロードの規則がそれを使う。callee に渡すこと（スタックの範囲を貸すこと）は U9 の後に回す（フレームの 24%、126 関数が該当）。
- 戻り：保持レジスタはスロットから戻した値でよい。`retOk` は変えない。
- `.ann`：`stack N` を許す。`pre_sat` の証拠はすでに sp を `stack` 以上の 16 の倍数にしている。

### 不変条件と証明

`Holds` に `slots : ∀ (c, e) ∈ S.slots, HasInt ι (read32 s.mem (sp₀ + c)) e` を足す（`sp₀` は `regVar` の sp の変数の値）。借用へのストアがスロットを壊さないことは、`Pre` の「能力はスタック領域と交わらない」（`Sem.lean:138`）と、借用が変わらないことから出る。`cap_congr` は要らない（能力の妥当性はメモリに依らないまま）。スタックへのストアは `writeLE_frame`（`Adequacy.lean:68`）で重ならないスロットを保つ。

### 変更するファイル

- Lean：`RV32/Step.lean` と `RV32/Spec.lean`（(i) の場合の `Perm` または `InstrOk`）、`RV32/Adequacy.lean`、`RV32/Check.lean`（`Ty.slots`、`stackFor`、`offOf`、`slotsAfter`、sp の規則）、`RV32/Sound/Stack.lean`（新規）、`Basic.lean`、`Load.lean`、`Store.lean`、`Ret.lean`、`Main.lean`、`Sat.lean`、`TypedTests/RV32Frame.lean`（新規）。
- Rust：`rv32/check.rs`、`infer.rs`（スロットを辺に沿って受け継ぐ）、`ann.rs`（`stack N`）、`lean.rs`。
- 文書：`trust.md`（現在の sp、スタックの余裕）、`cli.md`。

### 既存の結果への影響

RV64 と AArch64 は変えない。`stack > 0` でスタック領域が空でなくなるので、`Protected` はスタック領域についても本当の仮定になる。U9a の後は、callee のセグメント（IRAM の callee を含む）のどれにも書き込み可能なバイトが重ならないことを仮定する。(i) は RV32 の信頼の根拠（`Step` か `Spec`）を変えるので、`nc_*` の 3 関数と U7 の 2 関数の定理の意味が強くなる。CI でそれぞれが `proved` のままであること、`TypedTests/RV32Check.lean`、`RV32Sum.lean`、`RV32Spec.lean` が通ることを確かめる。

### 作業単位

| 単位 | 内容 | 終わりの確認 |
| --- | --- | --- |
| U8-1 | (i) の信頼の根拠の変更と、既存の証明の直し | `lake build` が通る。既存の RV32 の `TypedTests` と CI の 5 関数の `proved` が変わらない |
| U8-2 | スロット、スタックのロードとストア、sp の規則と健全性。`TypedTests/RV32Frame.lean` に手書きの parcel 列（s0 と ra を退避して戻す関数、ループの中でスロットを使う関数） | `Meets` が得られる。負例（現在の sp より下へのアクセス、sp を戻した後のスロットの読み出し、s0 を戻さない、`stack` を超える、誤整列）が `check = false` |
| U8-3 | Rust の検査器と `.ann` の `stack N` | `cargo test -p nocompiler-typed --test rv32_check` と `rv32_lean` で U8-2 と同じ判定 |
| U8-4 | 文書 | 差分のレビュー |

### 規模（外挿）

A64 のフレーム（c31db363）は約 1,645 行の追加で、Lean が約 1,200 行（ストアの書き直しと、RV32 にない `ldp`/`stp` の `Sound/Pair.lean` 227 行を含む）、Rust が約 430 行。4 バイトのスロット（8c1ef034）が約 350 行。RV32 は Lean 600〜1,000 行、(i) の変更に 150〜400 行、Rust 300〜500 行と見込む。

### 新しく証明できる実ファームウェアの関数

U8 だけで新しく証明できるものは、フィクスチャにはない。呼び出しのないフレームの 6 関数は、5 つが周辺レジスタに触れ、残りの `skip_to_arg` は規則表と終了の証明が足りない（「現状」の最後の段落）。フレームを持つ関数の 99%（531 中 525）は呼び出しも持つ。U8 の確認は手書きの parcel 列で行い、ファームウェアの関数は U9 と合わせて `realtime_getres` で証明する。

## U9：呼び出し

### 問題

- P1（領域をまたぐ呼び出し）：直接の呼び出しの約 50% が領域をまたぐ。`Code` は連続した 1 つの範囲なので、IRAM（`0x408…`）とフラッシュ（`0x420…`）の両方を含むイメージは、その間の SRAM 全体を `c.mem` に含む。ESP32-C61 ではスタックやバッファも同じ SRAM にある（Phase 0 の TRM の表による。リンカスクリプトでは確かめていない）。ra を退避する呼び出し元は必ずスタック領域を持つので、それが SRAM にあれば `Protected c P` は成り立たず、`VerifiedImg.hw` は空虚になる。
- P2（切り出したイメージ）：関数 1 つだけのイメージでは callee の番地で `Step` が命令を取れないので、callee の `Meets` の仮定は成り立たず、呼び出し元の定理は空虚になる（`phase4-design.md:212-216`）。
- P3（ROM）：ROM の関数はバイトがなく、シンボルの大きさが 0 で、スタックの使用量も分からない。callee の領域 `Dg` と、呼び出し元の `stack` に足す量が決まらない。
- P4（終わらない callee）：RV64 は `Done` の終了の分岐で `post = ff` の callee を扱う。RV32 の状態は終了を持たない（`RV32/Spec.lean:22-24`）ので、停止まで述べる（total の）`Meets` は、`post = ff` なら前提が成り立つ入口状態がない場合にしか成り立たない。それを仮定すると呼び出し元の定理は空虚になる。`__assert_func` と `abort` への呼び出しは 160 箇所ある。
- P5（周辺レジスタに触れる callee）：callee の実際のバイトについて契約を仮定する場合、callee が周辺レジスタを読み書きするなら、その番地は署名のどの領域にもないので `Step` が進めず、契約はモデルの中で偽になる（例：`rtc_clk_xtal_freq_get` の `0x600960e8` の読み出し）。仮定が偽なら呼び出し元の定理は空虚になる。

### 定式化の選択肢

共通の前提として、領域をまたぐ呼び出し（P1）には、`Code` を「番地と parcel の列」の組の列（セグメントの列）にする変更が要る。`fetch` は pc を含むセグメントから取り、`Code.mem` はどれかのセグメントに入ること、`Code.Loaded` はすべてのセグメントが載っていること、`Protected` はすべてのセグメントについて言う。これは RV32 の信頼の根拠（`RV32/Step.lean`）の変更である。あわせて、`D` の中のすべての pc で `fetch` が一致する 2 つのイメージ（`∀ pc, D.mem pc → c.fetch pc = c'.fetch pc`）の間で `Meets c D` が移ることを証明する（`exec` は命令と状態だけで決まる）。parcel の一致だけでは足りない。`D` の最後の parcel では、32 ビット命令の後半として次の parcel を読むからである（`RV32/Step.lean:70-74`）。検査した関数では、`pointsOk`（デコードがちょうど `size` で終わる）から parcel の一致が `fetch` の一致になる。そうすれば各関数は自分のセグメントだけで `decide +kernel` を通し、合成したイメージへは補題で移せるので、関数ごとのカーネルの負担は今と変わらない。

- (i) 閉じた集合：呼び出し元と、推移的なすべての callee を同じモジュールに入れ、すべて証明する（A64 の `Prog.check_sound` の形）。結果は `proved`。callee の `Meets` は証明されているので、仮定はなく空虚にならない（呼び出し元の前提は `pre_sat` で示す）。弱点は適用範囲で、callee のどれかが周辺レジスタ、ROM、`__assert_func` に触れると閉じない。フィクスチャで、直接の callee がすべて呼び出しなし・CSR なし・`lui 0x600xx` なしの呼び出し元は 36 関数（末尾呼び出しを見ていない上限）。`realtime_getres` と `monotonic_getres` はこれに入る。
- (ii) callee の実際のバイトの上で契約を仮定する：ELF から callee のセグメント（シンボルの範囲）を `code` に入れ、`Meets code Dg t T g` を定理の仮定にする。結果は `proved_assuming` で、仮定した callee（シンボル、番地、署名）を出力と台帳に並べる。仮定は具体的なバイトについての命題なので、P2 のように必ず偽になることはなく、後で (i) に置き換えて外せる。ただし P4 と P5 の callee では仮定が偽になり、そのときの結果は空虚である。道具は仮定の真偽を確かめられないので、`proved_assuming` は「並べた契約がすべて成り立つなら」という意味だと `trust.md` と出力に書く。
- (iii) 抽象的な契約（ROM、周辺レジスタ、終わらない callee）：callee をコードとして走らせず、証明で使うステップ関係に「契約の遷移」を足す。表 `E` にある番地への呼び出しは、`g` の前提と `g` の権限が呼び出し元の権限に含まれることを条件に、`g` の `Done` とフレームを満たす任意の状態へ移る。妥当性定理には、各 callee について機械の上の仮定（入口の状態から `HwStep` で走らせると、`g` の権限と呼び出し元が権限を持たないメモリ（周辺レジスタ）にだけ触れ、戻るなら `Done` とフレームを満たす）が要る。Lean の中では仮定はモデルの命題ではないので、モデルの都合で偽になることはない。真偽は ROM と周辺回路についての仮定で、名前つきで出力に並べる。`Spec`、`Step`、`Adequacy` に新しい定義が要り、前例はない。

終わらない callee（P4）の選択肢：

- (n1) 拒否する。ただし、その呼び出しに着く経路が型の事実で到達不能なら受理する（事実が偽を含む点の命令を無条件に受理する規則。A64 の 50a28521 が同じ考え方で辺を受理する）。`check_lock_nonzero` は `where` で `a0 ≠ 0` を前提にすれば、`__assert_func` の経路は到達不能になる。
- (n2) 「戻る」か「宣言した終わらない関数の入口に、その前提を満たして着く」を `Done` にする。RV64 の終了の分岐と同じ考え方で、機械の状態は変えず `Spec` だけを変える。定理は「正しく戻るか、`abort` や `__assert_func` を呼ぶ」と読める。
- (n3) 部分的な意味（`Core.ReachP`、RV64 の `MeetsP`）。終了を主張しなくなる。

### 推奨

段階的に進める。

1. セグメントの列の `Code` と、イメージの一致の補題（U9a）。
2. 閉じた集合 (i)（U9b）。`jal ra`、`c.jal`、`auipc ra` + `jalr ra`（定数の番地）を扱い、終わらない callee は (n1)。末尾呼び出しとレジスタからの呼び出しは後。
3. callee の実際のバイトの上の仮定 (ii)（U9c）。周辺レジスタに触れず、必ず戻る callee に限って使う。
4. ROM の callee を呼ぶ関数は、A64 と同じく定理を出さずに拒否する。(iii) と (n2) は、U9b と U9c の結果を見てから決める。

理由：(i) だけが仮定なしで、空虚にならないことを構成から言える。(ii) は (i) の部品（セグメント、呼び出し規則）をそのまま使い、仮定を外す道が残る。(iii) は ROM と周辺レジスタを扱える唯一の案だが、信頼の根拠に新しい種類の仮定を入れるので、必要になってから決めたい。

### 規則（U9b）

RV64 の `callAt` に合わせる。`Fn.callees : List (Word × Sig × Dom)`。呼び出しの点で、callee の `in` のレジスタが型を持ち、`g.pre` が成り立ち、現在の sp が 16 の倍数で、`−d + g.stack ≤ stack`（現在の sp を `sp₀ + d` として、深さ `−d` に callee のスタックを足して署名の `stack` に収まる）、callee の領域が呼び出し元のコードと交わらない。戻った後は、保持レジスタとスロットを残し（callee のフレームと `Preserved` による）、`out` のレジスタを callee の型で、他の caller-saved レジスタを未知の語にする。`auipc rd, imm` は、点の番地が決まっているので `rd` に定数の型を付ける（RV64 の `auipcOk`）。

### 変更するファイル

- Lean：`RV32/Step.lean`（セグメント）、`RV32/Adequacy.lean`（`fetchMem_eq`、`loaded_preserved`、`Protected`）、`RV32/Sound/Word.lean`（`fetch_len`）、RV32 の `Reach.bind`、ステップの決定性、`Step.mono`（RV64 の `Step.lean:223-231` に当たる）、`RV32/Check.lean`（`callees`、`callAt`、`auipc`）、`RV32/Sound/Call.lean`（新規）、`Main.lean`（`hcall`）、`RV32/Sound/Prog.lean`（新規、関数の列）、`TypedTests/RV32Call.lean`（新規）。
- Rust：`crates/nocompiler-rv/src/rv32_elf.rs`（複数のシンボルからセグメントを作る）、`rv32/check.rs`、`infer.rs`、`lean.rs`（複数の関数とセグメントのモジュール）、`crates/nocompiler-rel/src/kernel/rv32.rs`（callee の指定、`proved_assuming`、台帳の `callees_assumed`）、`cli.rs`。
- 文書：`trust.md`（セグメント、仮定した契約の意味）、`cli.md`。

### 既存の結果への影響

RV64 と AArch64 は変えない。セグメントの変更は RV32 の信頼の根拠と、`Code` を使うすべての RV32 の証明（`Word.lean`、`Adequacy.lean`、`Sat.lean`、生成する `def code`）に及ぶ。既存のモジュールは 1 セグメントのイメージとして書き直し、CI で全関数が `proved` のままであることを確かめる。

### 作業単位

| 単位 | 内容 | 終わりの確認 |
| --- | --- | --- |
| U9a | セグメントの列の `Code`、イメージの一致の補題、生成する `def code` の形の変更 | `lake build` が通る。CI で既存の関数が `proved` のまま |
| U9b-1 | RV32 の `Reach.bind`、`VerifiedImg.call` に当たる補題 | 手書きの 2 セグメント（`c.jal` で葉を呼ぶ関数）に当てはめた例がカーネルで通る |
| U9b-2 | 呼び出しの規則と健全性、`auipc`、関数の列 | `TypedTests/RV32Call.lean`：`realtime_getres` と `esp_system_get_time_resolution` のバイト列で両方の `Meets` が得られる。負例（callee のスタックが収まらない、s0 を戻さない、表にない番地、呼び出し時の sp が 16 の倍数でない、callee の領域が呼び出し元と交わる）が `check = false` |
| U9b-3 | Rust と `safe prove` の複数関数 | CI で `realtime_getres` と `monotonic_getres` が `proved`（`callees_assumed: []`） |
| U9c | 仮定した callee と `proved_assuming` | CLI のテストで、仮定を使う関数が `proved_assuming` になり仮定を並べる。ROM の callee を呼ぶ関数は拒否される |

### 規模（外挿）

A64 の呼び出し（08dd3618）は約 2,037 行の追加で、Lean が約 1,030 行（`Sound/Call.lean` 584、`Prog.lean` 90、`Main.lean` 84、`Check.lean` 123 など）、Rust が約 600 行。末尾呼び出し（6fc3cea8）が約 425 行。RV32 は、セグメントに Lean 150〜350 行と Rust 100〜200 行、呼び出しの規則と健全性に Lean 900〜1,500 行、Rust 600〜1,000 行と見込む。(iii) と (n2) は前例がないので見積もらない。

### 新しく証明できる実ファームウェアの関数

`realtime_getres` と `monotonic_getres`（フラッシュ）を、IRAM の `esp_system_get_time_resolution` と合わせて `proved` にする。U7、U8、U9b のすべてが要る。`esp_clk_xtal_freq` と `check_lock_nonzero` は、callee の P4/P5 のため (ii) では空虚になる。前者は (iii)、後者は (n1) と前提 `a0 ≠ 0` か (n2) が要る。

## 順序

推奨は **U7 → U8 → U9（U9a → U9b → U9c）**。

- U7 は最も小さく、単独で実ファームウェアの関数（`vListInitialise*`）を証明する。
- U8 のスロットの不変条件は、U7 のストアの下で保たれる必要がある。U7 を先に入れておけば、U8 の証明がその場合を最初から含む。
- U9 の呼び出しは、ra の退避（U8）なしには実際の関数に現れない。`realtime_getres` が U7〜U9 の共通の到達点になる。
- U9a（セグメント）は U7 と U8 に依らないので先に実装することもできるが、それだけでは新しい関数を証明しない。決定（質問 4）だけを先に済ませ、実装は U9 の最初に行う。

規則表の小さな追加（`lui`、`andi`、`ori`、`sltu`、`mulhu` など）は U7〜U9 と独立で、`esp_clk_xtal_freq`（`lui`）や `__umul128`（`mulhu`、`sltu`）に要る。必要になった単位で足す。

## CI の時間

CI の `core` ジョブは 40 分の上限（`.github/workflows/ci.yaml:29`）に対して約 27 分かかっている（依頼者の数字）。RV32 の分は、`lake build`（`ci.yaml:52-54`、RV32 の `TypedTests` を含む。`RV32Sum.lean` の elaboration は手元で約 11 秒）、「RV32 CLI」の手順（`ci.yaml:84-87`、約 15 秒）、`rv32_lean`（約 26 秒）である。

- 単位ごとに `TypedTests` のファイルは 1 つにし、負例は同じファイルの小さな `example` にする。手元で elaboration の時間を測り、1 ファイル 15 秒以内を目安にする。
- Lean との一致テストは Lean の 1 プロセスに複数の記録をまとめる。今の時間の大半は `NoCompiler.RV32.Sound.Main` の import の読み込みと推定される（`phase4-design.md:545`）。
- CLI の `safe prove` のテストは、単位ごとに 2 回以内（1 回 2〜3 秒）にする。
- 各単位の完了の記録に、CI の `core` の時間を書く。U7〜U9 全体で RV32 の追加を 3 分以内にする。`core` が 32 分を超えたら、RV32 の Lean のテストを並列の別ジョブに移すことを提案する（private リポジトリでは CI の時間が課金されるので、人間に確認する）。
- ファームウェアのビルドは `core` に入れない。`rv32-fixture.yaml` は手動実行（`workflow_dispatch`、上限 30 分）のままにする。新しい関数はフィクスチャにすでにあるものを使うので、フィクスチャを作り直す必要はない。

## 人間が決めること

1. 順序
   - (a) U7 → U8 → U9（推奨）
   - (b) U7 の後に U8 と U9 をまとめて行う
   - (c) U9a（セグメント）を最初に行う
2. U7 のフィールドと質問 8（語のフィールドの幅）
   - (a) U7 はフィールドなしの `rw` だけにし、質問 8 は U7b まで決めない（推奨）
   - (b) フィールドも入れ、語のフィールドは `RV32/Sem.lean` の今の読み方（4 バイト、4 バイト境界）に確定する。`Typed/Lang.lean` は変えず、Rust の riscv32 の幅を 4 にする
   - (c) `Typed.Field` に幅を足す（共有のファイルで、RV64 と AArch64 に及ぶ）
   - `u32`/`i32` の構文は、`where` で書けるので引き続き後回しにする
3. 現在の sp より下（U8）
   - (a) 定理で述べる。RV32 の `Step` か `Spec` を変え、スタックのアクセスを現在の sp 以上に限る（推奨）
   - (b) Lean の検査器の規律にとどめ、`trust.md` に書く
   - (c) 割り込みをモデル化する
4. 呼び出しのためのコードイメージ（U9a）
   - (a) `Code` をセグメントの列にする（RV32 の信頼の根拠の変更）。イメージの一致の補題で、関数ごとの検査はセグメント単位のまま（推奨）
   - (b) `Code` は 1 つの範囲のまま、同じ領域の中の呼び出し（1,870 箇所中 929 箇所）だけを扱う。イメージは間の関数のバイトも含む
   - (c) 呼び出しは扱わない
5. callee の契約（U9b、U9c）
   - (i) 閉じた集合だけ（`proved`）
   - (ii) 閉じた集合に加えて、callee の実際のバイトの上の仮定（`proved_assuming`）。周辺レジスタに触れず必ず戻る callee に限る。ROM の callee を呼ぶ関数は拒否（推奨。(i) を先に実装する）
   - (iii) さらに、ROM と周辺レジスタの callee の抽象的な契約
6. 終わらない callee（`__assert_func`、`abort`）
   - (n1) 拒否する。型の事実で到達不能な経路だけ受理する（推奨。U9b の範囲）
   - (n2) 「戻るか、宣言した終わらない関数をその前提を満たして呼ぶ」を `Done` にする（RV32 の `Spec` の変更）
   - (n3) 部分的な意味にする（終了を主張しない）

## 分からないこと

- 見積もりは A64 のコミットの行数からの外挿である。RV32 の `omega` と `bv_omega` が、スロットのオフセットとセグメントの番地の計算をどこまで自動で通すかは試していない。
- ファームウェアの数字は llvm-objdump の出力を正規表現で分類したもので、シンボルの境界、末尾呼び出し（`c.j` で関数の外へ飛ぶもの）、引数経由の周辺レジスタのアクセスは正確に数えていない。73 と 36 は上限である。
- `vListInitialise` の `List_t` が 20 バイトであることと、`realtime_getres` の構造体の大きさ（書き込むのは 12 バイト）は、オフセットからの推定で、C の型と FreeRTOS の設定は確かめていない。
- 割り込みの仮定が ESP-IDF のすべての割り込み経路（レベル、パニック、ネスト）で成り立つか（Phase 0 からの持ち越し）。タスクのスタックに割り込みの退避領域の余裕があるかも、モデルの外である。
- ESP-IDF の GCC が現在の sp より下にアクセスするコードを出さないこと。RISC-V の psABI に red zone がないことからの推定で、確かめていない。
- (ii) で仮定する契約が成り立つかどうかは、道具では確かめられない。周辺レジスタに触れない、必ず戻る、という条件の判定も、Rust の発見法になる。
- Espressif が esp32c61 の ROM の ELF（バイトとシンボルの大きさ）を公開しているか、それを使えるかは調べていない。使えれば、ROM の callee の一部は (ii) で扱える。
- 複数のセグメントを持つモジュールの `decide +kernel` の時間とメモリは測っていない。イメージの一致の補題で関数ごとに分ける設計は、これを抑えるためのもので、効果は未確認である。
- U8 の手書きの parcel 列のテストを Rust の CLI のテストにも使うには、clang で作った RV32 のオブジェクトを `rv32_elf` が読めるか、CI でリンクする必要がある。どちらにするかは確かめていない（`ld.lld` は手元にない）。
- U7 で `pre_sat` に `Protected` を足すと生成するモジュールの文面が変わる。`lean::audit` の固定した文面の更新が要るが、その範囲は確かめていない。

## 出典

- RV32：`lean/NoCompiler/RV32/{Check,Spec,Sem,Step,Machine,Adequacy}.lean`、`lean/NoCompiler/RV32/Sound/{Basic,Sat}.lean`、`docs/rv32/phase4-design.md`、`docs/rv32/phase0.md`、`docs/isa/trust.md`
- RV64：`lean/NoCompiler/Typed/{Check,CheckBase}.lean`、`lean/NoCompiler/Typed/Sound/{Main,CallStep}.lean`、`lean/NoCompiler/{Spec,Step,Lemmas}.lean`、`crates/nocompiler-rel/src/{kernel,prove}.rs`、`crates/nocompiler-typed/src/ledger.rs`、`docs/typed/checkers.md`
- AArch64：`lean/NoCompiler/A64/{Check,Spec,Sem}.lean`、`lean/NoCompiler/A64/Sound/Prog.lean`、コミット 4e8cc01d、c31db363、31967c2e、08dd3618、6fc3cea8、8c1ef034、50a28521
- ファームウェア：`tests/rv32/fixtures/esp32c61.elf`（ESP-IDF v6.1.1、GCC 15.2.0、`-Os`）、`llvm-objdump`、`llvm-nm`、`nocompiler safe disasm`
- CI：`.github/workflows/ci.yaml`、`.github/workflows/rv32-fixture.yaml`

## U7 の完了

2026-12-04。推奨案の (a)（フィールドなしの `rw` バイト列へのストア）を実装した。CI run `47241563368`（`3df6717b`）で全ジョブ成功（GitHub 側の障害で時間切れになった `test`、`recall`、`macos`、`typed-plan` は失敗したジョブだけの再実行で成功。`core` は 21 分）。コミットは `lean(rv32/U7)` が 3 件、`rust(rv32/U7)` が 3 件、`docs(rv32/U7)` が 1 件（`docs(rv32)` の設計の記録は `77bd5d0f` まで）。`77bd5d0f` 以降の差分は 23 ファイルで 1331 行の追加と 185 行の削除。

### 規則と健全性

- `Check.lean`：`Effect.store`、`Fn.storeOk`。ストアのアドレス `e = a + off` と幅 `w` について、ある借用の `mode = .rw` の範囲に対して `base ≤ e`、`e + w ≤ base + len` が成り立ち、`w > 1` なら `w ∣ e` が成り立つときに限り受理する。`succs` は現在の型 `S` をそのまま次の点へ渡す（フィールドなしなので `Holds` にメモリの条件がなく、ストアは型を変えない）。
- `Sound/Store.lean`（66 行）：`store_sound`。`InstrOk P (.store ..) s` とアドレスの整列を、`storeOk`、`Holds`、借用の領域が `P.wr` に入ること（`hP`）から示す。`load_sound` と同じく `mem_region` で組む。
- `borrowOk` は `mode` を見なくなった。読み込みは `ro` と `rw` のどちらからもできる（設計案は `ro` のみだったが、`rw` の範囲を読めないと `vListInitialise` のような関数以外で不便なため。`perm.rd ++ perm.wr` で証明が通る）。
- `Sound/Entry.lean`：`perm_rd` を `perm_caps` に置き換えた。借用ごとに、領域が `perm.rd ++ perm.wr` に入り、`rw` なら `perm.wr` に入る。
- `Sound/Ret.lean`：出口の `Separated` は、パラメータの値が入口と同じなので、入口の `Separated` から `separated_params` で示す。`separated_of_ro` は不要になり削除した。
- `Frame.lean`（新規、41 行、`Sound.Main` からは import しない）：`Reach.inv`、`Reach.frame`、`VerifiedImg.frame`。検査済みの関数の実行は、権限が書き込みを許さないバイトを変えない。U9 が使う。

### `pre_sat` の `Separated` と `Protected`

`Fn.satOk` は、コードのイメージ `img` を受け取り、次を `decide +kernel` で検査する。

- 借用の範囲が互いに離れている（どちらかが `rw` のもの。`Separated` の前提）。
- コードのイメージがアドレス空間に収まる。
- どの `rw` の範囲もコードのイメージと重ならない。
- スタックの領域が `sp` より下で、コードのイメージと重ならない。

`Fn.pre_sat` の主張に `Protected c ((Sig.spec f.sig T).perm a s)` を足した。`Protected` は書き込み可能なバイトがコードにない、という `VerifiedImg.hw` の前提である。`rw` の借用が入ったので、これは呼び出し元への本当の仮定になった。`mem_nat` の区間の議論に `mem_int` を足した。Rust の `witness.rs` は `witness::find(record, code)` になり、離れていることを `Formula::or` の選言として値の探索に加える。`lean.rs` の `pre_sat` と `proved` の文面は `Protected` を含み、`audit` の固定した文面も更新した。

### 新しく `proved` になった関数

`tests/rv32/fixtures/vListInitialiseItem.ann`、`vListInitialise.ann`（`bytes[20] rw`、`4 ∣ p`、`stack 0`）。手元（macOS arm64、`target/release/nocompiler safe prove`）の時間は、初回が `vListInitialiseItem` 3.5 s、`vListInitialise` 7.7 s、`nc_sum` 10.8 s、`nc_qmul` 6.8 s、`nc_pixel_index` 7.3 s。同じ関数を再実行すると 2〜11 秒の間で揺れる（`nc_qmul` は 6.8 s、11.0 s、2.1 s）。`nc_sum_contradiction.ann` は今も `REJECTED [sig]` で、Lean を走らせない。

### テストと時間

- `lake build NoCompiler`：成功。`TypedTests/RV32Store.lean` は `lake env lean` で 4.6 s（import を含む）、`RV32Sum.lean` は 11.5 s。
- `rv32_check`：21 件成功（読み込みだけの `rw` の借用、ヒープとフィールドの借用、`ro` へのストア、範囲が 4 バイト短い、範囲の始まりがポインタより後、整列、フィールド、witness がコードと重なる、`rw` の範囲が 2 つ、`audit` の `Protected` を落とした文面）。
- `rv32_lean`：Lean の 1 プロセスに複数のモジュールをまとめる形にした（同じ import を何度も読み込まない）。受理 11 件と拒否 19 件が Rust と Lean で一致し、偽造した witness（誤整列の `sp`、コードに重なる `rw` の範囲、重なる 2 つの `rw` の範囲、`0 < 0`）が Lean で `fn.satOk code wit = true` の失敗になる。約 26〜41 秒（以前は約 26 秒で受理 6 件。最後の 3 回は 26 秒前後。1 プロセスの最大メモリは約 1 GB）。
- CLI（`NOCOMPILER_REQUIRE_RV32_ORACLES=1`、`-p nocompiler-cli --test rv32`）：14 件成功、約 100 秒。`safe_prove_proves_firmware_functions` は 5 関数に増え（新しい `prove` は 2 回）、`safe_prove_riscv32_refuses_a_writable_range_over_the_code`（Lean なし）を足した。
- CI の `core` の時間は、まだ測っていない（push していないため）。手元の RV32 の追加分は上記で、設計案の 3 分の枠は `rv32_lean` の増加（約 +10 秒）と CLI の `prove` 2 回（約 +15 秒）で収まる見込み。

### 設計案との違い

- 読み込みは `rw` の借用からも許す（`borrowOk` は `mode` を見ない）。
- `Fn.satOk` の引数にコードのイメージが増えた。`Protected` はコードのバイトの範囲に依るため。スタックの領域とイメージの重なりも検査する。
- 設計案の「Q8 は保留、共有の `Typed` は変えない」は守った。フィールドのある借用は、これまでどおり `[sig]` の範囲外として拒否する。

### 未確認のこと

- `rw` の借用は排他的であるという仮定（割り込みや他のタスクが範囲に触れない）は、`trust.md` に書いたが、検査はできない。`vListInitialise` の `List_t` が 20 バイトであることは、オフセットからの推定のまま。
- CI の `core` の時間は測っていない（push していないため）。`ci.yaml` の「RV32 CLI」は `cargo test -p nocompiler-cli --test rv32` を実行するだけで、関数名を並べていないので、新しい 2 関数の `safe prove` も同じ手順で走る。
- `rv32-fixture.yaml` の再実行は要らない（フィクスチャの ELF は変えていない）。

## U8 の完了

2026-12-04。推奨案の (b)（sp を入口の sp の線形式で追い、4 バイトのスロットを持つ）と、「現在の sp より下」の (i)（定理で述べる）を実装した。U7 の記録 `ad2fcd8b` 以降の差分は、コミット 4 件（`lean(rv32/U8-1)`、`lean(rv32/U8-2)`、`rust(rv32/U8-3)`、`docs(rv32/U8-4)`）。`lean` と `crates` の差分は 24 ファイルで 1536 行の追加と 170 行の削除。CI は走らせていない（push していない）。

### 信頼の根拠の変更（U8-1）

`RV32/Step.lean` の `Perm` に `stk : Region` を足し、`Spec.perm` はスタック領域を `wr` に入れず `stk` に入れる。`InstrOk` は命令の前の状態の sp を読み、スタック領域のバイトは sp 以上のものだけを許す。定義の前後は [`trust.md`](../isa/trust.md) の「Accesses below sp」にある。`Perm.writable` は sp に依らず、`Protected` とメモリのフレーム（`Step.frame`、`VerifiedImg.frame`）はこれを読む。`HwStep` は権限を見ないので、妥当性定理の主張は変わらない。

### 規則と健全性（U8-2）

- `Check.lean`：`Ty.slots : List (Int × IExpr)`（`sp₀ + c` の 4 バイトの語が `int(e)`）、`spVar`、`spFacts`、`offOf`、`stackOk`、`slotsAfter`、`slotTy`、`loadTy`。`succs` に次の 3 つを足した。
  - sp の書き込み：型が `sp₀ + c` の形（`offOf`）で `−stack ≤ c ≤ 0` のときだけ受理する。ほかの形、sp へのロードは拒否する。新しい sp より下のスロットを捨てる。
  - ロード：借用の範囲に入らなければ `stackOk`。通れば、`lw` がスロットに当たればその型、それ以外は未知の語。
  - ストア：借用の `rw` の範囲に入らなければ `stackOk`。通れば `slotsAfter`（重なるスロットを捨て、4 バイトで位置が分かれば `(c, rs2 の型)` を足す）。
  - `stackOk e w`：`sp₀ − stack ≤ sp`、`sp ≤ e`、`e + w ≤ sp₀`、`w ∣ e`（`w > 1`）。`spFacts`（`0 ≤ sp₀ < 2^32`、`16 ∣ sp₀`、`stack ≤ sp₀`）は `globFacts` に入れず、この問い合わせにだけ足す。`retOk` は変えない。
- `Sound/Basic.lean`：`Holds` に `slots` を足した。各スロットは `−stack ≤ c`、`c + 4 ≤ 0`、`read32 mem (sp₀ + c)` が `int(e)`。`Holds.setReg`、`addFacts`、`fresh`、`sub_sound` を直した。
- `Sound/Stack.lean`（新規、347 行）：`read32_writeLE_of_apart`、`read32_writeLE_self`、`offOf_sound`、`spFacts_holds`、`stack_access`（`stackOk` が通れば、アドレスは `[sp₀ − stack, sp₀)` で現在の sp 以上、整列している）、`wr_clear`（`Sig.Pre` の「能力はスタック領域と交わらない」から、`wr` の領域はスタック領域と交わらない）、`Holds.store_out`（借用へのストアはスロットを壊さない）、`Holds.store_stack`（スタックへのストアの後の `slotsAfter` が成り立つ）、`load_stack_sound`、`store_stack_sound`。
- `Sound/Rules.lean`：`succs_sound` が sp の規則、スタックのロードとストアを扱う。`Sound/Main.lean`：`point_sound` が `hsp`（`sp₀` の変数の値）を `entryVal_reg` から作って渡す。`Sound/Entry.lean`：`init_holds` の `slots` は空。
- `TypedTests/RV32Frame.lean`（258 行、`lake env lean` で 6.1 s）：`frame`（`c.addi sp, -16`、`c.swsp ra, 12(sp)`、`c.swsp s0, 8(sp)`、本体、`c.lwsp s0, 8(sp)`、`c.lwsp ra, 12(sp)`、`c.addi sp, 16`、`ret`）と `loop`（本体はスロットを読むだけのループ。スロットはループの頭の型に入る）が `Meets` とメモリのフレーム（`frame_frame`）を得る。公理は標準の 3 つ。`pre_sat` の witness も `satOk` で通る。負例は `check = false` で、`instr` が拒否する点を名指しする。
  - `below`：`sw s0, -4(sp)` が現在の sp より下（`stack 32` で、スタック領域の外ではないことを確かめる）。
  - `afterRestore`：sp を戻した後に `lw s0, -8(sp)`（`stackOk` の `sp ≤ e` で拒否）。
  - `relower`（U8-5 以降は、検査器の拒否に加えて定理も除く。`Relower.relower_not_meets`）：sp を戻し、また下げて `lw s0, 8(sp)`。アクセスはスタック領域の中で現在の sp 以上なので `stackOk` は通る。スロットは sp を上げたときに捨てられているので s0 は未知の語になり、`retOk` が拒否する。点 4 の `instr` は `true`、点 6 の（`ret`）が `false`。s0 が戻ったと書いた記録は点 4 で拒否される。
  - `byteOver`：スロットの語の上への 1 バイトのストアがスロットを捨てる。
  - `noRestore`：`c.lwsp s0` を `c.nop` にすると `retOk` が拒否する。
  - `tooBig`：`stack 8` で 16 バイトのフレームは sp の規則が拒否する。
  - `misaligned`：`sw ra, 10(sp)` は `sp₀ − 6` で、整列で拒否する。
  - ループのスロットを型から落とした記録は、ループの外の `lw s0` と本体の `lw a4` の点で拒否される。

### Rust（U8-3）

- `check.rs`：`Ty.slots`、`Rule::Sp`、`sp_var`、`sp_facts`、`off_of`、`stack_ok`、`slots_after`、`slot_ty`、`load_ty`、`sub` のスロットの節、`succs` の sp、ロード、ストアの規則。`side = false`（記録を作るとき）は、拒否される sp の書き込みやスタックアクセスにも型を返す（後で `check` が拒否する）。`stack > 0` のときだけ、拒否の文面にスタックの理由を足す（`stack 0` の既存の文面は変えない）。
- `infer.rs`：スロットを辺に沿って受け継ぐ。注釈のある点（ループの頭、`join`）では、前向きの辺がそろって持つスロットを残す。後ろ向きの辺が変えずに戻さないスロットは、頭から捨てて前向きの計算をやり直す（最大 8 回）。注釈にスロットを書く構文は足していない（`stack N` は既に書ける）。
- `lean.rs`：記録の `slots` を出力する。`mod.rs`：`check_code`（手書きの parcel 列を受け取る入口。`check_function` はこれを呼ぶ）。
- `tests/frames/mod.rs`（新規）が U8-2 と同じ parcel 列と `.ann` を持ち、`rv32_check.rs`（4 件追加）と `rv32_lean.rs`（受理 2 件と拒否 7 件を追加）が使う。Rust の拒否は、規則名、parcel の位置、文面の一部を確かめる。`rv32_lean` は Rust と Lean が受理 13 件、拒否 27 件で一致し、witness を誤整列の sp に変えると Lean が拒否する。

### 新しく `proved` になった関数

なし。設計案のとおり、U8 だけで新しく証明できる実ファームウェアの関数はない。既存の 5 関数（`nc_sum`、`nc_qmul`、`nc_pixel_index`、`vListInitialiseItem`、`vListInitialise`）は `proved` のまま（手元で 1.7〜2.7 s）。`nc_sum_contradiction.ann` は今も `REJECTED [sig]`。

### テストと時間（手元、macOS arm64）

- `lake build`（全体、RV32 の `Check.lean` を変えた後の増分）：3 分 5 秒、643 ジョブ。`sorry`、`admit`、`axiom`、`native_decide` の grep は 4 件のまま。
- `TypedTests` の `lake env lean`：`RV32Frame` 6.1 s、`RV32Sum` 13.2 s（U8 の前の `ad2fcd8b` では同じ手元で 12.2 s）、`RV32Store` 2.6 s（同 1.9 s）、`RV32Check` 3.3 s（同 3.3 s）。
- `rv32_check`：25 件成功。`rv32_lean`：35 秒（受理 13 件、拒否 27 件）。CLI（`NOCOMPILER_REQUIRE_RV32_ORACLES=1`、`-p nocompiler-cli --test rv32`）：14 件成功、テスト本体 22.7 秒。`cargo test -p nocompiler-typed` は全体で成功。`cargo test --workspace --lib --bins` は成功、`cargo fmt --check`、`cargo clippy -D warnings` は問題なし。

### 設計案との違い

- `spFacts` は `globFacts` に入れず、`stackOk` の問い合わせにだけ足す。`globFacts` は署名だけから決まり、`Holds.glob` の入口での証明（`init_holds`）はそれだけを使う。`sp₀` の事実は `Entry` と `Sig.Pre` から出るので、`globFacts` とその補題を変えずに済ませた。
- sp の書き込みは、`offOf` の形で `−stack ≤ c ≤ 0` のものだけを許す。設計案の「`addi sp, sp, imm` の後の型」より狭く、`add sp, sp, a0` や sp へのロードは `[sp]` で拒否する。
- スロットには `θ` で置き換える辺の探索を足していない。スロットの型は入口の値の変数（保護された変数）か、ループの前から変わらない式で、頭の型へのスロットは前向きの辺の一致で決める。
- `Holds.slots` にスロットの範囲（`−stack ≤ c`、`c + 4 ≤ 0`）を入れ、別の well-formedness の不変条件を作らなかった。
- 設計案の変更ファイルのうち `Load.lean`（U8-1 で `Perm` の形に合わせて直した）、`Sat.lean`（同）、`Ret.lean`（変えていない）。

### 未確認のこと、空いていること

- **割り込みの穴（U8-5 で閉じた。下の「U8-5 の完了」。以下は U8 の時点の記述）**。定理が除くのは、アクセスの時点で現在の sp より下にあるバイトだけである。「スロットに書く、sp を上げる、sp をまた下げる、スロットを読む」は、どのアクセスも現在の sp より下ではないのでモデルは許す。実機では、sp を上げている間に割り込みがそのバイトを書き換えうる。これを `proved` から外しているのは検査器のスロットの規則（`relower` の拒否）だけで、検査器は信頼の根拠ではない。`trust.md` に書いた。選択肢は、割り込みをモデル化する（現在の sp より下を書き換える遷移）か、`Step` で sp を上げる命令のときにその下を havoc するか。決定が要る。
- タスクのスタックに、署名の `stack n` に割り込みの退避領域を足した余裕があること、ESP-IDF の GCC が red zone を使わないことは確かめていない（設計案のまま）。
- `ci.yaml` の `core` の時間は測っていない。`TypedTests/RV32Frame.lean` は `lake build` に入るので、`core` の `lake build` が約 6 秒伸びる。
- Rust の `off_of` は正規化した `Lin` で、Lean の `offOf` は項の並びを見る。正規化で打ち消し合う項（負の係数）を持つ型では、Rust が受理して Lean が拒否しうる。`rv32_lean` の例ではそうならなかった。

## U8-5 の完了

2026-12-04。AGENTS.md の判断「割り込みと sp の上げ下げ」（sp を上げる命令の後、新しい sp より下になったバイトを任意の値とする）を実装した。U8 の記録 `da0361d1` 以降のコミットは `lean(rv32/U8-5)` 2 件と `docs(rv32/U8-5)` 1 件。Rust は変えていない（記録の形、検査器の規則とも不変。生成する Lean の `check_sound` の使い方も同じ）。CI は走らせていない（push していない）。

### 信頼の根拠の変更

`RV32/Step.lean` の `Step.exec` に `P.Havoc s s₁ s'` を足した。`s₁` は `exec` の結果で、`s'` は `s₁` と、レジスタと pc が同じで、`Perm.lost` に入らないバイトが同じ状態。

```lean
-- 前
inductive Step (c : Code) (P : Perm) : State → State → Prop
  | exec {s s' : State} {d : Decoded} :
      c.fetch s.pc = some d → InstrOk P d.instr s → exec d.instr d.len s = some s' → Step c P s s'
-- 後
def Perm.lost (P : Perm) (sp sp' x : Word) : Prop := P.stackAt sp x ∧ ¬ P.stackAt sp' x
structure Perm.Havoc (P : Perm) (s s₁ s' : State) : Prop where
  regs : s'.regs = s₁.regs
  pc : s'.pc = s₁.pc
  mem : ∀ x, ¬ P.lost (s.reg Reg.sp) (s₁.reg Reg.sp) x → s'.mem x = s₁.mem x
inductive Step (c : Code) (P : Perm) : State → State → Prop
  | exec {s s₁ s' : State} {d : Decoded} :
      c.fetch s.pc = some d → InstrOk P d.instr s → exec d.instr d.len s = some s₁ →
      P.Havoc s s₁ s' → Step c P s s'
```

範囲の選び方。`lost` は「命令の前の sp では `stackAt`、後の sp では `stackAt` でないバイト」、つまりスタック領域のバイト `x` で `旧 sp ≤ x < 新 sp`。比較は `stackAt` と同じ数値の順序なので、sp が巻き戻る（ラップする）場合や下げる場合は何も失わない。スタック領域に限る理由は、`Perm.writable` が `P.stk` を全体として含むため、havoc するバイトがすべて書き込み可能に入り、メモリのフレーム `Step.frame`、`VerifiedImg.frame` の主張が変わらないこと。領域の外のバイトは sp に結びつかない（`rd`、`wr`）。入口の sp 以上に sp を上げる命令は havoc されないが、検査器は `sp₀ + c`、`c ≤ 0` の形しか許さず、定理だけでは除いていない（`trust.md` に書いた。**U8-6 で閉じた。以下は U8-5 の時点の記述**）。

### 妥当性とフレーム

- `HwStep.toStep`：機械の結果は havoc しない選択（`Perm.Havoc.refl`）なので、主張は変わらない。
- `Step.toHw`：前は `Step c P s s' → HwStep s s'`。後は `Step c P s s' → ∃ s₁, HwStep s s₁ ∧ P.Havoc s s₁ s'`（`Step` は機械の一歩だが、`lost` のバイトだけ違う）。使うのは `Exec.hw_safe` の「機械が一歩進める」だけで、`hw_safe`、`hw_final`、`hw_terminates`、`VerifiedImg.hw`、`Step.loaded`、`Step.frame`、`Reach.frame`、`VerifiedImg.frame` の主張は変わらない。`Step.frame` の証明は、havoc されるバイトが `P.stk` にあることを使う。
- 新しい補題：`Perm.Havoc.refl`、`Perm.Havoc.eq_of_sp`（sp が変わらなければ `s' = s₁`）、`Step.inv`。

### 健全性

`Sound/Stack.lean` の `Holds.havoc`（スロットの 4 バイトが失われたバイトに入らなければ、havoc された状態でも `Holds`）。`Sound/Rules.lean` の `succs_sound` は、結論を「`exec` の結果 `s1` があり、`s1` への任意の `Havoc` 後の状態が successor に着く」に変えた。sp を書く命令の規則だけが `lost` を空にしない。そこでは `c ≤ q.1` で残したスロットの 4 バイトは新しい sp 以上（`≥ ι x + c`）で、失われるバイトは新しい sp 未満なので交わらない。ほかの規則は sp が変わらず（ロードの `rd = sp` は検査器が拒否する）、`lands_havoc_of_sp` で足りる。`Sound/Main.lean` の `step_det` は成り立たなくなったので `Step.inv` に替えた。検査器のスロットの規則は残る。これが証明を通す部分で、信頼の根拠の外の穴を塞ぐ部分ではなくなった。

### 実証

`TypedTests/RV32Frame.lean`（`lake env lean` で 5.7 s）の `Relower.relower_not_meets`：`relowerCode` は `frame` の署名（s0 を入口のまま返す）を満たさない。入口で s0 = 0、メモリはすべて 0。7 命令の合法な `Step` の列で、3 つ目の命令（`c.addi sp, 16`）の後に、スロット `sp₀ − 8` のバイトを 1 にする（`Havoc` の `mem` を満たすことを証明）。4 つ目の命令が sp を下げ、5 つ目の `c.lwsp s0, 8(sp)` がそれを s0 に読み、`ret` で戻ると s0 = 1 なので、`Meets` の `Preserved` に反する。公理は標準の 3 つ。

### テストと時間（手元、macOS arm64）

- `lake build`（全体、`Step.lean` を変えた後の増分）：約 14 秒。`TypedTests.RV32Frame` は `lake env lean` で 5.7 s。`sorry`、`admit`、`axiom`、`native_decide` の grep は 4 件のまま。
- `safe prove`：`nc_sum`（40.6 s）、`nc_qmul`（1.8 s）、`nc_pixel_index`（1.9 s）、`vListInitialiseItem`（1.5 s）、`vListInitialise`（1.7 s）が `proved`（公理は標準の 3 つ）。`nc_sum_contradiction.ann` は `REJECTED [sig]`。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --locked --release -p nocompiler-cli --test rv32`：14 件成功。`cargo test -p nocompiler-typed`：成功。`cargo test --workspace --lib --bins` は全スイート成功、`cargo fmt --check` と `cargo clippy -D warnings` は問題なし。

### 残ること

- 前提：割り込みの退避領域が `stack n` の外にあること、ESP-IDF の GCC が red zone を使わないこと、割り込みが sp より下にだけ書くこと（`trust.md`）。
- **（U8-6 で閉じた。下の「U8-6 の完了」。以下は U8-5 の時点の記述）** 入口の sp より下にあったスタック領域のバイトは、最初に sp がそこまで下がるときには havoc されない（上げたときだけ）。検査器が受理する関数では、スタックのロードは「未知の語」か、sp 以上で書いたスロットの語しか返さないので、この値は読まれない。署名の `pre`/`post` が入口の sp より下のスタックのバイトを制約する手書きの `Spec` では、そうならない。対称に「上げ下げのどちらでも havoc」とすれば閉じるが、`Holds.slots` に「スロットは現在の sp 以上」を足す必要があり、今回の決定の範囲を超えるので入れていない。
- U9 の注意：`Core.Reach.lift` の `hdet`（callee の `Step` は caller の `Step` のうち 1 つ）は、callee の `lost` が caller の `lost` の部分集合であることを要る。

## U8-6 の完了

2026-12-04。AGENTS.md の判断「割り込みの残る穴」（U8-5 の後に残った 2 つの穴を U9 の前に定理で閉じる）を実装した。U8-5 の記録 `64b0b71c` 以降のコミットは `lean(rv32/U8-6)` 4 件と `docs(rv32/U8-6)` 4 件（`sp の一周` の決定 `e2292b02` を含む。下の「sp の一周（下限）」）。Rust は変えていない（記録の形、検査器の規則とも不変）。CI は走らせていない（push していない）。

### 信頼の根拠の変更

`RV32/Step.lean`。`Perm.gained`、`Perm.top`、`Perm.spOk` を足し、`Step.exec` に `P.spOk (s₁.reg Reg.sp)` を足し、`Perm.Havoc.mem` を「失った」バイトに加えて「得た」バイトも解放する形にした。

```lean
-- 前（U8-5）
def Perm.lost (P : Perm) (sp sp' x : Word) : Prop := P.stackAt sp x ∧ ¬ P.stackAt sp' x
structure Perm.Havoc (P : Perm) (s s₁ s' : State) : Prop where
  regs : s'.regs = s₁.regs
  pc : s'.pc = s₁.pc
  mem : ∀ x, ¬ P.lost (s.reg Reg.sp) (s₁.reg Reg.sp) x → s'.mem x = s₁.mem x
inductive Step (c : Code) (P : Perm) : State → State → Prop
  | exec {s s₁ s' : State} {d : Decoded} :
      c.fetch s.pc = some d → InstrOk P d.instr s → exec d.instr d.len s = some s₁ →
      P.Havoc s s₁ s' → Step c P s s'
-- 後（U8-6）
def Perm.lost (P : Perm) (sp sp' x : Word) : Prop := P.stackAt sp x ∧ ¬ P.stackAt sp' x
def Perm.gained (P : Perm) (sp sp' x : Word) : Prop := ¬ P.stackAt sp x ∧ P.stackAt sp' x
def Perm.top (P : Perm) : Word := P.stk.base + BitVec.ofNat 32 P.stk.size
def Perm.spOk (P : Perm) (sp : Word) : Prop := sp.toNat ≤ P.top.toNat
structure Perm.Havoc (P : Perm) (s s₁ s' : State) : Prop where
  regs : s'.regs = s₁.regs
  pc : s'.pc = s₁.pc
  mem : ∀ x, ¬ P.lost (s.reg Reg.sp) (s₁.reg Reg.sp) x → ¬ P.gained (s.reg Reg.sp) (s₁.reg Reg.sp) x →
    s'.mem x = s₁.mem x
inductive Step (c : Code) (P : Perm) : State → State → Prop
  | exec {s s₁ s' : State} {d : Decoded} :
      c.fetch s.pc = some d → InstrOk P d.instr s → exec d.instr d.len s = some s₁ →
      P.spOk (s₁.reg Reg.sp) → P.Havoc s s₁ s' → Step c P s s'
```

範囲と比較。

- (1) 上限。`top` は `stk.base + size` を `Word` の足し算で取った値で、`Spec.perm` の領域では `sp₀ - n + n` なので、`n` が何でも入口の sp に等しい（ラップが打ち消し合う。`Spec.top_of_stk`）。比較は `stackAt`、`lost`、`gained` と同じ数としての順序（`toNat`）で、`≤`。入口の sp に等しい sp は許す（`stack 0` で sp を動かさない関数、sp を戻して返る関数）。0 未満へ引き算でラップした sp は 2^32 に近い数で、上限より上なので止まる。2^32 を超えて足し算でラップし、小さい数になった sp は上限を通る。このときは領域のバイトがすべて「sp 以上」になり、すでにそうだったバイトは havoc されない。モデルはこれを、割り込みが sp より「数として」下に書くことを仮定して受け入れる。実機では、`sp₀` が 2^32 に近い（例 `0xFFFFFFF0`）と `addi sp, sp, 16` で sp が 0 になり、退避領域が 2^32 の手前（スタック領域）へラップするので、モデルが残すスロットが書き換わりうる。条件は、スタック領域が 2^32（と 0）から退避領域の大きさ以内にないこと。ESP32-C61 の RAM がそこにないことは ISA の事実で、TRM では確かめていない。定理で閉じるには `spOk` に下限 `P.stk.base.toNat ≤ sp.toNat` を足す（`stack ≤ sp₀` で領域はラップしないので、sp は数として `[base, top]` の中に留まる）。これは U8-6 の決定を超える `Step` の変更なので、決定を待つ（推奨）。**（決定 `e2292b02` で下限を足して閉じた。下の「sp の一周」。以下 (1) の記述は下限を足す前のもの）**`Sig.Pre` の `stack ≤ sp₀` があるので領域自体はラップしない。
- (2) 下げるとき。`gained` は「古い sp では `stackAt` でなく、新しい sp では `stackAt`」、つまりスタック領域のバイト `x` で `新 sp ≤ x < 旧 sp`。`lost` と合わせて `Havoc.mem` は、sp をまたいだバイトを両方向で解放する。sp が変わらなければ何も動かない（`Perm.Havoc.eq_of_sp` は両方の場合を扱う）。入口では領域の全バイトが sp より下なので、最初の `addi sp, -16` が届いたバイトを任意の値にする。

### 妥当性とフレーム

- 主張が変わらないもの：`Exec.hw_safe`、`hw_final`、`hw_terminates`、`VerifiedImg.hw`、`Step.loaded`、`Step.frame`、`Reach.frame`、`VerifiedImg.frame`、`HwStep.toStep`、`Step.toHw`（いずれも宣言の主張を `git diff` で確かめた）。`HwStep.toStep` の仮定は同じ状態からの `Step` で、そこに `spOk` が入っているので、機械の結果にも `spOk` が移る。`Step.frame` は解放されるバイトがすべて `P.stk` にあること（`lost.1.1`、`gained.2.1`）を使う。
- 変わったもの：`Step.inv` は結論に `P.spOk (s₁.reg Reg.sp)` を足した（`∃ s₁, exec = some s₁ ∧ P.spOk (s₁.reg Reg.sp) ∧ P.Havoc s s₁ s'`）。`Step.exec` の引数が 1 つ増えたので、手書きの `.exec` を作るテスト（`TypedTests/RV32Spec.lean`、`RV32Frame.lean`）に `spOk` の証明を足した。

### 健全性

`Holds`（`Sound/Basic.lean`）に 2 つのフィールドを足した。

- `spLe : ∀ x, f.spVar = some x → (s.reg Reg.sp).toNat ≤ ι x`：sp は入口の sp（`ι x`）を超えない。`Step` の `spOk`（`top` は入口の sp）はここから出る。
- `slotsAbove : ∀ p ∈ S.slots, ∀ x, f.spVar = some x → (s.reg Reg.sp).toNat ≤ ι x + p.1`：どのスロットも現在の sp 以上にある。sp を下げても、残るスロットのバイトは「得た」バイトに入らない（旧 sp 以上なので `¬ gained` の前半が偽）。

保つ仕組み。`Holds.setReg` は `rd ≠ sp` を要求し、sp を書く規則は `Holds.setReg_gen` を使う（新しい sp が `ι x + c`、`c ≤ 0`、残すスロットが `c ≤ q.1` から、2 つの不等式を出す）。ストアが作る新しいスロットは `stack_access` の `sp ≤ アドレス` から。`sub_sound`（辺の部分型）は `spVar` が保護変数なので `ι` を替えても同じ値。`Holds.havoc` は、スロットのバイトが `lost` にも `gained` にも入らないことを仮定する形にした。`succs_sound` の結論は `P.spOk (s1.reg Reg.sp)` を足し、sp を書かない規則は `Holds.sp_le_entry`（`spLe` と `spVar_some`）で、sp の規則は `ι x + c ≤ ι x` で示す。`return` は `kept_eq` の `sp = 入口の sp`。`spVar_some` は `structOk` の `regVar.map (·.1) = keptRegs` から出る。検査器の規則と記録の形は変えていない。

### 実証

`TypedTests/RV32Frame.lean`（`lake env lean` で約 6 s）。

- `Raise.raise_not_meets`：`c.addi sp, 16; ret` は `frame` の署名を満たさない。入口の sp に 16 を足した結果は上限より上で、`Step` がなく、最初の命令で止まる。公理は `propext`、`Quot.sound`。
- `Lower.lower_not_meets`：`c.addi sp, -16; c.lwsp s0, 8(sp); c.addi sp, 16; ret` は `frame` の署名を満たさない。まだ誰も書いていない `sp₀ - 8` の語は、下げた命令が「得た」バイトなので任意の値を取れる。1 にした実行は s0 = 1 で返り、入口の s0（0）に反する。公理は標準の 3 つ。
- 既存：`frame_meets`、`loop_meets`、`frame_frame` は新しい `Step` で通る。`Relower.relower_not_meets` は `spOk` の引数を足して通る。`TypedTests/RV32Spec.lean` の `meets`（`stack 0` の `c.jr ra`）は入口の sp で返るので、今も `Meets`。

### テストと時間（手元、macOS arm64）

- `lake build`（全体、`Sound/` の `Holds` を変えた後）：約 1 分 45 秒、643 ジョブ。`TypedTests.RV32Frame` は `lake env lean` で約 6 s（15 s の上限の内）。`sorry`、`admit`、`axiom`、`native_decide` の grep は 4 件のまま。
- `safe prove`：`nc_sum`（11.1 s）、`nc_qmul`（1.8 s）、`nc_pixel_index`（2.0 s）、`vListInitialiseItem`（1.8 s）、`vListInitialise`（1.9 s）が `proved`（公理は標準の 3 つ）。`nc_sum_contradiction.ann` は `REJECTED [sig]`。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --locked --release -p nocompiler-cli --test rv32`：14 件成功（約 15 s）。`cargo test -p nocompiler-typed`：全スイート成功（`rv32_lean` 約 48 s）。`cargo test --workspace --lib --bins`、`cargo fmt --check`、`cargo clippy -D warnings`：問題なし。

### 設計案との違い、残ること

- 検査器（Rust も Lean も）は変えていない。U8-5 のあと、検査器のスロットの規則（`relower` の拒否）は健全性の証明に必要な部分で、定理の穴を塞ぐ部分ではない。U8-6 でも同じで、入口の sp より上へ上げる sp の書き込み（`c ≤ 0`）の拒否は、定理だけでも成り立つ。
- 前提（`trust.md`）：割り込みの退避領域が `stack n` の外（`[sp₀ - n, sp₀)` より下）にあること、red zone を使わないこと、割り込みが sp より数として下にだけ書くこと。（足し算でラップした sp を通す穴は、下の「sp の一周」で閉じた。）
- U9 の注意：`Core.Reach.lift` の `hdet` は、callee の `lost` と `gained` が caller の `lost` と `gained` の部分集合であることを要る。callee の `top` は呼び出し時の caller の sp で、caller の `top` 以下なので、callee の `spOk` は caller の `spOk` を含意するはずだが、これは確かめていない（推測）。

### sp の一周（下限、決定 `e2292b02`）

上限だけの `spOk` には穴が残っていた。`sp₀` が 2^32 に近い（例 `0xFFFFFFF0`）と `addi sp, sp, 16` で sp が 0 になり、これは上限以下なので通る。モデルでは領域の全バイトが「sp 以上」になりスロットが残るが、実機では割り込みの退避領域が 2^32 の手前（スタック領域）へラップして重なりうる。決定どおり、下限を足した。

```lean
-- 前（上の「信頼の根拠の変更」の `spOk`）
def Perm.spOk (P : Perm) (sp : Word) : Prop := sp.toNat ≤ P.top.toNat
-- 後
def Perm.spOk (P : Perm) (sp : Word) : Prop := P.stk.base.toNat ≤ sp.toNat ∧ sp.toNat ≤ P.top.toNat
```

- `Sig.Pre` の `stack ≤ sp₀` で領域はラップせず、`base.toNat = sp₀ - stack`。sp は常に数として `[sp₀ - stack, sp₀]` にある。足し算で 2^32 を超えてラップした sp、引き算で 0 を割った sp、領域の下端より下へ下げた sp は、どれも `Step` にならない（止まる）。「ラップの穴は ISA の事実（RAM の位置）に頼る」という前提は不要になり、`trust.md` から外した。
- `Holds.spLe` を「`sp ≤ sp₀` かつ `sp₀ - stack ≤ sp`」に強めた（`Sound/Basic.lean`）。下半分は sp の規則の `-stack ≤ c` と、入口の `sp = sp₀` から出る。ほかの規則は sp を変えない。`Spec.spOk_of_bounds`（`Spec.lean`）が `spOk` を 2 つの不等式から作る。`Holds.sp_le_entry` は `Holds.sp_in_bounds` に替えた。`Step.inv` や適合性とフレームの主張は変わらない。
- 実証（`TypedTests/RV32Frame.lean`、`lake env lean` で 6.5 s）。`Stuck.first_stuck`：最初の命令の結果の sp が `spOk` を満たさなければ、そのコードは署名を満たさない。`Stuck.raise_wrap_not_meets`：`sp₀ = 0xFFFFFFF0`、`c.addi sp, 16; ret`、`stack 16`。結果の sp は 0 で、上限以下だが下端 `0xFFFFFFE0` より下なので `Step` がない（上限だけなら `Step` があった）。`Stuck.lower_below_base_not_meets`：`c.addi sp, -32; ret`、`stack 16`、sp が下端より下。公理は `propext`、`Quot.sound`。
- 手元の結果：`lake build` 通過、grep は 4 件、`safe prove` は 5 関数が `proved`（`nc_sum` 18.3 s、`nc_qmul` 10.1 s、`nc_pixel_index` 3.7 s、`vListInitialiseItem` 16.4 s、`vListInitialise` 10.5 s。同じ手元で上の値より遅いのは実行時の負荷による）、`nc_sum_contradiction.ann` は `REJECTED [sig]`、CLI の rv32 は 14 件、`nocompiler-typed`、workspace の lib/bins、fmt、clippy は問題なし。
- 残る前提：割り込みの退避領域が `stack n` の外にあること、red zone を使わないこと、割り込みが sp より数として下にだけ書くこと。ラップは上の下限で閉じた。

## U9a の完了

CI run `47284511239`（`2d289328`）で全ジョブ成功（`core` 18 分）。

2026-12-04。U9 の最初の単位（セグメントの列の `Code`、イメージの一致の補題、生成する `def code` の形）を実装した。コミットは `lean(rv32/U9a)` 1 件、`rust(rv32/U9a)` 1 件、`docs(rv32/U9a)`（この記録）。検査器の規則、`Meets`、`Spec`、`Step` の関係（`Step`、`HwStep`、`Perm`）は変えていない。CI は走らせていない（push していない）。

### 信頼の根拠の変更（`RV32/Step.lean`）

```lean
-- 前
structure Code where
  base : Word
  halves : Array Half
def Code.fetch (c : Code) (pc : Word) : Option Decoded :=
  let off := (pc - c.base).toNat
  if off % 2 = 0 then c.halves[off / 2]?.bind fun lo => decodeAt lo c.halves[off / 2 + 1]? else none
def Code.mem (c : Code) (x : Word) : Prop := (x - c.base).toNat < 2 * c.halves.size
def Code.Loaded (c : Code) (m : Word → Byte) : Prop :=
  ∀ i (h : i < c.halves.size), read16 m (c.base + BitVec.ofNat 32 (2 * i)) = c.halves[i]
-- 後
structure Seg where
  base : Word
  halves : Array Half
def Seg.fetch / Seg.mem / Seg.Loaded   -- 前の Code の 3 つの定義そのまま、Seg について
structure Code where
  segs : List Seg
def Code.fetch (c : Code) (pc : Word) : Option Decoded := c.segs.findSome? fun g => g.fetch pc
def Code.mem (c : Code) (x : Word) : Prop := ∃ g ∈ c.segs, g.mem x
def Code.Loaded (c : Code) (m : Word → Byte) : Prop := ∀ g ∈ c.segs, g.Loaded m
```

- `Protected c P := ∀ x, P.writable x → ¬ c.mem x`（式は変えず、`c.mem` が全セグメントの和になったので、どのセグメントのバイトも書き込めない、という意味になる）。`aligned c.base 2`（`Step.toHw`、`Exec.hw_safe`、`VerifiedImg.hw` の前提）は `Code.Aligned c := ∀ g ∈ c.segs, aligned g.base 2` に替えた。
- 重なりの扱い：セグメントの重なりを禁じず、先頭から見て命令が取れた最初のセグメントを採る（`findSome?`）。理由は、健全性が重なりを要らないこと。`fetch` が採ったセグメントは `Loaded` により載っているので `Code.fetchMem_eq` は通る。重なる 2 つが食い違えば `Loaded` が偽になり、定理の前提が成り立たない（空虚になるが偽にはならない）。禁止すると、すべての補題に離散性の仮定が付く。U9b の Rust は、別々のシンボルからセグメントを作るので重ならず、重なりは `Code.fetch_eq_of_disjoint` の仮定として、使う所で述べる。
- 32 ビット命令の後半の parcel は同じセグメントの次の parcel に限る。セグメントの末尾の前半は命令にならない（`TypedTests/RV32Image.lean` に例）。
- 1 セグメントのイメージは前と同じ振る舞い：`Seg.fetch`、`Seg.mem`、`Seg.Loaded` は前の `Code` の定義そのもの。既存のテストは `Code.single base halves`（`RV32/Image.lean`、信頼の根拠の外）と `Code.setHalf` で書き直した。証明は、`TypedTests/RV32Adequacy.lean` の `loaded`（セグメントを 1 つ取り出す 3 行を足した）と `aligned_base` を除いて変えていない。

### イメージの一致の補題（`RV32/Image.lean`、新規、信頼の根拠の外）

```lean
theorem Step.iff_of_fetch {c c' : Code} {P : Perm} {s s' : State}
    (h : c.fetch s.pc = c'.fetch s.pc) : Step c P s s' ↔ Step c' P s s'

theorem VerifiedImg.congr_fetch {α : Type} {c c' : Code} {D : Dom} {entry : Word} {sp : Spec α}
    (h : ∀ pc, D.mem pc → c.fetch pc = c'.fetch pc) (hv : VerifiedImg c D entry sp) :
    VerifiedImg c' D entry sp

theorem Meets.congr_fetch {c c' : Code} {D : Dom} {entry : Word} {T : TokEnv} {σ : Typed.Sig}
    (h : ∀ pc, D.mem pc → c.fetch pc = c'.fetch pc) (hm : Meets c D entry T σ) :
    Meets c' D entry T σ
```

`Reach.congr_fetch` と `Exec.congr_fetch` が途中の補題。`Core.Reach.lift` は使えない（その `hs` は `inD` に関係なく全状態で成り立つことを要るが、`Step` は `D` の外の pc では画像に依る）ので、`Reach` の帰納法で直接示した。U9b が使う形として、あと 4 つ：

- `Meets.of_seg`：`g ∈ c.segs`、`D` に他のどのセグメントも触れない、`Meets ⟨[g]⟩ D …` から `Meets c D …`。1 つの関数を自分のセグメントだけで検査し、callee や caller と並べたイメージへ移す。
- `Code.fetch_eq_of_disjoint`、`Code.fetch_eq_of_only`、`Seg.fetch_eq_none_of_not_mem`：その部品。

`TypedTests/RV32Image.lean`：`nc_qmul`（フラッシュ `0x4200626e`）と `nc_pixel_index`（IRAM `0x40801888`）を 1 つの 2 セグメントのイメージにし、それぞれの `Meets`（`qmul_meets`、`pixel_meets`）を `Meets.of_seg` で移す（公理は標準の 3 つ）。`fetch` は両方のセグメントで命令を返し、間の SRAM と各セグメントの終わりの先では `none`。`Protected` は、2 つのセグメントの間（`0x40a00000`）の 64 バイトを書き込める許可で成り立ち、IRAM のセグメントに重なる許可では成り立たない。前者は、2 つを含む連続した 1 つの範囲のイメージでは成り立たない（範囲が間を含む）。

### 変えた定理の主張

- `Adequacy.lean`：`Protected` の式は同じ。`Code.loaded_preserved` は `Seg.loaded_preserved` から。`Step.toHw`、`Exec.hw_safe`、`VerifiedImg.hw` の `hb : aligned c.base 2` が `hb : c.Aligned`。`Code.fetchMem_eq`（`Step.lean`）は `Seg.fetchMem_eq` から。ほかの主張（`HwStep.toStep`、`hw_run`、`hw_final`、`hw_terminates`、`Step.loaded`、`Step.frame`、`Frame.lean`）は文面が同じ。
- `Sound/Sat.lean`：`satOk` はイメージのセグメントごとに、アドレス空間に収まること、読み書きの範囲と離れていること、スタック領域と離れていることを調べる。`pre_sat` の主張は同じ（`Protected c …` は全セグメント）。1 セグメントでは前の式と同じ。
- `Sound/Word.lean`：`fetch_len` は `Seg.fetch_len` から。

### Rust

- `Code.lean()`（`nocompiler-rv/src/rv32_elf.rs`）：`({ segs := [{ base := 0x…#32, halves := #[…] }] } : NoCompiler.RV32.Code)`。Rust の `Code`（1 つの関数のバイト）は変えず、1 セグメントのイメージの描画とした。`witness.rs` の `image` は `segments` に替え、`Protected` の検査と離れの事実（`apart_facts`）をセグメントごとに回す。1 セグメントなので結果は同じ。
- `lean.rs` の定理の文面（`chk`、`meets`、`pre_sat`、`proved`）は同じ。`safe prove` の監査はモジュールの文面を比べるので、`def code` の行だけが変わる。

### テストと時間（手元、macOS arm64）

- `lake build`（全体、647 ジョブ）：通過。`TypedTests/RV32Image.lean` は `lake env lean` で約 0.5 s。`sorry`、`admit`、`axiom`、`native_decide` の grep は 4 件のまま。
- `safe prove`：`nc_sum`（12.6 s）、`nc_qmul`（1.8 s）、`nc_pixel_index`（1.9 s）、`vListInitialiseItem`（1.6 s）、`vListInitialise`（1.7 s）が `proved`（公理は標準の 3 つ）。`nc_sum_contradiction.ann` は `REJECTED [sig]`（Lean は走らない）。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --locked --release -p nocompiler-cli --test rv32`：14 件成功（約 23 s）。`-p nocompiler-typed`：全スイート成功（約 78 s、`rv32_lean` 35 s）。`-p nocompiler-rv`：`rv32_elf` の 12 件（Lean が `code.lean()` を受理し、`Code.fetch` が Rust の復号と同じ長さを返す 2 件を含む）と、`rv32_semantics` の Lean だけの 4 件は成功。`decode`（`decoder_agrees_with_llvm_mc`、手元の LLVM 23 によるベースラインの失敗）と、`rv32_semantics` の qemu の 2 件（`ld.lld`、qemu がないので、`NOCOMPILER_REQUIRE_RV32_ORACLES=1` では失敗、なしでは `SKIPPED`）は手元では測れていない（未実行、合格に数えない。CI の `core` で走る）。
- `scripts/rv32/check-decode.py`：通過（32 ビット 100000 件、圧縮 28492 件、差 0）。
- `cargo test --workspace --lib --bins`（約 36 s）、`cargo fmt --all --check`、`cargo clippy --release --workspace --all-targets -- -D warnings`：問題なし。

### 設計案との違い、残ること

- U9b-1 の `Reach.bind` に当たる補題の前提、`Core.Reach.lift` の `hdet`（callee の `lost`、`gained` が caller のそれの部分集合）は変えていない。U9a では要らない。
- Rust のイメージはまだ 1 関数 1 セグメントである。複数のシンボルからセグメントを作ること（`function` を複数回呼んで並べる）は U9b-3。
- 重なるセグメントと、32 ビット命令がセグメントの境にまたがる場合は、`Code.fetch` が「なし」を返すだけで検査器は何も言わない。U9b でセグメントを作る側が、重ならないことを `Meets.of_seg` の仮定として示す。

## U9b の完了

CI run `47296038053`（`589c12b6`）で全ジョブ成功。`core` は 28 分（U9a の run `47284511239` では 18 分）。Lean のビルドと検査の段階が 538 秒から 836 秒に増えたが、RV32 に関係しない RV64 / AArch64 の段階も 3〜4 割遅くなっており、増分のどれだけが U9b によるかは切り分けていない。上限は 40 分。

2026-12-04。閉じた集合 (i)（呼び出し元と、推移的なすべての callee を同じ実行ですべて証明する）を実装した。結果は `proved`、仮定した callee はない（台帳の `callees_assumed: []`）。コミットは `lean(rv32/U9b-1)`、`lean(rv32/U9b-2)`、`lean(rv32/U9b-3)` 2 件、`rust(rv32/U9b-3)` 2 件、`docs(rv32/U9b)`（この記録を含む）。RV64 と AArch64 は変えていない。CI は走らせていない（push していない）。

### 合成補題（U9b-1、`RV32/Call.lean`、信頼の根拠の外）

callee の run は、callee の許可が呼び出し元の許可に入っていれば、呼び出し元の run の一部になる。`Perm.Nest Pg P`：callee の各範囲が呼び出し元の範囲の 1 つに入り（読み取り専用は読み取りか書き込みの範囲に、書き込みは書き込みの範囲に）、callee のスタック領域が呼び出し元のスタック領域に入る（どちらも 2^32 に届かない）。`Step.nest_up`（`Pg` の許す `Step` は `P` の `Step`）と `Step.nest_down`（callee の run の状態から出る `P` の `Step` は `Pg` の `Step`。`Reach` が全後続を数えるのに要る）が部品。

```lean
theorem Reach.bind {c : Code} {Pg P : Perm} {Dg D : Dom} {Q₁ Q₂ : State → Prop} {s : State}
    (h : Reach c Pg Dg Q₁ s) (hN : Pg.Nest P) (hD : Dg.sub D) (hsp : Pg.spOk (s.reg Reg.sp))
    (k : ∀ s', Q₁ s' → Reach c P D Q₂ s') : Reach c P D Q₂ s

theorem VerifiedImg.call {α : Type} {c : Code} {Dg D : Dom} {entry : Word} {sp : Spec α} {P : Perm}
    {Q : State → Prop} {s : State} (hg : VerifiedImg c Dg entry sp) (a : α)
    (he : Entry Dg entry s) (hpre : sp.pre a s) (hn : sp.stack ≤ (s.reg Reg.sp).toNat)
    (hD : Dg.sub D) (hN : (sp.perm a s).Nest P)
    (k : ∀ s', sp.Done a s s' → (∀ x, ¬ (sp.perm a s).writable x → s'.mem x = s.mem x) →
      Reach c P D Q s') : Reach c P D Q s
```

havoc の条件（RV64 の `Core.Reach.lift` の `hdet`、callee の `lost`、`gained` が caller のそれの部分集合）の扱い：`Reach.bind` は `Pg.spOk (s.reg sp)` を run に沿って持ち回る。`Step` は結果の sp が `spOk` の範囲にあることを要るので、callee の run の sp は callee の下端と上端の間に留まる。その間では `Pg` と `P` の `lost`、`gained` は同じ集合になる（`Nest.lost_rev`、`Nest.gained_rev`）。だから `nest_up` と `nest_down` が両方向で成り立つ。`hdet` の形の仮定は足していない。

手書きの 2 セグメント（`c.jal` で葉を呼ぶ関数）への当てはめは `TypedTests/RV32Call.lean` の前半（`jal_prog`、`caller_meets`）。別のファイルにはしていない。

### 呼び出しの規則と健全性（U9b-2、`RV32/Check.lean`、`RV32/Sound/Call.lean`、`Prog.lean`）

- `Fn.callees : List (Word × Sig × Dom)`（既定は空）、`Instr.effect` の `call`（`jal ra`、`jalr ra`）と `auipc rd imm`、`Fn.fullDom := f.dom ++ f.callees.flatMap (·.2.2)`。
- 規則（`Fn.callAfter`）：

```lean
def callAfter (k : Nat) (S : Ty) (i : Instr) : Option Ty :=
  match f.callTarget k S i with
  | none => none
  | some t =>
    match f.callees.lookup t with
    | none => none
    | some (g, Dg) =>
      match callInst S g with
      | none => none
      | some θ =>
        if calleeSigOk g && decide (t.toNat % 2 = 0) && Dom.apart f.dom Dg &&
            (g.inRegs.all fun p => match S.reg p.1 with
              | some e => f.entEq S e (p.2.subst θ)
              | none => false) &&
            f.ent S (g.pre.subst θ) && f.callStackOk S g then
          some (f.afterCall S g θ)
        else none
```

  `callTarget` は `jal` の目標、または `jalr` で、レジスタの型が定数のときの `(定数 + off) & ~1`。`callInst` は callee の各パラメータ `y` に、`in` が `int(y)` と書くレジスタの型を当てる。`callStackOk` は sp が 16 の倍数、現在の sp が `sp₀` 以下、callee の `stack` が呼び出し元の `stack` に収まること。`afterCall` は `out` のレジスタに callee の型（`out` の変数は新しい変数）、`sp`、`gp`、`tp`、`s0`〜`s11` とスロットはそのまま、出口の制約を事実に足し、他のレジスタ（`ra` を含む）は型なし。`calleeSigOk`：capability なし、`partial` でない、`in` が `ra` でなく、すべての変数が範囲内。
- 健全性：`call_sound`（`Reach c P D (fun s2 => Lands …) s`）は、jal/jalr を 1 歩進め、`VerifiedImg.call` で callee の run を呼び出し元の run に入れ、次の点の型を `Lands` で示す。`point_sound` に D と callee の `Meets` の仮定（`hcalls`）を足し、`Fn.check_sound_in`（一般の形）を作った。`Fn.check_sound` は callee なしの形で、引数が 1 つ増えた（`hnc : f.callees = []`）。生成する単独関数のモジュールは `fn.check_sound code T chk rfl` になった。
- `Prog.ok c fs`：各 `f` が `f.check c`、その callee の表のすべての項が `fs` の後ろのどれかと入口、署名、全領域が同じ。呼び出し元が先で、自分や前の関数への呼び出しはない（再帰なし）。`Prog.sound`：`Prog.ok c fs = true → ∀ f ∈ fs, Meets c f.fullDom f.entry T f.sig`。`Prog.check_of_mem`（U9b-3）：`f ∈ fs` の各 `f` は `f.check c`。
- `TypedTests/RV32Call.lean`（`lake env lean` で 3.2 s、15 s 以下）：`realtime_getres` と `esp_system_get_time_resolution` の実バイト（`espImg`、2 セグメント）で両方の `Meets`（`getres_meets`、`timeRes_meets`）、`jal` で葉を呼ぶ手書きの例、負例（callee のスタックが収まらない、`s0` を戻さない callee、表にない番地、表の領域が callee のものでない、呼び出し時の sp が 16 の倍数でない、callee の領域が呼び出し元と交わる）がすべて `check = false`（`Prog.ok` が偽のものを含む）。公理は標準の 3 つ。

### セグメントの離れ（U9b-3、`RV32/Image.lean`）

`Code.Disjoint c`：どのセグメントも 2^32 を越えず、どの 2 つも離れている（`Seg.allApart`）。`Code.exists_loaded c (h : c.Disjoint = true) : ∃ m, c.Loaded m`：離れていれば `findSome?` の `byteAt` で作るメモリがイメージを載せる。つまり `Code.Loaded` は成り立ちうる。生成するモジュールは `theorem disjoint : code.Disjoint = true := by decide +kernel` と `theorem loaded : ∃ m, code.Loaded m` を述べ、各関数の `proved_i` に `∃ m, code.Loaded m` を含める。離れていない（同じ関数の別名、重なった範囲）イメージではモジュールが Lean で通らない（`TypedTests` ではなく `crates/nocompiler-typed/tests/rv32_lean.rs` の `lean_decides_a_closed_set` が、同じセグメントを 2 つ入れたモジュールを Lean が拒否することを確かめる）。`satOkIn img D w` は `D = fullDom` で ra が全領域の外にあることを言い、`Fn.pre_sat_in` が `D` を取る（`Fn.pre_sat` は `D = f.dom` の系）。

### Rust（U9b-3）

- `rv32_elf::Image`（セグメントの列、`lean()`、`overlap()`）と `function_symbols`。
- 検査器：規則を `check.rs` に移した（`call_after`、`after_call`、`call_stack_ok`、`callee_sig_ok`、`auipc`）。拒否は `[call]` で、命令の位置と理由を言う：集合にない関数（シンボル名が分かればそれを挙げ、`--function` を足すよう言う）、ROM の領域（`0x40000000`〜`0x407fffff`）、自分自身、値が定数でないレジスタ越しの呼び出し、capability か `partial` の callee、パラメータを運ぶ `in` のない callee、終わらない callee（`ensures false`。Lean の規則はこれを受理するが、Rust は拒否する。Rust は絞り込みなので安全側）、引数の型、入口の制約、スタックが合わない呼び出し。
- `check_set`：各関数のバイトを読み、命令から呼び出しの番地を拾って（`call_targets`。`jal ra` と、`auipc` の定数を `jalr` が使うもの。これは表に入れる候補を選ぶだけで、実際の呼び出しは型で検査する）呼び出しの順（`callee_first_order`、循環は `REJECTED [set]`）で callee から検査し、callee の署名と全領域を呼び出し元の表に入れる。結果は呼び出し元が先（`Prog.ok` の順）。
- `lean::set_module`、`lean::audit_set`：上の定理（`disjoint`、`chk`、`loaded`、各関数の `meets_i`、`pre_sat_i`、`proved_i`、全体の `proved`）の本文を固定し、監査する。`safe prove` が報告させる公理は `proved` の分。1 つの関数で呼び出しがないものは、これまでのモジュールと定理のまま。
- 証人（`witness::find_in`）：読み書きの範囲とスタックを全セグメントから離し、ra を全関数の全領域の外にする。
- CLI：`safe check|prove ELF --function A --ann A.ann --function B --ann B.ann …`。n 番目の `--function` が n 番目の `--ann` に対応する（数が違えば終了コード 3）。出力は関数ごとに 1 行（`checked` と `proved`）。台帳は関数ごとの項目に `callees_proved` と `callees_assumed: []`。
- 固定ファイル：`tests/rv32/fixtures/{realtime_getres,monotonic_getres,esp_system_get_time_resolution}.ann`。

### 実証（手元、macOS arm64）

3 つの関数（`realtime_getres`、`monotonic_getres`、`esp_system_get_time_resolution`）を 1 つの集合として `safe prove` した結果は 3 行とも `proved`（`closed set of 3`、公理は標準の 3 つ、7.4 s。2 関数の集合は 2.7 s で、最初の冷えた実行は 26.6 s だった。時間の大半はファイルの読み込み）。モジュールは `rv32_set_realtime_getres.lean`（`--log-dir`）。既存の 5 関数は `safe prove` で `proved`（`nc_sum` 12.9 s、`nc_qmul` 1.9 s、`nc_pixel_index` 2.0 s、`vListInitialiseItem` 1.7 s、`vListInitialise` 1.9 s）、`nc_sum_contradiction.ann` は `REJECTED [sig]`（Lean は走らない）。集合に入れない呼び出しは `realtime_getres: REJECTED realtime_getres+0x16 (0x420058b2): [call] the call goes to `esp_system_get_time_resolution` (0x408002c4), which is not in the closed set: …`（終了コード 1）。

### テストと時間（手元、macOS arm64）

- `lake build`（全体、657 ジョブ）：通過（2 分 10 秒、差分のビルド）。`sorry`、`admit`、`axiom`、`native_decide` の grep は 4 件のまま。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --locked --release -p nocompiler-cli --test rv32`：16 件成功（テストの時間は約 24 s。追加は 2 件で、Lean を使うのは 3 関数の集合の 1 件だけ。CI で足すのはその約 7 s）。
- `-p nocompiler-typed`：全スイート成功（`rv32_check` 32 件、`rv32_lean` 2 件で 38 s。追加は `lean_decides_a_closed_set` 約 11 s。ずれた sp の証人、重なったセグメント、表の領域が違う `Prog.ok` が Lean で通らないことを含む）。`-p nocompiler-rv --test rv32_elf`：15 件成功（追加 3 件、Lean を使うのは約 1 s）。
- `cargo test --workspace --lib --bins`（約 37 s）、`cargo fmt --all --check`、`cargo clippy --release --workspace --all-targets -- -D warnings`：問題なし。

### 設計案との違い、残ること

- callee の署名の形（`calleeSigOk`）は狭い：capability なし、`partial` でない、パラメータはすべて `in` のレジスタが `int(y)` として運ぶ。callee のスタックは呼び出し元の `stack` に収まる必要がある。
- 末尾呼び出し、値が分からないレジスタ越しの呼び出し、ROM、終わらない関数への呼び出し、再帰は拒否する（前の決定どおり）。(n1) の「型の事実で到達不能な経路だけ受理」は、事実が偽を含む点を無条件に受理する規則を足していないので、入っていない。ROM と周辺レジスタ、終わらない関数は U9c 以降。
- `Fn.check_sound` の引数が 1 つ増えた（`hnc`）。callee のある関数の `Meets` は全領域（`fullDom`）で述べる。
- 呼び出しの番地を拾う `call_targets` は命令を順に読む簡単な走査で、分岐の合流をまたいだ `auipc` の定数を拾いうる。外れても、表に使われない項が 1 つ増えるだけで、呼び出しの可否は型で決まる。
- ELF の関数シンボルの境界（アドレスと大きさ）を関数のバイトとしている。同じ関数の別名は重なるので拒否する。`ET_REL`（再配置前）の関数は、番地が 0 から始まり呼び出しの再配置が未解決なので、集合に入れても意味がない（呼び出しのない関数だけ従来どおり）。
- 実機の関数のうち、callee が閉じるもの（周辺レジスタ、ROM、`__assert_func` に触れない）に限る。本文の上の見積もり（36 関数、上限）はこの範囲のもの。

## U9c の完了

CI run `47309542681`（`8b5fcfca`）で全ジョブ成功（`core` 24 分）。

2026-12-04。callee の契約を証明せずに仮定する (ii) を実装した。結果は `proved_assuming`。コミットは `lean(rv32/U9c)`、`rust(rv32/U9c)`、`docs(rv32/U9c)`（この記録を含む）。RV64 と AArch64 は変えていない。CI は走らせていない（push していない）ので、`core` の時間は未測定。

### 定理の形（`RV32/Check.lean`、`RV32/Sound/Prog.lean`、信頼の根拠の外）

```lean
def Prog.okA (c : Code) (A : List (Word × Typed.Sig × Dom)) : List Fn → Bool
  | [] => true
  | f :: fs =>
    f.check c &&
    (f.callees.all fun p =>
      (fs.any fun f' => f'.entry == p.1 && f'.sig == p.2.1 && f'.fullDom == p.2.2) ||
      (A.any fun a => a.1 == p.1 && a.2.1 == p.2.1 && a.2.2 == p.2.2)) &&
    Prog.okA c A fs

theorem Prog.soundA (c : Code) (T : TokEnv) (A : List (Word × Typed.Sig × Dom))
    (hA : ∀ p ∈ A, Meets c p.2.2 p.1 T p.2.1) :
    ∀ (fs : List Fn), Prog.okA c A fs = true → ∀ f ∈ fs, Meets c f.fullDom f.entry T f.sig
```

`Prog.sound` は `A = []` の系になった（`Prog.ok_eq_okA`）。閉じた集合の生成物の文面は変わらない。証明は `Prog.sound` と同じ形で、callee の表の項が `fs` にあれば `Prog.soundA` の帰納法の仮定、`A` にあれば `hA` を使う。`Fn.check_sound_in` と `VerifiedImg.call` はそのままで、仮定した callee の領域は `fullDom` に入り、バイトは `code` のセグメントなので、`Code.Disjoint`、`Code.exists_loaded`、`Dom.apart`（呼び出し元の領域と callee の領域が離れている）、`pre_sat_in`（`Prog.checkA_of_mem`）が閉じた集合と同じに働く。生成するモジュールの文（`lean::set_module`）は次のとおり。`hA` は `meets_i`、`proved_i`、`proved` の文にだけあり、`pre_sat_i` にはない。

```lean
def assumed : List (NoCompiler.RV32.Word × NoCompiler.Typed.Sig × NoCompiler.RV32.Dom) :=
  [(0x408002c4#32, asig_0, [(0x408002c4#32, 6)])]
theorem chk : NoCompiler.RV32.Prog.okA code assumed prog = true := by decide +kernel
theorem meets_0 (T : NoCompiler.RV32.TokEnv)
    (hA : ∀ p ∈ assumed, NoCompiler.RV32.Meets code p.2.2 p.1 T p.2.1) :
    NoCompiler.RV32.Meets code fn_0.fullDom fn_0.entry T fn_0.sig :=
  NoCompiler.RV32.Prog.soundA code T assumed hA prog chk fn_0 (by simp [prog])
```

テキストの監査（`lean::audit_set(text, n, assumed)`）は、`hA` の文（`lean::ASSUME_HYP`）を 3 つの定理に逐語で固定し、`def assumed` と各 `def asig_k` を検査器が書いたとおりの文面で 1 回ずつ要る。`asig_k` は `.ann` のヘッダから解いた署名で、出力に出す `SYM@ADDR: SIG` と同じ元から作る。

### TypedTests と取り外しの例

`lean/TypedTests/RV32Call.lean` に追加（`lake env lean` で 2.8 s から 6.8 s）：`realtime_getres` を `esp_system_get_time_resolution` を仮定して受理する `assuming_ok : Prog.okA espImg timeResAssumed [getres] = true`、`getres_assuming`（`hA` を開いたままの `Meets`）、`timeRes_assumption`（同じバイトの閉じた集合の `Meets`、`timeRes_meets`、から `hA` を示す）、`getres_discharged`（`hA` を外した無条件の結果）。負例は `Prog.okA` が偽になる 4 つ（仮定なし、署名違い、領域違い、番地違い）。公理は標準の 3 つ。つまり、実在の callee について `hA` は偽ではなく、閉じた集合の経路で外せる。

### Rust と CLI

- `--assume SYM=FILE.ann`（`safe check` と `safe prove`。複数可）。`--function`/`--ann` の位置による対応を変えないために別のオプションにした（指示の例 `--assume SYM --ann SYM.ann` からの逸脱）。`FILE.ann` はヘッダの署名だけを読み、以降は無視する（`infer::signature`）。`=` の無い値は終了コード 3。
- 出力：`NAME: proved_assuming (assumes SYM@0x408002c4: fn SYM [] out a0: int(1000) stack 0; [proved set of N: ...; calls ...; ]theorem ...; axioms ...; T s)`。仮定は 1 回の定理の仮定なので、実行の全関数が同じ語と同じ一覧を持つ。終了コードは `proved` と同じ 0。RV64 の `safe prove` も仮定の有無で終了コードを変えない（`--allow-assumptions` は `compile` のフロントエンドのオプションで、`safe prove` にはない）ことに合わせ、`--assume` を書いたこと自体を了承とみなした。語を見ない呼び出し側は仮定を区別できない。`--out` の行は `result: proved_assuming` と `assumes`（`name`、`address`、`signature`、`bytes`）、台帳は `status: proved_assuming` と `evidence.callees_assumed` に同じ項目、`callees_proved` はその実行で証明した callee だけ。
- 仮定した callee の使われ方：そのバイトを `Image` の最後のセグメントにし、呼び出し元の表に `(名前、入口、署名、自分のバイトだけの領域)` を入れる。仮定した callee を呼ぶ関数がない（`call_targets` で見つからない）と `[assume] no function of the set calls it` で拒否する。`--function` と `--assume` の同名、ELF にバイトがない callee（ROM。関数シンボルがない、大きさ 0）も拒否する。ROM の番地への呼び出しは `[call]` のまま拒否する（`rv32_check` の既存のテストが `ROM region` の文言を固定している）。
- 発見法（`rv32::assume::screen`、証明ではなく、定理の一部でもない）。callee のシンボルの範囲の命令について、次をすべて見る。(1) すべての parcel が RV32IMC の命令にデコードできる（リテラルプール、データ、モデルにない命令、CSR は拒否）、(2) `lui`/`auipc` が `0x60000000..0x7fffffff`（周辺レジスタの窓。ESP32-C61 の周辺は `0x600cffff` まで）の定数を作らない、(3) 呼び出し（`jal`/`jalr` でリンクするもの）と、`ret`（`jalr x0, 0(ra)`）以外のレジスタ経由のジャンプがない、(4) 分岐とジャンプの行き先がシンボルの中の命令の先頭で、制御が末尾から外へ落ちない、(5) 入口から `ret` に着ける経路があり、入口から着ける全命令から `ret` に着ける（無限ループ、トラップ、`j .` を拒否）。見えないもの：ポインタ越しの周辺レジスタ、RAM から読んだ番地、終わるが終わらないかもしれないループ、署名にない領域へのアクセス、`stack` の値の誤り。(5) は到達可能性という命令の並びの性質で、「必ず戻る」の証明ではない。
- フィクスチャでの拒否：`rtc_clk_xtal_freq_get`（`lui a5, 0x60096`）は周辺、`check_lock_nonzero`、`esp_clk_xtal_freq`、`__assert_func` は呼び出しがある、`abort` はレジスタ経由の `jalr`、`esp_rom_printf` はバイトがない。「戻る経路がない」の拒否はフィクスチャの実関数では確かめていない（呼び出しも周辺もなく戻らない関数が見つかっていない）。手書きの parcel 列の単体テスト（`rv32::assume::tests`）で確かめた。

### テストと時間（手元、macOS arm64）

- `lake build`（657 ジョブ、差分）：通過（1 分 18 秒）。`sorry`、`admit`、`axiom`、`native_decide` の grep は 4 件のまま。
- `NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --locked --release -p nocompiler-cli --test rv32`：18 件成功（22〜29 s。追加は 2 件で、Lean を使う `safe_prove_assuming_a_callee_says_proved_assuming` が単独で約 13 s（Lean の確認、`safe check`、`safe prove` 1 回）、Lean を使わない拒否のテストが 0.2 s）。
- `-p nocompiler-typed`：全スイート成功（`rv32_check` 34 件（追加 `an_assumed_callee_is_in_the_image_and_the_table_but_not_in_the_set` と `the_text_audit_pins_the_assumption`）、`rv32_lean` 2 件で約 40 s。`lean_decides_a_closed_set` に、仮定した callee のモジュール（受理）、仮定の領域違い、閉じた集合の `chk` に仮定した callee を載せたもの、の 3 つを同じ Lean の実行に足した）、単体テスト `rv32::assume::tests` 5 件。`-p nocompiler-rv --test rv32_elf`：15 件成功。
- `cargo test --workspace --lib --bins`（75 s）、`cargo fmt --all --check`、`cargo clippy --release --workspace --all-targets -- -D warnings`：問題なし。
- `safe prove`：単独の 5 関数（`nc_sum`、`nc_qmul`、`nc_pixel_index`、`vListInitialise`、`vListInitialiseItem`）と 3 関数の閉じた集合は `proved`、`nc_sum_contradiction.ann` は `REJECTED [sig]`（終了コード 1、Lean は走らない）。`realtime_getres` を `--assume esp_system_get_time_resolution=...` で `proved_assuming`（2.3 s、冷えた初回は 12.9 s）。`realtime_getres` と `monotonic_getres` を同じ仮定で `proved_assuming`（2 関数）。
- CI への追加は、Lean を使うテストの約 13 s、`rv32_lean` の追加分（約 1〜2 s）、`TypedTests/RV32Call.lean` の約 4 s で、合わせて 20 s 弱と見込む（未測定）。

### 設計案との違い、残ること

- CLI の形が違う：`--assume SYM=FILE.ann`。理由は上のとおり。
- 発見法は、仮定した callee が呼び出しを持つことを拒否する（設計案は「周辺レジスタに触れず必ず戻る」だけ）。callee の契約は callee 自身のバイトの上で述べるので、呼び出しがあると `Meets` の領域が足りず仮定が偽になるため。呼び出しを持つ callee は仮定できない。そのような callee は、その callee の callee と合わせて `--function` で与えて証明する。
- 仮定した callee の署名は `callee_sig_ok`（capability なし、`partial` でない、`in` が `int(y)` で運ぶ）に従う。呼び出し元の規則は閉じた集合と同じなので、callee の署名が借用を持つ関数は呼び出せない。
- `proved_assuming` の仮定は、道具が確かめない。P4（終わらない）と P5（周辺レジスタ）の callee では偽になり、結果は空虚になる。発見法で見える場合だけ拒否する。
- 仮定の一覧は定理の外に出る：出力と台帳に並ぶ `SYM@ADDR: SIG` は Rust が `.ann` から作ったもので、監査は Lean の `def assumed` と `asig_k` をその文面に固定するので、出力と定理の仮定はずれない。ただし、出力の `SIG` の文字列は `.ann` のヘッダの写しで、Lean の署名（`asig_k`）の整形ではない。
- `Meets` の `T`（トークンの意味）は定理の `T` と仮定の `T` が同じ。仮定した callee は `T` に依らない署名しか持てない（トークンのない署名）ので、実用上は問題にならない見込み（確かめていない）。
- 仮定した callee どうしの呼び出し（callee が別の仮定した callee を呼ぶ）、callee の callee を仮定の領域に含めること、末尾呼び出しとレジスタ経由の呼び出しは扱わない。
