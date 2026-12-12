# U16：前に置かれた共有の末尾への後ろ向きの辺

2026-12-06。`-Os` の GCC は、戻りの命令列（エピローグ）を関数の途中に置き、後ろのコードからそこへ後ろ向きに飛ぶことがある。検査器はこれまで後ろ向きの辺をすべてループの辺として扱っていた。そのため、こうした関数はどの `.ann` でも `[rank]` で拒否されていた（`CTRL:back-tail`、[`coverage.md`](coverage.md)）。この単位で検査器の規則を広げる。

人間の制約：変えてよいのは検査器の規則だけ。信頼の根拠（`RV32/{Step,Spec,Isa,Compressed,Machine,Adequacy,Sem}.lean`）、共有の `Typed/`、`Core/` は変えない。

## なぜ今の規則は測度を求めるか

`Meets` は全正当性である。入口の契約を満たす状態から、関数は有限ステップで戻る（`Core.Reach` は帰納的に定義されていて、有限の実行しか表せない）。健全性の証明（`RV32/Sound/Main.lean`）は、点とその付値の組に階数（rank）を与え、受理された命令の 1 ステップごとに階数が整礎な順序で下がることを示す（`Core.Reach.wf`）。

階数は `Core.rank`（`Core/Rank.lean`）で、ループごとの成分を頭の順に並べ、最後に「関数の終わりまでの parcel 数」`size - k` を置いた辞書式のリストである。

- 前向きの辺（`k < k'`）：最後の成分が下がる。両端を含むループの測度は変わらない（`edgeOk0` が測度の変数の束縛を禁じる）。
- 後ろ向きの辺（`k' ≤ k`）：`size - k'` は増える。そこで、行き先がループの頭で、ループの区間が元を含み、そのループの測度が負でなく、辺で下がることを求める（`edgeOk0` の `back` の枝）。そのループより前の成分は変わらず、そのループの成分が下がる。

ループでない後ろ向きの辺には、この規則で示せる下がり方がない。行き先に `inv .. decreases ..` を書いても、ループの外から来る辺では `inv` の変数が束縛されず、パラメータは束縛し直せない（保護される変数）ので、測度が負でないことも下がることも導けない。

## ループでない後ろ向きの辺とは何か

`charge_pump_enable`（0x40800fe4、74 バイト）：

```
0x40801012  lw ra, 12(sp)      ← 末尾。前から 3 本、後ろから 2 本の辺が来る
0x40801014  lw s0, 8(sp)
0x40801016  addi sp, sp, 16
0x40801018  ret
0x4080101a  beq a5, zero, 0x40801012     ← 後ろ向き
  ...
0x4080102c  jal zero, 0x40801012         ← 後ろ向き
```

行き先 0x40801012 から先は 4 命令で `ret` に至り、元の 0x4080101a にも 0x4080102c にも戻れない。辺は 1 回の実行で高々 1 回しか通らないので、停止性は崩れない。崩れるのは証明の側で、階数が点の番号（番地の順）だけで決まることが原因である。

## 候補

1. **末尾の集合（採用）**。記録に「末尾」を点の集合の並びとして加える（`Fn.tails`）。各集合は、そこから出る辺がその集合の中に留まる（閉じている）。後ろ向きの辺は、行き先を含み元を含まない末尾があれば（末尾に入る辺）、測度を求めない。
2. **`join` の点への部分型付け**。行き先を `inv` ではなく `join` とし、辺では通常の部分型付けだけを確かめる。これは型の話で、停止性は与えない。辺を何度でも回る循環を `join` だけで受理すると `Meets`（停止）が偽になりうるので、単独では使えない。1 と組み合わせる（行き先の型は `join` か、1 本の辺から推論した型）。
3. **点の並べ替え（AArch64 の前例、`A64.Fn.tau`）**。記録に点の順列 τ を持たせ、「τ で上がらない辺」を後ろ向きとし、ループを τ の区間とする。末尾を τ の後ろに置けば同じ関数を受理できる。ただし、`structOk` で順列であることを確かめる費用（parcel 数の 2 乗の `contains`）がすべての関数にかかり、ループの区間の座標も τ に変わる。1 は、`tails = []` なら今と同じ判定のままで、既存の記録は何も変わらない。

1 と 2 の組み合わせを採る。2 の部分は既存の `join` と推論で足りる。

## 規則

`lean/NoCompiler/RV32/Check.lean`：

```lean
structure Fn where
  ...
  /-- (unit U16) The tails: sets of points that no edge leaves. -/
  tails : List (List Nat) := []

def entersTail (k k' : Nat) : Bool := f.tails.any fun T => T.contains k' && !T.contains k
def tailsClosed (k k' : Nat) : Bool := f.tails.all fun T => !T.contains k || T.contains k'

def edgeOk0 (k : Option Nat) (S S' : Ty) (k' : Nat) (θ : Subst) : Bool :=
  ...                                   -- これまでの範囲、束縛、部分型付け
  (match k with | some k => f.tailsClosed k k' | none => true) &&
  (if back then
    (match k with | some k => f.entersTail k k' | none => false) ||
    match f.loopAt k', k with ...       -- これまでのループの条件
   else true)
```

- 閉じていること（`tailsClosed`）：辺の元がある末尾に含まれるなら、行き先もその末尾に含まれる。
- 末尾に入る後ろ向きの辺（`entersTail`）：ループの頭も測度も求めない。束縛の制限（ループの測度の変数）は今までどおりかかる。
- 後ろ向きの辺がループの規則で確かめられるのは、行き先を含むどの末尾も元を含むとき（末尾の中の辺や、末尾に関係しない辺）だけである。末尾 A から、A が含む別の末尾 B（元を含まない）へ戻る辺は B に入る辺で、ループは要らない（`panic_soc_fill_info` の 2 段の末尾）。
- `structOk` には何も足さない。健全性に要るのは辺ごとの `tailsClosed` だけで、集合の形（区間であること、離れていること）は要らない。
- 死んだ型（U11）からの辺は、これまでどおり `edgeOk` の右の選言で受理され、この規則を通らない。

## 停止性の論証

階数の前に、末尾ごとの成分を 1 つずつ置く（`RV32/Sound/Main.lean` の `Fn.rk`）：

```
rk (k, ι) = [T₁ ∋ k ? 0 : 1, …, Tₘ ∋ k ? 0 : 1] ++ Core.rank spans size k ι
```

長さは `m + 2 × ループ数 + 1` で点によらないので、比較は今までどおり `Core.RankLt`（同じ長さのリストの辞書式順序、整礎は `Core.rankLt_wf`）でよい。`Core/` は変えない。

辺 `k → k'`（`edgeOk0` を通ったもの）について：

- 末尾の成分は各位置で増えない。`k ∈ T` なら `tailsClosed` から `k' ∈ T` で、どちらも 0。`k ∉ T` なら `k` の成分は 1 で、`k'` の成分は 0 か 1。
- 末尾に入る辺（`k' ∈ T`、`k ∉ T` となる `T` がある）：その位置で 1 から 0 に下がる。各位置で増えず 1 か所で下がる、同じ長さのリストは辞書式に小さい。後ろの `Core.rank` の部分はどうなってもよい。
- そうでない辺：各位置で増えず、下がる位置もないので、末尾の成分は等しい。このとき辺が後ろ向きなら `edgeOk0` の `back` の枝はループの条件で通っている。したがって `Core.rank_lt` の仮定がそのまま成り立ち、後ろの部分が下がる。

末尾の成分は 0 と 1 しか取らず、増えないので、末尾に入る辺は 1 回の実行で末尾の数より多くは通れない。これが「高々 1 回」の形式的な言い方である。

健全性の証明の変更：

| 補題 | 変更 |
| --- | --- |
| `edgeOk_sound`（`RV32/Sound/Basic.lean`） | `tailsClosed` の結論を加え、後ろ向きの結論を「末尾に入る、またはループの条件」にする |
| `tails_lex`、`tails_eq`（`RV32/Sound/Main.lean`） | 末尾の成分が下がる、または等しい |
| `land_sound` | 末尾に入る辺は末尾の成分で、そうでない辺は今までどおり `Core.rank_lt` で |

## 推論（Rust）

記録の `tails` は信頼しない手がかりで、`infer.rs` が作る。

- 後ろ向きの辺 `k → j`（分岐かジャンプ）のうち、`j` が `inv` の頭でないものについて、`j` から命令の後続（`succ_all`。Lean の `succs` の辺を必ず含む）でたどれる点の集合 `C(j)` を求める。`k ∉ C(j)` なら `C(j)` を末尾にする。`C(j)` は後続について閉じているので、`tailsClosed` は記録のどの辺でも成り立つ。
- `k ∈ C(j)` なら循環で、末尾にしない。その辺はループの規則で確かめられ、`inv` がなければ `[rank]` で拒否される。
- 型を前へ流す順序を階数の順にする。末尾の成分が大きい点から、同じ成分の中では番地の順に処理する。末尾に入る辺は「前向き」になり、行き先の型は、そこへ来るすべての辺（後ろから来る辺を含む）から作る。行き先に複数の辺が来るなら `join` を書く。
- この順序では、ループの頭へ戻る辺のほかはすべて後ろの点へ向かう。したがって、ある点の型を作るときには、そこへ来る辺（ループの辺を除く）の型がすべて出そろっている。

## 実装

信頼の根拠（`RV32/{Step,Spec,Isa,Compressed,Machine,Adequacy,Sem}.lean`）、共有の `Typed/`、`Core/`、RV64、AArch64 には差分がない。定理の文面も、`lean::audit` が固定する文面も変えていない。生成するモジュールの `Fn` に `tails := [...]` が加わるだけで、`tails` の既定値は `[]` なので、末尾のない関数の記録と判定は前と同じである。

| ファイル | 変更 |
| --- | --- |
| `lean/NoCompiler/RV32/Check.lean` | `Fn.tails`、`entersTail`、`tailsClosed`、`edgeOk0` の 2 つの連言 |
| `lean/NoCompiler/RV32/Sound/Basic.lean` | `edgeOk_sound` の結論（`tailsClosed`、後ろ向きの辺は「末尾に入る、またはループ」） |
| `lean/NoCompiler/RV32/Sound/Main.lean` | `Fn.tailRk`、`Fn.rk` の先頭、`tailRk_lex`、`tailRk_eq`、`land_sound` |
| `lean/TypedTests/RV32BackTail.lean` | 手書きの 10 バイトの関数の `Meets`。末尾なし、元を含む末尾、本物のループを末尾と呼ぶ 4 通りの記録が `check = false` |
| `crates/nocompiler-typed/src/rv32/check.rs` | `enters_tail`、`tail_left`、`edge_ok`（Lean と同じ真偽。拒否は `[rank]`） |
| `crates/nocompiler-typed/src/rv32/infer.rs` | 末尾の計算と、階数の順の型の流し方 |
| `crates/nocompiler-typed/src/rv32/lean.rs` | 2 つの記録の形に `tails := [...]` |

`sorry`、`admit`、新しい `axiom`、`native_decide` はない（grep は 4 件のまま）。

## テスト

- `lean/TypedTests/RV32BackTail.lean`：`bt_meets` の公理は `propext`、`Classical.choice`、`Quot.sound`。本物のループ（`c.addi a0, 1; c.j -2`）は、末尾なし、頭だけの末尾（ループの辺が末尾から出る）、ループ全体の末尾（後ろ向きの辺が末尾に入らない）、点ごとの末尾のどれでも `check = false`。
- `crates/nocompiler-typed/tests/backtail/mod.rs`：`back_tail`（末尾 1 つ）、`tail_chain`（末尾から別の末尾へ飛び込む 2 段。末尾は `[[2], [2, 4, 5]]`）、`loop_no_inv`（循環で `inv` がない。`[rank]`）。`rv32_check.rs` は推論した末尾、末尾を消した記録の `[rank]`、ループを末尾と偽る 4 通りの記録の拒否を確かめる。`rv32_lean.rs` は 3 つと `s_update_cache_state` を Lean にも判定させ、Rust と一致することを確かめる。
- `crates/nocompiler-cli/tests/rv32.rs` の `safe_prove_proves_backward_edges_into_a_tail`：`s_update_cache_state` と `charge_pump_enable` の集合を `checked`、記録に `tails := [[17, 19]]`、`s_update_cache_state` を `proved`。

## 実関数

`coverage.py` が U16 で候補になると予測した 14 関数（下の「数」）に `.ann` を書いた。手元（macOS arm64）の `safe prove` の結果で、公理はすべて `propext`、`Classical.choice`、`Quot.sound`。

| 関数 | 結果 | 秒 | `.ann` に要ったもの |
| --- | --- | --- | --- |
| `charge_pump_enable`（+ `efuse_hal_blk_version`） | `proved` | 42.9 | 末尾の頭に `join` |
| `s_update_cache_state` | `proved` | 3.5 | 末尾の頭に `join`。`abort` への後ろ向きの辺は入口の制約で死んだ辺（U11） |
| `spi_flash_chip_gd_detect_size` | `proved` | 12.6 | `join a0: int` と `join` |
| `spi_flash_chip_generic_detect_size` | `proved` | 2.4 | `join a0: int` と `join` 2 つ |
| `esp_ptr_executable` | `proved` | 2.0 | `join` |
| `memspi_host_read_data_slicer` | `proved` | 2.8 | `join a1: int, a2: int`、`join a0: int` |
| `memspi_host_write_data_slicer` | `proved` | 3.2 | 同上と `join a2: int` |
| `__bufio_setvbuf` | `proved` | 2.8 | `join a1: int, a3: int`、`join`、`join a0: int` |
| `vTaskGetSnapshot`（+ `xPortCheckValidTCBMem`、`xPortCheckValidListMem`、`esp_ptr_byte_accessible`） | `proved` | 4.7 | `join a0: int`、`join` |
| `panic_soc_fill_info`（+ `esp_cache_err_get_cpuid`、`esp_hw_stack_guard_get_fired_cpu`） | `proved` | 5.3 | `join` 2 つ、`join a0: int`。末尾が 2 段（`[[41, 42, 43, 44], [27, 28, 41, 42, 43, 44]]`） |
| `esp_mspi_get_alignment`（+ `esp_ptr_external_ram`、`esp_efuse_is_flash_encryption_enabled`） | `proved_assuming` | 2.6 | `efuse_hal_flash_encryption_enabled` を仮定した。そのループは `srli a5, a5, 1` で回り、`srli` の規則は結果に上限しか与えないので、測度が下がることを示せない（`inv` を書いて `[edge]` で拒否されることを確かめた） |
| `memcpy`、`strcmp`、`skip_to_arg` | 試していない | | 末尾とは別に、ループの不変条件が要る。`strcmp` と `skip_to_arg` はメモリの中身（NUL のバイト）で止まるループで、今の測度では書けないと推論した。`memcpy` は 4 つのループの不変条件が要り、この単位では書いていない |

10 関数が `proved`（集合の callee を除く）、1 つが `proved_assuming`。`esp_mspi_get_alignment` の集合と仮定の `.ann` を除いて、フィクスチャに置いた。

## 数

`coverage.py` では `CTRL:back-tail` を阻害要因から外し、後ろ向きの辺の数として数えるだけにした（`back_tails`）。末尾の判定は `infer.rs` と同じで、行き先から命令の後続でたどれる点に元が入らない辺である。

| 項目 | U16 の前 | U16 の後 |
| --- | --- | --- |
| 受理されうる関数（閉じた呼び出し集合） | 181 | 195 |
| `--assume` の callee も許したとき | 181 | 195 |
| 自己検査 | 通る | 通る |

増えた 14 関数は予測どおり（U15 の後の表の「増分 14」）。共有の末尾への後ろ向きの辺は 180 関数に 1078 本ある。U16 の前に `CTRL:back-tail` が最初の阻害要因だった 166 関数の、今の最初の阻害要因は `CALL` 74（`CALL:noreturn` 34、`CALL:rom` 21、`CALL:reg` 19）、`CALLEE` 28、`MEM` 25（`MEM:loaded-ptr` 15）、`FRAME` 13、`JUMP` 10、`TAIL` 2、なし 14。
