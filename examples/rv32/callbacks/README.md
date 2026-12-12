# RV32 で関数ポインタを渡す例（U25b）

[callbacks.c](callbacks.c) を Clang と LLD で ELF32 にし、4 関数を一緒に証明する。
外から呼ぶ `run` は 4 バイト境界にある読み取り可能な 1 ワードを借り、
16 バイトのスタックを使えることを要求する。入口で関数ポインタを仮定しない。
`run` の機械語が 2 つの関数の番地を作り、`dispatch` の入口契約を満たす。

| 関数 | 検査する動作 |
| --- | --- |
| [run](run.ann) | `a1` に `read_word`、`a2` に `increment` の番地を入れて `dispatch` へ飛ぶ |
| [dispatch](dispatch.ann) | +0 の `c.jr a2` で `increment` を末尾呼び出しする |
| [increment](increment.ann) | +4 の `c.jalr a1` で `read_word` を呼び、戻り値に 1 を足す |
| [read_word](read_word.ann) | `a0` が指す 4 バイトを読む |

証明するのは入口契約の下でのメモリ安全性と復帰である。戻り値の型は
`int` であり、値の計算が C と等価であることまでは主張しない。
ESP-IDF のファームウェアとは別の小さな ELF なので、既存のカバレッジには加算しない。

## 再実行

Lean プロジェクトをビルドした後、リポジトリ直下で実行する。
Clang と LLD のパスは `CLANG`、`LD_LLD` で指定できる。

```sh
NOCOMPILER_REQUIRE_RV32_ORACLES=1 cargo test --locked --release -p nocompiler-cli \
  --test rv32 safe_prove_follows_callbacks_from_c -- --exact
```

[CLI テスト](../../../crates/nocompiler-cli/tests/rv32.rs) は一時ディレクトリで
`-O2 -ffreestanding -march=rv32imc -mabi=ilp32` を使ってコンパイルし、
`.reader` を `0x42000000`、`.transform` を `0x42000040`、`.text` を
`0x42000080` に配置する。コンパイラが間接呼び出しを消したり位置を変えたり
したときは、生成された命令列と注釈のラベルを照合する。

4 関数の `proved`、集合のメンバー、各呼び出し先、公理
（`propext`、`Classical.choice`、`Quot.sound`）を確認する。次の変更は
それぞれ単独で `safe check` が拒否する。

- `dispatch` の借用だけを 3 バイトに縮めると、`increment` に 4 バイトを貸せない。
- 同じオブジェクトを `.reader` だけ 4 バイト後ろに移してリンクし直すと、
  `increment` の `a1` の契約と `target read_word` が一致しない。
