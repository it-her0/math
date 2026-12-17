# コラッツ予想と数論の研究ノート

コラッツ写像を繰り返して得られる整数の列は、別の空間で起きている運動を整数に射影したものだろうか。この問いを出発点に、3進数の空間で過去の軌道をどこまで復元できるか、通常の写像とほとんどの整数で一致しても収束の様子は変わるかを調べた。関連する訂正ノートと、数論の研究から生まれた2編も公開する。

**通常のコラッツ予想は未解決であり、ここに証明・反証は含まれない。** 全5稿で研究、証明の検討、英文執筆に OpenAI の AI を使用した。いずれも未査読で、証明の正しさや世界初の結果かどうかは確定していない。

## 英文原稿

| # | テーマ | 原稿 | Lean 補遺 |
|---|---|---|---|
| 1 | 3進シラキュース系のエントロピーと逆軌道の復元 | [PDF](collatz/entropy/main.pdf) ・ [TeX](collatz/entropy/main.tex) | なし |
| 2 | 密度1でコラッツ写像と一致する計算可能な写像族の到達問題 | [PDF](collatz/density/main.pdf) ・ [TeX](collatz/density/main.tex) | なし |
| 3 | Mori のメルセンヌ数判定に対する q = 5 の反例 | [PDF](collatz/mori/main.pdf) ・ [TeX](collatz/mori/main.tex) | [MoriFive](collatz/mori/MoriFive.lean) |
| 4 | 定量的部分空間定理における大きな解の被覆数 | [PDF](number-theory/frame/main.pdf) ・ [TeX](number-theory/frame/main.tex) | [5ファイル](number-theory/frame/lean/) |
| 5 | アダマール間隙をもつ S 単数級数の代数関係 | [PDF](number-theory/hadamard/main.pdf) ・ [TeX](number-theory/hadamard/main.tex) | なし |

## 検証への参加

各稿の主張と確認が必要な箇所は、[コラッツ関連3稿](collatz/README.md)と[数論2稿](number-theory/README.md)にまとめた。誤りや先行研究にお気づきの方は、[Issues](https://github.com/it-her0/math/issues) に原稿名、定理番号や該当箇所、疑問点や反例、関連文献などをお寄せください。

Lean 4.36.0 で形式化したのは、3稿目の帰還写像や整数係数関数の固定等式などと、4稿目の組合せ論的な補題などに限られる。複素ヒルベルト空間での議論や部分空間定理の主定理は形式化していない。

- [コラッツ関連3稿の組版と MoriFive の検証手順](collatz/README.md#再現)
- [数論2稿の組版手順](number-theory/README.md#再現と投稿前の確認)
- [部分空間定理の Lean 補遺と検証手順](number-theory/frame/lean/README.md#reproduce-the-checks)

## English summary

Could integer Collatz orbits be projections of dynamics in another space? This repository collects five AI-assisted, unreviewed manuscripts on Collatz dynamics and number theory. None resolves the classical Collatz conjecture. Priority is unconfirmed, and the Lean supplements check only selected arguments in papers 3 and 4. Please report proof gaps, counterexamples, or prior work in [Issues](https://github.com/it-her0/math/issues).
