[AT14](../README.md) · [中文首页](../README.zh-CN.md) · [Paper ↔ Lean](FORMALIZATION.md)

# Human–AI collaboration and version history

## Contributions

Lanqing (岚清) is the pen name of the independent researcher who initiated and coordinated AT14. Lanqing helped select the problem and decide which approaches to pursue, arranged proof reviews, contributed to the revisions and ran the Lean verification locally.

OpenAI's ChatGPT and Codex carried out the main mathematical derivations, including the construction of the strip functional, the two comparison inequalities and the discrete concavity argument. They also contributed to literature searches, manuscript preparation and Lean implementation. This work involved AI in the discovery and development of the proof.

Lanqing’s role does not imply an independent human derivation of every step. Readers can examine the argument in the [paper](../paper/AT14.pdf) and the exact hypotheses in the [Lean source](FORMALIZATION.md). The use of these tools implies no endorsement by their provider or by any institution.

## Scope of review

The local Lean checks cover the binary equality and coordinate statements. Identifying the paper's abstract spaces with coordinates and interpreting the external definitions remain mathematical tasks for readers. The separate review package was prepared for draft 0.1. Independent verification of draft 0.3 is pending. No claim of journal peer review is made.

| Draft | Changes relevant to verification |
| --- | --- |
| 0.1 | Reference version for the third-party review materials and the Lean correspondence work. |
| 0.2 | Expanded the proof outline, interpolation and copying arguments, Proposition 5.1, the order of stacking and the slope estimate. Added the second diagram. |
| 0.3 | Clarified the comparison with Nilsson, products on a common placement using empty fibres and the intertwining identity in Proposition 6.3. |
| 0.3 discussion copy | Aligned the square notation and contributions in both languages. Added the reference to Eto v3, the first-page AI disclosure and the [license notices](../LICENSE.md). This copy identifies the author as Lanqing. The mathematical sections retain the statements and proofs of the respective 0.3 texts. |

The 102 files in [`lean/`](../lean/) match the Lean inputs supplied with the 0.1 review materials byte for byte. This establishes source continuity. The expanded prose still requires its own review.

## 人机协作与版本说明

岚清（Lanqing）是本项目独立研究者使用的数学研究笔名。岚清发起并组织这项独立研究，参与选题、决定研究路线的取舍，安排证明复核，参与论文修订并亲自在本机运行 Lean 验证。

OpenAI 的 ChatGPT 和 Codex 完成了主要数学推导，包括构造长条泛函、推导两个比较不等式和建立离散凹性论证。它们也参与了文献检索、论文撰写和 Lean 代码编写。AI 参与了证明思路的发现和发展。

上述分工不代表研究者已独立推导每一个步骤。读者可以自行检查[论文](../paper/AT14-zh.pdf)和 [Lean 声明中的准确假设](FORMALIZATION.md)。使用这些工具不代表取得了工具提供方或任何机构的背书。

本机形式化核验覆盖二元主等式和四类泛函的坐标推论。把抽象空间写成坐标、将外部文献中的定义与形式化条件逐项对应，仍需数学判断。第三方复核材料依据 0.1 准备，0.3 尚未完成独立验收。本文未宣称通过期刊同行评议。

| 版本 | 与复核相关的变化 |
| --- | --- |
| 0.1 | 第三方复核材料和 Lean 命题对照所用版本。 |
| 0.2 | 展开证明概览、插值与复制、命题 5.1、叠放次序和斜率估计，新增第二幅图。 |
| 0.3 | 说明与 Nilsson 的区别、通过空纤维在共同放置下使用乘法公理的理由，以及命题 6.3 的交织恒等式。 |
| 0.3 讨论稿 | 统一两种语言的方形记号和研究分工说明，补引 Eto 第三版，增加首页 AI 说明和[许可声明](../LICENSE.md)。本版以岚清（Lanqing）署名。数学正文保留相应 0.3 稿的陈述和证明。 |

[`lean/`](../lean/) 下的 102 个文件与 0.1 复核材料中的 Lean 输入逐字节一致。它们说明核验所用的源码沿用至今。展开后的纸面论证仍需要另行核对。
