[Overview](../README.md) · [中文首页](../README.zh-CN.md) · [Paper ↔ Lean](FORMALIZATION.md)

# Human–AI collaboration

## Contributions

Lanqing (岚清) is the pen name of the independent researcher who initiated and coordinated this research. Lanqing helped select the problem and decide which approaches to pursue, arranged proof reviews, contributed to the revisions and ran the Lean verification locally.

OpenAI's ChatGPT and Codex carried out the main mathematical derivations, including the construction of the strip functional, the two comparison inequalities and the discrete concavity argument. They also contributed to literature searches, manuscript preparation and Lean implementation. This work involved AI in the discovery and development of the proof.

Lanqing’s role does not imply an independent human derivation of every step. Readers can examine the argument in the [paper](../paper/binary-square-test.pdf) and the exact hypotheses in the [Lean source](FORMALIZATION.md). The use of these tools implies no endorsement by their provider or by any institution.

## Formal verification and review

[Local verification record](VERIFICATION.md) · [Paper and Lean statements](FORMALIZATION.md)

The Lean proofs establish the binary equality and its coordinate consequences. Readers should check how the external definitions supply the formal hypotheses. The paper and Lean give different arguments for Proposition 5.1. Independent review of preprint v1 is pending.

**Version history.** This is the first preprint version. It retains the mathematical statements and proofs of internal version 0.3, with a shorter title and revised documentation. The earlier review materials were prepared for version 0.1. The 102 tracked inputs in [`lean/`](../lean/) are unchanged. The namespace `AT14` preserves the original theorem names for reproducibility.

## 人机协作

岚清（Lanqing）是本项目独立研究者使用的数学研究笔名。岚清发起并组织这项独立研究，参与选题、决定研究路线的取舍，安排证明复核，参与论文修订并亲自在本机运行 Lean 验证。

OpenAI 的 ChatGPT 和 Codex 完成了主要数学推导，包括构造长条泛函、推导两个比较不等式和建立离散凹性论证。它们也参与了文献检索、论文撰写和 Lean 代码编写。AI 参与了证明思路的发现和发展。

上述分工不代表研究者已独立推导每一个步骤。读者可以自行检查[论文](../paper/binary-square-test-zh.pdf)和 [Lean 声明中的准确假设](FORMALIZATION.md)。使用这些工具不代表取得了工具提供方或任何机构的背书。

## 形式化核验与复核

[本机核验记录](VERIFICATION.md) · [论文与 Lean 声明对照](FORMALIZATION.md)

Lean 证明覆盖二元主等式及相应的坐标推论。外部定义如何给出形式化假设仍需数学核对。命题 5.1 的正文论证与 Lean 证明采用不同方法。预印本 v1 尚待独立复核。

**版本沿革。** 这是第一个预印本版本。论文沿用内部 0.3 版的数学陈述和证明，缩短了题名并修订说明。早期复核材料以 0.1 版为准。[`lean/`](../lean/) 下的 102 个受版本控制的输入文件均未改动。保留 `AT14` 命名空间，便于按原声明名称核验。
