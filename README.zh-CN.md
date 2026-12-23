# 算术张量几何中的长条泛函与二元方形检验

**岚清（Lanqing）** · 独立研究者 · [引用信息](CITATION.cff)

[English](README.md) · [中文论文](paper/AT14-zh.pdf) · [英文论文](paper/AT14.pdf) · [复现说明](docs/REPRODUCE.md) · [论文与 Lean 对照](docs/FORMALIZATION.md) · [人机协作声明](docs/CONTRIBUTIONS.md)

**AT14 · 讨论稿 0.3 · 2026 年 12 月 23 日**　仓库包括中英文论文、LaTeX 源文件与 Lean 4 形式化证明。本版尚未完成第三方独立验收。主要数学推导由 ChatGPT 和 Codex 完成，详见[人机协作声明](docs/CONTRIBUTIONS.md)。

## 只保留奇偶性，取值还会相同吗？

沿正方形的两条对角线各放置一个二元恒等张量，取二者的张量积。现在允许给全部 16 个分量分别加上任意偶数，原来为零的分量也可以改变。每个 flat 的取值还会保持不变吗？

**在二元情形下，答案是肯定的。** 这回答了 [Eto 问题 7.13](https://hexagonmath.org/pdf/2612.04265v3#page=38) 的二元情形。设 $Q$ 为任意二元素集，按左、右、下、上的次序取

$$
y_{\mathrm{sq}}=((-1,0),(1,0),(0,-1),(0,1)),\qquad
(X_Q)_{ii'jj'}=\delta_{ii'}\delta_{jj'}.
$$

定理 1.1 表明，平面上任一平移不变的有理 preflat $F$ 都满足

$$
U\in\mathbb Z^{Q^4},\quad U\equiv X_Q\pmod 2
\quad\Longrightarrow\quad F(U;y_{\mathrm{sq}})=4\log 2.
$$

这里逐项取模，对数为自然对数。结论适用于原问题所列的四类泛函。本文未处理更大的字母表，也未去掉一般 preflat 的平移不变性假设。

## 证明的关键

把张量写成算子 $R$，使其沿一行逐列作用，由此定义长条泛函 $w$。第一个比较不等式涉及不变子空间与商空间，第二个涉及按指定次序叠放两行。在二维空间上，用交替形式缩并相邻因子，就能把这两个不等式转化为斜率估计。对任意正整数 $m,n$，同一个中心行满足

$$
2-\frac{1}{m}-\frac{1}{n+1}\leq w(R)\leq
\exp\!\left(\frac{F(U;y_{\mathrm{sq}})}{2}-\log 2\right)\leq 2.
$$

辅助序列可以随区间改变，中心行的 $w(R)$ 始终固定。让区间两端分别延伸，即得等式。

- **阅读证明**可先看[第 2 页](paper/AT14-zh.pdf#page=2)，再看[第 8–9 页](paper/AT14-zh.pdf#page=8)的命题 6.3 和定理收尾。第 1 节还比较了 Nilsson 的相关下界。
- **核查命题**可直接查看 [`squareTest`](lean/SquareTest.lean#L42)、[`etoBinary`](lean/Translation.lean#L41) 和 [`siteBinary`](lean/Translation.lean#L48)。[逐项对照表](docs/FORMALIZATION.md) 列出了仍需人工判断的数学对应。
- **重建证明**请先按[复现说明](docs/REPRODUCE.md)准备固定版本的依赖。依赖位于默认位置时，在仓库根目录打开 PowerShell 7，运行下列命令。

```powershell
& ./Verify-AT14.ps1
```

完整流程从源码重建 82 个项目模块，审计 489 条具名结果。形式化证明覆盖二元主等式和四类泛函的坐标推论。原文定义如何对应到这些坐标条件，仍需读者核对。

## 材料与交流

以[英文稿](paper/AT14.tex)为准，[中文稿](paper/AT14-zh.tex)的定理编号与其一致。两者共用 [`paper/`](paper/) 中的两幅矢量图。岚清与 ChatGPT、Codex 在证明推导、写作和形式化工作中的分工见[人机协作与版本说明](docs/CONTRIBUTIONS.md)。

讨论数学问题时，请注明版本、命题编号和具体的推理步骤。反馈复现问题时，请附操作系统、Lean 版本、出错模块及首条错误信息，并删去个人路径。

## 使用许可

论文、图示和说明文档采用 [CC BY 4.0](LICENSES/CC-BY-4.0.txt)。Lean、PowerShell 和 Python 代码采用 [MIT](LICENSES/MIT.txt)。两项许可仅覆盖本项目有权许可的部分。引用论文或图示时，请注明岚清（Lanqing）、题名和版本。第三方材料、授权范围和引用示例见[许可说明](LICENSE.md)。
