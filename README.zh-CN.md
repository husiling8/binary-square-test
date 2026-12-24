# 算术张量几何中的二元方形检验

[![Lean verification](https://github.com/husiling8/binary-square-test/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/husiling8/binary-square-test/actions/workflows/lean.yml)

**岚清（Lanqing）** · 独立研究者 · 预印本 v1 · 2026 年 12 月 24 日

[中文论文](paper/binary-square-test-zh.pdf) · [英文论文](paper/binary-square-test.pdf) · [English](README.md) · [引用信息](CITATION.cff)

**定理 1.1 肯定地回答了 [Eto 问题 7.13](https://hexagonmath.org/pdf/2612.04265v4#page=45) 的二元情形。** 沿正方形的两条对角线各放置一个二元恒等张量。给所得张量的 16 个分量分别加上任意偶数，每个 flat 对它的取值都保持不变。原来为零的分量也可以改变。

## Lean 4 形式化核验

上方徽章显示 GitHub Actions 在主分支上的最近一次核验状态。点击徽章可查看具体提交和日志。

**本机重建通过** · Lean 4.24.0 · 重建 82 个模块 · 核查 489 条具名结果的公理依赖

[逐项对照论文和 Lean](docs/FORMALIZATION.md) · [复现步骤](docs/REPRODUCE.md) · [核验记录](docs/VERIFICATION.md)

| 数学结论 | Lean 声明 |
| --- | --- |
| 定理 1.1，平移不变的有理 preflat | [`AT14.squareTest`](lean/SquareTest.lean#L42) |
| Eto 问题中四类泛函的坐标推论 | [`AT14.etoBinary`](lean/Translation.lean#L41) · [按位置给出的条件](lean/Translation.lean#L48) |
| [Eto 注 7.14](https://hexagonmath.org/pdf/2612.04265v4#page=46) 中 $W_2$ 的取值 | [`AT14.examplePrice`](lean/PaperExample.lean#L18) |

按[复现说明](docs/REPRODUCE.md)备好固定版本的依赖后，在仓库根目录用 PowerShell 7 运行

```powershell
& ./verify.ps1
```

本机重建使用已有的 Mathlib 缓存。预印本仍待独立复核，尤其要核对外部定义与坐标假设的对应。ChatGPT 和 Codex 完成了主要数学推导，详见[研究分工与核验范围](docs/CONTRIBUTIONS.md)。

## 定理陈述

设 $Q$ 为任意二元素集。按左、右、下、上的次序取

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

参见[证明概览](paper/binary-square-test-zh.pdf#page=2)和[命题 6.3](paper/binary-square-test-zh.pdf#page=8)。第 1 节比较了本文方法与 Nilsson 的相关下界。

## 引用与反馈

岚清（Lanqing），《算术张量几何中的二元方形检验》，预印本 v1，2026 年。

以[英文稿](paper/binary-square-test.tex)为准，[中文稿](paper/binary-square-test-zh.tex)沿用相同的命题编号。指出数学问题时，请注明版本、命题和有疑问的步骤。报告复现问题时，请附上工具版本和首条报错，并隐去个人路径。

## 许可

论文、图示和说明文字采用 [CC BY 4.0](LICENSES/CC-BY-4.0.txt)，Lean、PowerShell 和 Python 代码采用 [MIT](LICENSES/MIT.txt)。授权限于许可人有权授予的权利。第三方材料、署名及使用范围见[许可说明](LICENSE.md)。
