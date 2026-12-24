[Overview](../README.md) · [中文首页](../README.zh-CN.md) · [Run the checks / 复现](REPRODUCE.md)

# Paper ↔ Lean · 论文与形式化证明对照

[English PDF](../paper/binary-square-test.pdf) · [中文 PDF](../paper/binary-square-test-zh.pdf) · [Final audit / 最后阶段审计](../lean/AuditJoint.lean)

[Verification record / 核验记录](VERIFICATION.md)

## Read the quantifiers first · 先看量词

In [`AT14.squareTest`](../lean/SquareTest.lean#L42), the paper's alphabet $Q$ is the Lean type `α`. The Lean variable `Q` denotes the functional. The hypotheses are [`PreflatRules`](../lean/Preflat.lean#L34), [`ShiftLaw`](../lean/Preflat.lean#L49), cardinality two and the following entrywise condition.

```lean
∀ i j v w, ∃ k : ℤ, U i j v w = (if i = j ∧ v = w then 1 else 0) + 2*k
```

The integer can vary with all four indices. Negative entries and changes off the original support are allowed. The conclusion evaluates the original tensor, with the coordinates ordered left, right, bottom, top.

论文中的字母表 $Q$ 在 Lean 中写作 `α`，Lean 的 `Q` 表示泛函。除字母表基数为二和上述逐项同余外，主定理还要求坐标规则和平移不变性。每组下标可取各自的整数，允许负值，也允许改变原支撑之外的项。结论按左、右、下、上的次序计算原张量的取值。

The hypotheses of [`etoBinary`](../lean/Translation.lean#L41) list four alternatives. [`siteBinary`](../lean/Translation.lean#L48) gives the same numerical conclusion under three alternative coordinate conditions and does not require homogeneity. In the example, `exampleMod` checks the congruence for $W'_2$. The letter swap `exchangeW` transfers its value to $W_2$.

`etoBinary` 的假设列出四种情形。`siteBinary` 在三种坐标条件之一成立时给出相同的数值结论，无需齐次性。例子中 `exampleMod` 检查 $W'_2$ 的同余条件，`exchangeW` 给出交换字母的等式，由此得到 $W_2$ 的取值。

## Statement index · 命题索引

All declarations below are in the `AT14` namespace. The numbers are those of preprint v1 in both languages. / 下表沿用中英文预印本 v1 的命题编号。所有声明均位于 `AT14` 命名空间。

| Paper / 论文 | Lean declarations / 源码 | What to inspect / 核对重点 |
| --- | --- | --- |
| Thm 1.1 | [squareTest](../lean/SquareTest.lean#L42) · [squareEntries](../lean/SquareTest.lean#L28) | Arbitrary binary alphabet, original price / 任意二元素集与原取值 |
| Thm 1.1, four classes | [etoBinary](../lean/Translation.lean#L41) · [siteBinary](../lean/Translation.lean#L48) · [TwoLetterConclusion](../lean/FourClasses.lean#L12) | Disjunction of coordinate laws / 四种来源的坐标条件 |
| §1 example, Rem 6.2 | [exchangeW](../lean/PaperExample.lean#L12) · [examplePrice](../lean/PaperExample.lean#L18) · [orderExample](../lean/PaperExample.lean#L34) | Exchanging letters and reversing products / 换字母与反序乘积 |
| Lem 2.1 | [laurentLeading](../lean/Laurent.lean#L70) | Vanishing after summing by total degree / 按总次数合并后消去 |
| Lem 3.1 | [euclidCopy](../lean/Plane.lean#L28) | Extra length of the detour / 绕行多出的长度 |
| Def 4.1 | [atHeight, stripValue](../lean/StripLimit.lean#L22) · [columnLimit](../lean/StripLimit.lean#L39) · [heightLimit](../lean/StripLimit.lean#L78) | Length limit before height limit / 先取长度极限，再取高度极限 |
| Lem 4.2 | [oneColumnGL](../lean/PaperBounds.lean#L32) · [heightAndColumn](../lean/PaperBounds.lean#L37) | Dimension one, positivity at finite height / 一维情形与有限高度的正性 |
| Prop 5.1 | [invariantComparison](../lean/Invariant.lean#L37) · [Intertwines](../lean/ColumnGL.lean#L17) | Injection, surjection and the two intertwining laws / 单射、满射与两条交织式 |
| Prop 5.2 | [star](../lean/StackEntries.lean#L26) · [wideStarPrice](../lean/WideStack.lean#L71) · [orderedStack](../lean/StackFinish.lean#L8) | First the lower row, then the upper / 先作用下行，再作用上行 |
| Lem 6.1 | [binaryOrbit](../lean/Orbit.lean#L86) · [orderedCancel](../lean/Blocks.lean#L71) | One orbit on all integers, same inverse in each step / 一条双向轨道，每步共用同一个逆 |
| Prop 6.3 | [actualFiniteStrip](../lean/PaperBounds.lean#L49) · [Symmetry](../lean/Symmetry.lean) · [Window](../lean/Window.lean) | Finite interval, centre at index $m$ / 有限区间重标后中心为 $m$ |
| Thm 1.1, last step | [allWindows](../lean/Window.lean#L84) · [binaryStrip](../lean/Comparison.lean#L69) · [binarySquare](../lean/TypeFinish.lean#L85) · [squareTest](../lean/SquareTest.lean#L42) | A fixed central value across intervals / 不同区间共用中心取值 |

## What a successful run establishes

1. **Translation.** An early intermediate result takes a midpoint statement as input. [`provedMidpoints` and `flatTranslation`](../lean/Translation.lean#L33) supply the required special case for [`EtoFlat`](../lean/FlatLaws.lean#L56). No extra midpoint premise remains in `etoBinary`. A general preflat still needs `ShiftLaw`.
2. **Coordinate interfaces.** Compare [Eto v2](https://hexagonmath.org/2612.04265v2), Definitions 3.1, 3.2, 3.8 and §3.4, with [`EtoFlat` and `GAlp`](../lean/FlatLaws.lean#L56), [`GeometricSites`](../lean/EtoSites.lean#L10) and [`SpectralSites`](../lean/EtoSites.lean#L28). Check how coincident sites, empty fibres, wire normalization and positive width or spectral scale are handled. The formalization takes the relevant consequences as fields. It does not derive geometric width from its integral definition or construct the entire spectrum. [`restorePrice`](../lean/FourClasses.lean#L29) returns to the original price on the nonzero input.
3. **Proposition 5.1.** With bases chosen, check that the inclusion and quotient maps intertwine each vertical matrix coefficient. Lean obtains the comparison using a finite binomial estimate. The paper uses an entropy limit. The formal proof certifies the comparison without certifying each line of that alternative argument.
4. **Logic and scope.** The audit reports logical axioms underlying named results. Mathematical hypotheses are part of the theorem types. Read those types alongside the proof, especially when an intermediate result assumes strip laws. Neither larger alphabets nor an impossibility theorem for higher dimensions is covered.

## 通过检查后仍要判断什么

1. **平移条件。** 前期中间结论把中点命题作为前提。[共同中点与平移证明](../lean/Translation.lean#L33) 已从 `EtoFlat` 推出所需特例，最终的 `etoBinary` 无需另加中点假设。一般 preflat 仍需 `ShiftLaw`。
2. **四类坐标条件。** 请将 [Eto 第二版](https://hexagonmath.org/2612.04265v2) 的定义 3.1、3.2、3.8 及第 3.4 节，与[flat 和齐次条件](../lean/FlatLaws.lean#L56)、[几何和谱条件](../lean/EtoSites.lean#L10)逐项对应。重点核对同点合并、空纤维、二元线归一化和宽度或谱尺度的正性。Lean 从所需的坐标条件出发，未从积分定义推导几何宽度，也未构造整个谱空间。输入非零使 [`restorePrice`](../lean/FourClasses.lean#L29) 可返回原价格。
3. **命题 5.1。** 选基后要检查包含映射和商映射是否逐个交织竖向矩阵元。Lean 用有限二项式估计，正文用熵极限。两者的目标是同一比较式，机器核验没有逐行覆盖纸面的另一条推导。
4. **公理与范围。** 公理输出反映具名结果所用的逻辑公理，数学假设则写在声明类型中。检查中间结论时尤其要看其长条性质从哪里获得。本文未处理更大的字母表，也未证明高维情形必然失败。
