[Overview](../README.md) · [中文首页](../README.zh-CN.md) · [Reproduce / 复现](REPRODUCE.md) · [Statement map / 命题对照](FORMALIZATION.md)

# Lean 4 verification record · 形式化核验记录

**Preprint v1 · 24 December 2026 · Local rebuild passed / 本机重建通过**

The nine-stage run rebuilt all 82 project modules in a fresh output directory and checked the declarations at each stage. The [audit extract](lean-axioms.txt) contains exactly one line per audited declaration, including auxiliary lemmas. Its 489 lines are the original Lean dependency reports in run order. The extract omits paths, timestamps and other output.

本次在空的项目编译目录中重建了全部 82 个模块，完成九个阶段的检查。[逐条记录](lean-axioms.txt)按运行顺序保留 Lean 报告的 489 条公理依赖，每条对应一个具名声明，包含辅助引理。原始日志中的本机路径和其他输出未收入。

## Main results · 主要结论

```text
'AT14.squareTest' depends on axioms: [propext, Classical.choice, Quot.sound]
'AT14.etoBinary' depends on axioms: [propext, Classical.choice, Quot.sound]
'AT14.siteBinary' depends on axioms: [propext, Classical.choice, Quot.sound]
'AT14.examplePrice' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are logical dependencies. Read the mathematical assumptions in [`squareTest`](../lean/SquareTest.lean#L42), [`etoBinary`](../lean/Translation.lean#L41), [`siteBinary`](../lean/Translation.lean#L48) and [`examplePrice`](../lean/PaperExample.lean#L18). For a general preflat the argument uses `ShiftLaw`. For an `EtoFlat`, [`flatTranslation`](../lean/Translation.lean#L35) proves it. The formalization takes the relevant coordinate properties of the four classes as inputs.

上面列出的是逻辑公理依赖。数学假设写在各条定理的类型中。一般 preflat 须满足平移条件，`EtoFlat` 的平移条件则由 Lean 工程内部证明。四类泛函的形式化归约以对应的坐标条件为起点。原文定义与这些条件的对应、命题 5.1 正文采用的熵极限论证仍需人工审阅。

## Build inputs · 重建输入

| Item / 项目 | Value / 取值 |
| --- | --- |
| System / 系统 | Windows x64 · PowerShell 7.7.0 |
| Lean 4.24.0 | `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` |
| Git tree of `lean/` / 源码目录标识 | `abfb9bb3551ecf25fa9757e86fd94c5745df5059` |
| `verify.ps1` SHA-256 | `8C8128A6D5EF6A378D92904C0B6E0E4AC5FB17B8634642B7FBEA550EFD3F2A8A` |
| Mathlib | v4.24.0 toolchain pin · 15 direct imports · [manifest and target revision](REPRODUCE.md) |

The [upstream manifest](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/lake-manifest.json) and [toolchain pin](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/lean-toolchain) matched the two local files byte for byte. The cache has no Git metadata, so the origin of its compiled modules is unconfirmed. This is an author-side run with precompiled dependencies. Independent reproduction from the pinned checkout and external review of v1 are pending.

本次使用预编译的 Mathlib 缓存，已检查 15 项直接导入。缓存中的工具链版本文件和依赖清单与上游固定提交中的对应文件逐字节一致。缓存缺少 Git 元数据，编译产物的原始检出提交仍无法确认。独立复现请使用固定提交的新检出。v1 仍待第三方复核。

## Results by stage · 分阶段结果

| Stage / 阶段 | Modules / 模块 | Names / 声明 | Local log and first record / 日志名与记录起点 |
| --- | ---: | ---: | --- |
| 1 · Algebra and copying / 代数与复制 | 20 | 158 | [`CoreChecks.log`](lean-axioms.txt#L1) |
| 2 · Strip estimates / 长条估计 | 12 | 78 | [`AnalysisChecks.log`](lean-axioms.txt#L159) |
| 3 · Stacking / 叠放 | 4 | 16 | [`StackChecks.log`](lean-axioms.txt#L237) |
| 4 · Finite arrays / 有限阵列 | 10 | 55 | [`TypeChecks.log`](lean-axioms.txt#L253) |
| 5 · Preflat rules / 基本规则 | 5 | 20 | [`PreflatChecks.log`](lean-axioms.txt#L308) |
| 6 · Class implications / 类别归约 | 13 | 66 | [`ExtensionsChecks.log`](lean-axioms.txt#L328) |
| 7 · Coordinate models / 坐标模型 | 4 | 21 | [`SitesChecks.log`](lean-axioms.txt#L394) |
| 8 · Translations / 平移 | 8 | 45 | [`MotionChecks.log`](lean-axioms.txt#L415) |
| 9 · Final implications / 最终推论 | 6 | 30 | [`JointChecks.log`](lean-axioms.txt#L460) |
| **Total / 合计** | **82** | **489** | [Full extract / 完整清单](lean-axioms.txt) |

Of these declarations, 18 report no axiom dependencies, 14 use only `propext`, 5 use `propext` and `Quot.sound`, and 452 use the three axioms shown above. No audited declaration reports `sorryAx`.

其中 18 条未报告任何公理依赖，14 条仅依赖 `propext`，5 条依赖 `propext` 和 `Quot.sound`，452 条依赖上列三项。审计结果中未出现 `sorryAx`。

## Compare your run · 比对自己的结果

After a [full rebuild](REPRODUCE.md), run this optional check in PowerShell 7. It compares the ordered reports line by line. The comparison alone does not invoke Lean. For a Git checkout, `git rev-parse HEAD:lean` gives the committed tree ID. Also check `git status --short -- lean verify.ps1` for local changes.

请先[完整重建](REPRODUCE.md)，再从仓库根目录运行以下可选检查。它逐行比较两次审计记录，本身不编译 Lean。对于 Git 副本，可以另查上表的目录标识以及工作树是否有修改。

```powershell
$stages = 'Core','Analysis','Stack','Type','Preflat','Extensions','Sites','Motion','Joint'
$actual = @(foreach ($stage in $stages) {
    Get-Content -LiteralPath "./lean/${stage}Checks.log" -Encoding utf8 -ErrorAction Stop |
        Where-Object { $_.StartsWith("'AT14.") }
})
$expected = @(Get-Content ./docs/lean-axioms.txt -Encoding utf8 -ErrorAction Stop)
if ($actual.Count -ne 489 -or $expected.Count -ne 489) { throw 'Check the audit count' }
for ($i = 0; $i -lt 489; $i++) {
    if ($actual[$i] -cne $expected[$i]) { throw "Different audit record at line $($i + 1)" }
}
'All 489 axiom reports match.'
```
