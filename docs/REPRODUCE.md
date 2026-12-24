[Overview](../README.md) · [中文首页](../README.zh-CN.md) · [Statements and assumptions / 声明和假设](FORMALIZATION.md)

# Reproducing the Formal Verification · 复现形式化证明

**Two separate tasks.** Lean checks the formal statements. TeX produces the papers. You can do either without the other. The tested environment is Windows x64 with PowerShell 7. All commands below start in the repository root unless otherwise indicated.

**两项任务可以分开进行。** Lean 核查形式化声明，TeX 编译论文。本文的本机测试环境是 Windows x64 和 PowerShell 7。除特别说明外，命令均从仓库根目录运行。

[Author-side run and audit / 本机重建与核验记录](VERIFICATION.md)

Already have the pinned toolchain and cache? Go to [the launcher](../verify.ps1) and follow §3. Start with §1 for an independent installation. Preserve line endings when extracting or cloning.

若已有匹配的工具链和缓存，可直接使用第 3 节的[启动脚本](../verify.ps1)。独立安装请从第 1 节开始，并保留原始换行符。

## GitHub Actions · 自动核验

[Workflow runs](https://github.com/husiling8/binary-square-test/actions/workflows/lean.yml) · [Workflow source](../.github/workflows/lean.yml)

The workflow runs on pushes to `main` that change `lean/`, `verify.ps1`, the reference axiom reports or the workflow itself. To check another revision, use **Actions → Lean verification → Run workflow** and select a branch or tag. Check the run’s commit SHA before attributing a result to a version.

A fresh Ubuntu runner installs Lean 4.24.0, checks out the pinned Mathlib commit and downloads precompiled dependencies for the 15 direct imports. It runs the same nine-stage verifier and requires all 489 axiom reports to match the [reference](lean-axioms.txt). The [author-side record](VERIFICATION.md) describes a separate Windows run. The workflow checks the formal statements. It neither compiles the PDFs nor establishes that the external definitions match the Lean hypotheses.

推送到 `main` 的变更涉及 `lean/`、`verify.ps1`、公理清单或工作流文件时，GitHub 自动核验。也可在 **Actions → Lean verification → Run workflow** 选择分支或标签手动运行。请核对运行对应的实际提交。只修改论文或说明文件不会触发重建。

每次核验使用新的 Ubuntu 环境，安装固定版本的 Lean，核对 Mathlib 检出提交及清单，获取 15 个直接导入所需的预编译依赖。工作流执行九阶段核验，逐条比对 489 条公理报告。此记录与作者在 Windows 上的本机重建分开。工作流不编译 PDF，外部数学定义与 Lean 假设的对应仍需人工复核。

## 1. Prerequisites · 准备环境

Install [PowerShell 7](https://github.com/PowerShell/PowerShell/releases), [Git](https://git-scm.com/downloads) and [elan](https://github.com/leanprover/elan/releases). Use a short, writable working directory. Read [the launcher](../verify.ps1) and [the verifier](../lean/VerifyAll.ps1) before running them. The download steps require a network connection. The repository contains no compiled project modules or third-party libraries.

请安装上述三项工具，在较短的可写路径下操作。运行前可先检查启动脚本和核验脚本。获取工具链和依赖需要联网。仓库不含项目编译产物或第三方库。若终端找不到 `pwsh`，请直接从开始菜单打开 PowerShell 7，确认版本号后按以下命令操作。

```powershell
$ErrorActionPreference = 'Stop'
if ($PSVersionTable.PSVersion.Major -lt 7) { throw 'Open PowerShell 7' }
$env:PATH = (Join-Path $HOME '.elan/bin') + [IO.Path]::PathSeparator + $env:PATH
Get-Command git, elan, lean, lake
elan toolchain install leanprover/lean4:v4.24.0
if ($LASTEXITCODE -ne 0) { throw 'Lean installation failed' }
Push-Location ./lean
try {
    lean --version
    lake --version
} finally { Pop-Location }
```

| Input / 输入 | Expected version / 预期版本 |
| --- | --- |
| [Lean](../lean/lean-toolchain) | `4.24.0` · `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) | `v4.24.0` · `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` |
| `lake-manifest.json`, SHA-256 | `D1208145605D20579ECC91977126E7647E0216A3F7B7D2B9A55D33D040BCD0B8` |

## 2. Mathlib · 准备固定版本的数学库

For a fresh checkout, run this block once. To reuse an existing clean checkout, set `$ml` to its absolute path instead and skip the clone. Keep the same terminal open.

全新安装时执行下段一次。若已有相同版本的干净检出，请直接将 `$ml` 设为其绝对路径并跳过克隆。后续步骤在同一终端执行。

```powershell
$ml = Join-Path (Get-Location) 'Dependencies/mathlib4-4.24.0'
if (Test-Path -LiteralPath $ml) { throw 'Directory already exists. Check the existing copy first.' }
New-Item -ItemType Directory -Path ./Dependencies -Force | Out-Null
git clone -c core.autocrlf=false --depth 1 --branch v4.24.0 https://github.com/leanprover-community/mathlib4.git $ml
if ($LASTEXITCODE -ne 0) { throw 'Mathlib clone failed' }
```

Check the revision and working tree, then populate the cache for the 15 direct imports and their dependencies. Use the Mathlib directory for Lake commands. The project build calls Lean directly. Do not run `lake update`.

核对检出版本与工作树，再获取 15 个直接导入及其传递依赖的缓存。Lake 命令在 Mathlib 目录内执行。本项目直接调用 Lean。请勿用 `lake update` 改写依赖版本。

```powershell
$ml = (Resolve-Path -LiteralPath $ml).Path
$rev = git -C $ml rev-parse HEAD
if ($LASTEXITCODE -ne 0 -or $rev -cne 'f897ebcf72cd16f89ab4577d0c826cd14afaafc7') {
    throw 'Unexpected Mathlib revision'
}
$changes = git -C $ml status --porcelain --untracked-files=no
if ($LASTEXITCODE -ne 0 -or $changes) { throw 'Check the Mathlib working tree' }
$imports = @(Get-ChildItem ./lean -File -Filter '*.lean' |
    Select-String -CaseSensitive -Pattern '^import (Mathlib\.[A-Za-z0-9_.]+)$' |
    ForEach-Object { $_.Matches[0].Groups[1].Value } |
    Sort-Object -CaseSensitive -Unique)
if ($imports.Count -ne 15) { throw 'Unexpected number of imports' }
Push-Location -LiteralPath $ml
try {
    lake exe cache get @imports
    if ($LASTEXITCODE -ne 0) { throw 'Mathlib cache preparation failed' }
} finally { Pop-Location }
```

If the cache is unavailable, building the same imports with `lake build @imports` in the pinned Mathlib directory may take substantially longer. Keep the compiled dependencies under the same Mathlib root.

缓存服务不可用时，可以在固定版本的 Mathlib 目录内尝试 `lake build @imports`，耗时可能明显增加。所有直接导入的编译文件应位于同一个数学库根目录下。

## 3. Rebuild · 重建与审计

The launcher checks the pins, manifest and presence of all 15 direct imports before running the nine stages. The first command below is optional. If you reopened the terminal, restore `$ml` or omit `-MathlibRoot $ml` for the default directory.

启动脚本先核对工具链版本文件、依赖清单和 15 项直接导入，再进入九个阶段。第一行只做预检，可以省略。若重开终端，请重新设置 `$ml`，使用默认目录也可省略 `-MathlibRoot $ml`。

```powershell
& ./verify.ps1 -MathlibRoot $ml -CheckOnly
& ./verify.ps1 -MathlibRoot $ml
```

The full run calls `lean/VerifyAll.ps1`, creates a fresh `lean/.lake/audit-*` directory and overwrites nine local stage logs. Allow the entire process to finish in one terminal. Success requires the final summary.

完整运行会调用 `lean/VerifyAll.ps1`，创建新的 `lean/.lake/audit-*` 目录并更新九份阶段日志。请勿在同一目录并发运行。等到最后出现下列汇总才算重建完成。

```text
Fresh project rebuild finished.
PASS - 82 modules, 489 audited names. AT14.squareTest under PreflatRules and ShiftLaw. AT14.etoBinary and AT14.siteBinary prove the coordinate conclusions with no external midpoint premise.
```

The scripts compile with warnings treated as errors. For the 489 named results they check the reported axiom dependencies against `propext`, `Classical.choice` and `Quot.sound`. The count includes supporting lemmas. The [final audit](../lean/AuditJoint.lean) also exposes the theorem types.

脚本将编译警告视为错误，检查 489 条具名结果的公理依赖是否限于上述三项。计数包括辅助引理。[最后阶段的审计](../lean/AuditJoint.lean)还会输出关键声明类型。数学前提请另看[对照表](FORMALIZATION.md)。

| Observation / 现象 | Interpretation or action / 含义或处理 |
| --- | --- |
| Missing direct imports | Repeat §2 in the same Mathlib root. Check `Mathlib.Analysis.Subadditive` in particular. / 回到第 2 步补齐同一目录的缓存，尤其注意分析模块。 |
| No Mathlib Git metadata | A cache-only copy permits local checks, but the Git revision cannot be established. Use a clean checkout for independent review. / 仅缓存副本可供本机核验，无法据此证明检出版本。独立复核请采用干净检出。 |
| Manifest mismatch | Verify the tag, line endings and lockfile. / 检查版本、换行符与锁定文件。 |
| `-CheckOnly` or `-ReviewOnly` | The launcher checks direct dependencies with the former. The inner verifier rereads existing logs and source hashes with the latter. Neither compiles Lean. / 前者只预检直接依赖，后者只复查已有日志及源码摘要，均不编译。 |
| A stage reports `PASS` or mentions a provisional hypothesis | Continue to the final summary and inspect the final statements. / 阶段性通过或中间假设均以最终汇总和声明为准。 |

After the full run, the [verification record](VERIFICATION.md) gives a short PowerShell comparison against all 489 reported axiom dependencies. The first stages intentionally prove results under extra hypotheses. In particular, the midpoint assumption in stage 7 is discharged in stage 9 by [`provedMidpoints`](../lean/Translation.lean#L33).

完整重建后，可用[核验记录](VERIFICATION.md)中的 PowerShell 命令逐条比对全部 489 项公理依赖。早期阶段的附加假设有其适用范围。例如，第七阶段仍保留的中点假设在第九阶段由 [`provedMidpoints`](../lean/Translation.lean#L33) 证明。

For independent review, record versions, dependency provenance, the final summary and any discrepancies. Raw logs may contain personal paths. / 独立复核时请记录版本、依赖来源、最终汇总与差异。原始日志可能含本机路径。

## 4. Optional paper build · 可选的论文编译

Run from the repository root with pdfLaTeX and XeLaTeX, including AMS classes, Latin Modern, microtype, fontspec and xeCJK. The Chinese source uses Times New Roman, SimSun, SimHei and KaiTi. The two vector PDFs are supplied. The optional Python scripts for redrawing them use ReportLab and the Windows Times fonts.

请在仓库根目录执行。中文稿需要上述字体。两幅矢量图已提供，编译论文无需 Python。可选的重绘脚本使用 ReportLab 和 Windows 的 Times 字体。

```powershell
Push-Location ./paper
try {
    foreach ($run in 1..2) {
        pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error binary-square-test.tex
        if ($LASTEXITCODE -ne 0) { throw 'English paper build failed' }
        xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error binary-square-test-zh.tex
        if ($LASTEXITCODE -ne 0) { throw 'Chinese paper build failed' }
    }
} finally { Pop-Location }
```

This overwrites the two PDFs in the working copy. Rendered bytes can vary with the TeX installation, fonts and timestamps. / 此步骤会覆盖工作副本中的两份 PDF。TeX 发行版、字体和时间戳均可能影响输出文件的字节。
