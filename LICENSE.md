# Licensing and Attribution / 许可与来源标注

[English overview](README.md) · [中文首页](README.zh-CN.md) · [Contributions / 研究分工](docs/CONTRIBUTIONS.md)

Each part of this repository has the license listed below, to the extent that the licensor holds the relevant rights. The two licenses apply to different materials. The full texts linked in the table govern.

本仓库按材料类别分别许可，范围限于许可人有权授予的权利。下表列出各类材料适用的协议，具体条款以所链接的许可全文为准。

| Materials / 材料 | Scope / 文件范围 | License / 适用许可 |
| --- | --- | --- |
| Manuscripts and figures / 论文、排版源码与插图 | `paper/*.tex`, `paper/*.pdf` including `strip.pdf` and `stack.pdf` | [CC-BY-4.0](LICENSES/CC-BY-4.0.txt) |
| Explanatory text / 说明文字 | `README.md`, `README.zh-CN.md`, `docs/*.md`, `CITATION.cff`, original explanatory text in this guide / 本说明的原创文字 | [CC-BY-4.0](LICENSES/CC-BY-4.0.txt) |
| Proofs, audits and scripts / 形式化证明、审计与脚本 | `lean/*.lean`, `lean/*.ps1`, `verify.ps1`, `paper/*.py`, project code excerpts in the documentation / 文档中的本项目代码片段 | [MIT](LICENSES/MIT.txt) |
| Project configuration / 项目配置 | `lean/lean-toolchain`, `.gitattributes`, `.gitignore`, `.github/workflows/lean.yml` | [MIT](LICENSES/MIT.txt) |

The file [`docs/lean-axioms.txt`](docs/lean-axioms.txt) reports Lean’s output. The listed declarations remain covered by the code license. / [公理依赖清单](docs/lean-axioms.txt)摘录 Lean 的输出，相关声明的源码沿用代码许可。

## Using the material

**Text and figures.** Please credit **Lanqing** (岚清), the title and the version. Lanqing is a single research name. Retain the supplied notices, link to [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and, where reasonably practicable, the source. Indicate modifications and retain prior modification notices. For the unchanged paper a suggested credit is

> Lanqing. *The Binary Square Test in Arithmetic Tensor Geometry*. Preprint v1, 24 December 2026. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

**Code.** Include the copyright and permission notices from the [MIT license](LICENSES/MIT.txt) in copies or substantial portions of the software. A scholarly citation is welcome and does not replace those notices.

**Boundaries.** These grants do not assert exclusive rights over mathematical results, ideas or unprotected material. Third-party texts, quoted material, embedded font software and external libraries retain their own terms. The license texts themselves retain their original terms. The repository references Lean, Mathlib, TeX and ReportLab as external tools or dependencies. No grant here authorizes extracting or redistributing the embedded fonts. For the provenance of the mathematical derivations, see the [human–AI contribution statement](docs/CONTRIBUTIONS.md).

## 如何使用

**文字和图示。** 请注明作者**岚清（Lanqing）**、题名和版本。英文署名 Lanqing 为完整笔名。保留已有声明，附上 [CC BY 4.0 链接](https://creativecommons.org/licenses/by/4.0/)，合理可行时附原始材料链接。改编时注明所作修改并保留既有修改说明。原样转载论文时可写为

> 岚清（Lanqing），《算术张量几何中的二元方形检验》，预印本 v1，2026 年 12 月 24 日。[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。

**代码。** 分发软件副本或实质性部分时，请包含 [MIT 许可](LICENSES/MIT.txt)中的版权与许可声明。学术引用不能替代这些声明。

**权利边界。** 本项目不对数学结论、思想或不受保护的材料主张排他权。第三方文献、引文、嵌入的字体软件、外部依赖和许可文本本身保留各自的条款。Lean、Mathlib、TeX 和 ReportLab 是外部工具或依赖。本项目的许可不授予提取或另行分发嵌入字体的权利。数学推导的来源见[人机协作声明](docs/CONTRIBUTIONS.md)。
