# The Binary Square Test in Arithmetic Tensor Geometry

[![Lean verification](https://github.com/husiling8/binary-square-test/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/husiling8/binary-square-test/actions/workflows/lean.yml)

**Lanqing** (岚清) · Independent researcher · Preprint v1 · 24 December 2026

[Paper (PDF)](paper/binary-square-test.pdf) · [中文论文](paper/binary-square-test-zh.pdf) · [中文说明](README.zh-CN.md) · [Cite](CITATION.cff)

**Theorem 1.1 resolves the two-letter case of [Eto’s Problem 7.13](https://hexagonmath.org/pdf/2612.04265v4#page=45).** Put one binary identity wire on each diagonal of a square. Adding any even integer to each of the 16 entries, independently, preserves the value of the crossing for every flat. This includes changes to entries that were zero.

## Lean 4 verification

The badge links to GitHub Actions. Open a run to inspect the checked commit and its logs.

**Local rebuild passed** · Lean 4.24.0 · 82 modules · 489 named results audited

[Check the hypotheses](docs/FORMALIZATION.md) · [Reproduce the build](docs/REPRODUCE.md) · [Read the audit](docs/VERIFICATION.md)

| Result | Formal statement |
| --- | --- |
| Theorem 1.1 for a translation-invariant rational preflat | [`AT14.squareTest`](lean/SquareTest.lean#L42) |
| The four classes in Eto’s question, in coordinates | [`AT14.etoBinary`](lean/Translation.lean#L41) · [site hypotheses](lean/Translation.lean#L48) |
| The value of $W_2$ in [Eto’s Remark 7.14](https://hexagonmath.org/pdf/2612.04265v4#page=46) | [`AT14.examplePrice`](lean/PaperExample.lean#L18) |

With the [pinned dependencies](docs/REPRODUCE.md) in place, run the following from the repository root in PowerShell 7.

```powershell
& ./verify.ps1
```

The author-side check used cached Mathlib dependencies. Independent review is pending, including the correspondence between the external definitions and the coordinate hypotheses. ChatGPT and Codex carried out the main mathematical derivations. See [contributions and scope](docs/CONTRIBUTIONS.md).

## Statement

Let $Q$ have two elements. In the order left, right, bottom, top, put

$$
y_{\mathrm{sq}}=((-1,0),(1,0),(0,-1),(0,1)),\qquad
(X_Q)_{ii'jj'}=\delta_{ii'}\delta_{jj'}.
$$

For every translation-invariant rational preflat $F$ on the plane,

$$
U\in\mathbb Z^{Q^4},\quad U\equiv X_Q\pmod 2
\quad\Longrightarrow\quad F(U;y_{\mathrm{sq}})=4\log 2.
$$

The congruence is entrywise and the logarithm is natural. No modularity assumption is needed. The argument leaves larger alphabets and general preflats without translation invariance open.

## How the proof works

Read the tensor as an operator $R$ and apply it successively along a row. The resulting strip functional $w$ satisfies two comparisons, one for an invariant subspace and its quotient, the other for stacking rows in a prescribed order. A two-dimensional alternating form turns them into a slope estimate. For all positive integers $m,n$, the same central row satisfies

$$
2-\frac{1}{m}-\frac{1}{n+1}\leq w(R)\leq
\exp\!\left(\frac{F(U;y_{\mathrm{sq}})}{2}-\log 2\right)\leq 2.
$$

The auxiliary sequences may vary with the interval. The middle quantity $w(R)$ stays fixed. Letting both ends recede proves the equality.

See the [proof outline](paper/binary-square-test.pdf#page=2) and [Proposition 6.3](paper/binary-square-test.pdf#page=8). Section 1 compares the argument with Nilsson’s lower bound.

## Citation and feedback

Lanqing. *The Binary Square Test in Arithmetic Tensor Geometry*. Preprint v1, 2026.

The [English source](paper/binary-square-test.tex) is the reference text. The [Chinese edition](paper/binary-square-test-zh.tex) uses the same numbering. For a correction, please identify the version, statement and disputed step. For build failures, include the first error and tool versions, with personal paths removed.

## Licensing

The paper, figures and documentation use [CC BY 4.0](LICENSES/CC-BY-4.0.txt). Lean, PowerShell and Python code use the [MIT license](LICENSES/MIT.txt). Each grant covers only rights the licensor can grant. Please credit Lanqing, the title and the version when reusing the paper or figures. See the [scope and attribution guide](LICENSE.md) for third-party material and examples.
