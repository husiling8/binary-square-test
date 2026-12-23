# Strip functionals and the binary square test in arithmetic tensor geometry

**Lanqing** (岚清) · Independent Researcher · [Citation](CITATION.cff)

[中文说明](README.zh-CN.md) · [English paper](paper/AT14.pdf) · [中文论文](paper/AT14-zh.pdf) · [Reproduce the checks](docs/REPRODUCE.md) · [Paper ↔ Lean](docs/FORMALIZATION.md) · [Human–AI collaboration](docs/CONTRIBUTIONS.md)

**AT14 · Discussion draft 0.3 · 23 December 2026.** This repository contains the paper in two languages, its LaTeX sources and a Lean 4 formalization. Independent verification of this draft is pending. ChatGPT and Codex carried out the main mathematical derivations. See the [contribution statement](docs/CONTRIBUTIONS.md).

## What survives an even perturbation?

Put an identity wire on each diagonal of a square. Each wire carries a binary index. Change any of the resulting 16 tensor entries by an arbitrary even integer, including entries that were zero. Does every flat still assign the same value?

**Yes, for the binary square.** This is the two-letter case of [Eto's Problem 7.13](https://hexagonmath.org/pdf/2612.04265v3#page=38). Let $Q$ be any two-element set. In the order left, right, bottom, top, take

$$
y_{\mathrm{sq}}=((-1,0),(1,0),(0,-1),(0,1)),\qquad
(X_Q)_{ii'jj'}=\delta_{ii'}\delta_{jj'}.
$$

Theorem 1.1 gives the following implication for every translation-invariant rational preflat $F$ on the plane, with natural logarithms.

$$
U\in\mathbb Z^{Q^4},\quad U\equiv X_Q\pmod 2
\quad\Longrightarrow\quad F(U;y_{\mathrm{sq}})=4\log 2.
$$

The congruence holds entry by entry. The theorem applies to all four classes in Eto's question. Larger alphabets and arbitrary preflats without translation invariance are outside the claim.

## How the proof works

Read the tensor as an operator $R$ and apply it successively along a row. The resulting strip functional $w$ satisfies two comparisons, one for an invariant subspace and its quotient, the other for stacking rows in a prescribed order. A two-dimensional alternating form turns them into a slope estimate. For all positive integers $m,n$, the same central row satisfies

$$
2-\frac{1}{m}-\frac{1}{n+1}\leq w(R)\leq
\exp\!\left(\frac{F(U;y_{\mathrm{sq}})}{2}-\log 2\right)\leq 2.
$$

The auxiliary sequences may vary with the interval. The middle quantity $w(R)$ stays fixed. Letting both ends recede proves the equality.

- **Read the argument** on [page 2](paper/AT14.pdf#page=2), then see [Proposition 6.3 and the conclusion](paper/AT14.pdf#page=8). Section 1 compares the argument with Nilsson's related bounds.
- **Inspect the statements** in [`squareTest`](lean/SquareTest.lean#L42), [`etoBinary`](lean/Translation.lean#L41) and [`siteBinary`](lean/Translation.lean#L48). The [correspondence table](docs/FORMALIZATION.md) identifies the mathematical assumptions that require human review.
- **Run the checks** in PowerShell 7. With the [pinned dependencies](docs/REPRODUCE.md) in the default location, run the following command from the repository root.

```powershell
& ./Verify-AT14.ps1
```

A full run rebuilds 82 project modules and audits 489 named results. The formalization proves the binary equality and the coordinate implications for the four classes. Translating the external definitions into those coordinates is a separate mathematical check.

## Materials and feedback

The [English manuscript](paper/AT14.tex) is the reference text. The [Chinese manuscript](paper/AT14-zh.tex) uses the same theorem numbering. Both use the two vector figures in [`paper/`](paper/). See the [contribution statement and version history](docs/CONTRIBUTIONS.md) for the role of ChatGPT and Codex in the mathematical derivations, writing and Lean development.

For a mathematical correction, please identify the draft, proposition and disputed implication. For a build problem, include the operating system, Lean version, failing module and first error, with personal paths removed.

## Licensing

The paper, figures and documentation use [CC BY 4.0](LICENSES/CC-BY-4.0.txt). Lean, PowerShell and Python code use the [MIT license](LICENSES/MIT.txt). Each grant covers only rights the licensor can grant. Please credit Lanqing, the title and the version when reusing the paper or figures. See the [scope and attribution guide](LICENSE.md) for third-party material and examples.
