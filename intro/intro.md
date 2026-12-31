---
title: "Why Only the Tip Moves: A Sharp Bending Transition on Discrete Chains"
description: "A plain-language introduction to a sharp threshold in discrete bending inequalities: when a length-one penalty exceeds four, a clamped elastic chain concentrates all optimal motion at its free endpoint, and just below four it spreads cleanly across only the final two sites."
author: "Michaël Perreault"
date: "2026-12-31"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header-includes:
  - \usepackage{float}
  - \floatplacement{figure}{H}
header_title: "Why only the tip moves"
---

**Abstract.** Picture a chain of rigid beads joined by stiff springs, clamped flat to a wall at one end and free at the other. A classic family of inequalities, going back to John Nash in 1958, compares how much total deflection a configuration has against two competing costs: its bending energy and its total displacement. Heuristically, on a continuous cantilevered beam, minimizing the ratio tends to spread curvature broadly over its length. On a discrete chain, something much sharper happens. When the penalty parameter $\lambda$ is at least $4$, the optimal shape places all its weight on the single tip bead at the free end (uniquely up to an overall sign $\pm$), no matter how long the chain is. Drop $\lambda$ just below $4$, down to $39/10$, and the second-to-last bead smoothly turns on in step with the tip, while every earlier bead remains strictly at zero. This text explains the balance of forces behind that jump and accompanies the research paper containing the full proofs.

**Keywords.** discrete Nash inequality; bending energy; clamped chains; sharp constants; support transition.

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25822628](https://doi.org/10.5281/zenodo.25822628). This text is licensed under CC BY 4.0.*

# A clamped chain and two competing costs {#sec.chain}

Imagine a row of points numbered $0, 1, 2, \dots, N$ along a line. The first two points $u_0$ and $u_1$ are bolted down at height zero, clamping the left end flat against a wall. The remaining points $u_2, \dots, u_N$ can move up or down freely.

Each configuration has two kinds of cost. First, there is the **bending energy** $E_2(u)$: at every point $j$ from $2$ to $N$, we look at the discrete curvature $u_j - 2 u_{j-1} + u_{j-2}$, square it, and add up the squares. A straight line has zero curvature; any sharp bend or zigzag costs energy. Second, there is the **size penalty** $\lambda \|u\|_1$, which adds up all absolute heights $|u_j|$ multiplied by a tunable weight $\lambda > 0$.

To compare shapes fairly, we scale every configuration so that its squared Euclidean size $\sum_{j=2}^N u_j^2$ equals $1$. The question is simple: *for a given chain length $N$ and penalty $\lambda$, which shape on the unit sphere minimizes the combined cost $E_2(u) + \lambda \|u\|_1$?*

# Why the free tip wins for large penalties {#sec.tip}

Suppose $\lambda$ is large, so the height sum $\|u\|_1$ is expensive. Among all unit-length vectors on the sphere, the smallest possible height sum is $1$, achieved only when all the weight sits on a single bead and every other bead stays at zero.

Where should that single active bead be placed? If we lift an interior bead $u_k$ ($k < N$) to height $1$ while keeping its neighbors at zero, the curvature jumps by $1$ at $k$, by $-2$ at $k+1$, and by $1$ at $k+2$. Its bending energy is $1^2 + (-2)^2 + 1^2 = 6$ (or $1^2 + (-2)^2 = 5$ at $k = N-1$). By contrast, if we lift the free tip $u_N = 1$ with all earlier beads at zero, there are no beads beyond $N$ to bend back down! Only the single row $j = N$ sees a jump, giving bending energy $1$.

So the tip spike $e_N$ costs $1 + \lambda$. Could spreading a tiny amount of height $t > 0$ onto the neighbor $u_{N-1}$ ever help?

# The exact threshold at $\lambda = 4$ {#sec.threshold}

Let us test a two-bead shape $(0, \dots, 0, t, 1)$ scaled back to unit Euclidean length. Before scaling, row $N - 1$ has curvature $t$, and row $N$ has curvature $1 - 2t$, so the bending energy is $t^2 + (1 - 2t)^2 = 1 - 4t + 5t^2$. Dividing by $1 + t^2$ gives a bending drop of roughly $4t$ for tiny $t > 0$: bending dislikes a sheer cliff at the tip and prefers a gentle ramp. Meanwhile, the height sum $(1 + t)/\sqrt{1 + t^2}$ rises by roughly $t$, costing $\lambda t$.

Comparing the savings $4t$ against the cost $\lambda t$ explains the threshold immediately:

- When $\lambda \ge 4$, the height penalty at $\lambda = 4$ ties the leading bending drop ($g(t; 4) - 5 = 2 t^2 + O(t^3)$) while global localization forces the single tip bead $e_N$ uniquely up to sign for all $\lambda \ge 4$ and $N \ge 3$ (and for $\lambda > 4$ the penalty $\lambda t$ strictly exceeds $4t$).
- When $\lambda < 4$, the bending savings $4t$ beat $\lambda t$, so activating the neighbor $u_{N-1}$ with sufficiently small positive $t$ strictly lowers the total cost!

Figure \ref{fig:intro_branch} shows this sharp transition at $\lambda = 4$ alongside the strictly decreasing curve $\Phi(t)$ that determines the optimal ratio $t = u_{N-1}/u_N$ for $\lambda \in [39/10, 4)$ ($t \in (0, t^*(39/10)]$).

![Just below a penalty of 4, lifting the next-to-last bead improves on lifting only the last one (left). The lower the penalty, the higher that neighbor rises relative to the tip (right). The proof covers penalties down to 3.9.\label{fig:intro_branch}](../figures/fig1_transition_branch.png){width=96%}

<!-- audio-description
Figure 1 shows two side-by-side plots. The left panel plots the sharp Nash constant C_N(lambda) against lambda from 3.5 to 4.5: the solid blue curve (and dotted continuation below 3.9) matches the dashed orange single-tip curve at lambda = 4 and rises above it to the left, with red dots showing formula points matched separately by N = 3..10 optima. The right panel plots the strictly decreasing curve Phi(t) from Phi(0) = 4 through (t*(3.9), 3.9) and (1/5, 14/sqrt(26)) down to the local third-site KKT threshold marker.
-->

In panel (a), notice how the solid blue curve bends above the dashed orange single-bead curve as $\lambda$ drops below $4$, reflecting the energy savings gained by sharing height with the penultimate bead.

# Why fourth-order signs cannot hide in the tail {#sec.tail}

For second-order differences (stretching springs rather than bending beams), replacing every height $u_j$ by its absolute value $|u_j|$ always lowers or preserves the energy. For fourth-order bending energy, this fails: changing signs can lower curvature, creating a danger that oscillating ripples on earlier beads $\{2, \dots, N - 2\}$ might sneak under the two-bead cost. Indeed, a signed earlier tail can still stay below $1 + \lambda$ (for example, normalizing $(0.0001, 0.024, 1)$ at $N = 4, \lambda = 3.9$ gives $J_4 \approx 4.899379 < 4.9$ with $r > 0$), so ruling out tails requires comparing directly against the two-site minimum $J_{\min}(\lambda)$.

For any unit-sphere competitor with $J_N(u; \lambda) \le 1 + \lambda$, the paper bounds every such signed tail across all chain lengths $N \ge 3$ and all $\lambda \in [39/10, 4)$ in three elementary steps:

| Step | Quantity bounded | Exact threshold / margin |
|:---|:---|:---:|
| 1. Peak localization | Peak height $p = \max |u_i|$ and tail $q = \|u\|_1 - p$ | $p > 9/10 > 2q$ |
| 2. Peak position | Row $i_* + 1$ cost at least $(2p - q)^2$ if peak $i_* < N$ | $q \le 19/160$, $i_* = N$ |
| 3. Discarded mass | Excess over two-site minimum $J_{\min}(\lambda)$ for $r = \|u_{\le N-2}\|_1 > 0$ | $\ge \frac{57}{160}\, r > 0$ |

: Three-step finite-sum exclusion for $\lambda \in [39/10, 4)$ across all $N \ge 3$.

Because any nonzero mass $r > 0$ on sites $2, \dots, N - 2$ adds at least $\frac{57}{160} r$ above the two-site minimum $J_{\min}(\lambda)$, no earlier tail can beat or equal $J_{\min}(\lambda)$, and every earlier site must vanish identically for any global minimizer. On $\{N - 1, N\}$ itself, aligning signs strictly lowers bending energy, leaving one unique positive profile up to an overall sign $\pm$.

# Scope {#sec.scope}

The theorems apply to clamped finite chains of length $N \ge 3$ and penalty weights $\lambda \ge 39/10$. The degenerate $N = 2$ single-bead chain, additional active sites observed in numerical probes at smaller penalties $\lambda < 39/10$, and periodic or free boundary conditions lie outside the scope of this work.

# How the proof is checked {#sec.check}

The full proofs are given in the companion research paper. Six core theorem statements covering peak localization, terminal peak position, discarded-mass exclusion, unique two-site minimization on $[0, 1/5]$, and both sharp constant regimes are also formalized with zero admitted steps in the proof assistant Lean 4, alongside selected exact rational checks in zero-libm C99 and numerical experiments at 50-digit working precision including 14,100 random signed configurations.

# Concluding remarks {#sec.conclusion}

Discrete fourth-order inequalities can increase energy under entrywise absolute values, yet a direct finite-sum energy budget forces every optimal configuration onto the final one or two beads whenever $\lambda \ge 39/10$. The transition at $\lambda = 4$ reflects the exact tug-of-war between the bending savings of smoothing a boundary cliff and the linear height cost of waking a second site.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Alexei A. Ilyin, Ari Laptev, and Sergey V. Zelik, whose discrete interpolation framework in *Sharp interpolation inequalities for discrete operators and applications*, *Bulletin of Mathematical Sciences*, led us to the sharp finite-difference Nash constants on which the paper is built.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google), ChatGPT (OpenAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read .unnumbered}

*Exact Terminal Support Transition for a Clamped Discrete Fourth-Order L2-L1-H2 Nash Inequality*, Michaël Perreault. Research paper, version 1.0, 2026-12-30 (in the same archive as this text). It contains the exact statements, the proofs, the Lean 4 project and the verification scripts.

# References {#sec.refs .unnumbered}

- [CL93] E. A. Carlen and M. Loss, "Sharp constant in Nash's inequality," *International Mathematics Research Notices* 1993, no. 7, 213-215.
- [ILZ15] A. A. Ilyin, A. Laptev, and S. V. Zelik, "Sharp interpolation inequalities for discrete operators and applications," *Bulletin of Mathematical Sciences* 5 (2015), no. 1, 19-57. doi:10.1007/s13373-014-0060-8, arXiv:1407.0675.
- [Nas58] J. F. Nash, "Continuity of solutions of parabolic and elliptic equations," *American Journal of Mathematics* 80 (1958), no. 4, 931-954. doi:10.2307/2372841.
