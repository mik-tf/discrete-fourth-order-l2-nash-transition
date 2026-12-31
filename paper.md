---
title: "Exact Terminal Support Transition for a Clamped Discrete Fourth-Order L2-L1-H2 Nash Inequality"
description: "For N >= 3 and clamped sequences u_0 = u_1 = 0, we determine the exact N-independent sharp constant and unit-sphere extremizers of the discrete fourth-order L2-L1-H2 Nash inequality for lambda >= 39/10, proving a sharp transition at lambda = 4 and formalizing six main theorems in Lean 4 alongside exact rational C99 and numerical checks."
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
header_title: "Discrete fourth-order L2-L1-H2 Nash transition"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** For every integer $N \ge 3$ and every nonzero real sequence $u = (u_2, \dots, u_N) \in \mathbb{R}^{N-1}$ extended by clamped left boundary conditions $u_0 = u_1 = 0$, consider the discrete bending energy $E_2(u) := \sum_{j=2}^N (u_j - 2 u_{j-1} + u_{j-2})^2$ and the normalized fourth-order Nash functional $J_N(u; \lambda) := E_2(u)/\|u\|_2^2 + \lambda \|u\|_1/\|u\|_2$, which governs the sharp constant $C_N(\lambda) = 1 / \inf_{u \ne 0} J_N(u; \lambda)$ in $\|u\|_2^2 \le C_N(\lambda)\bigl(E_2(u) + \lambda \|u\|_2 \|u\|_1\bigr)$. We prove that $C_N(\lambda)$ and all unit-sphere extremizers are completely independent of the chain length $N \ge 3$ across the entire range $\lambda \ge 39/10$. Specifically, for every $\lambda \ge 4$ we obtain $C_N(\lambda) = 1/(1 + \lambda)$, uniquely attained on the unit sphere by $\pm e_N$, while for every $\lambda < 4$ a positive two-site perturbation on $\{N - 1, N\}$ strictly beats $e_N$. For every $\lambda \in [39/10, 4)$, every unit-sphere minimizer is uniquely given by $\pm (t e_{N-1} + e_N)/\sqrt{1 + t^2}$, where $t \in (0, 1/5)$ is the unique root of $\lambda = 4(1 - 2t - t^2)/((1 - t)\sqrt{1 + t^2})$. The proof establishes a four-step finite-sum exclusion mechanism (peak localization, nonterminal peak impossibility, a linear residual-mass spectral gap $\frac{57}{160} r > 0$ for nonzero earlier tail mass $r > 0$, and strict monotonicity of the stationary branch) that annihilates arbitrary signed tails $u_{\le N-2} = 0$ identically at any minimizer. Six core theorem statements are formalized with zero admissions in Lean 4, alongside selected exact rational checks in zero-libm C99, 50-digit-precision branch evaluations, and 14,100 binary64 random signed trials.

**Keywords.** discrete Nash inequality, fourth-order bending energy, Gagliardo-Nirenberg inequality, clamped boundary conditions, sharp constants, finite differences.

**MSC 2020.** 26D15 (primary); 39A12, 46E35, 49R05 (secondary).

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25822628](https://doi.org/10.5281/zenodo.25822628). Research paper. The text is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

```{=latex}
\newtheorem{proposition}[theorem]{Proposition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
```

# Introduction {#sec.intro}

## The clamped discrete Nash problem {#sec.question}

Classical Nash and Gagliardo-Nirenberg inequalities interpolate an $L^2$ norm against a Sobolev seminorm and a lower-order $L^1$ norm [Nas58; CL93; DPD02]. On discrete finite-difference chains, however, boundary conditions and discrete curvature operators introduce localized concentration phenomena that have no direct continuous analogue [ILZ15]. Even more delicately, discrete fourth-order bending operators fail energy contraction under entrywise absolute values: replacing a signed sequence $u$ by $|u|$ can strictly increase the second-difference energy, as shown for $N = 4$ by the free triple $(1, 0, -1)$ (whose second differences $(1, -2, 0)$ give energy $1^2 + (-2)^2 + 0^2 = 5$) compared with $(1, 0, 1)$ (whose second differences $(1, -2, 2)$ give energy $1^2 + (-2)^2 + 2^2 = 9$) at identical $\ell^2$ and $\ell^1$ norms. Notice that this non-contraction occurs even though the clamped finite-difference stiffness matrix $(D_2^{\top} D_2)$ here is entrywise inverse-positive ($D_2^{-1}$ has entries $i - j + 1$ for $i \ge j$). Because symmetric rearrangement or entrywise absolute values cannot be invoked cleanly, ruling out sign-changing tails in discrete fourth-order inequalities requires direct control of both signed cancellation and boundary coupling.

Let $N \ge 3$ be an integer, and let $u = (u_2, \dots, u_N) \in \mathbb{R}^{N-1}$ be any nonzero real sequence, extended on the left by the clamped cantilever conditions
$$u_0 = u_1 = 0.$$
Define the discrete fourth-order bending energy
$$E_2(u) := \sum_{j=2}^N (u_j - 2 u_{j-1} + u_{j-2})^2,$$
together with the Euclidean and $\ell^1$ norms $\|u\|_2 := \bigl(\sum_{j=2}^N u_j^2\bigr)^{1/2}$ and $\|u\|_1 := \sum_{j=2}^N |u_j|$. For any real $\lambda \in \mathbb{R}$, we consider the normalized additive Nash functional
$$J_N(u; \lambda) := \frac{E_2(u)}{\|u\|_2^2} + \lambda \frac{\|u\|_1}{\|u\|_2}, \tag{1}$$
and for $\lambda > 0$, the sharp scale-invariant inequality
$$\|u\|_2^2 \le C_N(\lambda)\bigl(E_2(u) + \lambda \|u\|_2 \|u\|_1\bigr), \qquad C_N(\lambda) := \frac{1}{\inf_{u \ne 0} J_N(u; \lambda)}. \tag{2}$$
Here $N = 2$ leaves only a single free coordinate $u_2$ (with $u_1 = u_0 = 0$ clamped), so $N \ge 3$ is the minimal chain length admitting a two-site terminal transition. Note that $J_N(c u; \lambda) = J_N(u; \lambda)$ for every nonzero scalar $c \in \mathbb{R} \setminus \{0\}$, so minimizing $J_N(\cdot; \lambda)$ over $\mathbb{R}^{N-1} \setminus \{0\}$ is equivalent to minimizing $E_2(u) + \lambda \|u\|_1$ over the unit sphere $S^{N-2} := \{u \in \mathbb{R}^{N-1} : \|u\|_2 = 1\}$.

## Main results {#sec.results}

Although the dimension $N - 1$ of the ambient space grows without bound, the sharp constant $C_N(\lambda)$ and all unit-sphere extremizers become completely independent of $N$ once $\lambda \ge 39/10$, collapsing onto the free right endpoint $\{N - 1, N\}$.

```{=latex}
\begin{theorem}[Terminal singleton regime $\lambda \ge 4$ and sharpness]\label{thm:singleton}
```

For every integer $N \ge 3$ and every $\lambda \ge 4$, the sharp constant in (2) is
$$C_N(\lambda) = \frac{1}{1 + \lambda},$$
and the unique minimizers of $J_N(\cdot; \lambda)$ on the unit sphere $\|u\|_2 = 1$ are $\pm e_N$, where $(e_N)_N = 1$ and $(e_N)_j = 0$ for $j < N$. Furthermore, the threshold $\lambda = 4$ is sharp: for every $\lambda < 4$ and every $N \ge 3$, there exists $t > 0$ such that the two-site perturbation $(t e_{N-1} + e_N)/\sqrt{1 + t^2}$ strictly satisfies $J_N\bigl((t e_{N-1} + e_N)/\sqrt{1 + t^2}; \lambda\bigr) < 1 + \lambda$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.singleton
label: PROVED
-->

Below $\lambda = 4$, the optimal profile smoothly activates the penultimate site $N - 1$ with matching sign while keeping every earlier coordinate identically zero across an entire $N$-uniform window.

```{=latex}
\begin{theorem}[Uniform two-site terminal regime $39/10 \le \lambda < 4$]\label{thm:twosite}
```

For every integer $N \ge 3$ and every $\lambda \in [39/10, 4)$, every minimizer of $J_N(\cdot; \lambda)$ on the unit sphere $\|u\|_2 = 1$ is supported strictly on $\{N - 1, N\}$ with matching signs, uniquely given by
$$u = \pm \frac{t e_{N-1} + e_N}{\sqrt{1 + t^2}},$$
where $t \in (0, 1/5)$ is the unique root of the stationary equation
$$\lambda = \Phi(t) := \frac{4(1 - 2t - t^2)}{(1 - t)\sqrt{1 + t^2}}. \tag{3}$$
Consequently, the sharp constant $C_N(\lambda)$ is independent of $N \ge 3$ and satisfies
$$\frac{1}{C_N(\lambda)} = \frac{1 - 4t + 5t^2}{1 + t^2} + \lambda \frac{1 + t}{\sqrt{1 + t^2}}. \tag{4}$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.twosite
label: PROVED
-->

The engine behind Theorems \ref{thm:singleton} and \ref{thm:twosite} is an explicit four-step finite-sum exclusion mechanism that controls arbitrary signed tails without assuming positivity or rearrangement monotonicity.

```{=latex}
\begin{theorem}[All-$N$ signed-tail exclusion mechanism]\label{thm:mechanism}
```

Let $N \ge 3$ and $\lambda \in [39/10, 4]$, and let $u \in \mathbb{R}^{N-1}$ satisfy $\|u\|_2 = 1$ and $J_N(u; \lambda) \le 1 + \lambda$. Choose $i_* \in \{2, \dots, N\}$ maximizing $|u_i|$, and set $p := |u_{i_*}|$ and $q := \|u\|_1 - p$. Then:
1. (Initial localization) $p > 9/10 > 2q$ and $1 - p \le \frac{10}{19} q^2$.
2. (Peak-row lower bound and terminal peak) $E_2(u) \ge (p - 2q)^2$, $q \le 19/160$, and necessarily $i_* = N$, because any nonterminal peak $i_* < N$ incurs at least $(2p - q)^2 > 1$ in row $i_* + 1$ alone.
3. (Discarded-mass residual bound) If $\lambda \in [39/10, 4)$, $N \ge 4$, and $J_N(u; \lambda) \le 1 + \lambda$, then splitting $u = u_{\le N-2} + u_{\mathrm{tail}}$ with $r := \|u_{\le N-2}\|_1$ and $J_{\min}(\lambda) := \inf_{s \in \mathbb{R}} J_N(s e_{N-1} + e_N; \lambda)$ yields
   $$J_N(u; \lambda) - J_{\min}(\lambda) \ge \bigl(\lambda - 2(p + 4q) - 5 r\bigr) r \ge \left(\frac{39}{10} - 2 - 13 q\right) r \ge \frac{57}{160} r, \tag{5}$$
   which is strictly positive whenever $r > 0$. In particular, if $J_N(u; \lambda) \le J_{\min}(\lambda)$, then $r = 0$, hence $u_{\le N-2} = 0$ identically.
4. (Monotone two-site branch) The function $\Phi(t)$ in (3) is strictly decreasing on $[0, 1/5]$ from $\Phi(0) = 4$ to $\Phi(1/5) = 14/\sqrt{26} < 39/10$, and for every $\lambda \in [39/10, 4)$ the unique root $t \in (0, 1/5)$ strictly minimizes $s \mapsto J_N(s e_{N-1} + e_N; \lambda)$ over all $s \in \mathbb{R}$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.mechanism
label: PROVED
-->

Figure \ref{fig:branch} illustrates the sharp transition at $\lambda = 4$ in $C_N(\lambda)$ together with the strictly decreasing curve $\Phi(t)$ across $[0, 1/5]$ and its unproved continuation below $39/10$.

![Phase transition and stationary branch. (a) Sharp constant $C_N(\lambda)$ across $\lambda = 4$, comparing the proved branch for $\lambda \ge 39/10$, its unproved continuation below $39/10$, the singleton curve $1/(1+\lambda)$, and formula points matched separately by multi-start optimization across $N = 3 \dots 10$. (b) Strictly decreasing stationary curve $\lambda = \Phi(t)$ on $[0, 1/5]$ (optimal for $t \in (0, t^*(39/10)]$) and its unproved continuation toward the local third-site KKT threshold $(t_3, \lambda_3)$. \label{fig:branch}](figures/fig1_transition_branch.png){width=98%}

<!-- audio-description
Figure 1 has two side-by-side panels. Panel (a) plots the sharp constant C_N(lambda) on [3.5, 4.5]: on [3.9, 4.0) the blue solid two-site branch (and dotted continuation below 3.9) lies strictly above the dashed orange singleton curve 1/(1+lambda), meeting it at lambda_1 = 4 where C_N(4) = 0.20, with red dots marking formula points matched separately by N = 3..10 optima at 3.90, 3.95, 3.99, 4.00, and 4.01. Panel (b) plots Phi(t) on [0, 0.40], strictly decreasing from Phi(0) = 4 through (t*(3.9), 3.9) and (1/5, 14/sqrt(26)) down to the local third-site KKT threshold marker (t_3, lambda_3).
-->

## Literature and priority {#sec.lit}

Nash's classical interpolation inequality [Nas58] bounds $\|u\|_{L^2(\mathbb{R}^d)}$ in terms of $\|\nabla u\|_{L^2(\mathbb{R}^d)}$ and $\|u\|_{L^1(\mathbb{R}^d)}$, and Carlen and Loss [CL93] determined its sharp multiplicative constant and extremal profiles via symmetric decreasing rearrangement and the first nonconstant radial Neumann Laplacian mode on a ball. Related sharp continuous Gagliardo-Nirenberg inequalities and nonlinear diffusion extremals were studied by del Pino and Dolbeault [DPD02], while $\ell^1$-regularized quadratic functionals producing compactly supported compressed modes were investigated by Ozoliņš, Lai, Caflisch, and Osher [OLCO13]. For continuous fourth-order and polyharmonic operators under clamped boundary conditions, Gazzola, Grunau, and Sweers [GGS10] analyze the loss of positivity and sign-changing Green's functions that obstruct classical rearrangement arguments. In the discrete setting, Ilyin, Laptev, and Zelik [ILZ15] established a general Green's-function framework for sharp constants and correction terms in discrete $\ell^\infty$-$\ell^2$ interpolation inequalities on lattices. Within the sources examined (arXiv, OpenAlex, Crossref, Zenodo, GitHub, and Hexagon), no prior work establishes the exact $N$-independent sharp constants, transition threshold $\lambda = 4$, or all-$N$ signed-tail exclusion mechanism for the clamped fourth-order $\ell^2$-$\ell^1$-$H^2$ additive Nash inequality studied here.

# Variational structure and two-site branch {#sec.variational}

In this section we record the scaling symmetry, unit-sphere compactness, and exact algebra of the two-site family on $\{N - 1, N\}$.

Because $E_2(c u) = c^2 E_2(u)$, $\|c u\|_2 = |c|\,\|u\|_2$, and $\|c u\|_1 = |c|\,\|u\|_1$ for every $c \in \mathbb{R}$, the functional $J_N(\cdot; \lambda)$ is invariant under nonzero scaling. On the compact unit sphere $S^{N-2} = \{u \in \mathbb{R}^{N-1} : \|u\|_2 = 1\}$, $J_N(u; \lambda) = E_2(u) + \lambda \|u\|_1$ is continuous, so a global minimizer on $S^{N-2}$ always exists.

Let $u = \pm e_N$. Since $N \ge 3$, $u_{N-2} = u_{N-1} = 0$ (where $u_1 = 0$ when $N = 3$). Every second difference $u_j - 2 u_{j-1} + u_{j-2}$ vanishes for $2 \le j \le N - 1$, while row $j = N$ contributes $u_N^2 = 1$. Thus $E_2(\pm e_N) = 1$, $\|\pm e_N\|_1 = 1$, and
$$J_N(\pm e_N; \lambda) = 1 + \lambda. \tag{6}$$

Next consider the two-site family $v(s) := s e_{N-1} + e_N$ for $s \in \mathbb{R}$, normalized to $u(s) := v(s)/\sqrt{1 + s^2} \in S^{N-2}$. Since $v_j = 0$ for $j \le N - 2$ (including the clamped entries $v_0 = v_1 = 0$), only the last two second differences can be nonzero: row $j = N - 1$ contributes $(v_{N-1} - 2 v_{N-2} + v_{N-3})^2 = s^2$, and row $j = N$ contributes $(v_N - 2 v_{N-1} + v_{N-2})^2 = (1 - 2s)^2$. Consequently, for every $N \ge 3$ and every $s \in \mathbb{R}$,
$$E_2(v(s)) = s^2 + (1 - 2s)^2 = 1 - 4s + 5s^2, \qquad \|v(s)\|_2^2 = 1 + s^2, \qquad \|v(s)\|_1 = 1 + |s|,$$
giving the $N$-independent objective
$$g(s; \lambda) := J_N(u(s); \lambda) = \frac{1 - 4s + 5s^2}{1 + s^2} + \lambda \frac{1 + |s|}{\sqrt{1 + s^2}}. \tag{7}$$

```{=latex}
\begin{lemma}[Sign alignment and derivative on the two-site manifold]\label{lem:twosite_calculus}
```

Let $\lambda > 0$.
1. For every $s < 0$, $g(-s; \lambda) < g(s; \lambda)$.
2. For every $s \ge 1$, $g(s; \lambda) > 1 + \lambda = g(0; \lambda)$.
3. Restricted to $[0, 1)$, $s \mapsto g(s; \lambda)$ is continuously differentiable (with right-hand derivative $\partial_s^+ g(0; \lambda) = \lambda - 4$ at $s = 0$) and satisfies
   $$\frac{\partial g}{\partial s}(s; \lambda) = \frac{1 - s}{(1 + s^2)^{3/2}} \bigl(\lambda - \Phi(s)\bigr), \tag{8}$$
   where $\Phi(s)$ is defined in (3). Moreover, $\Phi$ is strictly decreasing on $[0, 1/5]$ with $\Phi(0) = 4$ and $\Phi(1/5) = 14/\sqrt{26} < 39/10$, and $\Phi(s) \le 0$ whenever $1 - 2s - s^2 \le 0$ on $[0, 1)$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.twosite_calculus
label: PROVED
-->

*Proof of Lemma \ref{lem:twosite_calculus}.* For (1), replacing $s < 0$ by $-s > 0$ leaves $s^2$ and $|s|$ unchanged while changing $1 - 4s + 5s^2$ to $1 + 4s + 5s^2 < 1 - 4s + 5s^2$. For (2), when $s \ge 1$,
$$\frac{1 - 4s + 5s^2}{1 + s^2} = 1 + \frac{4s(s - 1)}{1 + s^2} \ge 1 \qquad\text{and}\qquad \frac{1 + s}{\sqrt{1 + s^2}} = \sqrt{1 + \frac{2s}{1 + s^2}} > 1,$$
so $g(s; \lambda) > 1 + \lambda = g(0; \lambda)$. For (3), differentiating (7) on $s \ge 0$ gives
$$\frac{d}{ds}\left(\frac{1 - 4s + 5s^2}{1 + s^2}\right) = \frac{-4(1 - 2s - s^2)}{(1 + s^2)^2}, \qquad \frac{d}{ds}\left(\frac{1 + s}{\sqrt{1 + s^2}}\right) = \frac{1 - s}{(1 + s^2)^{3/2}},$$
which combine into (8). To verify strict monotonicity of $\Phi$ on $[0, 1/5]$ (and in fact wherever $1 - 2s - s^2 > 0$ on $[0, 1)$), rewrite
$$\frac{1 - 2s - s^2}{1 - s} = (1 - s) - \frac{2s^2}{1 - s}.$$
On $[0, 1)$, $1 - s$ is strictly decreasing while $2s^2/(1 - s)$ is strictly increasing; multiplying the positive decreasing factor $(1 - s) - 2s^2/(1 - s)$ by the positive strictly decreasing factor $4/\sqrt{1 + s^2}$ shows that $\Phi$ is strictly decreasing on $[0, 1/5]$. Evaluating at the endpoints gives $\Phi(0) = 4$ and $\Phi(1/5) = 4(14/25)/\bigl((4/5)\sqrt{26/25}\bigr) = 14/\sqrt{26}$, and $14^2 \cdot 10^2 = 19600 < 39546 = 39^2 \cdot 26$ confirms $\Phi(1/5) < 39/10$. Finally, if $s \in [0, 1)$ has $1 - 2s - s^2 \le 0$, then $(1 - s)\sqrt{1 + s^2} > 0$ immediately implies $\Phi(s) \le 0$. $\square$

# Proofs of the main theorems {#sec.proofs}

Throughout this section we fix $N \ge 3$ and assume $u \in \mathbb{R}^{N-1}$ satisfies $\|u\|_2 = 1$, extended by $u_0 = u_1 = 0$.

## Initial localization and peak-row bound {#sec.loc}

Let $\lambda \ge 39/10$ and assume $J_N(u; \lambda) \le 1 + \lambda$. Since $E_2(u) \ge 0$ and $\|u\|_2 = 1$, we have $\lambda \|u\|_1 \le J_N(u; \lambda) \le 1 + \lambda$, so
$$\|u\|_1 \le 1 + \frac{1}{\lambda} \le 1 + \frac{10}{39} = \frac{49}{39}. \tag{9}$$
Choose an index $i_* \in \{2, \dots, N\}$ attaining $p := \max_{2 \le i \le N} |u_i| = |u_{i_*}|$, and set $q := \|u\|_1 - p = \sum_{i \ne i_*} |u_i| \ge 0$. Notice that $p^2 \le \|u\|_2^2 = 1$ gives $p \le 1$, whence $|u_i| \le 1$ and $u_i^2 \le |u_i|$ for every $i$, so $\|u\|_1 \ge \|u\|_2^2 = 1$. Moreover,
$$1 = \sum_{i=2}^N u_i^2 \le p \sum_{i=2}^N |u_i| = p \|u\|_1 \le \frac{49}{39} p,$$
so $p \ge 39/49$. On the other hand,
$$1 - p^2 = \sum_{i \ne i_*} u_i^2 \le \left(\sum_{i \ne i_*} |u_i|\right)^2 = q^2. \tag{10}$$
If $p \le 9/10$, then $39/49 \le p \le 9/10$ and $q \le 49/39 - p$ would imply
$$1 \le p^2 + q^2 \le p^2 + \left(\frac{49}{39} - p\right)^2.$$
Because $p \mapsto p^2 + (49/39 - p)^2$ is convex on $[39/49, 9/10]$, its maximum on that interval is attained at an endpoint: at $p = 39/49$ it equals $1521/2401 + (880/1911)^2 < 0.85 < 1$, and at $p = 9/10$ it equals $81/100 + (139/390)^2 = 142522/152100 < 1$. This contradiction forces
$$p > \frac{9}{10}, \qquad q \le \frac{49}{39} - p < \frac{139}{390} < \frac{9}{20} < \frac{p}{2}.$$
Hence $p > 2q$, and (10) yields
$$1 - p = \frac{1 - p^2}{1 + p} \le \frac{q^2}{1 + 9/10} = \frac{10}{19} q^2. \tag{11}$$
This proves part (1) of Theorem \ref{thm:mechanism}.

Now inspect the single second-difference term at $j = i_*$ in $E_2(u)$:
$$|u_{i_*} - 2 u_{i_*-1} + u_{i_*-2}| \ge |u_{i_*}| - 2|u_{i_*-1}| - |u_{i_*-2}|.$$
Because $u_0 = u_1 = 0$ and the indices $i_* - 1$ and $i_* - 2$ (when $\ge 2$) are distinct from $i_*$ and from each other, we have $|u_{i_*-1}| + |u_{i_*-2}| \le q$, and therefore $2|u_{i_*-1}| + |u_{i_*-2}| \le 2q$. Since $p - 2q > 0$, squaring preserves the lower bound:
$$E_2(u) \ge (u_{i_*} - 2 u_{i_*-1} + u_{i_*-2})^2 \ge (p - 2q)^2. \tag{12}$$
Assuming now $39/10 \le \lambda \le 4$, write $\delta := 1 - p \in [0, \frac{10}{19} q^2]$. Combining (12) with $J_N(u; \lambda) \le 1 + \lambda$ and expanding around $p = 1 - \delta$ gives
$$0 \ge J_N(u; \lambda) - (1 + \lambda) \ge (1 - \delta - 2q)^2 + \lambda(1 - \delta + q) - (1 + \lambda)$$
$$= 4 q^2 - (4 - \lambda) q - (2 - 4q + \lambda)\delta + \delta^2.$$
Since $q \ge 0$, $\lambda \le 4$, and $\delta \ge 0$, we have $2 - 4q + \lambda \le 6$ and $\delta^2 \ge 0$, so (11) yields
$$0 \ge 4 q^2 - (4 - \lambda) q - 6 \cdot \frac{10}{19} q^2 = \frac{16}{19} q^2 - (4 - \lambda) q.$$
Whether $q = 0$ or $q > 0$, dividing by $q$ in the latter case gives
$$q \le \frac{19}{16}(4 - \lambda) \le \frac{19}{16}\cdot \frac{1}{10} = \frac{19}{160}. \tag{13}$$

## Nonterminal peak exclusion {#sec.nonterminal}

Suppose for contradiction that $39/10 \le \lambda \le 4$, $J_N(u; \lambda) \le 1 + \lambda$, and the peak index satisfies $i_* < N$. Then $i_* + 1 \in \{3, \dots, N\}$ is a valid row of $E_2(u)$. Since $i_* + 1 \ne i_*$ and $i_* - 1 \ne i_*$ (with $u_{i_*-1} = 0$ if $i_* = 2$), we have $|u_{i_*+1}| + |u_{i_*-1}| \le q$, so row $i_* + 1$ alone satisfies
$$|u_{i_*+1} - 2 u_{i_*} + u_{i_*-1}| \ge 2|u_{i_*}| - |u_{i_*+1}| - |u_{i_*-1}| \ge 2p - q.$$
By $p > 9/10$ and (13),
$$2p - q > \frac{18}{10} - \frac{19}{160} = \frac{269}{160} > 1.$$
Using $\|u\|_1 \ge 1$ as shown in Section \ref{sec.loc}, we obtain
$$J_N(u; \lambda) \ge (2p - q)^2 + \lambda \|u\|_1 > 1 + \lambda,$$
contradicting $J_N(u; \lambda) \le 1 + \lambda$. Thus $i_* = N$ necessarily, completing part (2) of Theorem \ref{thm:mechanism}.

## Discarded-mass residual bound {#sec.residual}

Assume $\lambda \in [39/10, 4)$ and $J_N(u; \lambda) \le 1 + \lambda$. We first verify that $s \mapsto g(s; \lambda)$ attains its unique global minimum over $\mathbb{R}$ inside $(0, 1/5)$: by Lemma \ref{lem:twosite_calculus} and the intermediate value theorem, $\Phi$ has a unique root $t \in (0, 1/5)$ satisfying $\Phi(t) = \lambda$; using $(1 - 2s - s^2)/(1 - s) = (1 - s) - 2s^2/(1 - s)$ wherever $1 - 2s - s^2 > 0$ and $\Phi(s) \le 0 < \lambda$ otherwise, (8) gives $\partial_s g(s; \lambda) < 0$ on $(0, t)$ and $\partial_s g(s; \lambda) > 0$ on $(t, 1)$, while Lemma \ref{lem:twosite_calculus}(1)-(2) rules out $s < 0$ and $s \ge 1$. Hence $J_{\min}(\lambda) := \inf_{s \in \mathbb{R}} g(s; \lambda) = g(t; \lambda) < g(0; \lambda) = 1 + \lambda \le 5$, which simultaneously establishes part (4) of Theorem \ref{thm:mechanism}. Note also that any $u$ satisfying $J_N(u; \lambda) \le J_{\min}(\lambda)$ automatically satisfies $J_N(u; \lambda) \le 1 + \lambda$, so Sections \ref{sec.loc} and \ref{sec.nonterminal} apply whenever $J_N(u; \lambda) \le 1 + \lambda$, yielding $i_* = N$, $p = |u_N| > 9/10$, and $q = \|u\|_1 - p \le 19/160$.

If $N = 3$, there are no coordinates with index $\le N - 2$ other than the clamped entries $u_0 = u_1 = 0$, so $u_{\le N-2} = 0$ holds vacuously. Suppose now $N \ge 4$. Split $u = u_{\le N-2} + u_{\mathrm{tail}}$, where $u_{\mathrm{tail}} = (0, \dots, 0, u_{N-1}, u_N)$ and $u_{\le N-2} = (u_2, \dots, u_{N-2}, 0, 0)$. Set $r := \|u_{\le N-2}\|_1 = \sum_{j=2}^{N-2} |u_j| \le q$ and $s := \|u_{\mathrm{tail}}\|_2 = \sqrt{u_{N-1}^2 + u_N^2}$. Then $s \ge |u_N| = p > 0$, $s \le \|u\|_2 = 1$, and
$$1 - s^2 = \sum_{j=2}^{N-2} u_j^2 \le \left(\sum_{j=2}^{N-2} |u_j|\right)^2 = r^2.$$
Dropping the nonnegative rows $j \le N - 2$ from $E_2(u)$ and retaining only rows $N - 1$ and $N$, define $a := -2 u_{N-2} + u_{N-3}$ and $b := u_{N-2}$. Since $u_{N-3} = 0$ when $N = 4$ and $N - 3 \ne N - 2$ when $N \ge 5$, we have $|u_{N-2}| + |u_{N-3}| \le r$, hence $|a| \le 2r$ and $|b| \le r$. Also $|u_{N-1}| \le q$ and $|u_N - 2 u_{N-1}| \le p + 2q$. Expanding the last two rows gives
$$E_2(u) \ge (u_{N-1} + a)^2 + (u_N - 2 u_{N-1} + b)^2$$
$$= E_2(u_{\mathrm{tail}}) + 2 a u_{N-1} + a^2 + 2 b (u_N - 2 u_{N-1}) + b^2$$
$$\ge E_2(u_{\mathrm{tail}}) - 2|a||u_{N-1}| - 2|b||u_N - 2 u_{N-1}| \ge E_2(u_{\mathrm{tail}}) - 2(p + 4q)r.$$
Adding $\lambda \|u\|_1 = \lambda \|u_{\mathrm{tail}}\|_1 + \lambda r$ and using $0 < s \le 1$ (so $s \ge s^2$), we obtain
$$J_N(u; \lambda) \ge E_2(u_{\mathrm{tail}}) + \lambda \|u_{\mathrm{tail}}\|_1 + \bigl(\lambda - 2(p + 4q)\bigr) r$$
$$\ge s^2 J_N(u_{\mathrm{tail}}; \lambda) + \bigl(\lambda - 2(p + 4q)\bigr) r \ge s^2 J_{\min}(\lambda) + \bigl(\lambda - 2(p + 4q)\bigr) r.$$
Since $s^2 - 1 \ge -r^2$ and $0 < J_{\min}(\lambda) \le 5$, subtracting $J_{\min}(\lambda)$ yields
$$J_N(u; \lambda) - J_{\min}(\lambda) \ge \bigl(\lambda - 2(p + 4q) - 5r\bigr) r.$$
Substituting $\lambda \ge 39/10$, $p \le 1$, $r \le q$, and $q \le 19/160$ establishes (5):
$$J_N(u; \lambda) - J_{\min}(\lambda) \ge \left(\frac{39}{10} - 2 - 13q\right) r \ge \left(\frac{19}{10} - 13 \cdot \frac{19}{160}\right) r = \frac{57}{160} r.$$
In particular, if $J_N(u; \lambda) \le J_{\min}(\lambda)$, then $r \ge 0$ forces $r = 0$, so $u_{\le N-2} = 0$ identically. This proves part (3) of Theorem \ref{thm:mechanism}.

Figure \ref{fig:exclusion} illustrates the linear spectral gap $\frac{57}{160} r$ across signed perturbations at $N = 8, \lambda = 3.90$ alongside the unit-sphere normalized 3-site numerical candidate at $N = 8, \lambda = 0.50$ ($J_8 \approx 0.79531735 < g(t^*; 0.50) \approx 0.82141997$, without global optimality proof) computed by multi-start optimization in `code/verify.py`.

![Signed-tail exclusion mechanism. (a) Excess $J_N(u; \lambda) - J_{\min}(\lambda)$ against discarded tail mass $r$ for signed perturbations at $N = 8, \lambda = 3.90$, bounded below by the linear margin $\frac{57}{160} r$ from (5). (b) Unit-sphere profile at $N = 8$: identically zero for $j \le 6$ at $\lambda = 3.90$, versus the numerical 3-site candidate on $\{6, 7, 8\}$ at $\lambda = 0.50$. \label{fig:exclusion}](figures/fig2_exclusion_mechanism.png){width=98%}

<!-- audio-description
Figure 2 has two side-by-side panels. Panel (a) shows blue scatter points of excess J_N(u) - J_min against r x 10^4 up to 4.0 for signed perturbations at N = 8, lambda = 3.90, lying strictly above the red linear bound line (57/160)r. Panel (b) displays grouped bars for site indices j = 2 through 8 at N = 8: the dark blue bars for lambda = 3.90 are zero for j <= 6 and concentrate at j = 7, 8, whereas the orange bars for lambda = 0.50 show positive activation at j = 6, 7, 8.
-->

These numerical diagnostics confirm both parts of the finite-sum exclusion geometry visually: every signed perturbation clears the linear lower bound in (5), while sub-threshold activation at smaller penalty requires a dedicated global argument beyond $[39/10, 4)$.

## Terminal singleton and two-site optimality {#sec.optimality}

*Proof of part (4) of Theorem \ref{thm:mechanism} and Theorem \ref{thm:twosite}.* By the scalar minimization established in Section \ref{sec.residual}, $t \in (0, 1/5)$ is the unique global minimizer of $s \mapsto g(s; \lambda)$ on $\mathbb{R}$, with minimum value $J_{\min}(\lambda) = g(t; \lambda)$ equal to the right-hand side of (4).

Let $u \in S^{N-2}$ be any unit-sphere minimizer of $J_N(\cdot; \lambda)$ (or any competitor with $J_N(u; \lambda) \le J_{\min}(\lambda)$). By Section \ref{sec.residual}, $u_{\le N-2} = 0$, so $u$ is supported on $\{N - 1, N\}$. Moreover $u_N \ne 0$ (since $u_N = 0$ would force $u = \pm e_{N-1}$, whose energy satisfies $E_2(\pm e_{N-1}) \ge 5$, giving $J_N(\pm e_{N-1}; \lambda) \ge 5 + \lambda > 5 > J_{\min}(\lambda)$). Writing $u = u_N (s e_{N-1} + e_N)$ with $s := u_{N-1}/u_N$, scaling invariance yields $J_N(u; \lambda) = g(s; \lambda) \ge g(t; \lambda)$, with equality if and only if $s = t$, which by $\|u\|_2 = 1$ holds if and only if $u = \pm (t e_{N-1} + e_N)/\sqrt{1 + t^2}$. Lifting to nonzero $u \in \mathbb{R}^{N-1}$ by homogeneity establishes Theorem \ref{thm:twosite}. $\square$

*Proof of Theorem \ref{thm:singleton}.* We first treat $\lambda = 4$. Let $u \in S^{N-2}$ satisfy $J_N(u; 4) \le 1 + 4 = 5$. Applying Sections \ref{sec.loc} and \ref{sec.nonterminal} at $\lambda = 4$ gives $i_* = N$, $p = |u_N| > 9/10$, and (13) gives $q \le \frac{19}{16}(4 - 4) = 0$, whence $q = 0$. Hence $u_j = 0$ for all $j < N$ and $p = |u_N| = 1$, so $u = \pm e_N$ and $J_N(\pm e_N; 4) = 5$. Consequently $J_N(u; 4) \ge 5$ for every $u \in S^{N-2}$, with equality if and only if $u = \pm e_N$.

For $\lambda > 4$ and any $u \in S^{N-2}$, recall from Section \ref{sec.loc} that $\|u\|_1 \ge \|u\|_2^2 = 1$. Therefore
$$J_N(u; \lambda) = J_N(u; 4) + (\lambda - 4)\|u\|_1 \ge 5 + (\lambda - 4) \cdot 1 = 1 + \lambda,$$
with equality if and only if $J_N(u; 4) = 5$ and $\|u\|_1 = 1$, i.e., if and only if $u = \pm e_N$. Scaling homogeneity yields $C_N(\lambda) = 1/(1 + \lambda)$ for all $\lambda \ge 4$.

Finally, for sharpness at $\lambda = 4$, let $\lambda' < 4$. If $\lambda' < 0$, taking $t = 1/2$ in (7) gives $E_2(u(1/2)) = 1/5 < 1$ and $(1 + 1/2)/\sqrt{1 + 1/4} > 1$, so $g(1/2; \lambda') < 1 + \lambda'$. If $0 \le \lambda' < 4$, choose $t := \min\bigl((4 - \lambda')/20,\, 1/10\bigr) > 0$. Using $(1 + t)/\sqrt{1 + t^2} \le 1 + t$ and
$$\frac{1 - 4t + 5t^2}{1 + t^2} = 1 - \frac{4t(1 - t)}{1 + t^2},$$
we observe that $4(1 - t) - \lambda'(1 + t^2) = (4 - \lambda') - 4t - \lambda' t^2 \ge 20 t - 4 t - 0.4 t > 0$, whence $\lambda' t < 4t(1 - t)/(1 + t^2)$ and therefore $g(t; \lambda') < 1 + \lambda'$. $\square$

\begin{remark}[Behavior below $\lambda = 39/10$]\label{rem:subthreshold}
The parameter $\lambda = 39/10$ is a convenient rational cutoff for the finite-sum estimate (5), where $39/10 - 2 - 13(19/160) = 57/160 > 0$, rather than a sharp transition point (the same inequality still yields a positive coefficient $307/1600$ at $L = 3.89$). For $N \ge 4$ below $39/10$, a local first-order KKT test on the inactive coordinate $u_{N-2}$ around the two-site branch gives the local instability threshold $\lambda_3 = \Phi(t_3) \approx 0.84642254$ ($t_3 = (9 - \sqrt{57})/4 \approx 0.36254139$), where $\lambda \sqrt{1 + t^2} = 2(4t - 1)$ (while for $N \ge 5$ the next coordinate derivative at $u_{N-3}$ has smaller magnitude $2t/\sqrt{1 + t^2}$ there). In numerical probes at $N = 3$ and $N = 6$, the two-site value is still attained at $\lambda \in \{3.50, 2.00, 1.00\}$, while at $\lambda = 0.50$ a three-site numerical candidate on $\{N - 2, N - 1, N\}$ achieves $J_6 = 0.79531735 < g(t^*; 0.50) = 0.82141997$. Global optimality on $(0, 39/10)$ remains unproved here.
\end{remark}

# Verification and formalization {#sec.verify}

All results have been checked across six formalized Lean 4 theorem statements, selected exact rational arithmetic checks in zero-libm C99, and a symbolic and numerical Python suite.

1. **Lean 4 formalization:** Six formal theorem statements covering the peak-row lower bound, nonterminal peak impossibility, residual-mass exclusion ($J_N(u; \lambda) \le g(t; \lambda)$ forcing $u_k = 0$ for $k \le N - 2$), unique two-site branch minimization on $[0, 1/5]$ (stated as uniqueness of the coupled root-and-minimality condition, while internal strict antitonicity proves root uniqueness alone and minimization is proved over all $s \in \mathbb{R}$), singleton regime with sharpness, and two-site terminal regime are proved with zero `sorry` admissions on Mathlib using only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and verified against the compact challenge file `lean/Challenge.lean`. Auxiliary prose estimates (such as the negative-$s$ and $s \ge 1$ parts of Lemma \ref{lem:twosite_calculus} as standalone statements, the smooth extension and right derivative at $0$, the localized bound (11), $2q < 9/10$, standalone strict monotonicity of $\Phi$, and the unspecialized quantitative residual coefficient in (5) under $J_N \le 1 + \lambda$) are proved in Sections \ref{sec.variational}-\ref{sec.proofs} and checked independently rather than exported separately in `lean/Challenge.lean`.
2. **Zero-libm exact rational C99 certifier:** Pure checked 128-bit integer and rational interval arithmetic checks the exact localization constants ($\|u\|_1 \le 49/39$, $q \le 19/160$, $2p - q > 269/160$, and residual margin $57/160 > 0$), evaluates the monotonicity numerator of $\Phi$ on 41 rational sample points $k/200 \in [0, 1/5]$ (with continuous monotonicity proved analytically in Lemma \ref{lem:twosite_calculus} and Lean 4), computes exact rational upper bounds below $1 + \lambda$ for the stationary branch at $\lambda \in \{39/10, 79/20, 399/100\}$ alongside root sign-change intervals of width $1/81920$, and checks discrete alternating $N = 3 \dots 10$ competitors ($E_2 = 10 + 16(N - 3)$). Paired sabotage controls verify rejection of all four mutated checks (lowering the cutoff to $38/10$, flipping a sign in $\Phi$, collapsing the rational square-root interval upper bound, and lowering the assumed nonterminal energy floor from $5$ to $1$), while builds across optimization levels and undefined-behavior sanitization (`-O0 == -O2 == -fsanitize=undefined`) produce byte-identical outputs with zero FMA instructions verified on `-O2` (with optional `-fsanitize=address` supported by the harness).
3. **Symbolic, 50-digit, and multi-start numerical verification:** Exact symbolic differentiation and rational arithmetic confirm (8) and all exclusion margins; evaluation at 50-digit working precision supplies the rounded branch points $t^*(\lambda)$ and $C_N(\lambda)$; pure-NumPy binary64 spherical proximal-gradient and Riemannian Newton optimization across $N = 3 \dots 10$ matches the exact two-site formula within $\le 5.56 \times 10^{-17}$ (maximum observed difference $5.5511 \dots \times 10^{-17} = 2^{-54}$) with zero tail mass; and 14,100 binary64 random signed trials across $N = 3 \dots 20$ produce zero violations of (2) together with 280 direct numerical checks of the quantitative residual-mass inequality (5).

Table \ref{tab:verify} summarizes the rounded two-site roots, sharp constants, and multi-start optimization residuals across the transition window.

| $\lambda$ | $t^*(\lambda)$ | $C_N(\lambda)$ | $1/C_N(\lambda)$ | $N = 3 \dots 10$ max diff | Max tail mass |
|:---:|---:|---:|---:|---:|:---:|
| $3.90$ | $0.023589004417$ | $0.204131294538$ | $4.898807908232$ | $2.78 \times 10^{-17}$ | $0$ |
| $3.95$ | $0.012129497506$ | $0.202032650039$ | $4.949695011201$ | $0$ | $0$ |
| $3.99$ | $0.002484544566$ | $0.200401301121$ | $4.989987561998$ | $5.55 \times 10^{-17}$ | $0$ |
| $4.00$ | $0$ | $0.200000000000$ | $5.000000000000$ | $0$ | $0$ |
| $4.01$ | $0$ | $0.199600798403$ | $5.010000000000$ | $0$ | $0$ |

: Rounded two-site roots (12 decimal places), sharp constants, and multi-start optimization residuals across $N = 3 \dots 10$. Zero entries in the last two columns denote agreement within IEEE-754 double precision and zero tail coordinates after proximal thresholding. \label{tab:verify}

At $\lambda = 4.00$ and $\lambda = 4.01$, all multi-start binary64 optimizations recover $t^* = 0$, $C_N(\lambda) = 1/(1 + \lambda)$, and identically zero tail coordinates to machine precision.

# Concluding remarks {#sec.concluding}

We have determined the exact sharp constant $C_N(\lambda)$ and all unit-sphere extremizers in the clamped discrete fourth-order $\ell^2$-$\ell^1$-$H^2$ Nash inequality (2) for every integer $N \ge 3$ and every $\lambda \ge 39/10$. At $\lambda = 4$, the unique extremizers undergo a sharp transition from the terminal singleton $\pm e_N$ to the positive two-site terminal branch $\pm (t e_{N-1} + e_N)/\sqrt{1 + t^2}$ on $\{N - 1, N\}$, independently of the chain length $N$. The proof avoids entrywise absolute-value contraction, which can strictly increase fourth-order bending energy, and instead relies on an explicit finite-sum localization, nonterminal peak impossibility, and a linear discarded-mass spectral gap $\frac{57}{160} r > 0$ for nonzero earlier mass $r > 0$.

These results cover clamped finite chains of length $N \ge 3$ and penalty parameters $\lambda \ge 39/10$. The degenerate $N = 2$ single-coordinate case, multi-site support cascades below $\lambda = 39/10$, and periodic, free, or Neumann boundary conditions lie outside the scope of the present theorems.

# Code and data {#sec.code}

The code and data are archived at https://github.com/mik-tf/discrete-fourth-order-l2-nash-transition (DOI: 10.5281/zenodo.25822628).

All verification artifacts can be reproduced from the repository root:

- **Lean 4 formalization:** From `lean/`, run `lake build`, `lake env lean AxiomsCheck.lean`, and `lean-challenge-check` against `lean/Challenge.lean`.
- **Zero-libm C99 certifier:** Run `bash code/run_c99.sh`, which compiles `code/certify_fourth_order_l2_nash.c` with `-std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -fno-builtin` at `-O0`, `-O2`, and `-fsanitize=undefined` (add `C99_WITH_ASAN=1` for AddressSanitizer), checks `FMA=0` via `objdump -d`, verifies byte-identical SHA-256 outputs, and runs `--selftest` paired sabotage controls.
- **Python verification and figures:** Run `python3 code/verify.py` (requires only `numpy`, `sympy`, and `mpmath`) and `python3 code/make_figures.py` (requires `numpy` and `matplotlib`).

Together, these three layers reproduce every number in Table \ref{tab:verify}, the C99 certificate output, and the compiled figures from a clean checkout.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Alexei A. Ilyin, Ari Laptev, and Sergey V. Zelik, whose discrete interpolation framework in *Sharp interpolation inequalities for discrete operators and applications*, *Bulletin of Mathematical Sciences* [ILZ15], is the starting point of the sharp finite-difference Nash constants studied here.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google), ChatGPT (OpenAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search and drafting.

# References {#sec.refs .unnumbered}

- [CL93] E. A. Carlen and M. Loss, "Sharp constant in Nash's inequality," *International Mathematics Research Notices* 1993, no. 7, 213-215.
- [DPD02] M. A. del Pino and J. Dolbeault, "Best constants for Gagliardo-Nirenberg inequalities and applications to nonlinear diffusions," *Journal de Mathématiques Pures et Appliquées* 81 (2002), no. 9, 847-875. doi:10.1016/S0021-7824(02)01266-7.
- [GGS10] F. Gazzola, H.-C. Grunau, and G. Sweers, *Polyharmonic Boundary Value Problems*, Lecture Notes in Mathematics 1991, Springer, Berlin, 2010. doi:10.1007/978-3-642-12245-3.
- [ILZ15] A. A. Ilyin, A. Laptev, and S. V. Zelik, "Sharp interpolation inequalities for discrete operators and applications," *Bulletin of Mathematical Sciences* 5 (2015), no. 1, 19-57. doi:10.1007/s13373-014-0060-8, arXiv:1407.0675.
- [Nas58] J. F. Nash, "Continuity of solutions of parabolic and elliptic equations," *American Journal of Mathematics* 80 (1958), no. 4, 931-954. doi:10.2307/2372841.
- [OLCO13] V. Ozoliņš, R. Lai, R. Caflisch, and S. Osher, "Compressed modes for variational problems in mathematics and physics," *Proceedings of the National Academy of Sciences* 110 (2013), no. 46, 18368-18373. doi:10.1073/pnas.1318679110.
