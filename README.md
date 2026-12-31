# Exact Terminal Support Transition for a Clamped Discrete Fourth-Order L2-L1-H2 Nash Inequality

Michaël Perreault, ORCID [0009-0003-0017-7658](https://orcid.org/0009-0003-0017-7658), Independent researcher.

Version 1.0.1, 2026-12-31. (DOI: [10.5281/zenodo.25822628](https://doi.org/10.5281/zenodo.25822628))

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25822628.svg)](https://doi.org/10.5281/zenodo.25822628)

For every integer $N \ge 3$ and every nonzero real sequence $u = (u_2, \dots, u_N) \in \mathbb{R}^{N-1}$ extended by clamped left boundary conditions $u_0 = u_1 = 0$, we determine the exact $N$-independent sharp constant $C_N(\lambda)$ and all unit-sphere extremizers in the normalized fourth-order Nash inequality
$$\|u\|_2^2 \le C_N(\lambda)\bigl(E_2(u) + \lambda \|u\|_2 \|u\|_1\bigr), \qquad E_2(u) := \sum_{j=2}^N (u_j - 2 u_{j-1} + u_{j-2})^2,$$
across the entire parameter range $\lambda \ge 39/10$.

## Main results

- **Terminal singleton regime ($\lambda \ge 4$) and sharpness.** For every $N \ge 3$ and every $\lambda \ge 4$, $C_N(\lambda) = 1/(1 + \lambda)$, uniquely attained on the unit sphere by $\pm e_N$. For every $\lambda < 4$, sufficiently small $t > 0$ makes the positive two-site perturbation $(t e_{N-1} + e_N)/\sqrt{1 + t^2}$ strictly beat $e_N$.
- **Uniform two-site terminal regime ($39/10 \le \lambda < 4$).** For every $N \ge 3$ and every $\lambda \in [39/10, 4)$, every unit-sphere minimizer is supported strictly on $\{N - 1, N\}$ with matching signs, uniquely given by $\pm (t e_{N-1} + e_N)/\sqrt{1 + t^2}$ where $t \in (0, 1/5)$ is the unique root of $\lambda = 4(1 - 2t - t^2)/((1 - t)\sqrt{1 + t^2})$ and $1/C_N(\lambda) = (1 - 4t + 5t^2)/(1 + t^2) + \lambda(1 + t)/\sqrt{1 + t^2}$.
- **All-$N$ signed-tail exclusion mechanism.** A four-step finite-sum argument for $\lambda \in [39/10, 4)$ and $N \ge 4$ (localization $p > 9/10 > 2q$, peak-row bound $q \le 19/160$ with terminal peak $i_* = N$, discarded-mass residual bound $J_N(u) - J_{\min} \ge (39/10 - 2 - 13 q) r \ge \frac{57}{160} r > 0$ for every unit-sphere vector with $J_N(u) \le 1 + \lambda$ and $r > 0$, and strict monotonicity of the stationary branch on $[0, 1/5]$) forces $u_{\le N-2} = 0$ identically whenever $J_N(u) \le J_{\min}(\lambda)$ (in particular at every global minimizer).

The theorems hold for all $N \ge 3$ and $\lambda \ge 39/10$; the $N = 2$ single-coordinate case, multi-site cascades below $39/10$, and periodic or free boundary conditions lie outside the scope of this work.

## Contents

| Path | What it is |
|:--|:--|
| `paper.md`, `discrete-fourth-order-l2-nash-transition.pdf` | the research paper |
| `intro/intro.md`, `intro/intro.pdf` | a plain-language introduction |
| `lean/` | Lean 4 project on Mathlib v4.36.0 (`FourthOrderL2Nash` and `Challenge.lean`) |
| `code/` | zero-libm exact rational C99 certifier, 50-digit Python verification, and figure script |
| `figures/` | the two figures as PNG |
| `results/` | outputs of the C99, Python, boundary-scan, and Lean checks, and checksums |
| `PROVENANCE.md` | how the research paper was built, audited, and verified |

## Verification

```
pip install -r code/requirements.txt
make -B check   # forces C99 (-O0 == -O2 == UBSan, FMA=0, selftest) and 50-digit Python checks
make figures    # redraws the figures
make pdf        # compiles the research paper and introduction PDFs
make lean       # builds the Lean 4 proof library
```

The Lean 4 library `FourthOrderL2Nash` formalizes six core theorem statements (`finite_sum_peak_lower_bound`, `nonterminal_peak_impossible`, `residual_mass_exclusion`, `two_site_branch_unique`, `nash4_singleton_regime`, and `nash4_two_site_regime`) with zero `sorry`s and standard axioms only, audited against `lean/Challenge.lean`. The zero-libm C99 program checks exact rational inequalities, evaluates a 41-point sample of the `Phi` monotonicity numerator, computes root intervals and upper bounds below `1 + lambda`, and checks four paired sabotage controls (`C99_WITH_ASAN=1` adds AddressSanitizer).

## Cite as

Michaël Perreault, *Exact Terminal Support Transition for a Clamped Discrete Fourth-Order L2-L1-H2 Nash Inequality*, research paper, version 1.0.1, 2026. See `CITATION.cff`.

## Licenses

The text and figures are licensed under CC BY 4.0 (`LICENSE-paper.md`). The code and the Lean project are licensed under the MIT License (`LICENSE`).
