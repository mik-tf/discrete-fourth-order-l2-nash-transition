# Provenance

This record documents how the manuscript, formalization, and verification certificates in this archive were produced. All computational checks can be reproduced from `code/`, and the formal verification can be reproduced from `lean/`.

Author model family: Gemini (Google)
Referee model family: ChatGPT (OpenAI)
Priority auditor model family: ChatGPT (OpenAI)

## Timeline

| Date | Step |
|:--|:--|
| 2026-12-30 | Literature and priority audit against discrete and continuous Nash/Gagliardo-Nirenberg and polyharmonic literature (`Nas58`, `CL93`, `DPD02`, `GGS10`, `ILZ15`). |
| 2026-12-30 | Complete finite-sum localization, nonterminal peak exclusion, linear discarded-mass residual bound, and monotone two-site branch proofs (`paper.md`). |
| 2026-12-30 | Independent Lean 4 formalization (`lean/Challenge.lean`, `lean/FourthOrderL2Nash/`), zero-libm exact rational C99 certifier (`code/certify_fourth_order_l2_nash.c`), and 50-digit + pure-NumPy numerical verification (`code/verify.py`, `figures/`). |
| 2026-12-30 | Independent cross-family mathematical refereeing, boundary-hypothesis scan (`results/boundary_scan.txt`), and companion introduction (`intro/intro.md`). |

## Unformalized-Prose Lemma Inventory

| Lemma / Result | Status | Independent Referee Family |
|:--|:--|:--|
| Lemma 1 (parts 1-2 for arbitrary `lambda > 0`, smooth extension on `[0, 1)` and right derivative `lambda - 4` at `0`) as standalone exported statement (local helpers `hflip` and `hgt1` inside `gTwoSite_strict_min` and `gPos_hasDerivAt` for arbitrary `lam` and `s < 1` are private in `Proofs.lean`) | new | ChatGPT (OpenAI) |
| Theorem 3 part 1 auxiliary bounds `(11)` (`1 - p <= (10/19) q^2`) and `2q < 9/10` as separate exported claims (`localization_step1` proves `(11)` internally and the `q`-cap yields `2q < 9/10`) | new | ChatGPT (OpenAI) |
| Theorem 3 part 3 unspecialized quantitative lower bound (5) for nonzero tails `r > 0` under `J_N(u; lambda) <= 1 + lambda` (`lean/Challenge.lean` exports the vanishing conclusion under `J_N(u; lambda) <= gTwoSite lam t` directly, with `h_excess` and `h_margin` proved internally) | new | ChatGPT (OpenAI) |
| Theorem 3 part 4 standalone strict decreasing property of `Phi` on `[0, 1/5]` (`phiTwoSite_strictAntiOn` proves injectivity/antitonicity on `[0, 1/5]` internally and `gTwoSite_strict_min` minimizes over all real `s`; `lean/Challenge.lean` exports uniqueness of the coupled root-and-minimality condition) | new | ChatGPT (OpenAI) |
| Remark 4 (local KKT threshold `lambda_3` for `N >= 4` and sub-threshold numerical candidates) | new | ChatGPT (OpenAI) |

## Cross-Family Adversarial Priority Audit

Priority auditor model family: ChatGPT (OpenAI)

An independent ChatGPT (OpenAI) adversarial priority audit examined the full proof bodies and intermediate estimates of Nash (1958), Carlen-Loss (1993), del Pino-Dolbeault (2002), Gazzola-Grunau-Sweers (2010), and Ilyin-Laptev-Zelik (2015), confirming that none establish the `N`-independent terminal transition at `lambda = 4`, the `39/10 <= lambda < 4` two-site branch, or the all-`N` signed-tail exclusion mechanism. No blocking prior art or superseded claim was found (`CONVERGING: yes`).

## Authorship and scope limits

The author is Michaël Perreault. No human referee outside the automated cross-family audit has examined the proof. The theorems apply to clamped finite chains of length `N >= 3` and penalty parameter `lambda >= 39/10`; multi-site cascades below `lambda = 39/10` and alternative boundary conditions lie outside the proved regime. The use of AI families is disclosed in the `Use of AI` section of `paper.md`.
