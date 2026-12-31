import Mathlib

namespace FourthOrderL2Nash

noncomputable section

/-- Clamped extension of `u = (u_2, ..., u_N)` with `u_0 = u_1 = 0`. -/
def extU (N : ℕ) (u : Fin (N - 1) → ℝ) (j : ℕ) : ℝ :=
  if h : 2 ≤ j ∧ j ≤ N then u ⟨j - 2, by omega⟩ else 0

/-- Discrete fourth-order bending energy `E_2(u)`. -/
def E2 (N : ℕ) (u : Fin (N - 1) → ℝ) : ℝ :=
  ∑ k : Fin (N - 1),
    (extU N u (k.1 + 2) - 2 * extU N u (k.1 + 1) + extU N u k.1) ^ 2

/-- Squared Euclidean norm `‖u‖_2^2`. -/
def l2Sq (N : ℕ) (u : Fin (N - 1) → ℝ) : ℝ :=
  ∑ k : Fin (N - 1), (u k) ^ 2

/-- `ℓ^1` norm `‖u‖_1`. -/
def l1Norm (N : ℕ) (u : Fin (N - 1) → ℝ) : ℝ :=
  ∑ k : Fin (N - 1), |u k|

/-- Normalized fourth-order Nash functional `J_N(u; λ)`. -/
def J (N : ℕ) (lam : ℝ) (u : Fin (N - 1) → ℝ) : ℝ :=
  E2 N u / l2Sq N u + lam * l1Norm N u / Real.sqrt (l2Sq N u)

/-- Terminal unit coordinate vector `e_N`. -/
def eN (N : ℕ) : Fin (N - 1) → ℝ :=
  fun k => if k.1 = N - 2 then 1 else 0

/-- Unnormalized two-site terminal vector `t e_{N-1} + e_N`. -/
def twoSiteVec (N : ℕ) (t : ℝ) : Fin (N - 1) → ℝ :=
  fun k => if k.1 = N - 2 then 1 else if k.1 + 1 = N - 2 then t else 0

/-- Unit-sphere two-site terminal vector `(t e_{N-1} + e_N) / √(1 + t^2)`. -/
def twoSiteUnit (N : ℕ) (t : ℝ) : Fin (N - 1) → ℝ :=
  fun k => twoSiteVec N t k / Real.sqrt (1 + t ^ 2)

/-- Two-site stationary curve `Φ(t) = 4(1 - 2t - t^2) / ((1 - t)√(1 + t^2))`. -/
def phiTwoSite (t : ℝ) : ℝ :=
  4 * (1 - 2 * t - t ^ 2) / ((1 - t) * Real.sqrt (1 + t ^ 2))

/-- Signed two-site normalized objective `g(t; λ)`. -/
def gTwoSite (lam t : ℝ) : ℝ :=
  (1 - 4 * t + 5 * t ^ 2) / (1 + t ^ 2) + lam * (1 + |t|) / Real.sqrt (1 + t ^ 2)

theorem finite_sum_peak_lower_bound
    (N : ℕ) (hN : 3 ≤ N) (lam : ℝ) (hlam1 : (39 : ℝ) / 10 ≤ lam) (hlam2 : lam ≤ 4)
    (u : Fin (N - 1) → ℝ) (hu : l2Sq N u = 1) (hJ : J N lam u ≤ 1 + lam)
    (iStar : Fin (N - 1)) (hiStar : ∀ k : Fin (N - 1), |u k| ≤ |u iStar|) :
    (9 : ℝ) / 10 < |u iStar| ∧
      2 * (l1Norm N u - |u iStar|) < |u iStar| ∧
      l1Norm N u - |u iStar| ≤ 19 / 160 ∧
      (|u iStar| - 2 * (l1Norm N u - |u iStar|)) ^ 2 ≤ E2 N u := by
  sorry

theorem nonterminal_peak_impossible
    (N : ℕ) (hN : 3 ≤ N) (lam : ℝ) (hlam1 : (39 : ℝ) / 10 ≤ lam) (hlam2 : lam ≤ 4)
    (u : Fin (N - 1) → ℝ) (hu : l2Sq N u = 1) (hJ : J N lam u ≤ 1 + lam)
    (iStar : Fin (N - 1)) (hiStar : ∀ k : Fin (N - 1), |u k| ≤ |u iStar|) :
    iStar.1 = N - 2 := by
  sorry

theorem residual_mass_exclusion
    (N : ℕ) (hN : 3 ≤ N) (lam : ℝ) (hlam1 : (39 : ℝ) / 10 ≤ lam) (hlam2 : lam < 4)
    (u : Fin (N - 1) → ℝ) (hu : l2Sq N u = 1)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1 / 5) (hphi : phiTwoSite t = lam)
    (hJ : J N lam u ≤ gTwoSite lam t) :
    ∀ k : Fin (N - 1), k.1 < N - 3 → u k = 0 := by
  sorry

theorem two_site_branch_unique
    (lam : ℝ) (hlam1 : (39 : ℝ) / 10 ≤ lam) (hlam2 : lam < 4) :
    ∃! t : ℝ, 0 < t ∧ t < 1 / 5 ∧ phiTwoSite t = lam ∧
      (∀ s : ℝ, s ≠ t → gTwoSite lam t < gTwoSite lam s) := by
  sorry

theorem nash4_singleton_regime
    (N : ℕ) (hN : 3 ≤ N) (lam : ℝ) (hlam : 4 ≤ lam) :
    (∀ u : Fin (N - 1) → ℝ,
      l2Sq N u ≤ (1 / (1 + lam)) * (E2 N u + lam * Real.sqrt (l2Sq N u) * l1Norm N u)) ∧
    (∀ u : Fin (N - 1) → ℝ, l2Sq N u = 1 →
      (J N lam u = 1 + lam ↔ u = eN N ∨ u = fun k => - eN N k)) ∧
    (∀ lam' : ℝ, lam' < 4 → ∃ t : ℝ, 0 < t ∧ J N lam' (twoSiteUnit N t) < 1 + lam') := by
  sorry

theorem nash4_two_site_regime
    (N : ℕ) (hN : 3 ≤ N) (lam : ℝ) (hlam1 : (39 : ℝ) / 10 ≤ lam) (hlam2 : lam < 4)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1 / 5) (hphi : phiTwoSite t = lam) :
    (∀ u : Fin (N - 1) → ℝ,
      l2Sq N u ≤
        (1 / ((1 - 4 * t + 5 * t ^ 2) / (1 + t ^ 2) + lam * (1 + t) / Real.sqrt (1 + t ^ 2))) *
          (E2 N u + lam * Real.sqrt (l2Sq N u) * l1Norm N u)) ∧
    (∀ u : Fin (N - 1) → ℝ, l2Sq N u = 1 →
      (J N lam u = (1 - 4 * t + 5 * t ^ 2) / (1 + t ^ 2) + lam * (1 + t) / Real.sqrt (1 + t ^ 2) ↔
        u = twoSiteUnit N t ∨ u = fun k => - twoSiteUnit N t k)) := by
  sorry

end

end FourthOrderL2Nash
