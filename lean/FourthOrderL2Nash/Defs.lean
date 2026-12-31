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

end

end FourthOrderL2Nash
