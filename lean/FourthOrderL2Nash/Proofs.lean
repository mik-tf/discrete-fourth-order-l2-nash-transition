import Mathlib
import FourthOrderL2Nash.Defs

namespace FourthOrderL2Nash

noncomputable section

private lemma sum_sq_le_sq_sum {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∑ x ∈ s, (f x) ^ 2 ≤ (∑ x ∈ s, f x) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ x ∈ s, f x :=
      Finset.sum_nonneg (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have ih' := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    nlinarith [mul_nonneg ha0 hs0]

lemma l2Sq_nonneg (N : ℕ) (u : Fin (N - 1) → ℝ) : 0 ≤ l2Sq N u :=
  Finset.sum_nonneg (fun k _ => sq_nonneg (u k))

lemma l1Norm_nonneg (N : ℕ) (u : Fin (N - 1) → ℝ) : 0 ≤ l1Norm N u :=
  Finset.sum_nonneg (fun k _ => abs_nonneg (u k))

lemma E2_nonneg (N : ℕ) (u : Fin (N - 1) → ℝ) : 0 ≤ E2 N u :=
  Finset.sum_nonneg (fun k _ => sq_nonneg _)

lemma l2Sq_eq_zero_iff (N : ℕ) (u : Fin (N - 1) → ℝ) :
    l2Sq N u = 0 ↔ ∀ k, u k = 0 := by
  unfold l2Sq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (u k))]
  simp [sq_eq_zero_iff]

lemma extU_scale (N : ℕ) (c : ℝ) (u : Fin (N - 1) → ℝ) (j : ℕ) :
    extU N (fun k => c * u k) j = c * extU N u j := by
  unfold extU
  split_ifs <;> ring

lemma E2_scale (N : ℕ) (c : ℝ) (u : Fin (N - 1) → ℝ) :
    E2 N (fun k => c * u k) = c ^ 2 * E2 N u := by
  unfold E2
  simp only [extU_scale]
  have hterm : ∀ k : Fin (N - 1),
      (c * extU N u (k.1 + 2) - 2 * (c * extU N u (k.1 + 1)) + c * extU N u k.1) ^ 2 =
      c ^ 2 * (extU N u (k.1 + 2) - 2 * extU N u (k.1 + 1) + extU N u k.1) ^ 2 := by
    intro k; ring
  simp_rw [hterm, ← Finset.mul_sum]

lemma l2Sq_scale (N : ℕ) (c : ℝ) (u : Fin (N - 1) → ℝ) :
    l2Sq N (fun k => c * u k) = c ^ 2 * l2Sq N u := by
  unfold l2Sq
  have hterm : ∀ k : Fin (N - 1), (c * u k) ^ 2 = c ^ 2 * (u k) ^ 2 := fun k => by ring
  simp_rw [hterm, ← Finset.mul_sum]

lemma l1Norm_scale (N : ℕ) (c : ℝ) (u : Fin (N - 1) → ℝ) :
    l1Norm N (fun k => c * u k) = |c| * l1Norm N u := by
  unfold l1Norm
  simp_rw [abs_mul, ← Finset.mul_sum]

lemma J_scale (N : ℕ) (lam c : ℝ) (hc : c ≠ 0) (u : Fin (N - 1) → ℝ) :
    J N lam (fun k => c * u k) = J N lam u := by
  unfold J
  rw [E2_scale, l2Sq_scale, l1Norm_scale]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hca : |c| ≠ 0 := abs_ne_zero.mpr hc
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  field_simp [hc2, hca]

lemma J_unit_eq (N : ℕ) (lam : ℝ) (u : Fin (N - 1) → ℝ) (hu : l2Sq N u = 1) :
    J N lam u = E2 N u + lam * l1Norm N u := by
  unfold J
  rw [hu, Real.sqrt_one]
  ring

lemma extU_at_idx (N : ℕ) (u : Fin (N - 1) → ℝ) (k : Fin (N - 1)) :
    extU N u (k.1 + 2) = u k := by
  unfold extU
  have hk : 2 ≤ k.1 + 2 ∧ k.1 + 2 ≤ N := ⟨by omega, by omega⟩
  simp only [hk, and_self, ↓reduceDIte]
  exact congrArg u (Fin.ext (by simp))

lemma extU_lt_two (N : ℕ) (u : Fin (N - 1) → ℝ) {j : ℕ} (hj : j < 2) :
    extU N u j = 0 := by
  unfold extU
  have hnot : ¬(2 ≤ j ∧ j ≤ N) := by omega
  simp only [hnot, ↓reduceDIte]

lemma l2Sq_eN (N : ℕ) (hN : 3 ≤ N) : l2Sq N (eN N) = 1 := by
  unfold l2Sq eN
  let iN : Fin (N - 1) := ⟨N - 2, by omega⟩
  rw [Finset.sum_eq_single iN]
  · simp [iN]
  · intro k _ hk
    have hne : k.1 ≠ N - 2 := by intro heq; apply hk; ext; exact heq
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ iN) h

lemma l1Norm_eN (N : ℕ) (hN : 3 ≤ N) : l1Norm N (eN N) = 1 := by
  unfold l1Norm eN
  let iN : Fin (N - 1) := ⟨N - 2, by omega⟩
  rw [Finset.sum_eq_single iN]
  · simp [iN]
  · intro k _ hk
    have hne : k.1 ≠ N - 2 := by intro heq; apply hk; ext; exact heq
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ iN) h

lemma extU_eN (N : ℕ) (hN : 3 ≤ N) (j : ℕ) :
    extU N (eN N) j = if j = N then 1 else 0 := by
  unfold extU eN
  by_cases hj : 2 ≤ j ∧ j ≤ N
  · simp only [hj, and_self, ↓reduceDIte]
    split_ifs with h1 h2 <;> first | omega | rfl
  · simp only [hj, ↓reduceDIte]
    split_ifs with h1 <;> first | omega | rfl

lemma E2_eN (N : ℕ) (hN : 3 ≤ N) : E2 N (eN N) = 1 := by
  unfold E2
  let iN : Fin (N - 1) := ⟨N - 2, by omega⟩
  rw [Finset.sum_eq_single iN]
  · simp_rw [extU_eN N hN]
    have h1 : iN.1 + 2 = N := by simp [iN]; omega
    have h2 : iN.1 + 1 ≠ N := by simp [iN]; omega
    have h3 : iN.1 ≠ N := by simp [iN]; omega
    simp [h1, h2, h3]
  · intro k _ hk
    simp_rw [extU_eN N hN]
    have hne : k.1 ≠ N - 2 := by intro heq; apply hk; ext; exact heq
    have h1 : k.1 + 2 ≠ N := by omega
    have h2 : k.1 + 1 ≠ N := by omega
    have h3 : k.1 ≠ N := by omega
    simp [h1, h2, h3]
  · intro h; exact absurd (Finset.mem_univ iN) h

lemma J_eN (N : ℕ) (hN : 3 ≤ N) (lam : ℝ) : J N lam (eN N) = 1 + lam := by
  rw [J_unit_eq N lam (eN N) (l2Sq_eN N hN), E2_eN N hN, l1Norm_eN N hN]
  ring

private lemma sum_two_sites {N : ℕ} (hN : 3 ≤ N) (f : Fin (N - 1) → ℝ)
    (hf : ∀ k : Fin (N - 1), k.1 ≠ N - 2 → k.1 ≠ N - 3 → f k = 0) :
    ∑ k : Fin (N - 1), f k = f ⟨N - 2, by omega⟩ + f ⟨N - 3, by omega⟩ := by
  let k2 : Fin (N - 1) := ⟨N - 2, by omega⟩
  let k1 : Fin (N - 1) := ⟨N - 3, by omega⟩
  have hk12 : k1 ≠ k2 := by
    intro h; have := congrArg Fin.val h; simp [k1, k2] at this; omega
  have hk1_mem : k1 ∈ Finset.univ.erase k2 := Finset.mem_erase.mpr ⟨hk12, Finset.mem_univ k1⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ k2)]
  rw [← Finset.add_sum_erase (Finset.univ.erase k2) f hk1_mem]
  have hzero : ∑ k ∈ (Finset.univ.erase k2).erase k1, f k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hne1 : k ≠ k1 := (Finset.mem_erase.mp hk).1
    have hne2 : k ≠ k2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    apply hf k
    · intro h; apply hne2; ext; exact h
    · intro h; apply hne1; ext; exact h
  rw [hzero, add_zero, add_comm]

lemma l2Sq_twoSiteVec (N : ℕ) (hN : 3 ≤ N) (t : ℝ) :
    l2Sq N (twoSiteVec N t) = 1 + t ^ 2 := by
  unfold l2Sq twoSiteVec
  rw [sum_two_sites hN]
  · have hne : N - 3 ≠ N - 2 := by omega
    have hsucc : N - 3 + 1 = N - 2 := by omega
    simp [hne, hsucc]
  · intro k h1 h2
    have hsucc : k.1 + 1 ≠ N - 2 := by omega
    simp [h1, hsucc]

lemma l1Norm_twoSiteVec (N : ℕ) (hN : 3 ≤ N) (t : ℝ) :
    l1Norm N (twoSiteVec N t) = 1 + |t| := by
  unfold l1Norm twoSiteVec
  rw [sum_two_sites hN]
  · have hne : N - 3 ≠ N - 2 := by omega
    have hsucc : N - 3 + 1 = N - 2 := by omega
    simp [hne, hsucc]
  · intro k h1 h2
    have hsucc : k.1 + 1 ≠ N - 2 := by omega
    simp [h1, hsucc]

lemma extU_twoSiteVec (N : ℕ) (hN : 3 ≤ N) (t : ℝ) (j : ℕ) :
    extU N (twoSiteVec N t) j = if j = N then 1 else if j = N - 1 then t else 0 := by
  unfold extU twoSiteVec
  by_cases hj : 2 ≤ j ∧ j ≤ N
  · simp only [hj, and_self, ↓reduceDIte]
    split_ifs with h1 h2 h3 h4 <;> first | omega | rfl
  · simp only [hj, ↓reduceDIte]
    split_ifs with h1 h2 <;> first | omega | rfl

lemma E2_twoSiteVec (N : ℕ) (hN : 3 ≤ N) (t : ℝ) :
    E2 N (twoSiteVec N t) = 1 - 4 * t + 5 * t ^ 2 := by
  unfold E2
  rw [sum_two_sites hN]
  · simp_rw [extU_twoSiteVec N hN t]
    have a1 : N - 2 + 2 = N := by omega
    have a2 : N - 2 + 1 = N - 1 := by omega
    have a3 : N - 2 ≠ N := by omega
    have a4 : N - 2 ≠ N - 1 := by omega
    have a5 : N - 1 ≠ N := by omega
    have b1 : N - 3 + 2 = N - 1 := by omega
    have b3 : N - 3 + 1 ≠ N := by omega
    have b4 : N - 3 + 1 ≠ N - 1 := by omega
    have b5 : N - 3 ≠ N := by omega
    have b6 : N - 3 ≠ N - 1 := by omega
    simp [a1, a2, a3, a4, a5, b1, b3, b4, b5, b6]
    ring
  · intro k h1 h2
    simp_rw [extU_twoSiteVec N hN t]
    have a1 : k.1 + 2 ≠ N := by omega
    have a2 : k.1 + 2 ≠ N - 1 := by omega
    have a3 : k.1 + 1 ≠ N := by omega
    have a4 : k.1 + 1 ≠ N - 1 := by omega
    have a5 : k.1 ≠ N := by omega
    have a6 : k.1 ≠ N - 1 := by omega
    simp [a1, a2, a3, a4, a5, a6]

lemma l2Sq_twoSiteUnit (N : ℕ) (hN : 3 ≤ N) (t : ℝ) :
    l2Sq N (twoSiteUnit N t) = 1 := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hfun : twoSiteUnit N t = fun k => (1 / Real.sqrt (1 + t ^ 2)) * twoSiteVec N t k := by
    ext k; unfold twoSiteUnit; ring
  rw [hfun, l2Sq_scale, l2Sq_twoSiteVec N hN t]
  rw [one_div, inv_pow, Real.sq_sqrt (le_of_lt hpos)]
  field_simp [ne_of_gt hpos]

lemma J_twoSiteUnit (N : ℕ) (hN : 3 ≤ N) (lam t : ℝ) :
    J N lam (twoSiteUnit N t) = gTwoSite lam t := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsq : Real.sqrt (1 + t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hfun : twoSiteUnit N t = fun k => (1 / Real.sqrt (1 + t ^ 2)) * twoSiteVec N t k := by
    ext k; unfold twoSiteUnit; ring
  rw [hfun, J_scale N lam (1 / Real.sqrt (1 + t ^ 2)) (one_div_ne_zero hsq)]
  unfold J gTwoSite
  rw [E2_twoSiteVec N hN t, l2Sq_twoSiteVec N hN t, l1Norm_twoSiteVec N hN t]

private lemma peak_prev_sum_le (N : ℕ) (u : Fin (N - 1) → ℝ) (iStar : Fin (N - 1)) :
    |extU N u (iStar.1 + 1)| + |extU N u iStar.1| ≤ l1Norm N u - |u iStar| := by
  unfold l1Norm
  rw [← Finset.add_sum_erase Finset.univ (fun k => |u k|) (Finset.mem_univ iStar)]
  have hsub : |extU N u (iStar.1 + 1)| + |extU N u iStar.1| ≤
      ∑ k ∈ Finset.univ.erase iStar, |u k| := by
    by_cases h0 : iStar.1 = 0
    · rw [h0, extU_lt_two N u (by omega), extU_lt_two N u (by omega)]
      simp only [zero_add, abs_zero, add_zero]
      exact Finset.sum_nonneg (fun k _ => abs_nonneg (u k))
    · by_cases h1 : iStar.1 = 1
      · have hk0 : (⟨0, by omega⟩ : Fin (N - 1)) ∈ Finset.univ.erase iStar := by
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          intro h; have := congrArg Fin.val h; simp [h1] at this
        have hex1 : extU N u (iStar.1 + 1) = u ⟨0, by omega⟩ := by
          have : iStar.1 + 1 = (⟨0, by omega⟩ : Fin (N - 1)).1 + 2 := by
            simp only [Fin.val_mk]; omega
          rw [this, extU_at_idx]
        have hex0 : extU N u iStar.1 = 0 := extU_lt_two N u (by omega)
        rw [hex1, hex0, abs_zero, add_zero]
        exact Finset.single_le_sum (fun k _ => abs_nonneg (u k)) hk0
      · have hge2 : 2 ≤ iStar.1 := by omega
        let k1 : Fin (N - 1) := ⟨iStar.1 - 1, by omega⟩
        let k2 : Fin (N - 1) := ⟨iStar.1 - 2, by omega⟩
        have hk1_mem : k1 ∈ Finset.univ.erase iStar := by
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          intro h; have := congrArg Fin.val h; simp [k1] at this; omega
        have hk2_mem : k2 ∈ (Finset.univ.erase iStar).erase k1 := by
          rw [Finset.mem_erase, Finset.mem_erase]
          refine ⟨?_, ?_, Finset.mem_univ _⟩
          · intro h; have := congrArg Fin.val h; simp [k1, k2] at this; omega
          · intro h; have := congrArg Fin.val h; simp [k2] at this; omega
        have hex1 : extU N u (iStar.1 + 1) = u k1 := by
          have : iStar.1 + 1 = k1.1 + 2 := by simp [k1]; omega
          rw [this, extU_at_idx]
        have hex0 : extU N u iStar.1 = u k2 := by
          have : iStar.1 = k2.1 + 2 := by simp [k2]; omega
          rw [this, extU_at_idx]
        rw [hex1, hex0, ← Finset.add_sum_erase (Finset.univ.erase iStar) (fun k => |u k|) hk1_mem]
        have hle2 : |u k2| ≤ ∑ k ∈ (Finset.univ.erase iStar).erase k1, |u k| :=
          Finset.single_le_sum (fun k _ => abs_nonneg (u k)) hk2_mem
        linarith
  linarith

private lemma nonterminal_adj_sum_le (N : ℕ) (u : Fin (N - 1) → ℝ)
    (iStar : Fin (N - 1)) (hlt : iStar.1 + 1 < N - 1) :
    |u ⟨iStar.1 + 1, hlt⟩| + |extU N u (iStar.1 + 1)| ≤ l1Norm N u - |u iStar| := by
  unfold l1Norm
  rw [← Finset.add_sum_erase Finset.univ (fun k => |u k|) (Finset.mem_univ iStar)]
  have hsub : |u ⟨iStar.1 + 1, hlt⟩| + |extU N u (iStar.1 + 1)| ≤
      ∑ k ∈ Finset.univ.erase iStar, |u k| := by
    let kNext : Fin (N - 1) := ⟨iStar.1 + 1, hlt⟩
    have hkNext_mem : kNext ∈ Finset.univ.erase iStar := by
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro h; have := congrArg Fin.val h; simp [kNext] at this
    by_cases h0 : iStar.1 = 0
    · have hex0 : extU N u (iStar.1 + 1) = 0 := extU_lt_two N u (by omega)
      rw [hex0, abs_zero, add_zero]
      exact Finset.single_le_sum (fun k _ => abs_nonneg (u k)) hkNext_mem
    · let kPrev : Fin (N - 1) := ⟨iStar.1 - 1, by omega⟩
      have hkPrev_mem : kPrev ∈ (Finset.univ.erase iStar).erase kNext := by
        rw [Finset.mem_erase, Finset.mem_erase]
        refine ⟨?_, ?_, Finset.mem_univ _⟩
        · intro h; have := congrArg Fin.val h; simp [kPrev, kNext] at this
        · intro h; have := congrArg Fin.val h; simp [kPrev] at this; omega
      have hex1 : extU N u (iStar.1 + 1) = u kPrev := by
        have hidx : iStar.1 + 1 = kPrev.1 + 2 := by dsimp [kPrev]; omega
        rw [hidx, extU_at_idx]
      rw [hex1, ← Finset.add_sum_erase (Finset.univ.erase iStar) (fun k => |u k|) hkNext_mem]
      have hle2 : |u kPrev| ≤ ∑ k ∈ (Finset.univ.erase iStar).erase kNext, |u k| :=
        Finset.single_le_sum (fun k _ => abs_nonneg (u k)) hkPrev_mem
      linarith
  linarith

private lemma localization_step1
    (N : ℕ) (lam : ℝ) (hlam1 : (39 : ℝ) / 10 ≤ lam)
    (u : Fin (N - 1) → ℝ) (hu : l2Sq N u = 1) (hJ : J N lam u ≤ 1 + lam)
    (iStar : Fin (N - 1)) (hiStar : ∀ k : Fin (N - 1), |u k| ≤ |u iStar|) :
    (9 : ℝ) / 10 < |u iStar| ∧
      2 * (l1Norm N u - |u iStar|) < |u iStar| ∧
      1 - |u iStar| ≤ (10 / 19) * (l1Norm N u - |u iStar|) ^ 2 ∧
      1 ≤ l1Norm N u := by
  set p := |u iStar|
  set q := l1Norm N u - p
  have hp0 : 0 ≤ p := abs_nonneg _
  have hq_eq : q = ∑ k ∈ Finset.univ.erase iStar, |u k| := by
    unfold q l1Norm
    rw [← Finset.add_sum_erase Finset.univ (fun k => |u k|) (Finset.mem_univ iStar)]
    ring
  have hq0 : 0 ≤ q := by
    rw [hq_eq]
    exact Finset.sum_nonneg (fun k _ => abs_nonneg (u k))
  have hl1_eq : l1Norm N u = p + q := by ring
  have hlam_pos : 0 < lam := by linarith
  have hJ_eq : J N lam u = E2 N u + lam * l1Norm N u := J_unit_eq N lam u hu
  have hl1_ub : l1Norm N u ≤ 49 / 39 := by
    have hE2 := E2_nonneg N u
    nlinarith
  have hp_sq_le : p ^ 2 ≤ 1 := by
    have h1 : (u iStar) ^ 2 ≤ l2Sq N u :=
      Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ iStar)
    rw [hu, ← sq_abs] at h1
    exact h1
  have hp_le1 : p ≤ 1 := by nlinarith
  have hl1_lb : 1 ≤ l1Norm N u := by
    have hterm : ∀ k : Fin (N - 1), (u k) ^ 2 ≤ |u k| := by
      intro k
      have hk1 : |u k| ≤ 1 := le_trans (hiStar k) hp_le1
      rw [← sq_abs (u k)]
      nlinarith [abs_nonneg (u k)]
    calc (1 : ℝ) = l2Sq N u := hu.symm
      _ = ∑ k : Fin (N - 1), (u k) ^ 2 := rfl
      _ ≤ ∑ k : Fin (N - 1), |u k| := Finset.sum_le_sum (fun k _ => hterm k)
      _ = l1Norm N u := rfl
  have h1_le_pl1 : 1 ≤ p * l1Norm N u := by
    have hterm : ∀ k : Fin (N - 1), (u k) ^ 2 ≤ p * |u k| := by
      intro k
      rw [← sq_abs (u k), sq]
      have hle : |u k| ≤ p := hiStar k
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    calc (1 : ℝ) = l2Sq N u := hu.symm
      _ ≤ ∑ k : Fin (N - 1), p * |u k| := Finset.sum_le_sum (fun k _ => hterm k)
      _ = p * l1Norm N u := by unfold l1Norm; rw [← Finset.mul_sum]
  have hp_ge_39_49 : 39 / 49 ≤ p := by
    have h := le_trans h1_le_pl1 (mul_le_mul_of_nonneg_left hl1_ub hp0)
    linarith
  have h_one_sub_p2_le_q2 : 1 - p ^ 2 ≤ q ^ 2 := by
    have hsplit : 1 = p ^ 2 + ∑ k ∈ Finset.univ.erase iStar, (u k) ^ 2 := by
      conv_lhs => rw [← hu]
      unfold l2Sq
      rw [← Finset.add_sum_erase Finset.univ (fun k => (u k) ^ 2) (Finset.mem_univ iStar), sq_abs]
    have hsum : ∑ k ∈ Finset.univ.erase iStar, (u k) ^ 2 ≤ q ^ 2 := by
      rw [hq_eq]
      have hsq : ∀ k : Fin (N - 1), (u k) ^ 2 = (|u k|) ^ 2 := fun k => (sq_abs (u k)).symm
      simp_rw [hsq]
      exact sum_sq_le_sq_sum _ _ (fun k _ => abs_nonneg (u k))
    linarith
  have hp_gt : (9 : ℝ) / 10 < p := by
    by_contra hle
    push_neg at hle
    have hq_ub : q ≤ 49 / 39 - p := by linarith
    have hq2_ub : q ^ 2 ≤ (49 / 39 - p) ^ 2 := by
      have hdiff_nonneg : 0 ≤ 49 / 39 - p := by linarith
      nlinarith
    have hquad : p ^ 2 + (49 / 39 - p) ^ 2 < 1 := by
      have h1 : (p - 39 / 49) * (p - 9 / 10) ≤ 0 := by nlinarith
      nlinarith
    linarith
  have h2q_lt_p : 2 * q < p := by
    have hq_ub : q < 49 / 39 - 9 / 10 := by linarith
    linarith
  have hdelta : 1 - p ≤ (10 / 19) * q ^ 2 := by
    have h1p : (19 : ℝ) / 10 ≤ 1 + p := by linarith
    have hprod : (1 - p) * (1 + p) = 1 - p ^ 2 := by ring
    nlinarith
  exact ⟨hp_gt, h2q_lt_p, hdelta, hl1_lb⟩

theorem finite_sum_peak_lower_bound
    (N : ℕ) (hN : 3 ≤ N) (lam : ℝ) (hlam1 : (39 : ℝ) / 10 ≤ lam) (hlam2 : lam ≤ 4)
    (u : Fin (N - 1) → ℝ) (hu : l2Sq N u = 1) (hJ : J N lam u ≤ 1 + lam)
    (iStar : Fin (N - 1)) (hiStar : ∀ k : Fin (N - 1), |u k| ≤ |u iStar|) :
    (9 : ℝ) / 10 < |u iStar| ∧
      2 * (l1Norm N u - |u iStar|) < |u iStar| ∧
      l1Norm N u - |u iStar| ≤ 19 / 160 ∧
      (|u iStar| - 2 * (l1Norm N u - |u iStar|)) ^ 2 ≤ E2 N u := by
  have ⟨hp_gt, h2q_lt_p, hdelta, _⟩ := localization_step1 N lam hlam1 u hu hJ iStar hiStar
  set p := |u iStar|
  set q := l1Norm N u - p
  have hq0 : 0 ≤ q := by
    unfold q l1Norm
    rw [← Finset.add_sum_erase Finset.univ (fun k => |u k|) (Finset.mem_univ iStar)]
    linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ.erase iStar) => abs_nonneg (u k))]
  have hE2_lb : (p - 2 * q) ^ 2 ≤ E2 N u := by
    have hrow : (extU N u (iStar.1 + 2) - 2 * extU N u (iStar.1 + 1) + extU N u iStar.1) ^ 2 ≤
        E2 N u := by
      unfold E2
      exact Finset.single_le_sum
        (fun k _ => sq_nonneg (extU N u (k.1 + 2) - 2 * extU N u (k.1 + 1) + extU N u k.1))
        (Finset.mem_univ iStar)
    have hprev := peak_prev_sum_le N u iStar
    have htri : p - 2 * q ≤ |extU N u (iStar.1 + 2) - 2 * extU N u (iStar.1 + 1) + extU N u iStar.1| := by
      rw [extU_at_idx]
      have h_id : u iStar = (u iStar - 2 * extU N u (iStar.1 + 1) + extU N u iStar.1) +
          (2 * extU N u (iStar.1 + 1) + (-extU N u iStar.1)) := by ring
      have h1 : |u iStar| ≤
          |u iStar - 2 * extU N u (iStar.1 + 1) + extU N u iStar.1| +
          |2 * extU N u (iStar.1 + 1) + (-extU N u iStar.1)| := by
        conv_lhs => rw [h_id]
        exact abs_add_le _ _
      have h2 : |2 * extU N u (iStar.1 + 1) + (-extU N u iStar.1)| ≤
          2 * |extU N u (iStar.1 + 1)| + |extU N u iStar.1| := by
        have h := abs_add_le (2 * extU N u (iStar.1 + 1)) (-extU N u iStar.1)
        rw [abs_neg, abs_mul, abs_two] at h
        exact h
      have h3 : 2 * |extU N u (iStar.1 + 1)| + |extU N u iStar.1| ≤ 2 * q := by
        have hnn := abs_nonneg (extU N u iStar.1)
        linarith only [hprev, hnn]
      have hp_def : p = |u iStar| := rfl
      linarith only [hp_def, h1, h2, h3]
    have hp2q_pos : 0 ≤ p - 2 * q := by linarith
    have hsq : (p - 2 * q) ^ 2 ≤
        (extU N u (iStar.1 + 2) - 2 * extU N u (iStar.1 + 1) + extU N u iStar.1) ^ 2 := by
      rw [← sq_abs (extU N u (iStar.1 + 2) - 2 * extU N u (iStar.1 + 1) + extU N u iStar.1)]
      exact pow_le_pow_left₀ hp2q_pos htri 2
    exact le_trans hsq hrow
  have hq_le : q ≤ 19 / 160 := by
    have hJ_eq := J_unit_eq N lam u hu
    have hl1 : l1Norm N u = p + q := by ring
    have h1 : (p - 2 * q) ^ 2 + lam * (p + q) ≤ 1 + lam := by linarith
    have hp_le1 : p ≤ 1 := by
      have hsq : (u iStar) ^ 2 ≤ l2Sq N u :=
        Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ iStar)
      rw [hu, ← sq_abs] at hsq
      nlinarith [abs_nonneg (u iStar)]
    have hdelta0 : 0 ≤ 1 - p := by linarith
    have h_upper_c : 2 - 4 * q + lam ≤ 6 := by linarith
    have h_expand : (p - 2 * q) ^ 2 + lam * (p + q) - (1 + lam) =
        4 * q ^ 2 - (4 - lam) * q - (2 - 4 * q + lam) * (1 - p) + (1 - p) ^ 2 := by ring
    have h_bound1 : (2 - 4 * q + lam) * (1 - p) ≤ 6 * ((10 / 19) * q ^ 2) :=
      mul_le_mul h_upper_c hdelta hdelta0 (by norm_num)
    have h_quad : (16 : ℝ) / 19 * q ^ 2 ≤ (4 - lam) * q := by nlinarith [sq_nonneg (1 - p)]
    by_cases hq_zero : q = 0
    · rw [hq_zero]; norm_num
    · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_zero)
      have h_div : (16 : ℝ) / 19 * q ≤ 4 - lam := by nlinarith
      linarith
  exact ⟨hp_gt, h2q_lt_p, hq_le, hE2_lb⟩

theorem nonterminal_peak_impossible
    (N : ℕ) (hN : 3 ≤ N) (lam : ℝ) (hlam1 : (39 : ℝ) / 10 ≤ lam) (hlam2 : lam ≤ 4)
    (u : Fin (N - 1) → ℝ) (hu : l2Sq N u = 1) (hJ : J N lam u ≤ 1 + lam)
    (iStar : Fin (N - 1)) (hiStar : ∀ k : Fin (N - 1), |u k| ≤ |u iStar|) :
    iStar.1 = N - 2 := by
  by_contra hne
  have hlt : iStar.1 + 1 < N - 1 := by omega
  have ⟨hp_gt, _, hq_le, _⟩ := finite_sum_peak_lower_bound N hN lam hlam1 hlam2 u hu hJ iStar hiStar
  have ⟨_, _, _, hl1_lb⟩ := localization_step1 N lam hlam1 u hu hJ iStar hiStar
  let k1 : Fin (N - 1) := ⟨iStar.1 + 1, hlt⟩
  have hrow : (extU N u (k1.1 + 2) - 2 * extU N u (k1.1 + 1) + extU N u k1.1) ^ 2 ≤ E2 N u := by
    unfold E2
    exact Finset.single_le_sum
      (fun k _ => sq_nonneg (extU N u (k.1 + 2) - 2 * extU N u (k.1 + 1) + extU N u k.1))
      (Finset.mem_univ k1)
  have hk1_val : extU N u (k1.1 + 2) = u k1 := extU_at_idx N u k1
  have hi_val : extU N u (k1.1 + 1) = u iStar := by
    have : k1.1 + 1 = iStar.1 + 2 := by simp [k1]
    rw [this, extU_at_idx]
  have hk1_sum := nonterminal_adj_sum_le N u iStar hlt
  have htri : 2 * |u iStar| - (l1Norm N u - |u iStar|) ≤
      |extU N u (k1.1 + 2) - 2 * extU N u (k1.1 + 1) + extU N u k1.1| := by
    rw [hk1_val, hi_val]
    have h1 : 2 * |u iStar| = |2 * u iStar| := by rw [abs_mul, abs_two]
    have h_id : 2 * u iStar = -(u k1 - 2 * u iStar + extU N u k1.1) + (u k1 + extU N u k1.1) := by ring
    have h2 : |2 * u iStar| ≤
        |u k1 - 2 * u iStar + extU N u k1.1| + |u k1 + extU N u k1.1| := by
      conv_lhs => rw [h_id]
      have h := abs_add_le (-(u k1 - 2 * u iStar + extU N u k1.1)) (u k1 + extU N u k1.1)
      rwa [abs_neg] at h
    have h3 : |u k1 + extU N u k1.1| ≤ |u k1| + |extU N u k1.1| := abs_add_le _ _
    have hk1_idx : k1.1 = iStar.1 + 1 := rfl
    rw [hk1_idx] at h3
    linarith only [h1, h2, h3, hk1_sum]
  have h2pq_gt1 : 1 < 2 * |u iStar| - (l1Norm N u - |u iStar|) := by linarith
  have hE2_gt1 : 1 < E2 N u := by
    have hsq : 1 < (extU N u (k1.1 + 2) - 2 * extU N u (k1.1 + 1) + extU N u k1.1) ^ 2 := by
      rw [← sq_abs (extU N u (k1.1 + 2) - 2 * extU N u (k1.1 + 1) + extU N u k1.1)]
      nlinarith
    linarith
  have hJ_eq := J_unit_eq N lam u hu
  have hlam_pos : 0 < lam := by linarith
  nlinarith

-- ============================================================================
-- Section: Two-site branch uniqueness and global optimality (Theorem 2/3)
-- ============================================================================

private lemma phiTwoSite_eq_decomp {t : ℝ} (ht1 : t < 1) :
    phiTwoSite t = 4 * ((1 - t) - 2 * t ^ 2 / (1 - t)) / Real.sqrt (1 + t ^ 2) := by
  unfold phiTwoSite
  have hne : 1 - t ≠ 0 := by linarith
  have hsq : Real.sqrt (1 + t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp [hne, hsq]
  ring

private lemma phiTwoSite_at_zero : phiTwoSite 0 = 4 := by
  unfold phiTwoSite
  norm_num

private lemma phiTwoSite_at_fifth_lt : phiTwoSite (1 / 5) < 39 / 10 := by
  unfold phiTwoSite
  have hnum : 4 * (1 - 2 * ((1 : ℝ) / 5) - (1 / 5) ^ 2) = 56 / 25 := by norm_num
  have hden : (1 - (1 : ℝ) / 5) * Real.sqrt (1 + (1 / 5) ^ 2) = (4 / 25) * Real.sqrt 26 := by
    have h26 : 1 + ((1 : ℝ) / 5) ^ 2 = 26 / 25 := by norm_num
    have h25 : (25 : ℝ) = 5 ^ 2 := by norm_num
    rw [h26, Real.sqrt_div (by norm_num), h25, Real.sqrt_sq (by norm_num)]
    ring
  rw [hnum, hden]
  have hsqrt : (14 : ℝ) / Real.sqrt 26 < 39 / 10 := by
    have hpos : 0 < Real.sqrt 26 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_lt_div_iff₀ hpos (by norm_num)]
    have hsq : (140 : ℝ) ^ 2 < (39 * Real.sqrt 26) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 26]
  calc (56 / 25) / ((4 / 25) * Real.sqrt 26) = 14 / Real.sqrt 26 := by
        have hpos : Real.sqrt 26 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        field_simp [hpos]; norm_num
    _ < 39 / 10 := hsqrt

private lemma phiTwoSite_strictAntiOn_pos {t₁ t₂ : ℝ}
    (ht1 : 0 ≤ t₁) (hlt : t₁ < t₂) (ht2 : t₂ < 1) (hpoly2 : 0 < 1 - 2 * t₂ - t₂ ^ 2) :
    phiTwoSite t₂ < phiTwoSite t₁ := by
  rw [phiTwoSite_eq_decomp (by linarith : t₁ < 1), phiTwoSite_eq_decomp ht2]
  have h1t1 : 0 < 1 - t₁ := by linarith
  have h1t2 : 0 < 1 - t₂ := by linarith
  have hnum2 : 0 < (1 - t₂) - 2 * t₂ ^ 2 / (1 - t₂) := by
    have : (1 - t₂) - 2 * t₂ ^ 2 / (1 - t₂) = (1 - 2 * t₂ - t₂ ^ 2) / (1 - t₂) := by
      field_simp [ne_of_gt h1t2]; ring
    rw [this]
    exact div_pos hpoly2 h1t2
  have hfrac : 2 * t₁ ^ 2 / (1 - t₁) < 2 * t₂ ^ 2 / (1 - t₂) := by
    have hsq : t₁ ^ 2 < t₂ ^ 2 := by nlinarith
    have hdiv : 2 * t₁ ^ 2 / (1 - t₁) ≤ 2 * t₁ ^ 2 / (1 - t₂) := by
      by_cases ht1_z : t₁ = 0
      · simp [ht1_z]
      · exact div_le_div_of_nonneg_left (by positivity) h1t2 (by linarith)
    have hdiv2 : 2 * t₁ ^ 2 / (1 - t₂) < 2 * t₂ ^ 2 / (1 - t₂) :=
      div_lt_div_of_pos_right (by linarith) h1t2
    linarith
  have hnum_lt : (1 - t₂) - 2 * t₂ ^ 2 / (1 - t₂) < (1 - t₁) - 2 * t₁ ^ 2 / (1 - t₁) := by
    linarith
  have hsqrt1 : 0 < Real.sqrt (1 + t₁ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt2 : 0 < Real.sqrt (1 + t₂ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_lt : Real.sqrt (1 + t₁ ^ 2) < Real.sqrt (1 + t₂ ^ 2) := by
    apply Real.sqrt_lt_sqrt (by positivity)
    nlinarith
  calc 4 * ((1 - t₂) - 2 * t₂ ^ 2 / (1 - t₂)) / Real.sqrt (1 + t₂ ^ 2)
      < 4 * ((1 - t₁) - 2 * t₁ ^ 2 / (1 - t₁)) / Real.sqrt (1 + t₂ ^ 2) :=
        div_lt_div_of_pos_right (by linarith) hsqrt2
    _ < 4 * ((1 - t₁) - 2 * t₁ ^ 2 / (1 - t₁)) / Real.sqrt (1 + t₁ ^ 2) := by
        apply div_lt_div_of_pos_left (by linarith) hsqrt1 hsqrt_lt

private lemma phiTwoSite_continuousOn : ContinuousOn phiTwoSite (Set.Icc 0 (1 / 5)) := by
  unfold phiTwoSite
  apply ContinuousOn.div
  · exact Continuous.continuousOn (by continuity)
  · apply ContinuousOn.mul
    · exact Continuous.continuousOn (by continuity)
    · exact Continuous.continuousOn (by continuity)
  · intro x hx
    have hx1 : x ≤ 1 / 5 := hx.2
    have h1 : 1 - x ≠ 0 := by linarith
    have h2 : Real.sqrt (1 + x ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    exact mul_ne_zero h1 h2

private lemma phiTwoSite_strictAntiOn : StrictAntiOn phiTwoSite (Set.Icc 0 (1 / 5)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hpoly2 : 0 < 1 - 2 * t₂ - t₂ ^ 2 := by
    have : t₂ ≤ 1 / 5 := ht₂.2
    have : 0 ≤ t₂ := ht₂.1
    nlinarith
  exact phiTwoSite_strictAntiOn_pos ht₁.1 hlt (by linarith [ht₂.2]) hpoly2

private def gPos (lam s : ℝ) : ℝ :=
  (1 - 4 * s + 5 * s ^ 2) / (1 + s ^ 2) + lam * (1 + s) / Real.sqrt (1 + s ^ 2)

private lemma gTwoSite_eq_gPos {lam s : ℝ} (hs : 0 ≤ s) :
    gTwoSite lam s = gPos lam s := by
  unfold gTwoSite gPos
  rw [abs_of_nonneg hs]

private lemma gPos_hasDerivAt (lam s : ℝ) (hs1 : s < 1) :
    HasDerivAt (gPos lam)
      (((1 - s) * (lam - phiTwoSite s)) / ((1 + s ^ 2) * Real.sqrt (1 + s ^ 2))) s := by
  unfold gPos phiTwoSite
  have hd_quad : HasDerivAt (fun x => (1 - 4 * x + 5 * x ^ 2) / (1 + x ^ 2))
      ((-4 * (1 - 2 * s - s ^ 2)) / (1 + s ^ 2) ^ 2) s := by
    have hnum : HasDerivAt (fun x => 1 - 4 * x + 5 * x ^ 2) (-4 + 10 * s) s := by
      convert ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).const_mul 4)).add
        (((hasDerivAt_id s).pow 2).const_mul 5) using 1 <;> (try ext x) <;> (try simp) <;> (try ring)
    have hden : HasDerivAt (fun x => 1 + x ^ 2) (2 * s) s := by
      convert (hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_id s).pow 2) using 1 <;>
        (try ext x) <;> (try simp) <;> (try ring)
    have h1s2_ne : (1 + s ^ 2) ≠ 0 := by positivity
    have hd := hnum.div hden h1s2_ne
    have hval : ((-4 + 10 * s) * (1 + s ^ 2) - (1 - 4 * s + 5 * s ^ 2) * (2 * s)) / (1 + s ^ 2) ^ 2 =
        (-4 * (1 - 2 * s - s ^ 2)) / (1 + s ^ 2) ^ 2 := by ring
    rwa [hval] at hd
  have hd_sqrt : HasDerivAt (fun x => Real.sqrt (1 + x ^ 2)) (s / Real.sqrt (1 + s ^ 2)) s := by
    have hinner : HasDerivAt (fun x => 1 + x ^ 2) (2 * s) s := by
      convert (hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_id s).pow 2) using 1 <;>
        (try ext x) <;> (try simp) <;> (try ring)
    have hs_pos : 1 + s ^ 2 ≠ 0 := by positivity
    have hd := hinner.sqrt hs_pos
    have hsq_pos : Real.sqrt (1 + s ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have hval : 2 * s / (2 * Real.sqrt (1 + s ^ 2)) = s / Real.sqrt (1 + s ^ 2) := by
      field_simp [hsq_pos]
    rwa [hval] at hd
  have hd_l1 : HasDerivAt (fun x => lam * (1 + x) / Real.sqrt (1 + x ^ 2))
      (lam * (1 - s) / ((1 + s ^ 2) * Real.sqrt (1 + s ^ 2))) s := by
    have hnum : HasDerivAt (fun x => lam * (1 + x)) lam s := by
      convert ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).const_mul lam using 1 <;>
        (try ext x) <;> (try simp) <;> (try ring)
    have hsq_pos : Real.sqrt (1 + s ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have hd := hnum.div hd_sqrt hsq_pos
    have hsq2 : (Real.sqrt (1 + s ^ 2)) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
    have hval : (lam * Real.sqrt (1 + s ^ 2) - lam * (1 + s) * (s / Real.sqrt (1 + s ^ 2))) /
        Real.sqrt (1 + s ^ 2) ^ 2 = lam * (1 - s) / ((1 + s ^ 2) * Real.sqrt (1 + s ^ 2)) := by
      field_simp [hsq_pos]
      rw [hsq2]
      ring
    rwa [hval] at hd
  have hsum := hd_quad.add hd_l1
  have h1s : 1 - s ≠ 0 := by linarith
  have hsq_pos : Real.sqrt (1 + s ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have h1s2 : 1 + s ^ 2 ≠ 0 := by positivity
  have hsq2 : (Real.sqrt (1 + s ^ 2)) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hval : (-4 * (1 - 2 * s - s ^ 2)) / (1 + s ^ 2) ^ 2 +
      lam * (1 - s) / ((1 + s ^ 2) * Real.sqrt (1 + s ^ 2)) =
      ((1 - s) * (lam - 4 * (1 - 2 * s - s ^ 2) / ((1 - s) * Real.sqrt (1 + s ^ 2)))) /
        ((1 + s ^ 2) * Real.sqrt (1 + s ^ 2)) := by
    field_simp [h1s, hsq_pos, h1s2]
    nlinarith [hsq2]
  rwa [hval] at hsum

private lemma gPos_continuousOn (lam : ℝ) : ContinuousOn (gPos lam) (Set.Ici 0) := by
  unfold gPos
  apply ContinuousOn.add
  · apply ContinuousOn.div
    · exact Continuous.continuousOn (by continuity)
    · exact Continuous.continuousOn (by continuity)
    · intro x _; exact ne_of_gt (by positivity : (0 : ℝ) < 1 + x ^ 2)
  · apply ContinuousOn.div
    · exact Continuous.continuousOn (by continuity)
    · exact Continuous.continuousOn (by continuity)
    · intro x _; exact ne_of_gt (Real.sqrt_pos.mpr (by positivity))

lemma gTwoSite_strict_min {lam t : ℝ} (hlam1 : (39 : ℝ) / 10 ≤ lam) (_hlam2 : lam < 4)
    (ht0 : 0 < t) (ht1 : t < 1 / 5) (hphi : phiTwoSite t = lam) :
    ∀ s : ℝ, s ≠ t → gTwoSite lam t < gTwoSite lam s := by
  have hlam_pos : 0 < lam := by linarith
  have h_pos_min : ∀ s : ℝ, 0 ≤ s → s ≠ t → gPos lam t < gPos lam s := by
    intro s hs0 hsne
    by_cases hs1 : s < 1
    · rcases lt_trichotomy s t with hlt | heq | hgt
      · have hanti : StrictAntiOn (gPos lam) (Set.Icc 0 t) := by
          apply strictAntiOn_of_deriv_neg (convex_Icc 0 t)
          · exact (gPos_continuousOn lam).mono (fun x hx => hx.1)
          · intro x hx
            rw [interior_Icc] at hx
            have hx_lt1 : x < 1 := by linarith [hx.2]
            have hderiv := (gPos_hasDerivAt lam x hx_lt1).deriv
            rw [hderiv]
            have hphi_gt : lam < phiTwoSite x := by
              rw [← hphi]
              exact phiTwoSite_strictAntiOn ⟨le_of_lt hx.1, by linarith [hx.2]⟩
                ⟨le_of_lt ht0, le_of_lt ht1⟩ hx.2
            have h1x : 0 < 1 - x := by linarith [hx.2]
            have hden : 0 < (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) := by positivity
            exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1x (by linarith)) hden
        exact hanti ⟨hs0, le_of_lt hlt⟩ ⟨le_of_lt ht0, le_refl t⟩ hlt
      · exact absurd heq hsne
      · have hmono : StrictMonoOn (gPos lam) (Set.Ico t 1) := by
          apply strictMonoOn_of_deriv_pos (convex_Ico t 1)
          · exact (gPos_continuousOn lam).mono (fun x hx => le_trans (le_of_lt ht0) hx.1)
          · intro x hx
            rw [interior_Ico] at hx
            have hderiv := (gPos_hasDerivAt lam x hx.2).deriv
            rw [hderiv]
            have hphi_lt : phiTwoSite x < lam := by
              by_cases hpoly : 0 < 1 - 2 * x - x ^ 2
              · rw [← hphi]
                exact phiTwoSite_strictAntiOn_pos (le_of_lt ht0) hx.1 hx.2 hpoly
              · push_neg at hpoly
                have hle0 : phiTwoSite x ≤ 0 := by
                  unfold phiTwoSite
                  have hnum : 4 * (1 - 2 * x - x ^ 2) ≤ 0 := by linarith
                  have hden : 0 ≤ (1 - x) * Real.sqrt (1 + x ^ 2) :=
                    mul_nonneg (by linarith [hx.2]) (Real.sqrt_nonneg _)
                  exact div_nonpos_of_nonpos_of_nonneg hnum hden
                linarith
            have h1x : 0 < 1 - x := by linarith [hx.2]
            have hden : 0 < (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) := by positivity
            exact div_pos (mul_pos h1x (by linarith)) hden
        exact hmono ⟨le_refl t, by linarith⟩ ⟨le_of_lt hgt, hs1⟩ hgt
    · push_neg at hs1
      have h0_lt : gPos lam t < gPos lam 0 := by
        have hanti : StrictAntiOn (gPos lam) (Set.Icc 0 t) := by
          apply strictAntiOn_of_deriv_neg (convex_Icc 0 t)
          · exact (gPos_continuousOn lam).mono (fun x hx => hx.1)
          · intro x hx
            rw [interior_Icc] at hx
            have hderiv := (gPos_hasDerivAt lam x (by linarith [hx.2])).deriv
            rw [hderiv]
            have hphi_gt : lam < phiTwoSite x := by
              rw [← hphi]
              exact phiTwoSite_strictAntiOn ⟨le_of_lt hx.1, by linarith [hx.2]⟩
                ⟨le_of_lt ht0, le_of_lt ht1⟩ hx.2
            exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith [hx.2]) (by linarith))
              (by positivity)
        exact hanti ⟨le_refl 0, le_of_lt ht0⟩ ⟨le_of_lt ht0, le_refl t⟩ ht0
      have hg0 : gPos lam 0 = 1 + lam := by unfold gPos; norm_num
      have he2 : 1 ≤ (1 - 4 * s + 5 * s ^ 2) / (1 + s ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have hl1 : 1 < (1 + s) / Real.sqrt (1 + s ^ 2) := by
        have hpos : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
        rw [one_lt_div hpos]
        have hsq : (Real.sqrt (1 + s ^ 2)) ^ 2 < (1 + s) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
          nlinarith
        nlinarith [Real.sqrt_nonneg (1 + s ^ 2)]
      have hgt1 : 1 + lam < gPos lam s := by
        unfold gPos
        have : lam < lam * (1 + s) / Real.sqrt (1 + s ^ 2) := by
          have : lam * 1 < lam * ((1 + s) / Real.sqrt (1 + s ^ 2)) :=
            mul_lt_mul_of_pos_left hl1 hlam_pos
          linarith [show lam * ((1 + s) / Real.sqrt (1 + s ^ 2)) = lam * (1 + s) / Real.sqrt (1 + s ^ 2) by ring]
        linarith
      linarith
  intro s hsne
  by_cases hs0 : 0 ≤ s
  · rw [gTwoSite_eq_gPos (le_of_lt ht0), gTwoSite_eq_gPos hs0]
    exact h_pos_min s hs0 hsne
  · push_neg at hs0
    have hflip : gTwoSite lam (-s) < gTwoSite lam s := by
      unfold gTwoSite
      have h1 : (-s) ^ 2 = s ^ 2 := by ring
      have h2 : |-s| = |s| := abs_neg s
      have h3 : (1 - 4 * (-s) + 5 * (-s) ^ 2) / (1 + (-s) ^ 2) <
          (1 - 4 * s + 5 * s ^ 2) / (1 + s ^ 2) := by
        rw [h1]
        apply div_lt_div_of_pos_right (by linarith) (by positivity)
      rw [h1, h2] at *
      linarith
    have hle : gTwoSite lam t ≤ gTwoSite lam (-s) := by
      rw [gTwoSite_eq_gPos (le_of_lt ht0), gTwoSite_eq_gPos (by linarith)]
      by_cases hneg : -s = t
      · rw [hneg]
      · exact le_of_lt (h_pos_min (-s) (by linarith) hneg)
    linarith

theorem two_site_branch_unique
    (lam : ℝ) (hlam1 : (39 : ℝ) / 10 ≤ lam) (hlam2 : lam < 4) :
    ∃! t : ℝ, 0 < t ∧ t < 1 / 5 ∧ phiTwoSite t = lam ∧
      (∀ s : ℝ, s ≠ t → gTwoSite lam t < gTwoSite lam s) := by
  have hmem : lam ∈ Set.Ioo (phiTwoSite (1 / 5)) (phiTwoSite 0) := by
    rw [phiTwoSite_at_zero]
    exact ⟨lt_of_lt_of_le phiTwoSite_at_fifth_lt hlam1, hlam2⟩
  have h_ivt := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1 / 5) phiTwoSite_continuousOn hmem
  rcases h_ivt with ⟨t, ht_mem, hphi⟩
  refine ⟨t, ⟨ht_mem.1, ht_mem.2, hphi, gTwoSite_strict_min hlam1 hlam2 ht_mem.1 ht_mem.2 hphi⟩, ?_⟩
  intro t' ht'
  rcases ht' with ⟨ht'0, ht'1, hphi', _⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := phiTwoSite_strictAntiOn ⟨le_of_lt ht'0, le_of_lt ht'1⟩
      ⟨le_of_lt ht_mem.1, le_of_lt ht_mem.2⟩ hlt
    linarith
  · have := phiTwoSite_strictAntiOn ⟨le_of_lt ht_mem.1, le_of_lt ht_mem.2⟩
      ⟨le_of_lt ht'0, le_of_lt ht'1⟩ hgt
    linarith

-- ============================================================================
-- Section: Residual mass exclusion and full regime theorems (Theorems 1, 2, 3)
-- ============================================================================

private lemma exists_max_abs {N : ℕ} (hN : 3 ≤ N) (u : Fin (N - 1) → ℝ) :
    ∃ iStar : Fin (N - 1), ∀ k : Fin (N - 1), |u k| ≤ |u iStar| := by
  have hne : (Finset.univ : Finset (Fin (N - 1))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨iStar, _, hiStar⟩ := Finset.exists_max_image Finset.univ (fun k => |u k|) hne
  exact ⟨iStar, fun k => hiStar k (Finset.mem_univ k)⟩

theorem residual_mass_exclusion
    (N : ℕ) (hN : 3 ≤ N) (lam : ℝ) (hlam1 : (39 : ℝ) / 10 ≤ lam) (hlam2 : lam < 4)
    (u : Fin (N - 1) → ℝ) (hu : l2Sq N u = 1)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1 / 5) (hphi : phiTwoSite t = lam)
    (hJ : J N lam u ≤ gTwoSite lam t) :
    ∀ k : Fin (N - 1), k.1 < N - 3 → u k = 0 := by
  by_cases hN3 : N = 3
  · intro k hk; omega
  have hN4 : 4 ≤ N := by omega
  have hg_lt : gTwoSite lam t < 1 + lam := by
    have h0 := gTwoSite_strict_min hlam1 hlam2 ht0 ht1 hphi 0 (ne_of_lt ht0)
    have hg0 : gTwoSite lam 0 = 1 + lam := by unfold gTwoSite; norm_num
    linarith
  have hJ_sing : J N lam u ≤ 1 + lam := le_trans hJ (le_of_lt hg_lt)
  obtain ⟨iStar, hiStar⟩ := exists_max_abs hN u
  have hiStar_end : iStar.1 = N - 2 :=
    nonterminal_peak_impossible N hN lam hlam1 (le_of_lt hlam2) u hu hJ_sing iStar hiStar
  have ⟨hp_gt, _, hq_le, _⟩ :=
    finite_sum_peak_lower_bound N hN lam hlam1 (le_of_lt hlam2) u hu hJ_sing iStar hiStar
  let kLast : Fin (N - 1) := ⟨N - 2, by omega⟩
  let kPen : Fin (N - 1) := ⟨N - 3, by omega⟩
  have hiStar_eq : iStar = kLast := by ext; exact hiStar_end
  rw [hiStar_eq] at hp_gt hq_le
  set p := |u kLast|
  set q := l1Norm N u - p
  have hp_le1 : p ≤ 1 := by
    have hsq : (u kLast) ^ 2 ≤ l2Sq N u :=
      Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ kLast)
    rw [hu, ← sq_abs] at hsq
    nlinarith [abs_nonneg (u kLast)]
  let tailSet : Finset (Fin (N - 1)) := Finset.univ.filter (fun k : Fin (N - 1) => k.1 < N - 3)
  set r := ∑ k ∈ tailSet, |u k|
  have hr0 : 0 ≤ r := Finset.sum_nonneg (fun k _ => abs_nonneg (u k))
  let uTail : Fin (N - 1) → ℝ := fun k => if N - 3 ≤ k.1 then u k else 0
  have hkPen_ne_kLast : kPen ≠ kLast := by
    intro h; have := congrArg Fin.val h; simp [kPen, kLast] at this; omega
  have hr_le_q : r ≤ q := by
    have hsub : tailSet ⊆ Finset.univ.erase kLast := by
      intro k hk
      rw [Finset.mem_filter] at hk
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ k⟩
      intro h; have := congrArg Fin.val h; simp [kLast] at this; omega
    have hsum_le : r ≤ ∑ k ∈ Finset.univ.erase kLast, |u k| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => abs_nonneg (u k))
    have hq_eq : q = ∑ k ∈ Finset.univ.erase kLast, |u k| := by
      unfold q l1Norm
      rw [← Finset.add_sum_erase Finset.univ (fun k => |u k|) (Finset.mem_univ kLast)]
      ring
    linarith
  have huTail_l1 : l1Norm N u = l1Norm N uTail + r := by
    unfold l1Norm uTail r
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (N - 1)))
      (fun k : Fin (N - 1) => k.1 < N - 3) (fun k => |u k|)
    have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin (N - 1) => ¬ k.1 < N - 3), |u k| =
        ∑ k : Fin (N - 1), |if N - 3 ≤ k.1 then u k else 0| := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin (N - 1) => ¬ k.1 < N - 3) (fun k => |if N - 3 ≤ k.1 then u k else 0|)]
      have hz : ∑ k ∈ Finset.univ.filter (fun k : Fin (N - 1) => ¬ ¬ k.1 < N - 3),
          |if N - 3 ≤ k.1 then u k else 0| = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_filter] at hk
        have hlt : ¬ (N - 3 ≤ k.1) := by have := hk.2; push_neg at this; omega
        simp [hlt]
      rw [hz, add_zero]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_filter] at hk
      have hge : N - 3 ≤ k.1 := by omega
      simp [hge]
    linarith
  have huTail_l2 : l2Sq N uTail ≥ 1 - r ^ 2 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (N - 1)))
      (fun k : Fin (N - 1) => k.1 < N - 3) (fun k => (u k) ^ 2)
    have hsum_tail : ∑ k ∈ tailSet, (u k) ^ 2 ≤ r ^ 2 := by
      have hsq : ∀ k : Fin (N - 1), (u k) ^ 2 = (|u k|) ^ 2 := fun k => (sq_abs (u k)).symm
      simp_rw [hsq]
      exact sum_sq_le_sq_sum tailSet (fun k => |u k|) (fun k _ => abs_nonneg (u k))
    have h1 : l2Sq N uTail =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (N - 1) => ¬ k.1 < N - 3), (u k) ^ 2 := by
      unfold l2Sq uTail
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin (N - 1) => ¬ k.1 < N - 3) (fun k => (if N - 3 ≤ k.1 then u k else 0) ^ 2)]
      have hz : ∑ k ∈ Finset.univ.filter (fun k : Fin (N - 1) => ¬ ¬ k.1 < N - 3),
          (if N - 3 ≤ k.1 then u k else 0) ^ 2 = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_filter] at hk
        have hlt : ¬ (N - 3 ≤ k.1) := by have := hk.2; push_neg at this; omega
        simp [hlt]
      rw [hz, add_zero]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_filter] at hk
      have hge : N - 3 ≤ k.1 := by omega
      simp [hge]
    have hl2_eq : l2Sq N u = ∑ k : Fin (N - 1), (u k) ^ 2 := rfl
    linarith
  have huTail_l2_le1 : l2Sq N uTail ≤ 1 := by
    rw [← hu]
    apply Finset.sum_le_sum
    intro k _
    dsimp [uTail]
    split_ifs <;> simp [sq_nonneg]
  have huTail_l2_pos : 0 < l2Sq N uTail := by
    have hp2 : p ^ 2 ≤ l2Sq N uTail := by
      have h1 : (uTail kLast) ^ 2 ≤ l2Sq N uTail :=
        Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ kLast)
      have hval : uTail kLast = u kLast := by dsimp [uTail, kLast]; rw [if_pos (by omega)]
      rw [hval, ← sq_abs] at h1
      exact h1
    nlinarith
  have hkL_ne : u kLast ≠ 0 := by intro h; simp [p, h] at hp_gt; linarith
  have huTail_eq : uTail = fun k => u kLast * twoSiteVec N (u kPen / u kLast) k := by
    ext k
    dsimp [uTail, twoSiteVec]
    by_cases h1 : k.1 = N - 2
    · have hge : N - 3 ≤ k.1 := by omega
      have hk_eq : k = kLast := by ext; exact h1
      rw [if_pos hge, if_pos h1, hk_eq]
      ring
    · by_cases h2 : k.1 + 1 = N - 2
      · have hge : N - 3 ≤ k.1 := by omega
        have hk_eq : k = kPen := by ext; simp [kPen]; omega
        rw [if_pos hge, if_neg h1, if_pos h2, hk_eq]
        field_simp [hkL_ne]
      · have hlt : ¬ (N - 3 ≤ k.1) := by omega
        rw [if_neg hlt, if_neg h1, if_neg h2, mul_zero]
  have hE2_tail : E2 N uTail = (u kPen) ^ 2 + (u kLast - 2 * u kPen) ^ 2 := by
    rw [huTail_eq, E2_scale, E2_twoSiteVec N hN]
    field_simp [hkL_ne]
    ring
  have hE2_comp : E2 N uTail - 2 * (p + 4 * q) * r ≤ E2 N u := by
    have htwo : (extU N u (kPen.1 + 2) - 2 * extU N u (kPen.1 + 1) + extU N u kPen.1) ^ 2 +
        (extU N u (kLast.1 + 2) - 2 * extU N u (kLast.1 + 1) + extU N u kLast.1) ^ 2 ≤ E2 N u := by
      unfold E2
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kLast)]
      have hkPen_mem : kPen ∈ Finset.univ.erase kLast :=
        Finset.mem_erase.mpr ⟨hkPen_ne_kLast, Finset.mem_univ kPen⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase kLast) _ hkPen_mem]
      have hrest : 0 ≤ ∑ k ∈ (Finset.univ.erase kLast).erase kPen,
          (extU N u (k.1 + 2) - 2 * extU N u (k.1 + 1) + extU N u k.1) ^ 2 :=
        Finset.sum_nonneg (fun k _ => sq_nonneg _)
      linarith
    have hpen2 : extU N u (kPen.1 + 2) = u kPen := extU_at_idx N u kPen
    have hlast2 : extU N u (kLast.1 + 2) = u kLast := extU_at_idx N u kLast
    have hlast1 : extU N u (kLast.1 + 1) = u kPen := by
      have : kLast.1 + 1 = kPen.1 + 2 := by simp [kLast, kPen]; omega
      rw [this, extU_at_idx]
    let kM2 : Fin (N - 1) := ⟨N - 4, by omega⟩
    have hkM2_mem : kM2 ∈ tailSet := by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, by simp [kM2]; omega⟩
    have hlast0_le : |extU N u kLast.1| ≤ r := by
      have : kLast.1 = kM2.1 + 2 := by simp [kLast, kM2]; omega
      rw [this, extU_at_idx]
      exact Finset.single_le_sum (fun k _ => abs_nonneg (u k)) hkM2_mem
    have hpen1 : extU N u (kPen.1 + 1) = u kM2 := by
      have : kPen.1 + 1 = kM2.1 + 2 := by simp [kPen, kM2]; omega
      rw [this, extU_at_idx]
    have hpen_sum_le : |extU N u (kPen.1 + 1)| + |extU N u kPen.1| ≤ r := by
      rw [hpen1]
      by_cases hN4' : N = 4
      · have hlt : kPen.1 < 2 := by simp [kPen, hN4']
        rw [extU_lt_two N u hlt, abs_zero, add_zero]
        exact Finset.single_le_sum (fun k _ => abs_nonneg (u k)) hkM2_mem
      · let kM3 : Fin (N - 1) := ⟨N - 5, by omega⟩
        have hkM3_mem : kM3 ∈ tailSet.erase kM2 := by
          rw [Finset.mem_erase, Finset.mem_filter]
          refine ⟨?_, Finset.mem_univ _, by simp [kM3]; omega⟩
          intro h; have := congrArg Fin.val h; simp [kM3, kM2] at this; omega
        have : kPen.1 = kM3.1 + 2 := by simp [kPen, kM3]; omega
        rw [this, extU_at_idx]
        have hr_def : r = ∑ k ∈ tailSet, |u k| := rfl
        rw [hr_def, ← Finset.add_sum_erase tailSet (fun k => |u k|) hkM2_mem]
        have hle3 : |u kM3| ≤ ∑ k ∈ tailSet.erase kM2, |u k| :=
          Finset.single_le_sum (fun k _ => abs_nonneg (u k)) hkM3_mem
        linarith only [hle3]
    set a := -2 * extU N u (kPen.1 + 1) + extU N u kPen.1
    set b := extU N u kLast.1
    have ha_le : |a| ≤ 2 * r := by
      have h1 := abs_add_le (-2 * extU N u (kPen.1 + 1)) (extU N u kPen.1)
      have hneg : |-2 * extU N u (kPen.1 + 1)| = 2 * |extU N u (kPen.1 + 1)| := by
        rw [show -2 * extU N u (kPen.1 + 1) = -(2 * extU N u (kPen.1 + 1)) by ring, abs_neg, abs_mul, abs_two]
      rw [hneg] at h1
      have h2 := abs_nonneg (extU N u kPen.1)
      linarith only [h1, h2, hpen_sum_le]
    have hb_le : |b| ≤ r := hlast0_le
    have hpen_le_q : |u kPen| ≤ q := by
      have hkPen_mem : kPen ∈ Finset.univ.erase kLast :=
        Finset.mem_erase.mpr ⟨hkPen_ne_kLast, Finset.mem_univ kPen⟩
      have hq_eq : q = ∑ k ∈ Finset.univ.erase kLast, |u k| := by
        unfold q l1Norm
        rw [← Finset.add_sum_erase Finset.univ (fun k => |u k|) (Finset.mem_univ kLast)]
        ring
      rw [hq_eq]
      exact Finset.single_le_sum (fun k _ => abs_nonneg (u k)) hkPen_mem
    have hquad_a : (u kPen) ^ 2 - 2 * |a| * |u kPen| ≤ (u kPen + a) ^ 2 := by
      have h1 : -(|a| * |u kPen|) ≤ a * u kPen := by
        have h := neg_abs_le (a * u kPen); rwa [abs_mul] at h
      have h2 : (u kPen + a) ^ 2 = (u kPen) ^ 2 + 2 * (a * u kPen) + a ^ 2 := by ring
      have h3 : 0 ≤ a ^ 2 := sq_nonneg a
      linarith only [h1, h2, h3]
    have hquad_b : (u kLast - 2 * u kPen) ^ 2 - 2 * |b| * |u kLast - 2 * u kPen| ≤
        (u kLast - 2 * u kPen + b) ^ 2 := by
      have h1 : -(|b| * |u kLast - 2 * u kPen|) ≤ b * (u kLast - 2 * u kPen) := by
        have h := neg_abs_le (b * (u kLast - 2 * u kPen)); rwa [abs_mul] at h
      have h2 : (u kLast - 2 * u kPen + b) ^ 2 =
          (u kLast - 2 * u kPen) ^ 2 + 2 * (b * (u kLast - 2 * u kPen)) + b ^ 2 := by ring
      have h3 : 0 ≤ b ^ 2 := sq_nonneg b
      linarith only [h1, h2, h3]
    have h_abs_diff : |u kLast - 2 * u kPen| ≤ p + 2 * q := by
      have h1 := abs_add_le (u kLast) (-2 * u kPen)
      have h2 : |-2 * u kPen| = 2 * |u kPen| := by
        rw [show -2 * u kPen = -(2 * u kPen) by ring, abs_neg, abs_mul, abs_two]
      rw [h2] at h1
      have h3 : u kLast - 2 * u kPen = u kLast + -2 * u kPen := by ring
      rw [h3]
      linarith only [h1, hpen_le_q]
    have h_err_a : 2 * |a| * |u kPen| ≤ 2 * (2 * r) * q := by
      have h1 : 2 * |a| ≤ 4 * r := by linarith only [ha_le]
      have h2 : 0 ≤ |u kPen| := abs_nonneg _
      nlinarith only [h1, h2, hpen_le_q, hr0]
    have h_err_b : 2 * |b| * |u kLast - 2 * u kPen| ≤ 2 * r * (p + 2 * q) := by
      have h1 : 0 ≤ |u kLast - 2 * u kPen| := abs_nonneg _
      nlinarith only [hb_le, h_abs_diff, h1, hr0]
    rw [hpen2, hlast2, hlast1] at htwo
    have h_re1 : u kPen - 2 * extU N u (kPen.1 + 1) + extU N u kPen.1 = u kPen + a := by dsimp [a]; ring
    have h_re2 : u kLast - 2 * u kPen + extU N u kLast.1 = u kLast - 2 * u kPen + b := rfl
    rw [h_re1, h_re2] at htwo
    linarith only [htwo, hE2_tail, hquad_a, hquad_b, h_err_a, h_err_b]
  -- Now compare E2 N uTail + lam * l1Norm N uTail >= s^2 * J_min >= (1 - r^2) * gTwoSite lam t
  have hJ_tail_ge : gTwoSite lam t ≤ J N lam uTail := by
    have hsc := J_scale N lam (u kLast) hkL_ne (twoSiteVec N (u kPen / u kLast))
    rw [← huTail_eq] at hsc
    have hpos_v : 0 < 1 + (u kPen / u kLast) ^ 2 := by positivity
    have hsq_v : Real.sqrt (1 + (u kPen / u kLast) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos_v)
    have hsc2 := J_scale N lam (1 / Real.sqrt (1 + (u kPen / u kLast) ^ 2)) (one_div_ne_zero hsq_v)
      (twoSiteVec N (u kPen / u kLast))
    have hunit : (fun k => (1 / Real.sqrt (1 + (u kPen / u kLast) ^ 2)) *
        twoSiteVec N (u kPen / u kLast) k) = twoSiteUnit N (u kPen / u kLast) := by
      ext k; unfold twoSiteUnit; ring
    rw [hunit, J_twoSiteUnit N hN] at hsc2
    rw [hsc, ← hsc2]
    by_cases heq : u kPen / u kLast = t
    · rw [heq]
    · exact le_of_lt (gTwoSite_strict_min hlam1 hlam2 ht0 ht1 hphi _ heq)
  set s2 := l2Sq N uTail
  have hs_pos : 0 < Real.sqrt s2 := Real.sqrt_pos.mpr huTail_l2_pos
  have hs_le1 : Real.sqrt s2 ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt huTail_l2_le1
  have hs2_le_s : s2 ≤ Real.sqrt s2 := by
    have : Real.sqrt s2 * Real.sqrt s2 = s2 := Real.mul_self_sqrt (le_of_lt huTail_l2_pos)
    nlinarith
  have h_e2_l1_tail : s2 * gTwoSite lam t ≤ E2 N uTail + lam * l1Norm N uTail := by
    have hJ_def : J N lam uTail = E2 N uTail / s2 + lam * l1Norm N uTail / Real.sqrt s2 := rfl
    have hl1_nn : 0 ≤ lam * l1Norm N uTail := mul_nonneg (by linarith) (l1Norm_nonneg N uTail)
    have hmul : s2 * J N lam uTail = E2 N uTail + (s2 / Real.sqrt s2) * (lam * l1Norm N uTail) := by
      rw [hJ_def]
      have hs2_ne : s2 ≠ 0 := ne_of_gt huTail_l2_pos
      have hs_ne : Real.sqrt s2 ≠ 0 := ne_of_gt hs_pos
      field_simp [hs2_ne, hs_ne]
    have hfrac_le1 : s2 / Real.sqrt s2 ≤ 1 := by
      rw [div_le_one hs_pos]
      exact hs2_le_s
    have h1 : E2 N uTail + (s2 / Real.sqrt s2) * (lam * l1Norm N uTail) ≤
        E2 N uTail + lam * l1Norm N uTail := by
      nlinarith
    have h2 : s2 * gTwoSite lam t ≤ s2 * J N lam uTail :=
      mul_le_mul_of_nonneg_left hJ_tail_ge (le_of_lt huTail_l2_pos)
    linarith
  have hg_le5 : gTwoSite lam t ≤ 5 := by linarith
  have hg_pos : 0 < gTwoSite lam t := by
    unfold gTwoSite
    have hq1 : 0 < (1 - 4 * t + 5 * t ^ 2) / (1 + t ^ 2) := by
      apply div_pos _ (by positivity); nlinarith
    have hq2 : 0 ≤ lam * (1 + |t|) / Real.sqrt (1 + t ^ 2) := by positivity
    linarith only [hq1, hq2]
  have hJ_eq := J_unit_eq N lam u hu
  have h_excess : (lam - 2 * (p + 4 * q) - 5 * r) * r ≤ J N lam u - gTwoSite lam t := by
    have h1 : (1 - r ^ 2) * gTwoSite lam t ≤ s2 * gTwoSite lam t :=
      mul_le_mul_of_nonneg_right huTail_l2 (le_of_lt hg_pos)
    have h2 : gTwoSite lam t - 5 * r ^ 2 ≤ (1 - r ^ 2) * gTwoSite lam t := by
      nlinarith only [hg_le5, sq_nonneg r]
    have h_lin : (lam - 2 * (p + 4 * q)) * r + s2 * gTwoSite lam t ≤ J N lam u := by
      rw [hJ_eq, huTail_l1, mul_add]
      linarith only [hE2_comp, h_e2_l1_tail]
    have h_exp : (lam - 2 * (p + 4 * q) - 5 * r) * r = (lam - 2 * (p + 4 * q)) * r - 5 * r ^ 2 := by ring
    linarith only [h1, h2, h_lin, h_exp]
  have h_margin : (57 : ℝ) / 160 ≤ lam - 2 * (p + 4 * q) - 5 * r := by
    linarith only [hlam1, hp_le1, hq_le, hr_le_q]
  have hr_nonpos : (57 : ℝ) / 160 * r ≤ 0 := by nlinarith only [h_excess, hJ, h_margin, hr0]
  have hr_zero : r = 0 := by linarith only [hr_nonpos, hr0]
  intro k hk
  have hk_mem : k ∈ tailSet := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
  have h_abs0 : |u k| ≤ 0 := by
    calc |u k| ≤ r := Finset.single_le_sum (fun j _ => abs_nonneg (u j)) hk_mem
      _ = 0 := hr_zero
  exact abs_eq_zero.mp (le_antisymm h_abs0 (abs_nonneg (u k)))

private lemma J_singleton_four_ge (N : ℕ) (hN : 3 ≤ N) (u : Fin (N - 1) → ℝ)
    (hu : l2Sq N u = 1) :
    5 ≤ J N 4 u ∧ (J N 4 u = 5 ↔ u = eN N ∨ u = fun k => - eN N k) := by
  have hge : 5 ≤ J N 4 u := by
    by_contra hlt
    push_neg at hlt
    have hJ : J N 4 u ≤ 1 + 4 := by linarith
    obtain ⟨iStar, hiStar⟩ := exists_max_abs hN u
    have ⟨_, _, _, _⟩ := finite_sum_peak_lower_bound N hN 4 (by norm_num) (le_refl 4) u hu hJ iStar hiStar
    have ⟨_, _, hdelta, _⟩ := localization_step1 N 4 (by norm_num) u hu hJ iStar hiStar
    -- In fact at lam = 4, (16/19)*q^2 <= (4 - 4)*q = 0 directly gives q = 0!
    set p := |u iStar|
    set q := l1Norm N u - p
    have hprev := peak_prev_sum_le N u iStar
    have hrow : (extU N u (iStar.1 + 2) - 2 * extU N u (iStar.1 + 1) + extU N u iStar.1) ^ 2 ≤ E2 N u := by
      unfold E2
      exact Finset.single_le_sum
        (fun k _ => sq_nonneg (extU N u (k.1 + 2) - 2 * extU N u (k.1 + 1) + extU N u k.1))
        (Finset.mem_univ iStar)
    have ⟨hp_gt, h2q_lt_p, hq_le, hE2_lb⟩ :=
      finite_sum_peak_lower_bound N hN 4 (by norm_num) (le_refl 4) u hu hJ iStar hiStar
    have hJ_eq := J_unit_eq N 4 u hu
    have hl1 : l1Norm N u = p + q := by ring
    have hq0 : 0 ≤ q := by
      unfold q l1Norm
      rw [← Finset.add_sum_erase Finset.univ (fun k => |u k|) (Finset.mem_univ iStar)]
      linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ.erase iStar) => abs_nonneg (u k))]
    have hp_le1 : p ≤ 1 := by
      have hsq : (u iStar) ^ 2 ≤ l2Sq N u :=
        Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ iStar)
      rw [hu, ← sq_abs] at hsq
      nlinarith [abs_nonneg (u iStar)]
    have h1 : (p - 2 * q) ^ 2 + 4 * (p + q) < 5 := by linarith
    have h_quad : (16 : ℝ) / 19 * q ^ 2 < 0 := by
      have h_upper : (2 - 4 * q + 4) * (1 - p) ≤ 6 * ((10 / 19) * q ^ 2) :=
        mul_le_mul (by linarith) hdelta (by linarith) (by norm_num)
      nlinarith [sq_nonneg (1 - p)]
    nlinarith [sq_nonneg q]
  refine ⟨hge, ?_⟩
  constructor
  · intro hJ5
    have hJ : J N 4 u ≤ 1 + 4 := by linarith
    obtain ⟨iStar, hiStar⟩ := exists_max_abs hN u
    have hiStar_end : iStar.1 = N - 2 :=
      nonterminal_peak_impossible N hN 4 (by norm_num) (le_refl 4) u hu hJ iStar hiStar
    have ⟨hp_gt, h2q_lt_p, hq_le, hE2_lb⟩ :=
      finite_sum_peak_lower_bound N hN 4 (by norm_num) (le_refl 4) u hu hJ iStar hiStar
    have ⟨_, _, hdelta, _⟩ := localization_step1 N 4 (by norm_num) u hu hJ iStar hiStar
    set p := |u iStar|
    set q := l1Norm N u - p
    have hq0 : 0 ≤ q := by
      unfold q l1Norm
      rw [← Finset.add_sum_erase Finset.univ (fun k => |u k|) (Finset.mem_univ iStar)]
      linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ.erase iStar) => abs_nonneg (u k))]
    have hp_le1 : p ≤ 1 := by
      have hsq : (u iStar) ^ 2 ≤ l2Sq N u :=
        Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ iStar)
      rw [hu, ← sq_abs] at hsq
      nlinarith [abs_nonneg (u iStar)]
    have hJ_eq := J_unit_eq N 4 u hu
    have hl1 : l1Norm N u = p + q := by ring
    have h_quad : (16 : ℝ) / 19 * q ^ 2 ≤ 0 := by
      have h_upper : (2 - 4 * q + 4) * (1 - p) ≤ 6 * ((10 / 19) * q ^ 2) :=
        mul_le_mul (by linarith) hdelta (by linarith) (by norm_num)
      nlinarith [sq_nonneg (1 - p)]
    have hq_zero : q = 0 := by nlinarith [sq_nonneg q]
    have hp_one : p = 1 := by nlinarith
    have h_erase_zero : ∀ k : Fin (N - 1), k ≠ iStar → u k = 0 := by
      intro k hk
      have hq_eq : q = ∑ j ∈ Finset.univ.erase iStar, |u j| := by
        unfold q l1Norm
        rw [← Finset.add_sum_erase Finset.univ (fun j => |u j|) (Finset.mem_univ iStar)]
        ring
      have hle : |u k| ≤ 0 := by
        calc |u k| ≤ q := by rw [hq_eq]; exact Finset.single_le_sum (fun j _ => abs_nonneg (u j)) (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
          _ = 0 := hq_zero
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg (u k)))
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hp_one with hpos | hneg
    · left
      ext k
      by_cases hk : k = iStar
      · rw [hk, hpos]; unfold eN; rw [if_pos hiStar_end]
      · rw [h_erase_zero k hk]; unfold eN
        have hne : k.1 ≠ N - 2 := by intro h; apply hk; ext; rw [h, hiStar_end]
        rw [if_neg hne]
    · right
      ext k
      by_cases hk : k = iStar
      · rw [hk, hneg]; unfold eN; rw [if_pos hiStar_end]
      · rw [h_erase_zero k hk]; unfold eN
        have hne : k.1 ≠ N - 2 := by intro h; apply hk; ext; rw [h, hiStar_end]
        rw [if_neg hne, neg_zero]
  · intro hor
    rcases hor with rfl | rfl
    · rw [J_eN N hN 4]; norm_num
    · have hneg : (fun k => - eN N k) = fun k => (-1 : ℝ) * eN N k := by ext k; ring
      rw [hneg, J_scale N 4 (-1) (by norm_num), J_eN N hN 4]
      norm_num

theorem nash4_singleton_regime
    (N : ℕ) (hN : 3 ≤ N) (lam : ℝ) (hlam : 4 ≤ lam) :
    (∀ u : Fin (N - 1) → ℝ,
      l2Sq N u ≤ (1 / (1 + lam)) * (E2 N u + lam * Real.sqrt (l2Sq N u) * l1Norm N u)) ∧
    (∀ u : Fin (N - 1) → ℝ, l2Sq N u = 1 →
      (J N lam u = 1 + lam ↔ u = eN N ∨ u = fun k => - eN N k)) ∧
    (∀ lam' : ℝ, lam' < 4 → ∃ t : ℝ, 0 < t ∧ J N lam' (twoSiteUnit N t) < 1 + lam') := by
  have hlam_pos : 0 < 1 + lam := by linarith
  have h_unit_ge : ∀ u : Fin (N - 1) → ℝ, l2Sq N u = 1 →
      1 + lam ≤ J N lam u ∧ (J N lam u = 1 + lam ↔ u = eN N ∨ u = fun k => - eN N k) := by
    intro u hu
    have ⟨hJ4, hJ4_eq⟩ := J_singleton_four_ge N hN u hu
    obtain ⟨iStar, hiStar⟩ := exists_max_abs hN u
    have hp_le1 : |u iStar| ≤ 1 := by
      have hsq : (u iStar) ^ 2 ≤ l2Sq N u :=
        Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ iStar)
      rw [hu, ← sq_abs] at hsq
      nlinarith [abs_nonneg (u iStar)]
    have hl1_lb : 1 ≤ l1Norm N u := by
      have hterm : ∀ k : Fin (N - 1), (u k) ^ 2 ≤ |u k| := by
        intro k
        have hk1 : |u k| ≤ 1 := le_trans (hiStar k) hp_le1
        rw [← sq_abs (u k)]
        nlinarith [abs_nonneg (u k)]
      calc (1 : ℝ) = l2Sq N u := hu.symm
        _ ≤ ∑ k : Fin (N - 1), |u k| := Finset.sum_le_sum (fun k _ => hterm k)
        _ = l1Norm N u := rfl
    have hJ_split : J N lam u = J N 4 u + (lam - 4) * l1Norm N u := by
      rw [J_unit_eq N lam u hu, J_unit_eq N 4 u hu]; ring
    have hge : 1 + lam ≤ J N lam u := by nlinarith
    refine ⟨hge, ?_⟩
    constructor
    · intro heq
      have hJ4_eq5 : J N 4 u = 5 := by nlinarith
      exact hJ4_eq.mp hJ4_eq5
    · intro hor
      rcases hor with rfl | rfl
      · exact J_eN N hN lam
      · have hneg : (fun k => - eN N k) = fun k => (-1 : ℝ) * eN N k := by ext k; ring
        rw [hneg, J_scale N lam (-1) (by norm_num), J_eN N hN lam]
  refine ⟨?_, ?_, ?_⟩
  · intro u
    by_cases hu0 : l2Sq N u = 0
    · rw [hu0, Real.sqrt_zero, mul_zero, zero_mul, add_zero]
      exact mul_nonneg (div_nonneg (by norm_num) (le_of_lt hlam_pos)) (E2_nonneg N u)
    · have hu_pos : 0 < l2Sq N u := lt_of_le_of_ne (l2Sq_nonneg N u) (Ne.symm hu0)
      set s := Real.sqrt (l2Sq N u)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hu_pos
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      let v : Fin (N - 1) → ℝ := fun k => (1 / s) * u k
      have hv_norm : l2Sq N v = 1 := by
        rw [l2Sq_scale, one_div, inv_pow, Real.sq_sqrt (le_of_lt hu_pos)]
        field_simp [ne_of_gt hu_pos]
      have hv_ge := (h_unit_ge v hv_norm).1
      rw [J_scale N lam (1 / s) (one_div_ne_zero hs_ne)] at hv_ge
      unfold J at hv_ge
      have hmul : 1 + lam ≤ E2 N u / l2Sq N u + lam * l1Norm N u / s := hv_ge
      have h_clear : (1 + lam) * l2Sq N u ≤ E2 N u + lam * s * l1Norm N u := by
        have hs2 : s ^ 2 = l2Sq N u := Real.sq_sqrt (le_of_lt hu_pos)
        calc (1 + lam) * l2Sq N u
            ≤ (E2 N u / l2Sq N u + lam * l1Norm N u / s) * l2Sq N u :=
              mul_le_mul_of_nonneg_right hmul (le_of_lt hu_pos)
          _ = E2 N u + lam * s * l1Norm N u := by
              rw [← hs2]; field_simp [hs_ne]
      rw [← le_div_iff₀' hlam_pos] at h_clear
      simpa [one_div, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using h_clear
  · exact fun u hu => (h_unit_ge u hu).2
  · intro lam' hlam'
    by_cases hneg : lam' < 0
    · refine ⟨1 / 2, by norm_num, ?_⟩
      rw [J_twoSiteUnit N hN]
      unfold gTwoSite
      have h1 : (1 - 4 * ((1 : ℝ) / 2) + 5 * (1 / 2) ^ 2) / (1 + (1 / 2) ^ 2) = 1 / 5 := by norm_num
      have h2 : 1 < (1 + |(1 : ℝ) / 2|) / Real.sqrt (1 + (1 / 2) ^ 2) := by
        have hpos : 0 < Real.sqrt (1 + ((1 : ℝ) / 2) ^ 2) := Real.sqrt_pos.mpr (by positivity)
        rw [one_lt_div hpos]
        have hsq : (Real.sqrt (1 + ((1 : ℝ) / 2) ^ 2)) ^ 2 < (1 + |(1 : ℝ) / 2|) ^ 2 := by
          rw [Real.sq_sqrt (by positivity), abs_of_pos (by norm_num)]
          norm_num
        nlinarith [Real.sqrt_nonneg (1 + ((1 : ℝ) / 2) ^ 2)]
      have h3 : lam' * (1 + |(1 : ℝ) / 2|) / Real.sqrt (1 + (1 / 2) ^ 2) < lam' := by
        have : lam' * ((1 + |(1 : ℝ) / 2|) / Real.sqrt (1 + (1 / 2) ^ 2)) < lam' * 1 :=
          mul_lt_mul_of_neg_left h2 hneg
        linarith [show lam' * ((1 + |(1 : ℝ) / 2|) / Real.sqrt (1 + (1 / 2) ^ 2)) =
          lam' * (1 + |(1 : ℝ) / 2|) / Real.sqrt (1 + (1 / 2) ^ 2) by ring]
      linarith
    · push_neg at hneg
      have hgap : 0 < 4 - lam' := by linarith
      let t := min ((4 - lam') / 20) (1 / 10)
      have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
      have ht_le : t ≤ 1 / 10 := min_le_right _ _
      have ht_lt : t ≤ (4 - lam') / 20 := min_le_left _ _
      refine ⟨t, ht_pos, ?_⟩
      rw [J_twoSiteUnit N hN]
      unfold gTwoSite
      rw [abs_of_pos ht_pos]
      have h_sqrt_ge1 : 1 ≤ Real.sqrt (1 + t ^ 2) :=
        Real.le_sqrt_of_sq_le (by linarith [sq_nonneg t])
      have h_l1_le : (1 + t) / Real.sqrt (1 + t ^ 2) ≤ 1 + t :=
        div_le_self (by linarith) h_sqrt_ge1
      have h_t2_ne : 1 + t ^ 2 ≠ 0 := by positivity
      have h_e2_id : (1 - 4 * t + 5 * t ^ 2) / (1 + t ^ 2) = 1 - 4 * t * (1 - t) / (1 + t ^ 2) := by
        field_simp [h_t2_ne]; ring
      have h_key : lam' * (1 + t ^ 2) < 4 * (1 - t) := by
        have ht2 : t ^ 2 ≤ t / 10 := by nlinarith only [ht_pos, ht_le]
        have hlt_lam : lam' < 4 := hlam'
        nlinarith only [ht_pos, ht_le, ht_lt, ht2, hneg, hlt_lam]
      have h_bound : lam' * t < 4 * t * (1 - t) / (1 + t ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]
        nlinarith only [ht_pos, h_key]
      have h_l1_term : lam' * (1 + t) / Real.sqrt (1 + t ^ 2) ≤ lam' * (1 + t) := by
        have : lam' * ((1 + t) / Real.sqrt (1 + t ^ 2)) ≤ lam' * (1 + t) :=
          mul_le_mul_of_nonneg_left h_l1_le hneg
        linarith [show lam' * ((1 + t) / Real.sqrt (1 + t ^ 2)) =
          lam' * (1 + t) / Real.sqrt (1 + t ^ 2) by ring]
      linarith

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
  let invC : ℝ := (1 - 4 * t + 5 * t ^ 2) / (1 + t ^ 2) + lam * (1 + t) / Real.sqrt (1 + t ^ 2)
  change (∀ u : Fin (N - 1) → ℝ,
      l2Sq N u ≤ (1 / invC) * (E2 N u + lam * Real.sqrt (l2Sq N u) * l1Norm N u)) ∧
    (∀ u : Fin (N - 1) → ℝ, l2Sq N u = 1 →
      (J N lam u = invC ↔ u = twoSiteUnit N t ∨ u = fun k => - twoSiteUnit N t k))
  have hinvC_eq : invC = gTwoSite lam t := by
    unfold gTwoSite; rw [abs_of_pos ht0]
  have hinvC_pos : 0 < invC := by
    rw [hinvC_eq]; unfold gTwoSite
    have hq1 : 0 < (1 - 4 * t + 5 * t ^ 2) / (1 + t ^ 2) := by
      apply div_pos _ (by positivity); nlinarith
    have hq2 : 0 ≤ lam * (1 + |t|) / Real.sqrt (1 + t ^ 2) := by positivity
    linarith
  have h_unit_ge : ∀ u : Fin (N - 1) → ℝ, l2Sq N u = 1 →
      invC ≤ J N lam u ∧ (J N lam u = invC ↔ u = twoSiteUnit N t ∨ u = fun k => - twoSiteUnit N t k) := by
    intro u hu
    have hge : invC ≤ J N lam u := by
      by_contra hlt
      push_neg at hlt
      have hJ : J N lam u ≤ gTwoSite lam t := by linarith [hinvC_eq]
      have h_excl := residual_mass_exclusion N hN lam hlam1 hlam2 u hu t ht0 ht1 hphi hJ
      -- u is supported on {N-3, N-2}!
      let kLast : Fin (N - 1) := ⟨N - 2, by omega⟩
      let kPen : Fin (N - 1) := ⟨N - 3, by omega⟩
      have hu_last_ne : u kLast ≠ 0 := by
        intro hz
        have hsum : l2Sq N u = (u kPen) ^ 2 := by
          unfold l2Sq
          rw [sum_two_sites hN]
          · have hk1 : (⟨N - 2, by omega⟩ : Fin (N - 1)) = kLast := rfl
            have hk2 : (⟨N - 3, by omega⟩ : Fin (N - 1)) = kPen := rfl
            rw [hk1, hk2, hz]; ring
          · intro k hk1 hk2
            have hlt_k : k.1 < N - 3 := by omega
            rw [h_excl k hlt_k, sq, mul_zero]
        have hp1 : u kPen = 1 ∨ u kPen = -1 := by
          have : (u kPen) ^ 2 = 1 := by linarith
          exact sq_eq_one_iff.mp this
        -- If u = +- e_{N-1}, then E2 N u >= 5!
        have he2_ge5 : 5 ≤ E2 N u := by
          have hpen2 : extU N u (kPen.1 + 2) = u kPen := extU_at_idx N u kPen
          have hlast2 : extU N u (kLast.1 + 2) = 0 := by rw [extU_at_idx, hz]
          have hlast1 : extU N u (kLast.1 + 1) = u kPen := by
            have : kLast.1 + 1 = kPen.1 + 2 := by simp only [kLast, kPen, Fin.val_mk]; omega
            rw [this, extU_at_idx]
          have hpen1_z : extU N u (kPen.1 + 1) = 0 := by
            by_cases hN3 : N = 3
            · exact extU_lt_two N u (by simp only [kPen, Fin.val_mk]; omega)
            · have : kPen.1 + 1 = (⟨N - 4, by omega⟩ : Fin (N - 1)).1 + 2 := by
                simp only [kPen, Fin.val_mk]; omega
              rw [this, extU_at_idx]; exact h_excl _ (by simp only [Fin.val_mk]; omega)
          have hpen0_z : extU N u kPen.1 = 0 := by
            by_cases hN4 : N ≤ 4
            · exact extU_lt_two N u (by simp only [kPen, Fin.val_mk]; omega)
            · have : kPen.1 = (⟨N - 5, by omega⟩ : Fin (N - 1)).1 + 2 := by
                simp only [kPen, Fin.val_mk]; omega
              rw [this, extU_at_idx]; exact h_excl _ (by simp only [Fin.val_mk]; omega)
          have hlast0_z : extU N u kLast.1 = 0 := by
            by_cases hN3 : N = 3
            · exact extU_lt_two N u (by simp only [kLast, Fin.val_mk]; omega)
            · have : kLast.1 = (⟨N - 4, by omega⟩ : Fin (N - 1)).1 + 2 := by
                simp only [kLast, Fin.val_mk]; omega
              rw [this, extU_at_idx]; exact h_excl _ (by simp only [Fin.val_mk]; omega)
          have hsum_two : (extU N u (kPen.1 + 2) - 2 * extU N u (kPen.1 + 1) + extU N u kPen.1) ^ 2 +
              (extU N u (kLast.1 + 2) - 2 * extU N u (kLast.1 + 1) + extU N u kLast.1) ^ 2 ≤ E2 N u := by
            unfold E2
            have hkne : kPen ≠ kLast := by intro h; have := congrArg Fin.val h; simp only [kPen, kLast, Fin.val_mk] at this; omega
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kLast)]
            rw [← Finset.add_sum_erase (Finset.univ.erase kLast) _ (Finset.mem_erase.mpr ⟨hkne, Finset.mem_univ kPen⟩)]
            linarith [Finset.sum_nonneg (fun k (_ : k ∈ (Finset.univ.erase kLast).erase kPen) => sq_nonneg (extU N u (k.1 + 2) - 2 * extU N u (k.1 + 1) + extU N u k.1))]
          rw [hpen2, hpen1_z, hpen0_z, hlast2, hlast1, hlast0_z] at hsum_two
          have : (u kPen) ^ 2 = 1 := by linarith
          nlinarith
        have hJ_ge : 5 + lam ≤ J N lam u := by
          have hJu := J_unit_eq N lam u hu
          have hl1_eq : l1Norm N u = 1 := by
            unfold l1Norm
            rw [sum_two_sites hN]
            · have hk1 : (⟨N - 2, by omega⟩ : Fin (N - 1)) = kLast := rfl
              have hk2 : (⟨N - 3, by omega⟩ : Fin (N - 1)) = kPen := rfl
              rw [hk1, hk2, hz, abs_zero, zero_add]
              rcases hp1 with h1 | h1 <;> simp [h1]
            · intro k hk1 hk2
              rw [h_excl k (by omega), abs_zero]
          rw [hl1_eq, mul_one] at hJu
          linarith only [hJu, he2_ge5]
        have hg_lt5 : gTwoSite lam t < 5 := by
          have h0 := gTwoSite_strict_min hlam1 hlam2 ht0 ht1 hphi 0 (ne_of_lt ht0)
          have hg0 : gTwoSite lam 0 = 1 + lam := by unfold gTwoSite; norm_num
          linarith
        linarith
      -- So u kLast ≠ 0 and u = u kLast * twoSiteVec N (u kPen / u kLast)
      have hu_eq : u = fun k => u kLast * twoSiteVec N (u kPen / u kLast) k := by
        ext k
        dsimp [twoSiteVec]
        by_cases h1 : k.1 = N - 2
        · have hk_eq : k = kLast := by ext; exact h1
          rw [if_pos h1, hk_eq, mul_one]
        · by_cases h2 : k.1 + 1 = N - 2
          · have hk_eq : k = kPen := by ext; simp [kPen]; omega
            rw [if_neg h1, if_pos h2, hk_eq]
            field_simp [hu_last_ne]
          · rw [if_neg h1, if_neg h2, mul_zero]
            exact h_excl k (by omega)
      have hJ_val : J N lam u = gTwoSite lam (u kPen / u kLast) := by
        have hJ_u : J N lam u = J N lam (twoSiteVec N (u kPen / u kLast)) := by
          conv_lhs => rw [hu_eq]
          exact J_scale N lam (u kLast) hu_last_ne _
        have hpos_v : 0 < 1 + (u kPen / u kLast) ^ 2 := by positivity
        have hsq_v : Real.sqrt (1 + (u kPen / u kLast) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos_v)
        have hsc2 := J_scale N lam (1 / Real.sqrt (1 + (u kPen / u kLast) ^ 2)) (one_div_ne_zero hsq_v)
          (twoSiteVec N (u kPen / u kLast))
        have hunit : (fun k => (1 / Real.sqrt (1 + (u kPen / u kLast) ^ 2)) *
            twoSiteVec N (u kPen / u kLast) k) = twoSiteUnit N (u kPen / u kLast) := by
          ext k; unfold twoSiteUnit; ring
        rw [hunit, J_twoSiteUnit N hN] at hsc2
        rw [hJ_u, ← hsc2]
      by_cases heq : u kPen / u kLast = t
      · rw [hJ_val, heq] at hlt; linarith
      · have := gTwoSite_strict_min hlam1 hlam2 ht0 ht1 hphi _ heq
        linarith
    refine ⟨hge, ?_⟩
    constructor
    · intro hJ_eq
      have hJ_le : J N lam u ≤ gTwoSite lam t := by linarith
      have h_excl := residual_mass_exclusion N hN lam hlam1 hlam2 u hu t ht0 ht1 hphi hJ_le
      let kLast : Fin (N - 1) := ⟨N - 2, by omega⟩
      let kPen : Fin (N - 1) := ⟨N - 3, by omega⟩
      have hu_last_ne : u kLast ≠ 0 := by
        intro hz
        have hsum : l2Sq N u = (u kPen) ^ 2 := by
          unfold l2Sq
          rw [sum_two_sites hN]
          · have hk1 : (⟨N - 2, by omega⟩ : Fin (N - 1)) = kLast := rfl
            have hk2 : (⟨N - 3, by omega⟩ : Fin (N - 1)) = kPen := rfl
            rw [hk1, hk2, hz]; ring
          · intro k hk1 hk2
            rw [h_excl k (by omega), sq, mul_zero]
        have hp1 : u kPen = 1 ∨ u kPen = -1 := sq_eq_one_iff.mp (by linarith)
        have he2_ge5 : 5 ≤ E2 N u := by
          have hpen2 : extU N u (kPen.1 + 2) = u kPen := extU_at_idx N u kPen
          have hlast2 : extU N u (kLast.1 + 2) = 0 := by rw [extU_at_idx, hz]
          have hlast1 : extU N u (kLast.1 + 1) = u kPen := by
            have : kLast.1 + 1 = kPen.1 + 2 := by simp only [kLast, kPen, Fin.val_mk]; omega
            rw [this, extU_at_idx]
          have hpen1_z : extU N u (kPen.1 + 1) = 0 := by
            by_cases hN3 : N = 3
            · exact extU_lt_two N u (by simp only [kPen, Fin.val_mk]; omega)
            · have : kPen.1 + 1 = (⟨N - 4, by omega⟩ : Fin (N - 1)).1 + 2 := by
                simp only [kPen, Fin.val_mk]; omega
              rw [this, extU_at_idx]; exact h_excl _ (by simp only [Fin.val_mk]; omega)
          have hpen0_z : extU N u kPen.1 = 0 := by
            by_cases hN4 : N ≤ 4
            · exact extU_lt_two N u (by simp only [kPen, Fin.val_mk]; omega)
            · have : kPen.1 = (⟨N - 5, by omega⟩ : Fin (N - 1)).1 + 2 := by
                simp only [kPen, Fin.val_mk]; omega
              rw [this, extU_at_idx]; exact h_excl _ (by simp only [Fin.val_mk]; omega)
          have hlast0_z : extU N u kLast.1 = 0 := by
            by_cases hN3 : N = 3
            · exact extU_lt_two N u (by simp only [kLast, Fin.val_mk]; omega)
            · have : kLast.1 = (⟨N - 4, by omega⟩ : Fin (N - 1)).1 + 2 := by
                simp only [kLast, Fin.val_mk]; omega
              rw [this, extU_at_idx]; exact h_excl _ (by simp only [Fin.val_mk]; omega)
          have hsum_two : (extU N u (kPen.1 + 2) - 2 * extU N u (kPen.1 + 1) + extU N u kPen.1) ^ 2 +
              (extU N u (kLast.1 + 2) - 2 * extU N u (kLast.1 + 1) + extU N u kLast.1) ^ 2 ≤ E2 N u := by
            unfold E2
            have hkne : kPen ≠ kLast := by intro h; have := congrArg Fin.val h; simp only [kPen, kLast, Fin.val_mk] at this; omega
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kLast)]
            rw [← Finset.add_sum_erase (Finset.univ.erase kLast) _ (Finset.mem_erase.mpr ⟨hkne, Finset.mem_univ kPen⟩)]
            linarith [Finset.sum_nonneg (fun k (_ : k ∈ (Finset.univ.erase kLast).erase kPen) => sq_nonneg (extU N u (k.1 + 2) - 2 * extU N u (k.1 + 1) + extU N u k.1))]
          rw [hpen2, hpen1_z, hpen0_z, hlast2, hlast1, hlast0_z] at hsum_two
          have : (u kPen) ^ 2 = 1 := by linarith
          nlinarith
        have hJ_ge : 5 + lam ≤ J N lam u := by
          have hJu := J_unit_eq N lam u hu
          have hl1_eq : l1Norm N u = 1 := by
            unfold l1Norm
            rw [sum_two_sites hN]
            · have hk1 : (⟨N - 2, by omega⟩ : Fin (N - 1)) = kLast := rfl
              have hk2 : (⟨N - 3, by omega⟩ : Fin (N - 1)) = kPen := rfl
              rw [hk1, hk2, hz, abs_zero, zero_add]
              rcases hp1 with h1 | h1 <;> simp [h1]
            · intro k hk1 hk2
              rw [h_excl k (by omega), abs_zero]
          rw [hl1_eq, mul_one] at hJu
          linarith only [hJu, he2_ge5]
        have hg_lt5 : gTwoSite lam t < 5 := by
          have h0 := gTwoSite_strict_min hlam1 hlam2 ht0 ht1 hphi 0 (ne_of_lt ht0)
          have hg0 : gTwoSite lam 0 = 1 + lam := by unfold gTwoSite; norm_num
          linarith
        linarith
      have hu_eq : u = fun k => u kLast * twoSiteVec N (u kPen / u kLast) k := by
        ext k
        dsimp [twoSiteVec]
        by_cases h1 : k.1 = N - 2
        · have hk_eq : k = kLast := by ext; exact h1
          rw [if_pos h1, hk_eq, mul_one]
        · by_cases h2 : k.1 + 1 = N - 2
          · have hk_eq : k = kPen := by ext; simp [kPen]; omega
            rw [if_neg h1, if_pos h2, hk_eq]
            field_simp [hu_last_ne]
          · rw [if_neg h1, if_neg h2, mul_zero]
            exact h_excl k (by omega)
      have hJ_val : J N lam u = gTwoSite lam (u kPen / u kLast) := by
        have hJ_u : J N lam u = J N lam (twoSiteVec N (u kPen / u kLast)) := by
          conv_lhs => rw [hu_eq]
          exact J_scale N lam (u kLast) hu_last_ne _
        have hpos_v : 0 < 1 + (u kPen / u kLast) ^ 2 := by positivity
        have hsq_v : Real.sqrt (1 + (u kPen / u kLast) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos_v)
        have hsc2 := J_scale N lam (1 / Real.sqrt (1 + (u kPen / u kLast) ^ 2)) (one_div_ne_zero hsq_v)
          (twoSiteVec N (u kPen / u kLast))
        have hunit : (fun k => (1 / Real.sqrt (1 + (u kPen / u kLast) ^ 2)) *
            twoSiteVec N (u kPen / u kLast) k) = twoSiteUnit N (u kPen / u kLast) := by
          ext k; unfold twoSiteUnit; ring
        rw [hunit, J_twoSiteUnit N hN] at hsc2
        rw [hJ_u, ← hsc2]
      have hs_eq_t : u kPen / u kLast = t := by
        by_contra hne
        have := gTwoSite_strict_min hlam1 hlam2 ht0 ht1 hphi _ hne
        linarith
      rw [hs_eq_t] at hu_eq
      have hnorm : (u kLast) ^ 2 * (1 + t ^ 2) = 1 := by
        have h := congrArg (l2Sq N) hu_eq
        rw [hu, l2Sq_scale, l2Sq_twoSiteVec N hN] at h
        exact h.symm
      have hsq : (u kLast) ^ 2 = (1 / Real.sqrt (1 + t ^ 2)) ^ 2 := by
        have hpos : 0 < 1 + t ^ 2 := by positivity
        rw [one_div, inv_pow, Real.sq_sqrt (le_of_lt hpos)]
        field_simp [ne_of_gt hpos]
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · left
        ext k
        rw [hu_eq, hpos]
        unfold twoSiteUnit
        ring
      · right
        ext k
        rw [hu_eq, hneg]
        unfold twoSiteUnit
        ring
    · intro hor
      rcases hor with rfl | rfl
      · rw [J_twoSiteUnit N hN, hinvC_eq]
      · have hneg : (fun k => - twoSiteUnit N t k) = fun k => (-1 : ℝ) * twoSiteUnit N t k := by ext k; ring
        rw [hneg, J_scale N lam (-1) (by norm_num), J_twoSiteUnit N hN, hinvC_eq]
  refine ⟨?_, ?_⟩
  · intro u
    by_cases hu0 : l2Sq N u = 0
    · rw [hu0, Real.sqrt_zero, mul_zero, zero_mul, add_zero]
      exact mul_nonneg (div_nonneg (by norm_num) (le_of_lt hinvC_pos)) (E2_nonneg N u)
    · have hu_pos : 0 < l2Sq N u := lt_of_le_of_ne (l2Sq_nonneg N u) (Ne.symm hu0)
      set s := Real.sqrt (l2Sq N u)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hu_pos
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      let v : Fin (N - 1) → ℝ := fun k => (1 / s) * u k
      have hv_norm : l2Sq N v = 1 := by
        rw [l2Sq_scale, one_div, inv_pow, Real.sq_sqrt (le_of_lt hu_pos)]
        field_simp [ne_of_gt hu_pos]
      have hv_ge := (h_unit_ge v hv_norm).1
      rw [J_scale N lam (1 / s) (one_div_ne_zero hs_ne)] at hv_ge
      unfold J at hv_ge
      have h_clear : invC * l2Sq N u ≤ E2 N u + lam * s * l1Norm N u := by
        have hs2 : s ^ 2 = l2Sq N u := Real.sq_sqrt (le_of_lt hu_pos)
        calc invC * l2Sq N u
            ≤ (E2 N u / l2Sq N u + lam * l1Norm N u / s) * l2Sq N u :=
              mul_le_mul_of_nonneg_right hv_ge (le_of_lt hu_pos)
          _ = E2 N u + lam * s * l1Norm N u := by
              rw [← hs2]; field_simp [hs_ne]
      rw [← le_div_iff₀' hinvC_pos] at h_clear
      simpa [one_div, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using h_clear
  · exact fun u hu => (h_unit_ge u hu).2

end

end FourthOrderL2Nash
