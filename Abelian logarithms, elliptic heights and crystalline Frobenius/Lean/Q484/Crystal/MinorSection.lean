import Q484.Crystal.Minor
import Q484.Crystal.Separation

namespace Q484.Crystal

variable {n : ℕ} {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem inverse_minor_opNorm (A : Matrix (Fin n) (Fin n) ℂ)
    (B : ℝ) (hB : 0 ≤ B) (h : ∀ i j, ‖A i j‖ ≤ B) (hd : 1 ≤ ‖A.det‖) :
    ‖(A⁻¹).mulVecLin.toContinuousLinearMap‖ ≤
      n * ((n-1).factorial * B ^ (n-1)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  change ‖∑ j, A⁻¹ i j * x j‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin n, ((n-1).factorial * B ^ (n-1)) * ‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul (complex_inverse_minor A B h hd i j) (norm_le_pi_norm x j)
        (norm_nonneg _) (by positivity)
    _ = _ := by simp [mul_assoc]

noncomputable def minorSection (b : (Fin n → ℂ) →L[ℂ] E)
    (Q : H →L[ℂ] (Fin n → ℂ)) (A : Matrix (Fin n) (Fin n) ℂ) : H →L[ℂ] E :=
  b.comp ((A⁻¹).mulVecLin.toContinuousLinearMap.comp Q)

theorem minorSection_spec (W : Submodule ℂ E) (P : E →L[ℂ] H)
    (b : (Fin n → ℂ) →L[ℂ] E) (Q : H →L[ℂ] (Fin n → ℂ))
    (A : Matrix (Fin n) (Fin n) ℂ)
    (hb : ∀ u, b u ∈ W) (hp : ∀ w ∈ W, ∃ u, P w = P (b u))
    (hq : ∀ u, Q (P (b u)) = A.mulVec u)
    (B : ℝ) (hB : 0 ≤ B) (h : ∀ i j, ‖A i j‖ ≤ B) (hd : 1 ≤ ‖A.det‖) :
    (∀ v ∈ W, minorSection b Q A (P v) ∈ W ∧ P (minorSection b Q A (P v)) = P v) ∧
    ‖minorSection b Q A‖ ≤ ‖b‖ * (n * ((n-1).factorial * B ^ (n-1)) * ‖Q‖) := by
  constructor
  · intro v hv
    obtain ⟨u, hu⟩ := hp v hv
    rw [hu]
    have unit : IsUnit A.det := isUnit_iff_ne_zero.mpr (by
      intro e
      norm_num [e] at hd)
    have e : minorSection b Q A (P (b u)) = b u := by
      change b ((A⁻¹).mulVec (Q (P (b u)))) = b u
      rw [hq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A unit, Matrix.one_mulVec]
    rw [e]
    exact ⟨hb u, rfl⟩
  · unfold minorSection
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (inverse_minor_opNorm A B hB h hd) (norm_nonneg _))

theorem pure_correction_minor (W : Submodule ℂ E) (P : E →L[ℂ] H)
    (b : (Fin n → ℂ) →L[ℂ] E) (Q : H →L[ℂ] (Fin n → ℂ))
    (A : Matrix (Fin n) (Fin n) ℂ)
    (hb : ∀ u, b u ∈ W) (hp : ∀ w ∈ W, ∃ u, P w = P (b u))
    (hq : ∀ u, Q (P (b u)) = A.mulVec u)
    (B : ℝ) (hB : 0 ≤ B) (h : ∀ i j, ‖A i j‖ ≤ B) (hd : 1 ≤ ‖A.det‖)
    {x v : E} (hx : P x = 0) (hv : v ∈ W) :
    ∃ w ∈ W ⊓ LinearMap.ker P.toLinearMap,
      ‖x - w‖ ≤ (1 + ‖b‖ * (n * ((n-1).factorial * B ^ (n-1)) * ‖Q‖) * ‖P‖) * ‖x-v‖ := by
  obtain ⟨hs, hn⟩ := minorSection_spec W P b Q A hb hp hq B hB h hd
  obtain ⟨w, hw, he⟩ := pure_correction W P (minorSection b Q A) hs hx hv
  refine ⟨w, hw, he.trans ?_⟩
  gcongr

end Q484.Crystal
