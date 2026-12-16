import Mathlib

namespace Q484.Stopping

/-- L1214. Correct only pivot coordinates. T consists of the selected
independent equations, E inserts the pivot coordinates. -/
theorem pivot_correction {I X : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (W : Submodule ℂ X) (T : X →ₗ[ℂ] (I → ℂ)) (E : (I → ℂ) →ₗ[ℂ] X)
    (A : Matrix I I ℂ) (h : X) (R ε : ℝ)
    (hW : ∀ v, T v = 0 → v ∈ W) (hTE : ∀ y, T (E y) = A.mulVec y)
    (hE : ∀ y, ‖E y‖ ≤ ‖y‖) (hA : 1 ≤ ‖A.det‖) (hR : 0 ≤ R)
    (hadj : ∀ i j, ‖A.adjugate i j‖ ≤ R) (hh : ‖T h‖ ≤ ε) :
    ∃ v ∈ W, ‖h-v‖ ≤ Fintype.card I * (R * ε) := by
  have he : 0 ≤ ε := (norm_nonneg _).trans hh
  have hd : A.det ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hA)
  let y := A.det⁻¹ • A.adjugate.mulVec (T h)
  have hy : T (E y) = T h := by
    rw [hTE]
    unfold y
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, inv_smul_smul₀ hd]
  refine ⟨h - E y, hW _ (by rw [map_sub, hy, sub_self]), ?_⟩
  rw [sub_sub_cancel]
  refine (hE y).trans ?_
  unfold y
  rw [norm_smul, norm_inv]
  refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hA)).trans ?_
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖∑ j, A.adjugate i j * T h j‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ j, ‖A.adjugate i j * T h j‖ ≤ R * ε := by
    intro j
    rw [norm_mul]
    exact mul_le_mul (hadj i j) ((norm_le_pi_norm (T h) j).trans hh) (norm_nonneg _) hR
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j))

end Q484.Stopping
