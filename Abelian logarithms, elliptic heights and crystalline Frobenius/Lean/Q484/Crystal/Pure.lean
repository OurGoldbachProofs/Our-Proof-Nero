import Q484.Crystal.Pivot

namespace Q484.Crystal

variable {K : Type*} [Field K]

/-- The first pure pair in §7. The second pure pair is fixed. -/
theorem pureTransport (U₀ U B : Matrix (Fin 2) (Fin 2) K)
    (he : U₀.det = U.det) (hu : U.det ≠ 0) (hb : B.det = 1) :
    (U₀ * B * U⁻¹).det = 1 ∧ U₀ * B * U⁻¹ * U = U₀ * B := by
  have ha : U₀ * B * U⁻¹ * U = U₀ * B := by
    rw [mul_assoc, Matrix.nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hu), mul_one]
  refine ⟨mul_right_cancel₀ hu ?_, ha⟩
  rw [← Matrix.det_mul, ha, Matrix.det_mul, he, hb, mul_one, one_mul]

open scoped Matrix.Norms.Operator

theorem pureTransportBounded (U₀ U B : Matrix (Fin 2) (Fin 2) ℂ)
    (he : U₀.det = U.det) (hu : U.det ≠ 0) (hb : B.det = 1) :
    ∃ z : Fin 5 → ℂ, fiveShears z = U₀ * B * U⁻¹ ∧
      fiveShears z * U = U₀ * B ∧
      ‖fiveShears z‖ ≤ ‖U₀‖ * ‖B‖ * ‖U⁻¹‖ ∧
      ∀ i, ‖z i‖ ≤ 2 * shearSize (U₀ * B * U⁻¹) ^ 2 := by
  obtain ⟨hd, ha⟩ := pureTransport U₀ U B he hu hb
  obtain ⟨z, hz, hn⟩ := fiveShears_bounded _ hd
  refine ⟨z, hz, by rw [hz, ha], ?_, hn⟩
  rw [hz]
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

noncomputable def shearConstant : ℝ :=
  ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ +
    ‖(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)‖ +
    ‖(!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)‖

theorem fiveShears_norm (z : Fin 5 → ℂ) (R : ℝ) (hr : ∀ i, ‖z i‖ ≤ R) :
    ‖fiveShears z‖ ≤ (shearConstant * (1 + R)) ^ 5 := by
  have hR : 0 ≤ R := (norm_nonneg _).trans (hr 0)
  have hC : 0 ≤ shearConstant := by unfold shearConstant; positivity
  have hb (E : Matrix (Fin 2) (Fin 2) ℂ) (hE : ‖E‖ ≤ shearConstant) (i : Fin 5) :
      ‖1 + z i • E‖ ≤ shearConstant * (1 + R) := by
    apply (norm_add_le _ _).trans
    rw [norm_smul, mul_add, mul_one, mul_comm shearConstant R]
    apply add_le_add _ (mul_le_mul (hr i) hE (norm_nonneg _) hR)
    unfold shearConstant
    exact le_trans (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_right (norm_nonneg _))
  have hu (i : Fin 5) : ‖upperShear (z i)‖ ≤ shearConstant * (1 + R) := by
    have he : upperShear (z i) = 1 + z i • (!![0, 1; 0, 0] :
        Matrix (Fin 2) (Fin 2) ℂ) := by
      ext j k
      fin_cases j <;> fin_cases k <;> simp [upperShear]
    rw [he]
    apply hb
    unfold shearConstant
    exact le_trans (le_add_of_nonneg_left (norm_nonneg _))
      (le_add_of_nonneg_right (norm_nonneg _))
  have hl (i : Fin 5) : ‖lowerShear (z i)‖ ≤ shearConstant * (1 + R) := by
    have he : lowerShear (z i) = 1 + z i • (!![0, 0; 1, 0] :
        Matrix (Fin 2) (Fin 2) ℂ) := by
      ext j k
      fin_cases j <;> fin_cases k <;> simp [lowerShear]
    rw [he]
    apply hb
    unfold shearConstant
    exact le_add_of_nonneg_left (by positivity)
  unfold fiveShears
  rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_one]
  iterate 4
    apply (norm_mul_le _ _).trans
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
  · exact hu 0
  · exact hl 1
  · exact hu 2
  · exact hl 3
  · exact hu 4

theorem pureTransportNodes (U₀ U : Matrix (Fin 2) (Fin 2) ℂ)
    (he : U₀.det = U.det) (hu : U.det ≠ 0)
    (z : Fin 5 → ℂ) (R : ℝ) (hr : ∀ i, ‖z i‖ ≤ R) :
    (U₀ * fiveShears z * U⁻¹).det = 1 ∧
    U₀ * fiveShears z * U⁻¹ * U = U₀ * fiveShears z ∧
    ‖U₀ * fiveShears z * U⁻¹‖ ≤ ‖U₀‖ * (shearConstant * (1 + R)) ^ 5 * ‖U⁻¹‖ := by
  obtain ⟨hd, ha⟩ := pureTransport U₀ U _ he hu (fiveShears_det z)
  refine ⟨hd, ha, (norm_mul_le _ _).trans ?_⟩
  exact mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (fiveShears_norm z R hr) (norm_nonneg _))) (norm_nonneg _)

end Q484.Crystal
