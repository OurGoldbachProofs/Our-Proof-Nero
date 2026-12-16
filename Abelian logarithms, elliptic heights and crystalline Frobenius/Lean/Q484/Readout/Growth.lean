import Q484.Readout.Shear

/-! Q484_Heights_Frobenius.tex, lines 1164–1167 and 1320–1324.
The orbit parameter admits a uniform linear bound. -/
namespace Q484.Readout

open scoped Matrix

variable {ι : Type*} [Fintype ι]

theorem shear_parameter_linear (τ : ℂ) (U : Matrix ι ι ℂ) (b : ι → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ι → ℂ,
      ‖τ⁻¹ • (U *ᵥ (b - z))‖ ≤ C * (1 + ‖z‖) := by
  let L := U.mulVecLin.toContinuousLinearMap
  refine ⟨‖τ⁻¹‖ * ‖L‖ * (1 + ‖b‖), by positivity, fun z => ?_⟩
  change ‖τ⁻¹ • L (b - z)‖ ≤ _
  rw [norm_smul]
  calc
    _ ≤ ‖τ⁻¹‖ * (‖L‖ * ‖b - z‖) :=
      mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _)
    _ ≤ ‖τ⁻¹‖ * (‖L‖ * ((1 + ‖b‖) * (1 + ‖z‖))) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (norm_sub_le b z).trans (by
        nlinarith [mul_nonneg (norm_nonneg b) (norm_nonneg z)])
    _ = _ := by ring

theorem periodVector_orbit_growth (τ : ℂ) (hτ : τ ≠ 0)
    (U : Matrix ι ι ℂ) (b : ι → ℂ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ z : ι → ℂ, ∃ u : ι → ℂ,
      periodVector τ U z = coordinateShear u (periodVector τ U b) ∧
      ‖u‖ ≤ (C : ℝ) * (1 + ‖z‖) ^ C := by
  obtain ⟨D, hD, h⟩ := shear_parameter_linear τ U b
  obtain ⟨C, hC⟩ := exists_nat_gt D
  have hpos : 0 < C := by exact_mod_cast (hD.trans_lt hC)
  refine ⟨C, hpos, fun z => ⟨_, (coordinateShear_periodVector τ hτ U b z).symm, ?_⟩⟩
  apply (h z).trans
  refine mul_le_mul hC.le ?_ (by positivity) (by positivity)
  simpa only [pow_one] using
    (pow_le_pow_right₀ (show (1 : ℝ) ≤ 1 + ‖z‖ by simp) (show 1 ≤ C from hpos))

end Q484.Readout
