import Mathlib

namespace Q484.Crystal

theorem trace_transport_constant (σ : Type*) {K : Type*} [NormedField K] [CharZero K]
    (q : ℕ) (hq : 0 < q) (V F₀ : Matrix (Fin 2) (Fin 2) K)
    (prod : V * F₀ = (q : K) • (1 : Matrix (Fin 2) (Fin 2) K))
    (hv : ∀ i j, ‖V i j‖ ≤ 1) (bound : ‖(q : K)⁻¹‖ ≤ (q : ℝ)) :
    ∃ U : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K),
      U * F₀.map MvPowerSeries.C = 1 ∧
      ∀ i j d, ‖MvPowerSeries.coeff d (U i j)‖ ≤ (q : ℝ) := by
  have hqK : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have inv : ((q : K)⁻¹ • V) * F₀ = 1 := by
    rw [Matrix.smul_mul,prod,smul_smul,inv_mul_cancel₀ hqK,one_smul]
  refine ⟨((q : K)⁻¹ • V).map MvPowerSeries.C,?_,?_⟩
  · rw [← Matrix.map_mul,inv]
    exact Matrix.map_one _ (map_zero (MvPowerSeries.C : K →+* MvPowerSeries σ K))
      (map_one (MvPowerSeries.C : K →+* MvPowerSeries σ K))
  · intro i j d
    change ‖MvPowerSeries.coeff d (MvPowerSeries.C ((q : K)⁻¹ * V i j))‖ ≤ (q : ℝ)
    by_cases h : d = 0
    · rw [h,MvPowerSeries.coeff_zero_C,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hv i j)).trans bound
    · rw [MvPowerSeries.coeff_C_of_ne_zero h,norm_zero]
      exact Nat.cast_nonneg q

end Q484.Crystal
