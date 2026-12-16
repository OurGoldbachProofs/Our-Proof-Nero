import Q484.Crystal.TraceTransportRecurrence
import Q484.Crystal.TraceTransportConstant

namespace Q484.Crystal

theorem trace_transport_forward_of_inverse {A : Type*} [CommRing A]
    (φ : A →+* A) (U R P F F₀ : Matrix (Fin 2) (Fin 2) A)
    (hu : F₀ * U = 1) (eq : R = U * R.map φ * F)
    (hRP : R * P = 1) (hPR : P * R = 1) :
    F * P = P.map φ * F₀ := by
  have hr : (U * R.map φ) * (F * P) = 1 := by
    rw [← mul_assoc,← eq,hRP]
  have hl : (P.map φ * F₀) * (U * R.map φ) = 1 := by
    rw [← mul_assoc,mul_assoc (P.map φ),hu,mul_one]
    exact trace_transport_map_one P R hPR φ
  exact (left_inv_eq_right_inv hl hr).symm

theorem trace_transport_forward {σ K : Type*} [Field K]
    (q : ℕ) (hq : (q : K) ≠ 0) (V F₀ : Matrix (Fin 2) (Fin 2) K)
    (prod : V * F₀ = (q : K) • (1 : Matrix (Fin 2) (Fin 2) K))
    (φ : MvPowerSeries σ K →+* MvPowerSeries σ K)
    (U R P F : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (hU : U = ((q : K)⁻¹ • V).map MvPowerSeries.C)
    (eq : R = U * R.map φ * F) (hRP : R * P = 1) (hPR : P * R = 1) :
    F * P = P.map φ * F₀.map MvPowerSeries.C := by
  have inv : ((q : K)⁻¹ • V) * F₀ = 1 := by
    rw [Matrix.smul_mul,prod,smul_smul,inv_mul_cancel₀ hq,one_smul]
  refine trace_transport_forward_of_inverse φ U R P F _ ?_ eq hRP hPR
  rw [hU]
  exact trace_transport_map_one F₀ _ (mul_eq_one_comm.mp inv) MvPowerSeries.C

theorem trace_transport_forward_bound (σ : Type*) {K : Type*} [NormedField K]
    (q : ℕ) (V : Matrix (Fin 2) (Fin 2) K) (hv : ∀ i j, ‖V i j‖ ≤ 1)
    (bound : ‖(q : K)⁻¹‖ ≤ (q : ℝ)) :
    ∀ i j (d : σ →₀ ℕ), ‖MvPowerSeries.coeff d
      ((((q : K)⁻¹ • V).map MvPowerSeries.C) i j)‖ ≤ (q : ℝ) := by
  intro i j d
  change ‖MvPowerSeries.coeff d (MvPowerSeries.C ((q : K)⁻¹ * V i j))‖ ≤ (q : ℝ)
  by_cases h : d = 0
  · rw [h,MvPowerSeries.coeff_zero_C,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hv i j)).trans bound
  · rw [MvPowerSeries.coeff_C_of_ne_zero h,norm_zero]
    exact Nat.cast_nonneg q

end Q484.Crystal

