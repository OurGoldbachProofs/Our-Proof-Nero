import Q484.HeightGrid.HChart


namespace Q484.Signed
open PowerSeries Q484.HeightGrid

variable {F K : Type} [NormedField F] [NormedField K]

noncomputable def cm_mark_chart_map (σ : F →+* K) {E : WeierstrassCurve F}
    {v : PowerSeries F} (d : SigmaFormalChart E v) :
    SigmaFormalChart (E.map σ) (PowerSeries.map σ v) where
  t := PowerSeries.map σ d.t
  w := PowerSeries.map σ d.w
  zero_t := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, d.zero_t, map_zero]
  zero_w := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, d.zero_w, map_zero]
  tangent := by
    have he : derivative (PowerSeries.map σ d.t) = PowerSeries.map σ (derivative d.t) := by
      ext n
      simp only [coeff_derivative, coeff_map, map_mul, map_natCast, map_add, map_one]
    rw [he, d.tangent]
    simp [WeierstrassCurve.map, PowerSeries.map_C, map_ofNat]
  equation := by
    simpa [WeierstrassCurve.map, PowerSeries.map_C] using congrArg (PowerSeries.map σ) d.equation
  coordinate := by
    simpa [PowerSeries.map_X] using congrArg (PowerSeries.map σ) d.coordinate

variable [CharZero K] [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]

include p in
theorem cm_mark_chart_bound (σ : F →+* K) {E : WeierstrassCurve F}
    {v U : PowerSeries F} (d : SigmaFormalChart E v) (ht : d.t = X*U) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ (∀ n, ‖σ (coeff n U)‖ * R^n ≤ 1) ∧
      (∀ n, ‖σ (coeff n (X^2*v))‖ * R^n ≤ 1) := by
  let D := cm_mark_chart_map σ d
  obtain ⟨P,Q,B,hB,_,hQ,hP,hW,hT,hp,hq⟩ := hChart_normalized p D
  have hw : D.w ≠ 0 := by
    intro he
    rw [he, mul_zero] at hW
    exact pow_ne_zero 3 PowerSeries.X_ne_zero hW.symm
  have hp' : P = 1 + X^2 * PowerSeries.map σ v :=
    mul_right_cancel₀ hw (hP.trans D.coordinate.symm)
  have hu : P * Q⁻¹ = PowerSeries.map σ U := by
    apply mul_left_cancel₀ PowerSeries.X_ne_zero
    rw [← mul_assoc]
    change hParameter P Q = _
    rw [hT]
    change PowerSeries.map σ d.t = _
    rw [ht, map_mul, PowerSeries.map_X]
  have hb := zero_lt_one.trans_le hB
  have hs (n : ℕ) {a : ℝ} (h : a ≤ B^n) : a * (B⁻¹)^n ≤ 1 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hb _), one_mul]
    exact h
  refine ⟨B⁻¹, inv_pos.mpr hb, inv_le_one_of_one_le₀ hB, ?_, ?_⟩
  · intro n
    apply hs
    rw [← coeff_map, ← hu]
    exact hSeries_mul_bound hp (hSeries_inv_bound hQ hq hb.le) hb.le n
  · intro n
    apply hs
    rw [← coeff_map, map_mul, map_pow, PowerSeries.map_X]
    by_cases hn : n = 0
    · subst n
      simp
    · have hh := hp n
      rw [hp', map_add] at hh
      simpa [coeff_one, hn, Ne.symm hn] using hh

end Q484.Signed

