import Q484.HeightGrid.HChart

namespace Q484.HeightGrid
open Q484.Signed PowerSeries
variable {K : Type*} [NormedField K] [CharZero K]
    {E : WeierstrassCurve K} {v : PowerSeries K}
set_option maxHeartbeats 3500000

theorem hChart_curve (d : SigmaFormalChart E v) {X₀ Y₀ : PowerSeries K}
    (hX : X₀*d.w = X^2*d.t) (hY : Y₀*d.w = X^3)
    {g₂ g₃ : K} (h₂ : E.a₂ = 0) (h₄ : 4*E.a₄ = -g₂) (h₆ : 4*E.a₆ = -g₃) :
    4*Y₀^2 = 4*X₀^3 - C g₂*X^4*X₀ - C g₃*X^6 := by
  have hn : d.w ≠ 0 := fun h => (pow_ne_zero 3 PowerSeries.X_ne_zero)
    (hY.symm.trans (by rw [h,mul_zero]))
  have h4 : 4*C E.a₄ = -C g₂ := by simpa [map_ofNat] using congrArg (C : K →+* PowerSeries K) h₄
  have h6 : 4*C E.a₆ = -C g₃ := by simpa [map_ofNat] using congrArg (C : K →+* PowerSeries K) h₆
  have he := d.equation
  rw [h₂,map_zero] at he
  apply mul_right_cancel₀ (pow_ne_zero 3 hn)
  calc
    _ = 4 * (Y₀*d.w)^2 * d.w := by ring
    _ = 4 * (X₀*d.w)^3 - C g₂*X^4*(X₀*d.w)*d.w^2 - C g₃*X^6*d.w^3 := by
      rw [hY,hX]
      linear_combination 4 * X^6 * he + X^6*d.t*d.w^2 * h4 + X^6*d.w^3 * h6
    _ = _ := by ring

theorem hChart_derivative (d : SigmaFormalChart E v) {X₀ Y₀ : PowerSeries K}
    (hX : X₀*d.w = X^2*d.t) (hY : Y₀*d.w = X^3) :
    X * derivative X₀ = 2*X₀ - 2*Y₀ := by
  have hn : d.w ≠ 0 := fun h => (pow_ne_zero 3 PowerSeries.X_ne_zero)
    (hY.symm.trans (by rw [h,mul_zero]))
  have dw := sigma_chart_derivative_w E d.t d.w d.zero_t d.zero_w d.equation d.tangent
  have h : derivative d.t * d.w - d.t * derivative d.w = -2 * d.w := by
    rw [d.tangent,dw]
    linear_combination 3 * d.equation
  have hd := congrArg derivative hX
  simp only [pow_two, Derivation.leibniz, smul_eq_mul, derivative_X] at hd
  apply mul_right_cancel₀ (pow_ne_zero 2 hn)
  linear_combination X*d.w * hd + X^3 * h - (X*derivative d.w+2*d.w)*hX + 2*d.w*hY

end Q484.HeightGrid
