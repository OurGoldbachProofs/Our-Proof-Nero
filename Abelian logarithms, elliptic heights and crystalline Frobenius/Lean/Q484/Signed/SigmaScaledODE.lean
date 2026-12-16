import Q484.Signed.SigmaAnalyticChart

namespace Q484.Signed
open PowerSeries

variable {K : Type*} [NormedField K] [CharZero K]

theorem sigma_scaled_ode (E : WeierstrassCurve K) {v : PowerSeries K}
    (htarget : SigmaFormalChart E v) (l : Kˣ) (t w : PowerSeries K)
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0)
    (dt : derivative t = C (l : K) *
      (1 - C E.a₂ * t ^ 2 - 2 * C E.a₄ * t * w - 3 * C E.a₆ * w ^ 2))
    (dw : derivative w = C (l : K) *
      (3 * t ^ 2 + 2 * C E.a₂ * t * w + C E.a₄ * w ^ 2)) :
    t = rescale (l : K) htarget.t ∧ w = rescale (l : K) htarget.w := by
  have rc (a : K) : rescale (l : K)⁻¹ (C a) = C a := by
    ext n
    rw [coeff_rescale,coeff_C]
    split_ifs with hn
    · subst n
      simp
    · simp
  have rd (a : PowerSeries K) :
      derivative (rescale (l : K)⁻¹ a) = C (l : K)⁻¹ * rescale (l : K)⁻¹ (derivative a) := by
    ext n
    rw [coeff_derivative,coeff_rescale,coeff_C_mul,coeff_rescale,coeff_derivative,pow_succ]
    ring
  have rz (a : PowerSeries K) (ha : constantCoeff a = 0) :
      constantCoeff (rescale (l : K)⁻¹ a) = 0 := by
    rw [← coeff_zero_eq_constantCoeff,coeff_rescale,coeff_zero_eq_constantCoeff,ha,mul_zero]
  have ri (a : PowerSeries K) : rescale (l : K) (rescale (l : K)⁻¹ a) = a := by
    ext n
    rw [coeff_rescale,coeff_rescale,← mul_assoc,← mul_pow,mul_inv_cancel₀ l.ne_zero,one_pow,one_mul]
  have dr (a b : PowerSeries K) (h : derivative a = C (l : K) * b) :
      derivative (rescale (l : K)⁻¹ a) = rescale (l : K)⁻¹ b := by
    rw [rd,h,map_mul,rc,← mul_assoc,← map_mul,inv_mul_cancel₀ l.ne_zero,map_one,one_mul]
  have dt' := dr t _ dt
  have dw' := dr w _ dw
  simp only [map_mul,map_sub,map_one,map_ofNat,map_pow,map_add,rc] at dt' dw'
  have de := sigma_chart_derivative_w E htarget.t htarget.w htarget.zero_t htarget.zero_w
    htarget.equation htarget.tangent
  obtain ⟨a,b⟩ := sigma_chart_ode_unique E _ _ _ _ (rz t ht) (rz w hw) dt' dw'
    htarget.zero_t htarget.zero_w htarget.tangent de
  exact ⟨(ri t).symm.trans (congrArg (rescale (l : K)) a),
    (ri w).symm.trans (congrArg (rescale (l : K)) b)⟩

end Q484.Signed
