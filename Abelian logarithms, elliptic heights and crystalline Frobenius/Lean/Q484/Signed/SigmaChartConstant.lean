import Q484.Signed.SigmaAnalyticChart

namespace Q484.Signed
open PowerSeries

variable {K : Type*} [NormedField K] [CharZero K]

theorem SigmaFormalChart.constant {E : WeierstrassCurve K} {v : PowerSeries K}
    (d : SigmaFormalChart E v) : constantCoeff v = -E.a₂ / 3 := by
  have dw := sigma_chart_derivative_w E d.t d.w d.zero_t d.zero_w d.equation d.tangent
  obtain ⟨⟨u,ht,hu,hu0⟩,_⟩ := sigma_ode_parity E.a₂ E.a₄ E.a₆ d.t d.w d.zero_t d.zero_w
    (by rw [d.tangent]; simp only [map_mul,map_ofNat]; ring)
    (by rw [dw]; simp only [map_mul,map_ofNat]; ring)
  obtain ⟨r,hr⟩ := X_dvd_iff.mpr d.zero_w
  obtain ⟨w,hw⟩ : X^3 ∣ d.w := by
    refine ⟨u^3 + C E.a₂ * u^2 * r + C E.a₄ * u * r^2 + C E.a₆ * r^3, ?_⟩
    exact d.equation.trans (by rw [ht,hr]; ring)
  have hc : u = (1 + X^2*v)*w := by
    apply mul_left_cancel₀ (pow_ne_zero 3 (X_ne_zero (R := K)))
    have h := d.coordinate
    rw [ht,hw] at h
    linear_combination -h
  have hw0 : constantCoeff w = 1 := by simpa [hc] using hu0
  have h2 : 3 * coeff 2 u = -E.a₂ := by
    have h : derivative d.t = 1 + X^2 *
        (-C E.a₂ * u^2 - 2*C E.a₄*X^2*u*w - 3*C E.a₆*X^4*w^2) := by
      rw [d.tangent,ht,hw]
      ring
    have he := congrArg (coeff 2) h
    rw [coeff_derivative, ht, ← pow_one (X : PowerSeries K), coeff_X_pow_mul', pow_one, map_add, coeff_X_pow_mul'] at he
    norm_num [pow_one,coeff_one,coeff_zero_eq_constantCoeff,hu0] at he
    all_goals linear_combination he
  obtain ⟨b,hb⟩ : X^2 ∣ u-1 := by
    obtain ⟨a,ha⟩ := X_dvd_iff.mpr (show constantCoeff (u-1) = 0 by simp [hu0])
    have hh := congrArg (coeff 1) ha
    rw [map_sub,hu 1 (by decide),coeff_one,← pow_one (X : PowerSeries K), coeff_X_pow_mul'] at hh
    obtain ⟨b,hb⟩ := X_dvd_iff.mpr (show constantCoeff a = 0 by
      simpa [coeff_zero_eq_constantCoeff] using hh.symm)
    exact ⟨b,by rw [ha,hb,pow_two,mul_assoc]⟩
  have hb' : u = 1 + X^2*b := by rw [← hb]; ring
  have hb0 : coeff 2 u = constantCoeff b := by
    rw [hb',map_add,coeff_X_pow_mul']
    simp [coeff_one,coeff_zero_eq_constantCoeff]
  have he : w = u^3 + X^2*(C E.a₂*u^2*w + C E.a₄*X^2*u*w^2 + C E.a₆*X^4*w^3) := by
    apply mul_left_cancel₀ (pow_ne_zero 3 (X_ne_zero (R := K)))
    have h := d.equation
    rw [ht,hw] at h
    linear_combination h
  have hf : 0 = b*u*(u+1) + (C E.a₂*u^2*w + C E.a₄*X^2*u*w^2 + C E.a₆*X^4*w^3) + v*w := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := K)))
    linear_combination hc + he + u*(u+1)*hb
  have hg := congrArg constantCoeff hf
  simp [hu0,hw0] at hg
  rw [hb0] at h2
  apply (eq_div_iff (by norm_num : (3:K) ≠ 0)).mpr
  linear_combination -3 * hg - 2 * h2

end Q484.Signed



