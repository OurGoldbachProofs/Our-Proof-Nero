import Q484.Signed.SigmaBernardiEven
import Q484.Signed.SigmaODE
import Q484.Signed.SigmaExp

namespace Q484.Height
open PowerSeries Q484.Signed

variable {K : Type*} [Field K] [CharZero K]

private theorem bernardi_shift_deriv {g : PowerSeries K} (hg : sigmaEven g) :
    constantCoeff (derivative g) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_derivative, hg 1 ⟨0,rfl⟩, zero_mul]

/-- Shifting the regular part of x by a constant changes the normalized
sigma by the unique normalized quadratic exponential. -/
theorem bernardi_shift {P : PowerSeries K} (even : sigmaEven P) (c : K) :
    bernardiSeries P = sigmaExp c * bernardiSeries (P + C c) := by
  have ec : sigmaEven (P + C c) := by
    intro i hi
    have hn : i ≠ 0 := by obtain ⟨j,hj⟩ := hi; omega
    simp [even i hi, coeff_C, hn, Ne.symm hn]
  obtain ⟨g,hg,eg,cg⟩ := bernardi_series_factor even
  obtain ⟨b,hb,eb,cb⟩ := bernardi_series_factor ec
  let w := g * b⁻¹
  have nb : constantCoeff b ≠ 0 := by rw [cb]; exact one_ne_zero
  have hw : w*b = g := by rw [show w = g*b⁻¹ from rfl, mul_assoc, PowerSeries.inv_mul_cancel b nb, mul_one]
  have hw0 : constantCoeff w = 1 := by simp [w,cg,cb,PowerSeries.constantCoeff_inv]
  have hw1 : constantCoeff (derivative w) = 0 := by
    have h := congrArg (fun f : PowerSeries K => constantCoeff (derivative f)) hw
    simpa only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, cb,
      bernardi_shift_deriv eb, bernardi_shift_deriv eg, mul_zero, zero_mul, mul_one,
      one_mul, add_zero, zero_add] using h
  have ratio : bernardiSeries P = w * bernardiSeries (P+C c) := by
    rw [hg,hb,← hw]; ring
  have hF := bernardi_series_curvature P
  have hG := bernardi_series_curvature (P+C c)
  rw [ratio,sigmaCurv_mul] at hF
  have nz : bernardiSeries (P+C c) ≠ 0 := by
    rw [hb]
    exact mul_ne_zero X_ne_zero (fun h => nb (by rw [h,map_zero]))
  have curv : sigmaCurv w = C c * w^2 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (X_ne_zero (R := K))) (pow_ne_zero 2 nz))
    linear_combination hF - w^2 * hG
  have eq := sigma_ode_unique hw0 hw1 curv (sigmaExp_constantCoeff c) (sigmaExp_derivative c)
  rw [ratio,eq]

end Q484.Height
