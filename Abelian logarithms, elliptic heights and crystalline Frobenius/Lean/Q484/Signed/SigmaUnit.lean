import Q484.Signed.SigmaEven

namespace Q484.Signed

open PowerSeries

variable {K : Type*} [Field K]

theorem sigma_even_unit {A B a b : PowerSeries K}
    (hA : A = X ^ 2 * a) (hB : B = X ^ 2 * b)
    (hc : constantCoeff a = constantCoeff b) (hb : constantCoeff b ≠ 0)
    (heA : sigmaEven A) (heB : sigmaEven B) :
    ∃ w : PowerSeries K, w * B = A ∧ constantCoeff w = 1 ∧
      constantCoeff (PowerSeries.derivative w) = 0 ∧ B ≠ 0 := by
  have hu : IsUnit b := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hb)
  have hn : B ≠ 0 := by
    rw [hB]
    exact mul_ne_zero (pow_ne_zero 2 PowerSeries.X_ne_zero) hu.ne_zero
  obtain ⟨w, hw⟩ := (hu.dvd : b ∣ a)
  have he : w * B = A := by rw [hA, hB, hw]; ring
  refine ⟨w, he, ?_, sigma_even_derivative (sigma_even_quotient heA heB hn he), hn⟩
  apply mul_left_cancel₀ hb
  rw [mul_one, ← map_mul, ← hw, hc]

end Q484.Signed

