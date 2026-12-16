import Q484.Signed.SigmaProduct

namespace Q484.Signed
open PowerSeries

variable {K : Type*} [NormedField K]

theorem sigma_coeff_linear (l : K) (F : PowerSeries K) (n : ℕ) :
    coeff n (PowerSeries.subst (C l * X : PowerSeries K) F) = coeff n F * l ^ n := by
  have hs : HasSubst (C l * X : PowerSeries K) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  rw [coeff_subst' hs, finsum_eq_single _ n]
  · rw [mul_pow, ← map_pow, coeff_C_mul, coeff_X_pow_self, mul_one, smul_eq_mul]
  · intro j hj
    rw [mul_pow, ← map_pow, coeff_C_mul, coeff_X_pow,
      ite_eq_right (Ne.symm hj), mul_zero, smul_zero]

theorem SeriesValue.subst_linear {l x S : K} {F : PowerSeries K}
    (h : SeriesValue (l * x) F S) :
    SeriesValue x (PowerSeries.subst (C l * X : PowerSeries K) F) S := by
  unfold SeriesValue at h ⊢
  simpa only [sigma_coeff_linear, mul_pow, mul_assoc] using h

theorem SeriesValue.normalize_denominator {x a : K} {N : PowerSeries K}
    (h : SeriesValue x N a) (hx : x ≠ 0) (n : ℕ) :
    SeriesValue x N (a / x ^ (2*n-2) * x ^ (2*n-2)) := by
  rwa [div_mul_cancel₀ _ (pow_ne_zero _ hx)]

end Q484.Signed
