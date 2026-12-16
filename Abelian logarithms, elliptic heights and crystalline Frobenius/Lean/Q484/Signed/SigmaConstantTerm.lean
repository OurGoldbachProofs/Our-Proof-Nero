import Q484.Signed.SigmaOrigin
import Q484.Signed.SigmaNumeratorCoeff

namespace Q484.Signed
open PowerSeries
variable {K : Type*} [Field K] [CharZero K]

theorem sigma_constant_term_coeff {source target N L : PowerSeries K}
    {l d S : K} {n m : ℕ} (hl : l ≠ 0)
    (h0 : constantCoeff N = l ^ 2) (h1 : coeff 1 N = 0) (h2 : coeff 2 N = l ^ 2 * S)
    (hL : L = -C (m : K) + X * (derivative N * N⁻¹))
    (atZero : 2 * (-(1 + (C l * X) ^ 2 * subst (C l * X) target)) -
      2 * (n : PowerSeries K) * (-(1 + X ^ 2 * source)) -
      (X * derivative L - L) = X ^ 2 * C d) :
    d = -2 * l ^ 2 * constantCoeff target + 2 * (n : K) * constantCoeff source - 2 * S := by
  have hn : constantCoeff N ≠ 0 := by rw [h0]; exact pow_ne_zero 2 hl
  have hi := congrArg (constantCoeff (R := K)) (PowerSeries.mul_inv_cancel N hn)
  rw [map_mul, h0, map_one] at hi
  have hD : constantCoeff (derivative N) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_derivative]
    simp [h1]
  have hDD : constantCoeff (derivative (derivative N)) = 2 * (l ^ 2 * S) := by
    rw [← coeff_zero_eq_constantCoeff, coeff_derivative, coeff_derivative]
    norm_num [h2] <;> ring
  have hlog : constantCoeff (derivative (derivative N * N⁻¹)) = 2 * S := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hD, hDD]
    linear_combination 2 * S * hi
  have ht : constantCoeff (subst (C l * X) target) = constantCoeff target := by
    rw [← PowerSeries.smul_eq_C_mul, ← rescale_eq_subst, ← coeff_zero_eq_constantCoeff,
      coeff_rescale]
    simp
  rw [sigma_origin_difference hL, mul_pow] at atZero
  have eq : X ^ 2 * (C d - (-2 * C l ^ 2 * subst (C l * X) target +
      2 * (n : PowerSeries K) * source - derivative (derivative N * N⁻¹))) =
      -2 + 2 * (n : PowerSeries K) - C (m : K) := by
    linear_combination -atZero
  have hc := congrArg (coeff (R := K) 2) eq
  rw [coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff] at hc
  have hC : -2 + 2 * (n : PowerSeries K) - C (m : K) = C (-2 + 2 * (n : K) - (m : K)) := by
    simp only [map_sub, map_add, map_neg, map_mul, map_ofNat, map_natCast]
  rw [hC, coeff_C, ite_eq_right (by decide)] at hc
  simp only [map_add, map_mul, map_pow, map_sub, map_neg, map_ofNat, map_natCast, ht, hlog,
    constantCoeff_C, sub_eq_zero] at hc
  exact hc

theorem sigma_constant_term {F ι : Type*} [NormedField F] [CharZero F]
    (s : Finset ι) (t : ι → F) {source target N L : PowerSeries F}
    {l d : F} {n m : ℕ} (hl : l ≠ 0)
    (num : N = sigmaNumerator s l t source)
    (hL : L = -C (m : F) + X * (derivative N * N⁻¹))
    (atZero : 2 * (-(1 + (C l * X) ^ 2 * subst (C l * X) target)) -
      2 * (n : PowerSeries F) * (-(1 + X ^ 2 * source)) -
      (X * derivative L - L) = X ^ 2 * C d) :
    d = -2 * l ^ 2 * constantCoeff target + 2 * (n : F) * constantCoeff source -
      2 * ∑ i ∈ s, (constantCoeff source - t i) := by
  subst N
  exact sigma_constant_term_coeff hl (sigmaNumerator_constant s l t source)
    (sigmaNumerator_coeff_one s l t source) (sigmaNumerator_coeff_two s l t source) hL atZero

end Q484.Signed
