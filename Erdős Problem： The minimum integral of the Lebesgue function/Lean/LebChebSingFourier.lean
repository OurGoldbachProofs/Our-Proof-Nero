import LebChebSingFourierCoeff
import LebChebSingFourierLift
import LebChebSingFourierInt
open Real AddCircle
namespace Leb
local instance : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
theorem sin_abs_series (y : ℝ) : HasSum (fun k : ℕ => (1-Real.cos (2*((k:ℝ)+1)*y)) / ((2*((k:ℝ)+1))^2-1)) (π/4*|Real.sin y|) := by
  have cf (k : ℤ) : fourierCoeff absSin k =
      (Complex.ofReal ((-2 / π) * (1 / ((2 * (k:ℝ))^2 - 1)))) := by
    rw [absSin_coeff, sin_fourier_coeff]
    push_cast
    rw [div_mul_eq_div_div]
    ring
  have sp : Summable (fun k : ℕ => fourierCoeff absSin (k:ℤ)) := by
    apply (summable_nat_add_iff 1).mp
    simp_rw [cf, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
    exact Complex.ofRealCLM.summable (coeff_sum.summable.mul_left (-2 / π))
  have sm : Summable (fourierCoeff absSin) := by
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨sp,?_⟩
    simpa only [cf, Int.cast_neg,mul_neg,neg_sq] using sp
  have h := (Complex.hasSum_re (has_pointwise_sum_fourier_series_of_summable sm (y : AddCircle π))).nat_add_neg
  simp only [cf, smul_eq_mul, Complex.re_ofReal_mul, phase_apply, absSin_apply, Complex.ofReal_re,
    Int.cast_natCast, Int.cast_neg, mul_neg, neg_mul, Real.cos_neg] at h
  have hr := h.mul_left (π/4)
  have tail {f : ℕ → ℝ} {a : ℝ} (hs : HasSum f a) : HasSum (fun k => f (k+1)) (a-f 0) :=
    (hasSum_nat_add_iff 1).mpr (by simpa)
  convert coeff_sum.add (tail hr) using 1
  · funext k
    push_cast
    simp only [neg_sq]
    field_simp
    <;> ring
  · norm_num
    field_simp
    <;> ring
end Leb
