import Mathlib

namespace Q484.Readout

private theorem boundedFloor (x : ℝ) (n : ℤ) (h : |x| ≤ (n : ℝ)) :
    |⌊x⌋| ≤ n := by
  rw [abs_le] at h ⊢
  constructor
  · exact Int.le_floor.mpr (by simpa using h.1)
  · exact_mod_cast (Int.floor_le x).trans h.2

theorem roundComplex (z : ℂ) (r : ℕ) :
    ∃ a b : ℤ, ‖z - ((a : ℂ) + (b : ℂ) * Complex.I) / 2^r‖ ≤ 2 / (2 : ℝ)^r ∧
      (‖z‖ ≤ 2^r → |a| ≤ 2^(2*r) ∧ |b| ≤ 2^(2*r)) := by
  let w := z * (2 : ℂ)^r
  refine ⟨⌊w.re⌋, ⌊w.im⌋, ?_, ?_⟩
  · have h (x : ℝ) : |x - (⌊x⌋ : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
      linarith [Int.lt_floor_add_one x]
    have hw : ‖w - ((⌊w.re⌋ : ℂ) + (⌊w.im⌋ : ℂ) * Complex.I)‖ ≤ 2 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.intCast_re,
        Complex.intCast_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.add_im,
        Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
      linarith [h w.re, h w.im]
    have he : z = w / (2 : ℂ)^r := (mul_div_cancel_right₀ z (pow_ne_zero r (by norm_num : (2 : ℂ) ≠ 0))).symm
    conv_lhs => arg 1; lhs; rw [he]
    rw [← sub_div, norm_div, norm_pow, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right hw (by positivity)
  · intro hz
    have hw : ‖w‖ ≤ ((2^(2*r) : ℤ) : ℝ) := by
      unfold w
      push_cast
      rw [norm_mul, norm_pow, Complex.norm_ofNat, two_mul, pow_add]
      exact mul_le_mul_of_nonneg_right hz (by positivity)
    exact ⟨boundedFloor _ _ ((Complex.abs_re_le_norm w).trans hw),
      boundedFloor _ _ ((Complex.abs_im_le_norm w).trans hw)⟩

end Q484.Readout

