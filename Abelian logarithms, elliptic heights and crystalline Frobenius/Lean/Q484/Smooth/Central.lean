import Q484.Smooth.Expansion

open MeasureTheory Finset

namespace Q484.Smooth

theorem kernelCoeff_le_center (n k : ℕ) :
    kernelCoeff n k ≤ kernelCoeff n n := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show (2*n).choose k ≤ (2*n).choose n by
    simpa only [show 2 * n / 2 = n by omega] using Nat.choose_le_middle k (2*n))

theorem bitCharacter_add (m : ℤ) (x y : ℝ) :
    bitCharacter m (x + y) = bitCharacter m x * bitCharacter m y := by
  simpa using bitCharacter_sub m x (-y)

theorem bitCharacter_periodic (m : ℤ) : Function.Periodic (bitCharacter m) 1 := by
  intro x
  rw [bitCharacter_add]
  have h : bitCharacter m 1 = 1 := by
    unfold bitCharacter
    push_cast
    convert Complex.exp_int_mul_two_pi_mul_I m using 2
    ring
  rw [h, mul_one]

theorem bitCharacter_integral_zero {m : ℤ} (hm : m ≠ 0) :
    (∫ t in Set.Ioc (-(1/2 : ℝ)) (1/2), bitCharacter m t) = 0 := by
  let r : ℝ := 1 / (2 * (m : ℝ))
  have hr : bitCharacter m r = -1 := by
    have e : 2 * (m : ℝ) * (Real.pi * r) = Real.pi := by
      have hn : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      unfold r
      field_simp
    unfold bitCharacter
    rw [e, Complex.exp_pi_mul_I]
  have hp := (bitCharacter_periodic m).intervalIntegral_add_eq (-(1/2) + r) (-(1/2))
  rw [show -(1/2) + r + 1 = 1/2 + r by ring,
      show -(1/2 : ℝ) + 1 = 1/2 by norm_num] at hp
  have hs := (intervalIntegral.integral_comp_add_right
    (a := -(1/2)) (b := 1/2) (bitCharacter m) r).trans hp
  rw [intervalIntegral.integral_of_le (by norm_num : -(1/2 : ℝ) ≤ 1/2),
      intervalIntegral.integral_of_le (by norm_num : -(1/2 : ℝ) ≤ 1/2)] at hs
  simp_rw [bitCharacter_add, hr, mul_neg_one] at hs
  rw [integral_neg] at hs
  linear_combination -hs / 2

theorem kernel_integral_center (n : ℕ) :
    (∫ t in Set.Ioc (-(1/2 : ℝ)) (1/2), Real.cos (Real.pi * t) ^ (2*n)) =
      kernelCoeff n n := by
  have e (t : ℝ) : ((Real.cos (Real.pi * t) ^ (2*n) : ℝ) : ℂ) =
      ∑ k ∈ range (2*n+1), (kernelCoeff n k : ℂ) * bitCharacter (kernelFreq n k) t := by
    rw [Complex.ofReal_pow, cosKernel_expansion]
    simp only [bitCharacter, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [e]
  rw [integral_finsetSum]
  · rw [Finset.sum_eq_single n]
    · have hz (t : ℝ) : bitCharacter (kernelFreq n n) t = 1 := by
        simp [kernelFreq, bitCharacter]
      simp_rw [hz, mul_one]
      rw [← intervalIntegral.integral_of_le (by norm_num : -(1/2 : ℝ) ≤ 1/2),
          intervalIntegral.integral_const]
      norm_num
    · intro k _ hkn
      rw [integral_const_mul, bitCharacter_integral_zero (by unfold kernelFreq; omega), mul_zero]
    · intro h
      exact (h (mem_range.mpr (by omega))).elim
  · intro k _
    have hc : Continuous (fun t : ℝ => (kernelCoeff n k : ℂ) *
        bitCharacter (kernelFreq n k) t) := by
      unfold bitCharacter
      fun_prop
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

end Q484.Smooth
