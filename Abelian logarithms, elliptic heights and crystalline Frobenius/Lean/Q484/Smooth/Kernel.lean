import Mathlib

namespace Q484.Smooth

open Finset

/-! The unnormalised cosine kernel in the bit tests of the paper, line 524.
Use x = πt for the period-one kernel. -/

noncomputable def kernelCoeff (n k : ℕ) : ℝ :=
  ((2 * n).choose k : ℝ) / 2 ^ (2 * n)

def kernelFreq (n k : ℕ) : ℤ := (k : ℤ) - n

theorem kernelCoeff_nonneg (n k : ℕ) : 0 ≤ kernelCoeff n k := by
  unfold kernelCoeff
  positivity

theorem kernelFreq_abs_le (n k : ℕ) (hk : k ∈ range (2 * n + 1)) :
    |kernelFreq n k| ≤ (n : ℤ) := by
  rw [mem_range] at hk
  unfold kernelFreq
  rw [abs_le]
  omega

theorem cosKernel_expansion (n : ℕ) (x : ℝ) :
    (Real.cos x : ℂ) ^ (2 * n) =
      ∑ k ∈ range (2 * n + 1), (kernelCoeff n k : ℂ) *
        Complex.exp (2 * (kernelFreq n k : ℂ) * (x : ℂ) * Complex.I) := by
  rw [Complex.ofReal_cos, Complex.cos, div_pow, add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have h : k ≤ 2 * n := Nat.le_of_lt_succ (mem_range.mp hk)
  simp only [kernelCoeff, kernelFreq, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Int.cast_sub, Int.cast_natCast,
    ← Complex.exp_nat_mul, Nat.cast_sub h, Nat.cast_mul, Nat.cast_ofNat]
  rw [← Complex.exp_add]
  have he : (k : ℂ) * ((x : ℂ) * Complex.I) +
      (2 * (n : ℂ) - k) * (-(x : ℂ) * Complex.I) =
      2 * ((k : ℂ) - n) * (x : ℂ) * Complex.I := by ring
  simp only [neg_mul] at he ⊢
  rw [he]
  ring

theorem kernelCoeff_sum (n : ℕ) :
    ∑ k ∈ range (2 * n + 1), kernelCoeff n k = 1 := by
  apply Complex.ofReal_injective
  simpa using (cosKernel_expansion n 0).symm

theorem kernelCoeff_abs_sum (n : ℕ) :
    ∑ k ∈ range (2 * n + 1), |kernelCoeff n k| = 1 := by
  simp only [abs_of_nonneg (kernelCoeff_nonneg n _)]
  exact kernelCoeff_sum n

theorem kernelFreq_scaled_le (n k j : ℕ) (hk : k ∈ range (2 * n + 1)) :
    |(2 : ℤ) ^ j * kernelFreq n k| ≤ (2 : ℤ) ^ j * n := by
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ j)]
  exact mul_le_mul_of_nonneg_left (kernelFreq_abs_le n k hk) (by positivity)

theorem kernelTerm_count (R : ℕ) (hR : 0 < R) :
    (range (2 * (R / 2) + 1)).card ≤ 3 * R := by
  rw [card_range]
  omega

end Q484.Smooth
