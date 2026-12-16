import Mathlib

namespace Q484.Tensor

theorem physical_term_bound {H count n bits h e a : ℕ} {B W : ℝ}
    (hH : H ≤ 2^h) (hc : count ≤ 2^e) (h₀ : 0 ≤ B) (ha : B ≤ 2^a)
    (hW : ((e+3+h+2*(h+a)*n : ℕ) : ℝ) ≤ W) :
    let Z := max 1 (((H : ℝ)*B)^n)
    (count : ℝ)*((1+2/(2:ℝ)^bits)*((H : ℝ)*2*Z))*Z ≤ (2:ℝ)^W := by
  intro Z
  have hH' : (H : ℝ) ≤ 2^h := by exact_mod_cast hH
  have hc' : (count : ℝ) ≤ 2^e := by exact_mod_cast hc
  have hz : 0 ≤ Z := le_trans zero_le_one (le_max_left _ _)
  have hZ : Z ≤ (2:ℝ)^((h+a)*n) := by
    refine max_le (one_le_pow₀ (by norm_num)) ?_
    rw [pow_mul, pow_add]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul hH' ha h₀ (by positivity)) _
  have htwo : 1 + 2/(2:ℝ)^bits ≤ 2^(2:ℕ) := by
    have hd : 2/(2:ℝ)^bits ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    linarith
  calc
    _ ≤ (2:ℝ)^e*(2^(2:ℕ)*(2^h*2*2^((h+a)*n)))*2^((h+a)*n) := by gcongr
    _ = (2:ℝ)^(e+3+h+2*(h+a)*n) := by
      rw [show e+3+h+2*(h+a)*n = e+(2+(h+1+(h+a)*n))+(h+a)*n by ring]
      simp only [pow_add, pow_one]
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hW

theorem physical_array_bound {W : ℝ} (h : 0 ≤ W) :
    (2:ℝ)^W + 1 ≤ (2:ℝ)^(⌈W⌉₊ + 1) := by
  have h₁ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (Nat.le_ceil W)
  rw [Real.rpow_natCast] at h₁
  have h₂ : 1 ≤ (2:ℝ)^W := Real.one_le_rpow (by norm_num) h
  rw [pow_succ]
  linarith

end Q484.Tensor
