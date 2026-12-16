import Mathlib

namespace Q484.Tensor
open Real

theorem uniform_copies (d H U V I S : ℕ) (hd : 0 < d) (hh : 0 < H) (hu : 0 < U) :
    let x := log d + log H + 1 + 7*log 2 + 600*log U
    let r := ⌈exp x⌉₊
    2*exp x*(V:ℝ)^1000 ≤ I → 2*exp x*(V:ℝ)^1000 ≤ S →
    0 < r ∧ x ≤ log r ∧ r*V^1000 ≤ I ∧ r*V^1000 ≤ S := by
  intro x r hi hs
  have hx : 0 ≤ x := by
    have h₁ := log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd)
    have h₂ := log_nonneg (show (1:ℝ) ≤ H by exact_mod_cast hh)
    have h₃ := log_nonneg (show (1:ℝ) ≤ U by exact_mod_cast hu)
    have h₄ := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    unfold x
    positivity
  have hlow : exp x ≤ (r:ℝ) := Nat.le_ceil _
  have hhigh : (r:ℝ) ≤ 2 * exp x := by
    have h : (r:ℝ) < exp x + 1 := Nat.ceil_lt_add_one (exp_pos x).le
    linarith [Real.one_le_exp_iff.mpr hx]
  have hmul := mul_le_mul_of_nonneg_right hhigh (by positivity : (0:ℝ) ≤ (V:ℝ)^1000)
  refine ⟨Nat.cast_pos.mp ((exp_pos x).trans_le hlow), ?_, ?_, ?_⟩
  · simpa only [log_exp] using log_le_log (exp_pos x) hlow
  · exact_mod_cast hmul.trans hi
  · exact_mod_cast hmul.trans hs

end Q484.Tensor
