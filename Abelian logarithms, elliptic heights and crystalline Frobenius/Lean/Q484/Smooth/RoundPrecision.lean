import Mathlib

namespace Q484.Smooth

theorem round_precision {r U M bits P : ℕ} {B : ℝ}
    (hr : r ≤ 2^U) (hb : 0 ≤ B) (hB : B ≤ 2^M)
    (hbits : P+U+M+4 ≤ bits) :
    (r : ℝ) * (1 * (2 / 2^bits) + (2 / 2^bits) * (B + 2 / 2^bits)) ≤
      1 / (2 : ℝ)^(P+1) ∧
    2 / (2 : ℝ)^bits ≤ 1 / (2 : ℝ)^(P+1) ∧
    (r : ℝ) * (1 * (2 / 2^bits) + (2 / 2^bits) * (B + 2 / 2^bits)) +
      2 / 2^bits ≤ 1 / (2 : ℝ)^P := by
  have he : 2 / (2 : ℝ)^bits ≤ 1 / 2^(P+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm,
      ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 : (1 : ℝ) ≤ 2^M := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ 2^(P+1) := one_le_pow₀ (by norm_num)
  have he1 := he.trans (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) h2)
  have hsum : 1 + (B + 2 / 2^bits) ≤ 4 * (2 : ℝ)^M := by linarith
  have hmul : (r : ℝ) * (1 * (2 / 2^bits) + (2 / 2^bits) * (B + 2 / 2^bits)) ≤
      1 / (2 : ℝ)^(P+1) := by
    calc
      _ = (r : ℝ) * (1 + (B + 2 / 2^bits)) * (2 / 2^bits) := by ring
      _ ≤ 2^U * (4 * (2 : ℝ)^M) * (2 / 2^bits) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (by exact_mod_cast hr) hsum (by positivity) (by positivity))
          (by positivity)
      _ ≤ _ := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        refine le_trans (le_of_eq ?_) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hbits)
        simp only [pow_add]
        ring
  refine ⟨hmul, he, (add_le_add hmul he).trans_eq ?_⟩
  rw [pow_succ]
  field_simp
  <;> ring

end Q484.Smooth
