import Mathlib

namespace Q484.Arch

/-- Use the same polynomial exponent on the tangent increment for all
requested accuracies. Only the number of integrations q will vary. -/
theorem shell_bits {m t L H J d e : ℕ} {A : ℝ}
    (hm : 5 ≤ m) (ht : (m : ℝ) ≤ 2 ^ t) (hl : L ≤ m ^ 2)
    (ha : 0 ≤ A) (ha' : A ≤ (m : ℝ) ^ e) :
    (2 : ℝ) ^ H * (A * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d ≤
      2 ^ (H + t * (e + 3) * (J + d)) := by
  have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hl' : (L : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hl
  have hg : 4 * (L : ℝ) + 1 ≤ (m : ℝ) ^ 3 := by
    have hh := mul_le_mul_of_nonneg_right hm' (sq_nonneg (m : ℝ))
    nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ m by linarith) (n := 2)]
  have hupper : (m : ℝ) ^ (e + 3) ≤ 2 ^ (t * (e + 3)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) ht _
  have h₁ : A * (2 * L) ≤ (2 : ℝ) ^ (t * (e + 3)) := by
    refine le_trans ?_ hupper
    rw [pow_add]
    exact mul_le_mul ha' (by linarith) (by positivity) (by positivity)
  have h₂ : 4 * (L : ℝ) + 1 ≤ 2 ^ (t * (e + 3)) :=
    hg.trans ((pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ m)
      (show 3 ≤ e + 3 by omega)).trans hupper)
  rw [pow_add (2 : ℝ) H, pow_mul (2 : ℝ) (t * (e + 3)), pow_add,
    ← mul_assoc ((2 : ℝ) ^ H)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ J)
    (by positivity)) (pow_le_pow_left₀ (by positivity) h₂ d) (by positivity) (by positivity)

theorem jet_bits {n t q h : ℕ} (hn : (n : ℝ) ≤ 2 ^ t) (hq : h + t ≤ q) :
    (n : ℝ) * (1 / 2 : ℝ) ^ q ≤ (1 / 2 : ℝ) ^ h := by
  refine (mul_le_mul hn (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) hq) (by positivity) (by positivity)).trans ?_
  rw [pow_add, mul_left_comm, ← mul_pow]
  norm_num

end Q484.Arch
