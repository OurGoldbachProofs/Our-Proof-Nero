import Mathlib

namespace Q484.Scales

theorem receiving_rest {t q w : ℕ} {paths B fieldSize d z f : ℝ}
    (hp : Real.sqrt paths ≤ (2 : ℝ)^d)
    (hB : 0 ≤ B) (hb : B ≤ (2 : ℝ)^z)
    (hf : 0 < fieldSize) (hlog : Real.logb 2 fieldSize ≤ f)
    (hq : f + d + z * t + w ≤ (q : ℝ)) :
    0 ≤ Real.sqrt paths * B^t ∧
    Real.sqrt paths * B^t ≤ (2 : ℝ)^(d + z * t) ∧
    fieldSize ≤ (2 : ℝ)^f ∧ f + (d + z * t) + w ≤ (q : ℝ) := by
  refine ⟨by positivity, ?_, ?_, by linarith only [hq]⟩
  · rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul hp (pow_le_pow_left₀ hB hb t) (by positivity) (by positivity)
  · exact (Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hf).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog)

theorem receiving_rest_bound {t q w : ℕ} {paths B fieldSize d z f : ℝ}
    (hp : Real.sqrt paths ≤ (2 : ℝ)^d)
    (hB : 0 ≤ B) (hb : B ≤ (2 : ℝ)^z)
    (hf : 0 < fieldSize) (hlog : Real.logb 2 fieldSize ≤ f)
    (hq : f + d + z * t + w ≤ (q : ℝ)) :
    fieldSize * (2 : ℝ)^(-(q : ℤ)) * (Real.sqrt paths * B^t) ≤ 1 / (2 : ℝ)^w := by
  obtain ⟨hn, hg, he, ht⟩ := receiving_rest hp hB hb hf hlog hq
  rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ (2 : ℝ)^f * (2 : ℝ)^(-(q : ℝ)) * (2 : ℝ)^(d + z * t) :=
      mul_le_mul (mul_le_mul_of_nonneg_right he (by positivity)) hg hn (by positivity)
    _ ≤ (2 : ℝ)^(-(w : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [ht])
    _ = _ := by rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div]

end Q484.Scales
