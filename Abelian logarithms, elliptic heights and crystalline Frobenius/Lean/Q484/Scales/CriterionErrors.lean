import Q484.Scales.LogScale

namespace Q484.Scales
open Filter

/-- A common exponent works for every sample with the stipulated log loss,
including the cost of summing all samples. -/
theorem criterion_common_accuracy (A c : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ P q loss : ℝ, 0 ≤ P → q ≤ P →
      loss ≤ A * P * smoothR m ^ c →
      (2 : ℝ) ^ (-P * smoothR m ^ C + loss) ≤ (2 : ℝ) ^ (-q) := by
  refine ⟨max c 0 + 1, by have := le_max_right c (0 : ℝ); linarith, ?_⟩
  filter_upwards [smooth_top.eventually (eventually_ge_atTop (max A 0 + 1))]
    with m hm
  intro P q loss hp hq hl
  have hr : 1 ≤ smoothR m := by linarith [le_max_right A (0 : ℝ)]
  have hu := Real.one_le_rpow hr (le_max_right c 0)
  have he := Real.rpow_le_rpow_of_exponent_le hr (le_max_left c 0)
  have h₁ : A * P * smoothR m ^ c ≤ max A 0 * P * smoothR m ^ (max c 0) := by
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hp) he
      (by have := smoothR_pos m; positivity)
      (mul_nonneg (le_max_right _ _) hp)
  have h₂ := mul_le_mul_of_nonneg_left hm
    (mul_nonneg hp (zero_le_one.trans hu))
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Real.rpow_add (smoothR_pos m), Real.rpow_one]
  linarith only [hl, h₁, h₂, hq, mul_le_mul_of_nonneg_left hu hp]

theorem criterion_paired_tail {m u v w : ℕ} {loss M rows : ℝ}
    (hrows : 0 ≤ rows) (hr : rows ≤ (2 : ℝ)^u) (hm : M ≤ (2 : ℝ)^v)
    (hl : loss ≤ 1 / (2 : ℝ)^(w+1)) (hb : u + v + w + 2 ≤ m) :
    loss + rows * (2 * M / (2 : ℝ)^m) ≤ 1 / (2 : ℝ)^w := by
  have ht : rows * (2 * M / (2 : ℝ)^m) ≤ 1 / (2 : ℝ)^(w+1) := by
    calc
      _ ≤ rows * (2 * (2 : ℝ)^v / (2 : ℝ)^m) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm (by norm_num)) (by positivity)) hrows
      _ ≤ (2 : ℝ)^u * (2 * (2 : ℝ)^v / (2 : ℝ)^(u+v+w+2)) :=
        mul_le_mul hr (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by norm_num) hb)) (by positivity) (by positivity)
      _ = _ := by simp only [pow_add]; field_simp <;> ring
  rw [pow_succ] at hl ht
  have hdiv : 1 / ((2 : ℝ)^w * 2) = (1 / (2 : ℝ)^w) / 2 := by field_simp
  rw [hdiv] at hl ht
  linarith

end Q484.Scales
