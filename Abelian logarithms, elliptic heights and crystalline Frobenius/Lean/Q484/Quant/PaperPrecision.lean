import Q484.Quant.StagePaper

namespace Q484.Quant
open Filter Q484.Scales

theorem paper_precision_slack {d : ℕ → ℝ} (hd : Tendsto d atTop atTop)
    {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) :
    let a' := (1 + θ / 2) * a / 2
    0 < a' ∧ ∀ᶠ n in atTop, ∀ m : ℕ,
      40 * precision a' m ⌈d n⌉₊ ≤ 30 * ((m : ℝ) * d n ^ ((1+θ)*a)) := by
  intro a'
  have ha' : 0 < a' := by unfold a'; positivity
  have hg : 0 < (1+θ)*a - 2*a' := by
    unfold a'
    nlinarith [mul_pos hθ ha]
  refine ⟨ha',?_⟩
  filter_upwards [hd.eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_atTop hg).comp hd).eventually
      (eventually_ge_atTop (2 * (2 : ℝ) ^ (2*a')))] with n hn hgap
  intro m
  have hd' := zero_lt_one.trans_le hn
  have hceil : (⌈d n⌉₊ : ℝ) ≤ 2 * d n :=
    (Nat.ceil_lt_add_one hd'.le).le.trans (by linarith)
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hceil (by positivity : 0 ≤ 2*a')
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hd'.le] at hpow
  have hr : 2 * (⌈d n⌉₊ : ℝ) ^ (2*a') ≤ d n ^ ((1+θ)*a) := by
    calc
      _ ≤ (2 * (2 : ℝ) ^ (2*a')) * d n ^ (2*a') := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ ≤ d n ^ ((1+θ)*a - 2*a') * d n ^ (2*a') :=
        mul_le_mul_of_nonneg_right hgap (by positivity)
      _ = _ := by rw [← Real.rpow_add hd',sub_add_cancel]
  unfold precision
  have hmul := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) m)
  have hnon : 0 ≤ (m : ℝ) * d n ^ ((1+θ)*a) := by positivity
  linarith

end Q484.Quant

