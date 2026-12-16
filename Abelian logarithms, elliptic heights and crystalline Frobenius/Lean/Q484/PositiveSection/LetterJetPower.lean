import Q484.PositiveSection.LetterTerminal

namespace Q484.PositiveSection
open Q484.Scales Filter

theorem letterJetPower (j C : ℕ) (hj : j+1 ≤ C) :
    ∀ᶠ m : ℕ in atTop, ((m*⌈smoothR m⌉₊^j : ℕ) : ℝ) ≤ (m : ℝ)*smoothR m^C := by
  filter_upwards [smooth_top.eventually (eventually_ge_atTop ((2 : ℝ)^j))] with m hm
  have hr : 1 ≤ smoothR m := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)).trans hm
  have hc : (⌈smoothR m⌉₊ : ℝ) ≤ 2 * smoothR m :=
    (Nat.ceil_lt_add_one (zero_le_one.trans hr)).le.trans (by linarith)
  rw [Nat.cast_mul, Nat.cast_pow]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hc j).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right hm (pow_nonneg (zero_le_one.trans hr) j)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ hr hj

end Q484.PositiveSection
