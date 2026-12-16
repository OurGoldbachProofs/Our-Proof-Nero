import Q484.Scales.Supply
namespace Q484.Quant
open Filter Q484.Scales Q484.Stopping

theorem real_supply (p : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ y w f b : ℕ, y ≤ L → w ≤ b → f ≤ b → 1 ≤ b →
      ∀ t : ℝ, (L:ℝ)^(2*b) ≤ t^((1:ℝ)/20) → 0 < t →
      max p (2*y) * L^w ≤ ⌊t⌋₊ ∧
      (2*L)^f < (conditioningPool ⌊t⌋₊ (L^w) ∅).card := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp eventually_prime_estimate
  filter_upwards [eventually_ge_atTop 512,eventually_ge_atTop N,eventually_ge_atTop p]
    with L hL hn hp
  intro y w f b hy hw hf hb t ht ht'
  have hl : 1 ≤ L := by omega
  have hd : 0 < L^w := pow_pos hl _
  have hpow : L^(2*b*20) ≤ ⌊t⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_pow,pow_mul]
    refine (pow_le_pow_left₀ (by positivity) ht 20).trans ?_
    rw [← Real.rpow_mul_natCast ht'.le]
    norm_num
  have hq : L^(4*b) ≤ ⌊t⌋₊ / L^w := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [← pow_add]
    exact (Nat.pow_le_pow_right hl (by omega)).trans hpow
  have h2 : 2*L ≤ L^2 := by nlinarith
  have hlow := h2.trans ((Nat.pow_le_pow_right hl (show 2 ≤ 4*b by omega)).trans hq)
  have hk : ((2*L)^f)^2 ≤ ⌊t⌋₊ / L^w := by
    refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left h2 f) 2).trans ?_
    rw [← pow_mul,← pow_mul]
    exact (Nat.pow_le_pow_right hl (by omega)).trans hq
  refine ⟨(Nat.le_div_iff_mul_le hd).mp (by omega),?_⟩
  exact conditioningPool_budget _ _ _ _ (by
    simpa using conditioning_supply ⌊t⌋₊ (L^w) ((2*L)^f) hd (by omega)
      (hN _ (by omega) _ hk))

end Q484.Quant
