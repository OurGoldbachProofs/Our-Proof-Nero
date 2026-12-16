import Q484.ReceivingFull.GridAux

namespace Q484.ReceivingFull
open Filter Q484.Scales

theorem point_scale {m D : ℕ → ℕ} (scale : PaperScale m D) (k : ℕ) (C : ℝ)
    {z : ℝ} (hz : 65 ≤ z) :
    ∀ᶠ i in atTop, C*(1+Real.log ((m i^k:ℕ):ℝ)) ≤ smoothR (m i)^z := by
  filter_upwards [gridAux scale k (z := 64) le_rfl,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (2*C)),
    scale.m_top.eventually (eventually_ge_atTop 1)] with i h hc hm
  let R := smoothR (m i)
  obtain ⟨hr,hl,_⟩ := h
  have hr₁ : 1 ≤ R := le_trans (by norm_num : (1:ℝ) ≤ 100) hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hN : 0 ≤ Real.log ((m i^k:ℕ):ℝ) := Real.log_nonneg
    (by exact_mod_cast (one_le_pow₀ hm : 1 ≤ m i^k))
  have h₁ : 1 ≤ R^(64:ℝ) := Real.one_le_rpow hr₁ (by norm_num)
  calc
    _ ≤ R/2 * (1+Real.log ((m i^k:ℕ):ℝ)) := mul_le_mul_of_nonneg_right
      (by change 2*C ≤ R at hc; linarith only [hc]) (by positivity)
    _ ≤ R/2 * (2*R^(64:ℝ)) := mul_le_mul_of_nonneg_left
      (by change _ ≤ R^(64:ℝ) at hl; linarith only [hl,h₁]) (by positivity)
    _ = R^(64+1:ℝ) := by rw [Real.rpow_add hr₀, Real.rpow_one]; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hr₁ (by linarith only [hz])

#print axioms point_scale
end Q484.ReceivingFull
