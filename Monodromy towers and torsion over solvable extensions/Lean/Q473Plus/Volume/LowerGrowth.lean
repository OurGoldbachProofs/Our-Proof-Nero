import Q473Plus.Volume.SectionGrowth
open Filter Topology Module
namespace Q473Plus.Volume
theorem lower_growth {m : ℕ → ℕ} {r : ℕ} {c C : ℝ}
    (hc : 0 ≤ c) (hm : Tendsto (fun i => (m i : ℝ)) atTop atTop)
    (hp : ∀ i, 0 < m i) (h : ℕ → ℕ)
    (bound : ∀ᶠ i in atTop, (h i : ℝ) ≤ C * (m i : ℝ)^r) :
    Tendsto (fun i => c / (m i : ℝ)^(r+1) * (h i : ℝ)) atTop (𝓝 0) := by
  have lim : Tendsto (fun i => (c*C) * (m i : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hm).const_mul (c*C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun i => by positivity) ?_
  filter_upwards [bound] with i hi
  have hmi : (0 : ℝ) < m i := by exact_mod_cast hp i
  refine (mul_le_mul_of_nonneg_left hi (show 0 ≤ c / (m i : ℝ)^(r+1) by positivity)).trans ?_
  rw [pow_succ]
  exact le_of_eq (by field_simp)
end Q473Plus.Volume
