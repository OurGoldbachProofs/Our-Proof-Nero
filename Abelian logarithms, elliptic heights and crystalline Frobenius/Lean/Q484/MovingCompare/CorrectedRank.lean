import Q484.MovingCompare.StreamLoss
namespace Q484.MovingCompare
open Filter Q484.Scales
theorem eventual_corrected_rank {m D : ℕ → ℕ} (scale : PaperScale m D) (B C : ℝ) :
    ∀ᶠ i in atTop, ∀ (r a dim : ℕ), 0 < dim →
      (r:ℝ) * smoothR (m i)^31 ≤ dim * B →
      (a:ℝ) * smoothR (m i)^31 ≤ dim * C →
      ((r+a:ℕ):ℝ) / dim ≤ (smoothR (m i)^18)⁻¹ := by
  have ht := smooth_top.comp scale.m_top
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (B+C))] with i h hr
  change 1 ≤ smoothR (m i) at h
  change B+C ≤ smoothR (m i) at hr
  intro r a dim hd h₁ h₂
  have hp : 0 < smoothR (m i) := zero_lt_one.trans_le h
  have hdim : 0 < (dim:ℝ) := by exact_mod_cast hd
  rw [Nat.cast_add, div_le_iff₀ hdim, mul_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < smoothR (m i)^13 by positivity)
  rw [mul_assoc, ← pow_add, show 18 + 13 = 31 by decide, add_mul]
  exact (add_le_add h₁ h₂).trans (by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hr.trans (le_self_pow₀ h (by decide : (13:ℕ) ≠ 0))) hdim.le)

end Q484.MovingCompare
