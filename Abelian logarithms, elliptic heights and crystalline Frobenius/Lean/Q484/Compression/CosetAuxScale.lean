import Q484.Scales.Paper

namespace Q484.Scales
open Filter Asymptotics

set_option maxRecDepth 8192 in
theorem PaperScale.coset_aux_scale {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (d z : ℕ) :
    ∀ᶠ i in atTop, ∀ n₀ : ℕ, n₀ ≤ d → ∀ f : ℕ, f ≤ auxU k (m i) →
      2 ≤ auxU k (m i) ∧ 1 + n₀ ≤ (auxU k (m i))^500 ∧ f ≤ m i ∧
      (f : ℝ) ≤ (m i : ℝ) * smoothR (m i)^z := by
  have hu := exp_little (F := fun i => (auxU k (m i) : ℝ)) (G := fun i => (m i : ℝ))
    ((h.m_top.eventually (U_pos k)).mono fun _ hi => Nat.cast_pos.mpr hi)
    (tendsto_natCast_atTop_atTop.comp h.m_top)
    (((U_log k).comp_tendsto h.m_top).trans (h.log_R.trans h.log_D))
    1 (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [((U_top hk).comp h.m_top).eventually (eventually_ge_atTop (d + 2)),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
    hu.def zero_lt_one] with i hU hR hi
  change d + 2 ≤ auxU k (m i) at hU
  change 1 ≤ smoothR (m i) at hR
  simp only [Real.rpow_one, Real.norm_eq_abs, Nat.abs_cast, one_mul] at hi
  have hm : auxU k (m i) ≤ m i := by exact_mod_cast hi
  intro n₀ hn f hf
  have ht : 2 ≤ auxU k (m i) := by omega
  have hp : auxU k (m i) ≤ (auxU k (m i))^500 := by
    simpa only [pow_one] using pow_le_pow_right₀
      (show 1 ≤ auxU k (m i) by omega) (show 1 ≤ (500 : ℕ) by decide)
  refine ⟨ht, (show 1 + n₀ ≤ auxU k (m i) by omega).trans hp, hf.trans hm, ?_⟩
  exact (Nat.cast_le.mpr (hf.trans hm)).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hR))

end Q484.Scales
