import Q484.Scales.CriterionBudget

namespace Q484.MovingCompare
open Q484.Scales Filter Real

theorem field_log_bound {x : ℝ} {n : ℕ} (hx : 0 ≤ x)
    (h : x ≤ (2 : ℝ)^n) : logb 2 x ≤ n := by
  rcases hx.eq_or_lt with h0 | hp
  · rw [← h0]; simp [Real.logb]
  have hl := Real.log_le_log hp h
  rw [Real.log_pow] at hl
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hl

theorem field_cost {k : ℕ} (hk : 0 < k) (c : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ (K : Type) [Field K] [NumberField K] (L : ℕ) (W : ℝ),
      let u := auxU k m
      Module.finrank ℚ K ≤ m^c → L ≤ m^c →
      |(NumberField.discr K : ℝ)| ≤ ((m : ℝ)^c)^(Module.finrank ℚ K) →
      (u : ℝ) ≤ W →
      (u : ℝ) ≤ (u : ℝ)^2 ∧ Module.finrank ℚ K ≤ 2^u ∧
      logb 2 (Module.finrank ℚ K : ℝ) ≤ W ∧
      logb 2 |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) ≤ W ∧
      L ≤ 2^u := by
  filter_upwards [Q484.Scales.grid_size hk c] with m h
  intro K _ _ L W u hK hL hd hw
  have hk' : Module.finrank ℚ K ≤ 2^u := hK.trans h
  have hf : (Module.finrank ℚ K : ℝ) ≤ (2 : ℝ)^u := by exact_mod_cast hk'
  refine ⟨?_,hk',(field_log_bound (Nat.cast_nonneg _) hf).trans hw,?_,hL.trans h⟩
  · exact_mod_cast (show u ≤ u^2 by nlinarith)
  · have hp : (0 : ℝ) < Module.finrank ℚ K := by
      exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)
    have hm : (m : ℝ)^c ≤ 2^u := by exact_mod_cast h
    have hd' : |(NumberField.discr K : ℝ)| ≤ (2 : ℝ)^(u * Module.finrank ℚ K) := by
      rw [pow_mul]
      exact hd.trans (pow_le_pow_left₀ (by positivity) hm _)
    refine le_trans ((div_le_iff₀ hp).mpr ?_) hw
    simpa only [Nat.cast_mul] using field_log_bound (abs_nonneg _) hd'

end Q484.MovingCompare
