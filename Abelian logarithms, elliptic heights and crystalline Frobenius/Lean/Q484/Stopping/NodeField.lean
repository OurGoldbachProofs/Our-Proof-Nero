import Q484.Scales.CriterionBudget
import Q484.Local.BallPlaces

namespace Q484.Stopping
open Q484.Scales Q484.Division Q484.Local Real Module Filter

theorem node_field_bounds {k : ℕ} (hk : 0 < k) (C : ℝ) (e : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ (K : Type) [Field K] [NumberField K] (W : ℝ),
    ((auxU k m : ℝ) ≤ W ∨ (m : ℝ) ≤ W) →
    (finrank ℚ K : ℝ) + rootDiscr K ≤ C * (m : ℝ)^e →
    finrank ℚ K ≤ 2^((auxU k m)^2) ∧
    (finrank ℚ K : ℝ) ≤ (2 : ℝ)^W ∧
    logb 2 |(NumberField.discr K : ℝ)| / (finrank ℚ K : ℝ) ≤ W := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have ht : Tendsto (fun m : ℕ => (m : ℝ) * log 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const h₂
  filter_upwards [grid_size hk (e+1), eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C),
    ((Real.tendsto_exp_div_pow_atTop e).comp ht).eventually
      (eventually_ge_atTop (C / (log 2)^e))] with m hg hm hc he
  intro K _ _ W hw h
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hu : C * (m : ℝ)^e ≤ (2 : ℝ)^(auxU k m) := by
    refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (m : ℝ)^e)).trans ?_
    rw [mul_comm, ← pow_succ]
    exact_mod_cast hg
  have hw' : C * (m : ℝ)^e ≤ (2 : ℝ)^W := by
    rcases hw with hw | hw
    · have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hw
      rw [Real.rpow_natCast] at hpow
      exact hu.trans hpow
    · change C / (log 2)^e ≤ exp ((m : ℝ) * log 2) / ((m : ℝ) * log 2)^e at he
      rw [le_div_iff₀ (by positivity), mul_pow, mul_comm _ ((log 2)^e),
        ← mul_assoc, div_mul_cancel₀ _ (by positivity), mul_comm (m : ℝ) (log 2),
        ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at he
      exact he.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hw)
  have hd := (le_add_of_nonneg_right (rootDiscr_nonneg K)).trans h
  have hu' : finrank ℚ K ≤ 2^(auxU k m) := by exact_mod_cast hd.trans hu
  refine ⟨hu'.trans (Nat.pow_le_pow_right (by decide) (by nlinarith)), hd.trans hw', ?_⟩
  have hr : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  have bound : rootDiscr K ≤ (2 : ℝ)^W :=
    (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (h.trans hw')
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hr (1 / (finrank ℚ K : ℝ))) bound
  rw [Real.log_rpow hr, Real.log_rpow (by norm_num)] at hl
  unfold Real.logb
  rw [div_right_comm, div_le_iff₀ h₂]
  simpa [div_eq_mul_inv, mul_comm] using hl

end Q484.Stopping
