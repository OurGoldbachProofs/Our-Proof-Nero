import Q484.Division.Bounds

namespace Q484.MovingCompare
open Q484.Division Filter

theorem orbit_register_field (C : ℝ) (z : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ (K : Type) [Field K] [NumberField K],
      (Module.finrank ℚ K : ℝ) + rootDiscr K ≤ C*(m:ℝ)^z →
      Module.finrank ℚ K ≤ m^(z+1) ∧
      |(NumberField.discr K : ℝ)| ≤ ((m:ℝ)^(z+1))^(Module.finrank ℚ K) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)] with m hm
  intro K _ _ h
  have hbound : (Module.finrank ℚ K : ℝ) + rootDiscr K ≤ (m:ℝ)^(z+1) :=
    h.trans (by rw [pow_succ']; exact mul_le_mul_of_nonneg_right hm (by positivity))
  constructor
  · exact_mod_cast (le_add_of_nonneg_right (rootDiscr_nonneg K)).trans hbound
  · have hd : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    have hr := (le_add_of_nonneg_left hd.le).trans hbound
    have heq : (rootDiscr K)^(Module.finrank ℚ K) = |(NumberField.discr K : ℝ)| := by
      change (|(NumberField.discr K : ℝ)| ^ (1 / (Module.finrank ℚ K : ℝ))) ^ (Module.finrank ℚ K) = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), one_div, inv_mul_cancel₀ hd.ne', Real.rpow_one]
    exact heq.ge.trans (pow_le_pow_left₀ (rootDiscr_nonneg K) hr _)

end Q484.MovingCompare


