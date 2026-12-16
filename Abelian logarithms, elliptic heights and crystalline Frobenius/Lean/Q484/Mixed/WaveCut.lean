import Mathlib

namespace Q484.Mixed

/-- Every truncation at or above the explicit threshold works. -/
theorem mixed_wave_cut_of_le (m prec : ℝ) {cut : ℕ}
    (hcut : ⌊m + 40 * prec⌋₊ ≤ cut) :
    (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (cut + 1) ≤ (2 : ℝ) ^ (-40 * prec) := by
  have hc : m + 40 * prec < (cut : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).trans_le (add_le_add (Nat.cast_le.mpr hcut) le_rfl)
  rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  push_cast
  linarith

/-- The same truncation works for every entry of the wave matrix. -/
theorem mixed_wave_cut (m prec : ℝ) (hm : 0 ≤ m) (hp : 0 ≤ prec) :
    ∃ cut : ℕ, (cut : ℝ) ≤ m + 40 * prec ∧
      (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (cut + 1) ≤ (2 : ℝ) ^ (-40 * prec) :=
  ⟨⌊m + 40 * prec⌋₊, Nat.floor_le (by positivity), mixed_wave_cut_of_le m prec le_rfl⟩

end Q484.Mixed
