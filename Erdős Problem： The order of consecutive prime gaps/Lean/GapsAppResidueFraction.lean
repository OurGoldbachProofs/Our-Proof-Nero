import Mathlib

namespace GapsApp

theorem frac_gap (h : ℕ) (hh : 0 < h) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      c ≤ |Int.fract ((n+h : ℕ) * Real.sqrt 2) - Int.fract (n * Real.sqrt 2)| := by
  have pos : 0 < Int.fract (h * Real.sqrt 2) := by
    rw [Int.fract, sub_pos]
    exact lt_of_le_of_ne (Int.floor_le _) ((irrational_sqrt_two.natCast_mul hh.ne').ne_int _).symm
  refine ⟨min (Int.fract (h * Real.sqrt 2)) (1 - Int.fract (h * Real.sqrt 2)),
    lt_min pos (sub_pos.mpr (Int.fract_lt_one _)), ?_⟩
  intro n
  rw [Nat.cast_add, add_mul]
  obtain ⟨z,hz⟩ := Int.fract_add ((n : ℝ) * Real.sqrt 2) ((h : ℝ) * Real.sqrt 2)
  by_cases h0 : 0 ≤ z
  · have hz0 : (0 : ℝ) ≤ z := by exact_mod_cast h0
    exact le_trans (min_le_left _ _) (le_trans (by linarith) (le_abs_self _))
  · have hz1 : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    exact le_trans (min_le_right _ _) (le_trans (by linarith) (neg_le_abs _))

#print axioms frac_gap
end GapsApp
