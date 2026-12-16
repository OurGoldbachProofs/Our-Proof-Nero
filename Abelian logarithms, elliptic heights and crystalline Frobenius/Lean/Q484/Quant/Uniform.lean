import Mathlib

open Filter

namespace Q484.Quant

/-- Absorb the finitely many exceptional polynomials below the height cutoff. -/
theorem uniform_measure {ι : Type*} (S : Set ι) (H cost : ι → ℝ) (E : ℝ)
    (hmin : ∀ i ∈ S, 2 ≤ H i)
    (hf : ∀ B : ℝ, {i | i ∈ S ∧ H i < B}.Finite)
    (ht : ∀ᶠ B : ℝ in atTop, ∀ i ∈ S, B ≤ H i →
      cost i ≤ (2 : ℝ) ^ ((Real.log (H i)) ^ E)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i ∈ S,
      cost i ≤ (2 : ℝ) ^ (C * (Real.log (H i)) ^ E) := by
  obtain ⟨B,hB⟩ := ht.exists
  obtain ⟨M,hM⟩ := ((hf B).image (fun i =>
    Real.log (max 1 (cost i)) / Real.log 2 / (Real.log (H i)) ^ E)).bddAbove
  refine ⟨max 1 M, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro i hi
  have hp := Real.rpow_pos_of_pos (Real.log_pos (lt_of_lt_of_le (by norm_num) (hmin i hi))) E
  by_cases h : B ≤ H i
  · exact (hB i hi h).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (le_mul_of_one_le_left hp.le (le_max_left _ _)))
  have hu : Real.log (max 1 (cost i)) / Real.log 2 / (Real.log (H i)) ^ E ≤ M :=
    hM ⟨i, ⟨hi, lt_of_not_ge h⟩, rfl⟩
  refine (le_max_right (1 : ℝ) (cost i)).trans ?_
  apply (Real.log_le_log_iff (zero_lt_one.trans_le (le_max_left _ _))
    (Real.rpow_pos_of_pos (by norm_num) _)).mp
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp
    ((div_le_iff₀ hp).mp (hu.trans (le_max_right _ _)))

end Q484.Quant
