import Q484.Readout.ShiftDirection

namespace Q484.Readout

theorem shiftBudget {d n : ℕ} (f : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (δ : Fin d → ℂ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A : ℝ, 0 ≤ A → ∀ b : Fin d → ℤ,
      (∀ j, ‖(b j : ℂ)‖ ≤ A) →
      (∀ j i, ‖(shiftFreq (shiftBaseFreq f) b j i : ℂ)‖ ≤ C * A) ∧
      ‖shiftDelta δ b‖ ≤ C * A := by
  refine ⟨max 1 (∑ j, ‖δ j‖), le_max_left _ _, ?_⟩
  intro A hA b hb
  constructor
  · intro j i
    rw [shiftFreq_base]
    exact (hb _).trans (le_mul_of_one_le_left hA (le_max_left _ _))
  · unfold shiftDelta
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hA)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hb j) (norm_nonneg _)

end Q484.Readout
