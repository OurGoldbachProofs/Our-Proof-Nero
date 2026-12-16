import Q484.Readout.ShiftBasis

namespace Q484.Smooth
open Q484.Readout Matrix
variable {n d : ℕ} {F : Type} {P B L : ℝ}

theorem globalShiftDeltaMagnitude (δ : Fin d → ℂ) (b : Fin d → ℤ)
    (hP : 0 ≤ P) (hb : ∀ i, ‖(b i : ℂ)‖ ≤ P) (hδ : ∀ i, ‖δ i‖ ≤ B) :
    ‖shiftDelta δ b‖ ≤ (d : ℝ) * P * B := by
  unfold shiftDelta
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin d, P * B := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (hb i) (hδ i) (norm_nonneg _) hP
    _ = _ := by simp [mul_assoc]

theorem globalShiftMagnitude (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (δ : Fin d → ℂ) (freq : F → Fin d → ℤ)
    (hP : 0 ≤ P) (hf : ∀ w i, ‖(freq w i : ℂ)‖ ≤ P)
    (hδ : ∀ i, ‖δ i‖ ≤ B) (hL : P ≤ L) (hD : (d : ℝ) * P * B ≤ L) :
    (∀ w j k, ‖(shiftFreq (shiftBaseFreq h) (freq w) j k : ℂ)‖ ≤ L) ∧
    (∀ w, ‖shiftDelta δ (freq w)‖ ≤ L) := by
  constructor
  · intro w j k
    rw [shiftFreq_base]
    exact (hf w _).trans hL
  · exact fun w => (globalShiftDeltaMagnitude δ (freq w) hP (hf w) hδ).trans hD

theorem globalShiftMatrixMagnitude (M : Matrix (Fin d) (Fin d) ℂ) (b : Fin d → ℤ)
    (hP : 0 ≤ P) (hb : ∀ i, ‖(b i : ℂ)‖ ≤ P) (hM : ∀ i j, ‖M i j‖ ≤ B) :
    ∑ i, ‖(M *ᵥ (fun j => (b j : ℂ))) i‖ ≤ (d : ℝ) * (d * (P * B)) := by
  calc
    _ ≤ ∑ _ : Fin d, (d : ℝ) * P * B := by
      apply Finset.sum_le_sum
      intro i _
      have h := globalShiftDeltaMagnitude (M i) b hP hb (hM i)
      simpa only [Matrix.mulVec,dotProduct,shiftDelta,mul_comm] using h
    _ = _ := by simp [mul_assoc]

end Q484.Smooth
