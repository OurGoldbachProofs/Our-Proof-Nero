import Mathlib

namespace Q484.Compression

variable {J : Type*} [DecidableEq J] (j₀ : J) (a : ℂ) (c : J → ℂ)

noncomputable def absorbPhase (j : J) : ℂ :=
  (if j = j₀ then a else 1) * c j

theorem absorbPhase_prod [Fintype J] (χ : J → ℂ) :
    (∏ j, absorbPhase j₀ a c j * χ j) = a * ∏ j, (c j * χ j) := by
  simp only [absorbPhase, mul_assoc, Finset.prod_mul_distrib]
  simp

theorem absorbPhase_norm {B C : ℝ} (ha : ‖a‖ ≤ B) (hB : 1 ≤ B)
    (hc : ∀ j, ‖c j‖ ≤ C) (j : J) :
    ‖absorbPhase j₀ a c j‖ ≤ B * C := by
  rw [absorbPhase, norm_mul]
  refine mul_le_mul ?_ (hc j) (norm_nonneg _) ((norm_nonneg a).trans ha)
  split
  · exact ha
  · simpa only [norm_one] using hB

end Q484.Compression
