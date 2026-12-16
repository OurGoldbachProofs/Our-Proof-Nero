import Mathlib

namespace Q484.Smooth
open Finset

/-- Combine two entrywise error budgets on a finite slice. -/
theorem sliceFrob {ι : Type*} [Fintype ι] (f g h : ι → ℂ) (K : ℕ)
    (hfg : ∑ i, ‖f i - g i‖ ≤ 1 / (2 : ℝ)^(K+1))
    (hgh : ∑ i, ‖g i - h i‖ ≤ 1 / (2 : ℝ)^(K+1)) :
    Real.sqrt (∑ i, ‖f i - h i‖ ^ 2) ≤ 1 / (2 : ℝ)^K := by
  have hb : ∑ i, ‖f i - h i‖ ≤ 1 / (2 : ℝ)^K := by
    calc
      _ ≤ ∑ i, (‖f i - g i‖ + ‖g i - h i‖) :=
        sum_le_sum fun i _ => by
          simpa only [dist_eq_norm] using dist_triangle (f i) (g i) (h i)
      _ = (∑ i, ‖f i - g i‖) + ∑ i, ‖g i - h i‖ := sum_add_distrib
      _ ≤ 1 / (2 : ℝ)^(K+1) + 1 / (2 : ℝ)^(K+1) := add_le_add hfg hgh
      _ = 1 / (2 : ℝ)^K := by rw [pow_succ]; field_simp <;> ring
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ i, ‖f i - h i‖ * (1 / (2 : ℝ)^K) := by
      refine sum_le_sum fun i hi => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        ((single_le_sum (f := fun j => ‖f j - h j‖) (fun j _ => norm_nonneg _) hi).trans hb)
        (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul, sq]
      exact mul_le_mul_of_nonneg_right hb (by positivity)

end Q484.Smooth
