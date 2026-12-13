import LebFarErrorBound
import LebFarWeightFinal
open Real Filter MeasureTheory
open scoped Real
namespace Leb
theorem discrepancy_of_grid
    (grid : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
      |smoothA (zeros n) t - 2/π * smooth (r n) w t| ≤ C / n ∧
      |smoothB (zeros n) t - 1/π * smooth (r n) w t| ≤ C / n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, Continuous (discrepancy n) ∧
      (∀ t, discrepancy n t ≤ A * h n * Real.log n) ∧
      (∫ t in (-π)..π, discrepancy n t) ≤ A * h n := by
  obtain ⟨C,hc,g⟩ := grid
  obtain ⟨D,hd,u⟩ := far_weight_error
  exact discrepancy_from hc hd g u
#print axioms discrepancy_of_grid
end Leb

