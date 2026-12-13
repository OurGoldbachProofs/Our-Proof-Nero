import LebNearComparison
import LebNearPhaseSingle
open Filter
namespace Leb

theorem near_comparison :
    ∀ᶠ M : ℝ in atTop, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → ℝ, Interior x →
      integral x ≤ 100 * Real.log n →
      near (delta M n) (zeros n) - C * rate n ≤ near (delta M n) x :=
  near_of_phase phase

#print axioms near_comparison
end Leb
