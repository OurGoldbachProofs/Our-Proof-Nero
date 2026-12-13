import LebFar
import LebRecipProduct
import LebInverse
open Real Filter
namespace Leb
theorem far_comparison :
    ∀ᶠ M : ℝ in atTop, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ∀ x : Fin n → ℝ, Interior x → integral x ≤ 100 * Real.log n →
      far (delta M n) (zeros n) - C * rate n ≤ far (delta M n) x :=
  far_of_inverse smooth_product inverse
#print axioms far_comparison
end Leb
