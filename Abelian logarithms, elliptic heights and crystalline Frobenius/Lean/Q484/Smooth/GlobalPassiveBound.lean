import Q484.Smooth.GlobalPassive

namespace Q484.Smooth
open scoped Kronecker

variable {Q X F W I P : Type} {H : ℕ}
    (reg : W × I ≃ F) (row : (Q × X) × P ≃ Fin H)
    (idx : I × ((Q × W) × P) ≃ Fin H) [DecidableEq Q] [DecidableEq P]

theorem globalPassiveCore_bound (M : Matrix X F ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x y, ‖M x y‖ ≤ B) (i j : Fin H) :
    ‖globalPassiveCore reg row idx M i j‖ ≤ B := by
  simp only [globalPassiveCore, Matrix.of_apply]
  split
  · exact h _ _
  · simpa using hB

theorem globalPassiveCore_boundD (D : Matrix F X ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x y, ‖D x y‖ ≤ B) (i j : Fin H) :
    ‖(globalPassiveCore reg row idx D.transpose).transpose i j‖ ≤ B :=
  globalPassiveCore_bound reg row idx D.transpose hB (fun x y => h y x) j i

end Q484.Smooth
