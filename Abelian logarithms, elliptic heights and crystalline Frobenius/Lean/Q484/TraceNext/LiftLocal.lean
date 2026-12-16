import Q484.TraceNext.LiftOne
import Q484.TraceNext.LiftCell

namespace Q484.TraceNext

variable {T I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (e : T ≃ (I → A)) (i : I) (M : Matrix A A ℂ)

noncomputable def jointShift : Matrix T T ℂ :=
  (liftOne (fun _ : I => A) i M).submatrix e e

theorem jointShift_back :
    (jointShift e i M).submatrix e.symm e.symm = liftOne (fun _ : I => A) i M := by
  ext p q : 1
  simp only [jointShift, Matrix.submatrix_apply, Equiv.apply_symm_apply]

theorem jointShift_bound {ε : ℝ} (hε : 0 ≤ ε) (hM : ∀ x y, ‖M x y‖ ≤ ε)
    (p q : T) : ‖jointShift e i M p q‖ ≤ ε :=
  liftOne_bound (fun _ : I => A) i M hε hM (e p) (e q)

theorem jointShift_cell {C : Type} (cell : I → A → C)
    (hM : ∀ x y, M x y ≠ 0 → cell i x = cell i y)
    (p q : T) (hne : jointShift e i M p q ≠ 0) :
    (fun r => cell r (e p r)) = (fun r => cell r (e q r)) := by
  simp only [jointShift, Matrix.submatrix_apply, liftOne_apply] at hne
  split at hne
  · rename_i h
    funext r
    by_cases hr : r = i
    · subst r
      exact hM _ _ hne
    · exact congrArg (cell r) (h r hr)
  · exact (hne rfl).elim

end Q484.TraceNext
