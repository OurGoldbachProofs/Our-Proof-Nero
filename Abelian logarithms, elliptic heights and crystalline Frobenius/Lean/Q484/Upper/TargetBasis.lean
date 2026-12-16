import Q484.Stopping.TargetSample
import Q484.Tensor.Sides

namespace Q484.Upper
open Q484.Stopping Q484.Main Q484.Readout Q484.Tensor

variable {n d b w k : ℕ}
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (A : Matrix (Fin k → Letter (Fin n)) (Fin w) ℤ)
    (enum : Fin b ≃ (Fin k → Letter (Fin n)))

theorem targetBasis (j : Fin w) :
    (fun t => (A.submatrix (targetWord k h) id)
      ((enum.trans (targetWord k h).symm) t) j) = fun t => A (enum t) j := by
  funext t
  change A (targetWord k h ((targetWord k h).symm (enum t))) j = A (enum t) j
  rw [Equiv.apply_symm_apply]

theorem targetBasisSides (D t₀ η : ℝ) :
    sideMultiplier (fun j => ‖fun t => (A.submatrix (targetWord k h) id)
      ((enum.trans (targetWord k h).symm) t) j‖) D t₀ η =
      sideMultiplier (fun j => ‖fun t => A (enum t) j‖) D t₀ η := by
  exact congrArg (fun v => sideMultiplier v D t₀ η)
    (funext fun j => congrArg (fun x : Fin b → ℤ => ‖x‖) (targetBasis h A enum j))

end Q484.Upper

