import Q484.Signed.CMMarkSingleResidual
import Q484.HeightGrid.MarkWordError

namespace Q484.Signed
open Q484.HeightGrid

variable {X K : Type} [Fintype X] [DecidableEq X] [NormedField K] [IsUltrametricDist K]

theorem cm_mark_single_truncated (L Dstar D T C Ehat : Matrix X X K)
    {ε δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hb : δ*B ≤ ε)
    (hd : ∀ i j, ‖Dstar i j - D i j‖ ≤ ε)
    (he : ∀ i j, ‖(L - Dstar + D * (1 - C)) i j - Ehat i j‖ ≤ ε)
    (ht : ∀ i j, ‖D i j - T i j‖ ≤ δ)
    (hc : ∀ i j, ‖C i j‖ ≤ B)
    (i j : X) : ‖L i j - (T * C + Ehat) i j‖ ≤ ε := by
  have eq : L - (T*C + Ehat) = (L - (D*C + Ehat)) + (D-T)*C := by
    rw [sub_mul]
    abel
  rw [← Matrix.sub_apply, eq, Matrix.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    (cm_mark_single_residual L Dstar D C Ehat hd he i j)
    ((mark_mul_bound (P := D-T) (Q := C) hδ hB ht hc i j).trans hb))

end Q484.Signed
