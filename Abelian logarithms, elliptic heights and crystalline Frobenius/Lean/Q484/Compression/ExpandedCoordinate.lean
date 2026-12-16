import Q484.Compression.ExpandMatrix
import Q484.Compression.PhaseLinear

namespace Q484.Compression
variable {ι U : Type*} [DecidableEq ι] [DecidableEq U] [Fintype U]

theorem expanded_coordinate (S : Finset (Finset ι)) (full : Finset ↥S)
    (H : Matrix ↥full U ℂ) (r : ι → ℂ) (u : U) :
    phaseCoordinates S (expandMatrix full H) r (Sum.inr u) =
      ∑ q : ↥full, (∏ i ∈ q.val.val, r i) * H q u := by
  unfold phaseCoordinates
  rw [← (splitCornerEquiv full).sum_comp, Fintype.sum_sum_type]
  simp only [expandMatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  rfl

end Q484.Compression
