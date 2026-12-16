import Q484.Height.ColumnProduct
import Q484.Height.ColumnEncoding
import Q484.Height.ColumnLinear
import Q484.Height.ColumnScale

namespace Q484.Height
open Q484.Crystal Q484.Stopping

variable {E I G : Type} [AddCommGroup E] [LinearOrder I] [Group G] [DistribMulAction G E]
  (N : ℕ) [NeZero N] (R Q : E) (hQ : N • Q = R)
  (b : killedBy N E ≃+ TorsionCoords I N)
  (fixed : ∀ g : G, g • R = R)
  (τ : G →* (PureCopies (ZMod N) ≃ₗ[ZMod N] PureCopies (ZMod N)))

theorem column_encode_one (x : Col I (PairIndex I) → ZMod N) :
    columnBasis N R Q hQ b (columnEncode 1 R Q hQ b x) = (columnSplit I N x).1 := by
  rw [columnSplit_encode]
  unfold columnBasis
  rw [Equiv.trans_apply, Equiv.apply_symm_apply]
  exact Prod.ext rfl (b.apply_symm_apply _)

/-- The finite representation is defined before multiplying the mark by n.
No inverse of n modulo N is used. -/
theorem column_action (n : ℤ) (hs : N • (n • Q) = n • R)
    (fixed' : ∀ g : G, g • (n • R) = n • R) (g : G)
    (x : Col I (PairIndex I) → ZMod N) :
    columnEncode n (n • R) (n • Q) hs b
        (columnProduct (columnLinear N R Q hQ fixed b) τ g x) =
      markedTranslate N (n • R) fixed' g (columnEncode n (n • R) (n • Q) hs b x) := by
  apply columnEncode_scale_action N n R Q hQ hs b fixed fixed' g x
  apply (columnBasis N R Q hQ b).injective
  rw [column_encode_one, columnProduct_fst, columnLinear_apply,
    ← column_encode_one N R Q hQ b x]
  let B := columnBasis N R Q hQ b
  change B (markedTranslate N R fixed g (B.symm (B _))) = B _
  rw [B.symm_apply_apply]

end Q484.Height
