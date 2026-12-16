import Q484.Height.ColumnProduct
import Q484.Height.PureRepresentation

namespace Q484.Height
open Q484.Crystal Q484.Stopping Q484.Upper

variable {E I G : Type} [AddCommGroup E] [LinearOrder I] [Group G] [DistribMulAction G E]
  {N p : ℕ} [NeZero N]
  (ρ : G →* (MOneCoords I (ZMod N) ≃ₗ[ZMod N] MOneCoords I (ZMod N)))
  (b : killedBy N E ≃+ ZMod N × ZMod N)

theorem column_pure (h : p ∣ N) (g : G)
    (fix : ∀ z : killedBy N E, (N/p) • (g • z.val) = (N/p) • z.val)
    (x : Col I (PairIndex I) → ZMod N) :
    (splitPureCopies I (ZMod p)
      (residueMap _ h (columnProduct ρ (pureRepresentation N b) g x))).2 =
    (splitPureCopies I (ZMod p) (residueMap _ h x)).2 := by
  have he := columnProduct_snd ρ (pureRepresentation N b) g x
  have hp := pureRepresentation_mod N b h g fix (splitPureCopies I (ZMod N) x).2
  apply Prod.ext
  · ext i j
    exact (congrArg (fun z : PureCopies (ZMod N) => ZMod.castHom h (ZMod p) (z.1 i j))
      he).trans (hp i j).1
  · ext i j
    exact (congrArg (fun z : PureCopies (ZMod N) => ZMod.castHom h (ZMod p) (z.2 i j))
      he).trans (hp i j).2

end Q484.Height
