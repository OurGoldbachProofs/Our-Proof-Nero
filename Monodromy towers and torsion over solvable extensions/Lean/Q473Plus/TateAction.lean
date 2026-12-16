import Q473Plus.TateCoordEquiv

namespace Q473Plus
open Q473.PrimeBridge Q473.DepthBridge

variable {p : ℕ} [Fact p.Prime] {N X G : Type*} [AddCommGroup X]
    [Fintype N] [DecidableEq N] [Group G] [DistribMulAction G X]

theorem tateCoord_action (E : LayerCoordinates p N X) (g : G) (a b : fullTate X p)
    (act : ∀ i, g • a.val i = b.val i) :
    (LayerCoordinates.representation G E g).val.mulVec (tateCoord E a) = tateCoord E b := by
  funext i
  apply padic_ext_positive
  intro n hn
  have e := congrFun (LayerCoordinates.representation_apply G E n hn g
    (component a n) (component b n) (act n)) i
  rw [tateCoord_spec E b n hn i,← e]
  simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply,tateCoord_spec E a n hn]

end Q473Plus
