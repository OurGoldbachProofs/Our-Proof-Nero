import Q484.Crystal.TraceTransportActionOverlap
import Q484.Crystal.TraceTransportFrobComposePoints
import Q484.Crystal.TraceTransportRealizedCompose
import Q484.Crystal.TraceTransportOverlapLocalization

namespace Q484.Crystal
universe u
variable {R : Type u} [CommRing R] {D₀ : Ideal R} {N : ℕ}
  {g : DividedPowers D₀} {A B W : WeierstrassCurve.Affine R}

noncomputable section
abbrev TraceFrobCover (D₀ : Ideal R) (A W : WeierstrassCurve.Affine R) (q : ℕ) :=
  PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
    A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A)
    (TraceFrobU D₀ A W q) (TraceFrobV D₀ A W q) (TraceFrobU D₀ A W q ⊕ TraceFrobV D₀ A W q)

structure TraceActionBundle (E L M : Type*) (a b c : E → Prop) where
  cover : E
  affine : a cover
  infinity : b cover
  real : c cover
  start : L
  stop : M

set_option maxHeartbeats 2000000 in
abbrev TraceFrobAction (g : DividedPowers D₀) (N : ℕ)
    (A W : WeierstrassCurve.Affine R) (q : ℕ) :=
  TraceActionBundle (TraceFrobCover D₀ A W q) (TraceFrobU D₀ A W q) (TraceFrobV D₀ A W q)
    (fun cover => ∀ i, cover.left.f i (traceFrobX W) = i.val.1 ∧ cover.left.f i (traceFrobY W) = i.val.2)
    (fun cover => ∀ i, cover.right.f i (traceFrobT W) = i.val.1 ∧ cover.right.f i (traceFrobZ W) = i.val.2)
    (fun cover => cover.realized g N)

end
end Q484.Crystal

