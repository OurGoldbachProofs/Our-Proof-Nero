import Q484.Crystal.TraceTransportFrobAction
import Q484.Crystal.TraceTransportActionId

namespace Q484.Crystal
universe u
variable {R : Type u} [CommRing R] {D₀ : Ideal R} {g : DividedPowers D₀} {N : ℕ}
    {A B : WeierstrassCurve.Affine R} [A.IsElliptic] [B.IsElliptic]

theorem TraceFrobAction.inverse (P : TraceFrobAction g N A B 1)
    (Q : TraceFrobAction g N B A 1) (I : TraceFrobAction g N A A 1) :
    (P.cover.homologyMap P.start P.stop).comp (Q.cover.homologyMap Q.start Q.stop) =
      LinearMap.id := by
  exact (TraceFrobAction.comp (p := 1) (r := 0) (s := 0) Q P I).symm.trans I.id

noncomputable def TraceFrobAction.comparison (P : TraceFrobAction g N A B 1)
    (Q : TraceFrobAction g N B A 1) (I : TraceFrobAction g N A A 1)
    (J : TraceFrobAction g N B B 1) :
    (curveCech R B.CoordinateRing (pdInfinityRing B) (pdAffineIntersection B)).homology ≃ₗ[R]
      (curveCech R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A)).homology :=
  LinearEquiv.ofLinear (P.cover.homologyMap P.start P.stop) (Q.cover.homologyMap Q.start Q.stop)
    (P.inverse Q I) (Q.inverse P J)

end Q484.Crystal

