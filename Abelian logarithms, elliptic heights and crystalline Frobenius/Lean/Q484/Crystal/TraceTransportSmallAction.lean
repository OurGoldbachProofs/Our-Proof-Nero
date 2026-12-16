import Q484.Crystal.TraceTransportMatrixAction

namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R : Type u} [CommRing R] {A W : WeierstrassCurve.Affine R} {ε : R}
set_option maxHeartbeats 5500000
noncomputable section

def TraceSmallReal (ε : R) (P : TraceFrobCover (Ideal.span {ε}) A W 1) : Prop :=
  (∀ i x y, P.left.pull i (x • D R W.CoordinateRing y) =
    P.left.f i x • D R A.CoordinateRing (P.left.f i y)) ∧
  (∀ i x y, P.right.pull i (x • D R (pdInfinityRing W) y) =
    P.right.f i x • D R (pdInfinityRing A) (P.right.f i y)) ∧
  (∀ i j x y, P.both.integral i j (x • D R (pdAffineIntersection W) y) =
    P.both.f i x * (P.both.f j y - P.both.f i y)) ∧
  (∀ i j x, P.both.f j x - P.both.f i x ∈
    Ideal.span {algebraMap R (pdAffineIntersection A) ε})

abbrev TraceSmallAction (ε : R) (A W : WeierstrassCurve.Affine R) :=
  TraceActionBundle (TraceFrobCover (Ideal.span {ε}) A W 1)
    (TraceFrobU (Ideal.span {ε}) A W 1) (TraceFrobV (Ideal.span {ε}) A W 1)
    (fun cover => ∀ i, cover.left.f i (traceFrobX W) = i.val.1 ∧ cover.left.f i (traceFrobY W) = i.val.2)
    (fun cover => ∀ i, cover.right.f i (traceFrobT W) = i.val.1 ∧ cover.right.f i (traceFrobZ W) = i.val.2)
    (TraceSmallReal ε)

def TraceSmallAction.coords [A.IsElliptic] [W.IsElliptic] (P : TraceSmallAction ε A W) :
    (R × R) →ₗ[R] (R × R) :=
  (traceTransportBasis A).equiv.symm.toLinearMap.comp
    ((P.cover.homologyMap P.start P.stop).comp (traceTransportBasis W).equiv.toLinearMap)

def TraceSmallAction.matrix [A.IsElliptic] [W.IsElliptic] (P : TraceSmallAction ε A W) :
    Matrix (Fin 2) (Fin 2) R := traceTransportRowMatrix P.coords

end
end Q484.Crystal
