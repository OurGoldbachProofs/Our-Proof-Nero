import Q484.Crystal.TraceTransportActionOverlap
import Q484.Crystal.TraceTransportRealizedMaps
import Q484.Crystal.TraceTransportScalarSquares
import Q484.Crystal.TraceTransportOverlapLocalization
import Q484.Crystal.TraceTransportPadicPD

namespace Q484.Crystal
universe u
set_option maxHeartbeats 8000000
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {D₀ : Ideal R} {D₁ : Ideal S} {g : DividedPowers D₀} {d : DividedPowers D₁}
  {A W : WeierstrassCurve.Affine R} [W.IsElliptic] {q N N' : ℕ}

structure TraceCurveScalar (A : WeierstrassCurve.Affine R) (S : Type u)
    [CommRing S] [Algebra R S] where
  affine : A.CoordinateRing →ₐ[R] (A.map (algebraMap R S)).CoordinateRing
  infinity : pdInfinityRing A →ₐ[R] pdInfinityRing (A.map (algebraMap R S))
  both : pdAffineIntersection A →ₐ[R] pdAffineIntersection (A.map (algebraMap R S))
  x : affine (traceFrobX A) = traceFrobX (A.map (algebraMap R S))
  y : affine (traceFrobY A) = traceFrobY (A.map (algebraMap R S))
  t : infinity (traceFrobT A) = traceFrobT (A.map (algebraMap R S))
  z : infinity (traceFrobZ A) = traceFrobZ (A.map (algebraMap R S))
  left : ∀ a, both (algebraMap A.CoordinateRing (pdAffineIntersection A) a) =
    algebraMap (A.map (algebraMap R S)).CoordinateRing
      (pdAffineIntersection (A.map (algebraMap R S))) (affine a)
  right : ∀ b, both (traceTransportOverlapMap A b) =
    traceTransportOverlapMap (A.map (algebraMap R S)) (infinity b)

noncomputable def TraceCurveScalar.map (f : TraceCurveScalar A S) :=
  traceScalarHomologyOfMaps S f.affine f.infinity f.both f.left f.right

end Q484.Crystal

