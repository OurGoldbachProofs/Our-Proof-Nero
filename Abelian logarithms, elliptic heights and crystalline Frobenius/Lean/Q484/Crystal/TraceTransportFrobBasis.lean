import Q484.Crystal.PDLocEquation
import Q484.Crystal.PDInfinityRing

namespace Q484.Crystal
open Polynomial
noncomputable section
variable {R : Type*} [CommRing R] (A : WeierstrassCurve.Affine R)

abbrev traceFrobX : A.CoordinateRing := AdjoinRoot.of A.polynomial X
abbrev traceFrobY : A.CoordinateRing := AdjoinRoot.root A.polynomial
abbrev traceFrobT : pdInfinityRing A := AdjoinRoot.of (pdInfinityPolynomial A) X
abbrev traceFrobZ : pdInfinityRing A := AdjoinRoot.root (pdInfinityPolynomial A)

theorem trace_transport_frob_basis_affine :
    (A.map (algebraMap R A.CoordinateRing)).Equation (traceFrobX A) (traceFrobY A) := by
  simpa only [pdLocX, pdLocY, Algebra.algebraMap_self_apply] using
    pdLocEquation A A.CoordinateRing

theorem trace_transport_frob_basis_infinity :
    pdInfinityEq (A.map (algebraMap R (pdInfinityRing A))) (traceFrobT A) (traceFrobZ A) = 0 := by
  simpa only [pdInfX, pdInfZ, pdInfinityEq, WeierstrassCurve.Affine.map,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, Algebra.algebraMap_self_apply] using
    pdInfEquation A (pdInfinityRing A)

end
end Q484.Crystal
