import Q484.Crystal.PrimeToPChart

namespace Q484.Crystal
open Polynomial WeierstrassCurve.Affine

variable {L U : Type*} [Field L] [Field U] [Algebra L U]

theorem trace_coordinate_dimension (V : WeierstrassCurve.Affine L) :
    Ring.DimensionLEOne V.CoordinateRing := by
  have : Algebra.IsIntegral L[X] V.CoordinateRing :=
    AdjoinRoot.isIntegral_of_monic monic_polynomial
  exact Ring.DimensionLEOne.of_isIntegral L[X] V.CoordinateRing

theorem trace_dimension (V : WeierstrassCurve.Affine L) (R : Subalgebra L U)
    (u v : U) (hR : R = Algebra.adjoin L ({u,v} : Set U))
    (hu : Transcendental L u)
    (src : v^2 + algebraMap L U V.a₁*u*v + algebraMap L U V.a₃*v =
      u^3 + algebraMap L U V.a₂*u^2 + algebraMap L U V.a₄*u + algebraMap L U V.a₆) :
    Ring.DimensionLEOne R := by
  subst R
  obtain ⟨e,_,_⟩ := primeToPChartEquiv V u v hu src
  have := trace_coordinate_dimension V
  exact Ring.DimensionLEOne.of_ringEquiv e.symm.toRingEquiv

end Q484.Crystal
