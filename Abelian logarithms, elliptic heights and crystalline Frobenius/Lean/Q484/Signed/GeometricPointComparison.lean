import Q484.Signed.WeierstrassDivision

namespace Q484.Signed
open Q484.Geometry WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj

abbrev geometricPointComparison [DecidableEq (AlgebraicClosure ℚ)]
    (A : AbelianVariety ℚ) (E : WeierstrassCurve.Affine ℚ) :=
  A.pointsOver (AlgebraicClosure ℚ) ≃+ Point (E.baseChange (AlgebraicClosure ℚ))

end Q484.Signed
