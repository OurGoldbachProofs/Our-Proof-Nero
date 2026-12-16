import Q484.Curve.JacobianHigh
import Q484.Curve.QuotientKernel
import Q484.Curve.StollSchemeGGK

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Spread Q484.Rank Module MvPolynomial
open scoped CategoryTheory.MonObj

theorem highQuotientZero {k : Type} [Field k] (H A Y : AbelianVariety k)
    (i : H.variety ⟶ A.variety) [IsMonHom i]
    (π : A.variety ⟶ Y.variety) [IsMonHom π]
    (pb : IsPullback i.left H.variety.hom π.left Y.origin.left)
    (v : lieSpace H.variety H.origin) :
    factorDifferential Y A π (factorDifferential A H i v) = 0 := by
  apply tangentPoint_injective
  have hi : tangentPoint (factorDifferential A H i v) = tangentPoint v ≫ i.left :=
    (TraceTangent.projected_exists A.variety H.variety A.origin H.origin i
      (MonObj.one_comp (X := fieldSource k) i) v).choose_spec
  have hp : tangentPoint (factorDifferential Y A π (factorDifferential A H i v)) =
      tangentPoint (factorDifferential A H i v) ≫ π.left :=
    (TraceTangent.projected_exists Y.variety A.variety Y.origin A.origin π
      (MonObj.one_comp (X := fieldSource k) π) _).choose_spec
  rw [hp,hi,Category.assoc,pb.w,← Category.assoc,tangentPoint_base,tangentPoint_zero_vector]

end Q484.Curve
