import Q484.TangentBase.Linear
import Q484.Geometry.LieFinite
import Q484.Geometry.Statement

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.TangentBase
namespace Q484.Local

variable {K : Type} [Field K]

theorem lieBaseDimension (L : Type) [Field L] [Algebra K L]
    {A : Over (Spec (.of K))} [LocallyOfFiniteType A.hom] (e : fieldSource K ⟶ A) :
    Module.finrank L (lieSpace (ambientBase A L) (baseOrigin L e)) =
      Module.finrank K (lieSpace A e) := by
  letI := lieSpace_finite A e
  obtain ⟨T, _⟩ := baseTangentEquiv_exists L e
  exact T.finrank_eq.symm.trans Module.finrank_baseChange

theorem lieAlgebraicClosureDimension (A : AbelianVariety K) :
    Module.finrank (AlgebraicClosure K)
      (lieSpace (ambientBase A.variety (AlgebraicClosure K))
        (baseOrigin (AlgebraicClosure K) A.origin)) =
      Module.finrank K (lieSpace A.variety A.origin) :=
  lieBaseDimension (AlgebraicClosure K) A.origin

end Q484.Local
