import Q484.Geometry.BasePoints
import Q484.Geometry.Universal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry

namespace Q484.Local

variable {K : Type} [Field K] (A : Over (Spec (.of K)))
    (L : Type) [Field L] [Algebra K L]

theorem ambientBaseFinite [LocallyOfFiniteType A.hom] :
    LocallyOfFiniteType (ambientBase A L).hom := by
  change LocallyOfFiniteType (pullback.snd A.hom (fieldSpecMap K L))
  infer_instance

theorem ambientBaseSeparated [IsSeparated A.hom] :
    IsSeparated (ambientBase A L).hom := by
  change IsSeparated (pullback.snd A.hom (fieldSpecMap K L))
  infer_instance

/-- The two hypotheses for the flow on the vector extension already
belong to its structure over K. -/
theorem ambientTotalProperties {B : AbelianVariety K} (E : VectorExtension B) :
    LocallyOfFiniteType (ambientBase E.total L).hom ∧
      IsSeparated (ambientBase E.total L).hom :=
  ⟨ambientBaseFinite E.total L, ambientBaseSeparated E.total L⟩

end Q484.Local
