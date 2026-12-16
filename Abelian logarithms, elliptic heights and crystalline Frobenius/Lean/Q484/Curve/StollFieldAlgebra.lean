import Q484.Curve.StollChart

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry TopologicalSpace
attribute [local instance] Lie.localAlgebra
variable {k : Type} [Field k] (C : Over (Spec (.of k))) [IsIntegral C.left]

noncomputable def stollFieldAlgebra : Algebra k C.left.functionField :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ C.hom.appTop ≫
    C.left.presheaf.germ ⊤ (genericPoint C.left) trivial).hom.toAlgebra

theorem stollFieldTower (x : fieldSource k ⟶ C) :
    letI := stollFieldAlgebra C
    IsScalarTower k (stollStalk C x) C.left.functionField := by
  letI := stollFieldAlgebra C
  apply IsScalarTower.of_algebraMap_eq
  intro c
  exact (C.left.algebraMap_germ_eq_germToFunctionField
    (show pointSupport C x ∈ (⊤ : C.left.Opens) from trivial)
    (C.hom.appTop ((Scheme.ΓSpecIso (.of k)).inv c))).symm

end Q484.Curve
