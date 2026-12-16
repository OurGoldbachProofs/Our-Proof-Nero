import Q484.Geometry.ProperLift
import Q484.Geometry.UltraEval
import Q484.Geometry.UltraLimit
import Q484.Geometry.AffineEval

open CategoryTheory AlgebraicGeometry

namespace Q484.Geometry

attribute [local instance] sectionAlgebra

/-- A family of evaluations on an affine open extends over the bounded
germs by properness. Its specialization is a point over the given base. -/
theorem ultraLift {K L I : Type} [Field K] [NontriviallyNormedField L]
    [ProperSpace L] [Algebra K L] {A : Over (Spec (.of K))} [IsProper A.hom]
    (U : A.left.Opens) (hU : IsAffineOpen U) (u : Ultrafilter I)
    (ev : I → Γ(A.left, U) →ₐ[K] L) :
    ∃ y : Spec (.of (boundedRing u L)) ⟶ A.left,
      Spec.map (CommRingCat.ofHom (algebraMap (boundedRing u L) (UltraField u L))) ≫ y =
        Spec.map (CommRingCat.ofHom (ultraEval u ev)) ≫ hU.fromSpec ∧
      (Spec.map (CommRingCat.ofHom (limitHom u L)) ≫ y) ≫ A.hom = fieldSpecMap K L := by
  let b := (constantHom u L).comp (algebraMap K L)
  obtain ⟨y, hy, hb⟩ := properLift A (boundedRing u L) b
    (Spec.map (CommRingCat.ofHom (ultraEval u ev)) ≫ hU.fromSpec) (by
      rw [Category.assoc, sectionAlgebra_fromSpec (A := A) U hU, ultraEval_spec,
        ← Spec.map_comp]
      apply congrArg Spec.map
      ext k
      rfl)
  refine ⟨y, hy, ?_⟩
  rw [Category.assoc, hb, ← Spec.map_comp]
  unfold fieldSpecMap
  apply congrArg Spec.map
  ext k
  exact limitHom_constantHom u L (algebraMap K L k)

end Q484.Geometry
