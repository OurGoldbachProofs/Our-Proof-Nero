import Q484.Geometry.AffineEval

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.Projection

/-- On an affine open, the given structural map determines the scalar action. -/
theorem eq_sectionAlgebra {F : Type} [Field F] (X : Over (Spec (.of F)))
    (V : X.left.Opens) (hV : IsAffineOpen V) [alg : Algebra F Γ(X.left, V)]
    (hbase : hV.isoSpec.inv ≫ V.ι ≫ X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap F Γ(X.left, V)))) :
    alg = sectionAlgebra (A := X) V := by
  have h := sectionAlgebra_fromSpec (A := X) V hV
  rw [IsAffineOpen.fromSpec, Category.assoc] at h
  have he := Spec.map_injective (hbase.symm.trans h)
  apply Algebra.algebra_ext
  intro a
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) a

end Q484.Projection
