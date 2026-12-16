import Q473Plus.Volume.ProperNormalization

open CategoryTheory AlgebraicGeometry

namespace Q473Plus.Volume

set_option backward.isDefEq.respectTransparency false in
theorem normalization_charts {U W X S : Scheme} (p : U ⟶ W) (j : W ⟶ X) (g : X ⟶ S)
    [AlgebraicGeometry.IsIntegral U] [IsReduced X] [IrreducibleSpace X]
    [Surjective p] [IsDominant j] [IsProper g]
    [QuasiCompact (p ≫ j)] [QuasiSeparated (p ≫ j)]
    [LocallyOfFiniteType (p ≫ j).fromNormalization]
    {A : X.Opens} (hA : IsAffineOpen A) :
    IsAffineOpen ((p ≫ j).fromNormalization ⁻¹ᵁ A) ∧
    ((p ≫ j).fromNormalization.app A).hom.Finite ∧
    (p ≫ j).fromNormalization.app A ≫ ((p ≫ j).normalizationObjIso hA).hom =
      CommRingCat.ofHom (algebraMap _ _) := by
  have : AlgebraicGeometry.IsFinite (p ≫ j).fromNormalization :=
    (proper_normalization p j g).2.2.1
  refine ⟨hA.preimage _, (p ≫ j).fromNormalization.finite_app A hA, ?_⟩
  rw [Scheme.Hom.fromNormalization_app _ hA, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

end Q473Plus.Volume
