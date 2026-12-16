import Mathlib

open CategoryTheory AlgebraicGeometry

namespace Q473Plus.Volume

/-- Relative normalization of the composite from the open cover to the
compact base. Local finite type is the finiteness input from excellence. -/
theorem proper_normalization {U W X S : Scheme} (p : U ⟶ W) (j : W ⟶ X) (g : X ⟶ S)
    [AlgebraicGeometry.IsIntegral U] [IsReduced X] [IrreducibleSpace X]
    [Surjective p] [IsDominant j] [IsProper g]
    [QuasiCompact (p ≫ j)] [QuasiSeparated (p ≫ j)]
    [LocallyOfFiniteType (p ≫ j).fromNormalization] :
    AlgebraicGeometry.IsIntegral X ∧ AlgebraicGeometry.IsIntegral (p ≫ j).normalization ∧
    AlgebraicGeometry.IsFinite (p ≫ j).fromNormalization ∧
    Surjective (p ≫ j).fromNormalization ∧ IsProper ((p ≫ j).fromNormalization ≫ g) := by
  letI : AlgebraicGeometry.IsFinite (p ≫ j).fromNormalization :=
    (AlgebraicGeometry.IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr
      ⟨inferInstance, inferInstance⟩
  letI : IsDominant ((p ≫ j).toNormalization ≫ (p ≫ j).fromNormalization) := by
    rw [Scheme.Hom.toNormalization_fromNormalization]
    infer_instance
  letI : IsDominant (p ≫ j).fromNormalization :=
    IsDominant.of_comp (f := (p ≫ j).toNormalization) (g := (p ≫ j).fromNormalization)
  exact ⟨isIntegral_of_irreducibleSpace_of_isReduced X, inferInstance, inferInstance,
    inferInstance, inferInstance⟩

end Q473Plus.Volume
