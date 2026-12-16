import Q473Plus.Volume.ProperNormalization

open CategoryTheory AlgebraicGeometry

namespace Q473Plus.Volume

/-- Stacks 0BXS over a field, restricted to quasi-separated maps so that
the Mathlib relative normalization is defined. -/
def NormalizationFiniteness (K : Type) [Field K] : Prop :=
  ∀ {U X : Scheme.{0}} (f : U ⟶ X) (g : X ⟶ Spec (.of K))
    [QuasiCompact f] [QuasiSeparated f] [IsReduced U]
    [LocallyOfFiniteType g] [LocallyOfFiniteType (f ≫ g)],
    AlgebraicGeometry.IsFinite f.fromNormalization

theorem normalized_open_cover {K : Type} [Field K] (finite : NormalizationFiniteness K)
    {U W X : Scheme.{0}} (p : U ⟶ W) (j : W ⟶ X) (g : X ⟶ Spec (.of K))
    [AlgebraicGeometry.IsIntegral U] [IsReduced X] [IrreducibleSpace X]
    [AlgebraicGeometry.IsFinite p] [Surjective p] [IsOpenImmersion j]
    [IsDominant j] [QuasiCompact j] [IsProper g] :
    AlgebraicGeometry.IsIntegral X ∧ AlgebraicGeometry.IsIntegral (p ≫ j).normalization ∧
    AlgebraicGeometry.IsFinite (p ≫ j).fromNormalization ∧
    Surjective (p ≫ j).fromNormalization ∧ IsProper ((p ≫ j).fromNormalization ≫ g) := by
  have : AlgebraicGeometry.IsFinite (p ≫ j).fromNormalization := finite (p ≫ j) g
  exact proper_normalization p j g

end Q473Plus.Volume
