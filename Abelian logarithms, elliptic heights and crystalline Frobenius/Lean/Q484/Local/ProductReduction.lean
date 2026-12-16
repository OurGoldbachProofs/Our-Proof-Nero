import Q484.Local.DimensionTransfer
import Q484.Local.BinaryDimension
import Q484.Local.PowerDimension

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped ENat

namespace Q484.Local

theorem dimensions_of_affine {K : Type} [Field K]
    (smoothDim : ∀ A : AbelianVariety K, topologicalKrullDim A.variety.left ≤
      (Module.finrank K (lieSpace A.variety A.origin) : WithBot ℕ∞))
    (aff : ∀ (X Y : Over (Spec (.of K))) [IsAffine X.left] [IsAffine Y.left]
      [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom],
      topologicalKrullDim (X ⨯ Y).left ≤ topologicalKrullDim X.left + topologicalKrullDim Y.left) :
    divisorDimensions K := by
  apply divisorDimensions_of_product smoothDim
  apply productDimension_of_binary
  apply binaryDimension
  intro X Y _ _ _ _ a b hx hy
  rw [Nat.cast_add]
  exact (aff X Y).trans (add_le_add hx hy)

end Q484.Local
