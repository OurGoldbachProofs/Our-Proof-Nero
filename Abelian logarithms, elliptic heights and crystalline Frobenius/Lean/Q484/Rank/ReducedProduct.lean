import Q484.Rank.ReducedProductCore
import Q484.Rank.ReducedExtension

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory

theorem reduced_product {K : Type} [Field K] [IsAlgClosed K]
    (X : Over (Spec (.of K))) [AlgebraicGeometry.IsReduced X.left]
    [LocallyOfFiniteType X.hom] : AlgebraicGeometry.IsReduced (X ⊗ X).left :=
  reduced_product_of_extension (fun L R _ _ _ _ _ _ => reduced_extension K L R) X

end Q484.Rank
