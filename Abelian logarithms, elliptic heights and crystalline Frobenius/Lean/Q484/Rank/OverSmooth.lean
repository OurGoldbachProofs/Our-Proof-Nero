import Mathlib

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry CategoryTheory.MonoidalCategory

theorem over_smooth (X Y : Over (Spec (.of ℚ))) [Smooth X.hom] [Smooth Y.hom] :
    Smooth (X ⊗ Y).hom := by
  let i : X ⊗ Y ≅ Limits.prod X Y := (CartesianMonoidalCategory.tensorProductIsBinaryProduct X Y).conePointUniqueUpToIso (Limits.limit.isLimit _)
  have e : (Limits.prod X Y).hom = (Over.prodLeftIsoPullback X Y).hom ≫
      Limits.pullback.fst X.hom Y.hom ≫ X.hom := by
    rw [← Category.assoc, Over.prodLeftIsoPullback_hom_fst, Over.w]
  rw [← Over.w i.hom, e]
  infer_instance

end Q484.Rank

