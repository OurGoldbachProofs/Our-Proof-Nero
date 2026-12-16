import Q484.Local.OpenDimension
import Q484.Local.EmbeddingDimension
import Q484.Local.ProductCover
import Q484.Local.AllAffineOpens

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped ENat

namespace Q484.Local

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem binaryDimension {K : Type} [Field K]
    (aff : ∀ (X Y : Over (Spec (.of K))) [IsAffine X.left] [IsAffine Y.left]
      [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
      (a b : ℕ), topologicalKrullDim X.left ≤ (a : WithBot ℕ∞) →
        topologicalKrullDim Y.left ≤ (b : WithBot ℕ∞) →
        topologicalKrullDim (X ⨯ Y).left ≤ ((a+b : ℕ) : WithBot ℕ∞))
    (X Y : Over (Spec (.of K))) [IsProper X.hom] [IsProper Y.hom]
    (a b : ℕ) (hx : topologicalKrullDim X.left ≤ (a : WithBot ℕ∞))
    (hy : topologicalKrullDim Y.left ≤ (b : WithBot ℕ∞)) :
    topologicalKrullDim (X ⨯ Y).left ≤ ((a+b : ℕ) : WithBot ℕ∞) := by
  rw [homeomorphDimension (Over.prodLeftIsoPullback X Y).hom.homeomorph]
  let U := fun p : X.left.affineOpens × Y.left.affineOpens =>
    productOpen X.hom Y.hom p.1.val p.2.val
  apply openDimension U
  · intro x
    obtain ⟨i,j,h⟩ := productOpen_cover X.hom Y.hom
      (fun i : X.left.affineOpens => i.val) (fun j : Y.left.affineOpens => j.val)
      (allAffineCover X.left) (allAffineCover Y.left) x
    exact ⟨(i,j),h⟩
  rintro ⟨i,j⟩
  let P := Over.mk (i.val.ι ≫ X.hom)
  let Q := Over.mk (j.val.ι ≫ Y.hom)
  have : IsAffine P.left := i.property
  have : IsAffine Q.left := j.property
  have : LocallyOfFiniteType P.hom := by change LocallyOfFiniteType (i.val.ι ≫ X.hom); infer_instance
  have : LocallyOfFiniteType Q.hom := by change LocallyOfFiniteType (j.val.ι ≫ Y.hom); infer_instance
  have e := (Over.prodLeftIsoPullback P Q) ≪≫ productOpenIso X.hom Y.hom i.val j.val
  have h := aff P Q a b ((topologicalKrullDim_subspace_le X.left i.val).trans hx)
    ((topologicalKrullDim_subspace_le Y.left j.val).trans hy)
  exact (homeomorphDimension e.hom.homeomorph).ge.trans h

end Q484.Local
