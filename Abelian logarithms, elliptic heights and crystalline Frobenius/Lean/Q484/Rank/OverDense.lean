import Q484.Geometry.ClosedDense
import Q484.Geometry.Abelian

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false in
theorem over_dense (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (X : Over (Spec (.of ℚ))) [LocallyOfFiniteType X.hom] :
    Dense (Set.range (fun x : Over.mk (fieldSpecMap ℚ K) ⟶ X =>
      x.left (⊥ : PrimeSpectrum K))) := by
  let π := pullback.fst X.hom (fieldSpecMap ℚ K)
  let B := Over.mk (pullback.snd X.hom (fieldSpecMap ℚ K))
  have : LocallyOfFiniteType B.hom := by
    change LocallyOfFiniteType (pullback.snd X.hom (fieldSpecMap ℚ K))
    infer_instance
  have : Surjective (fieldSpecMap ℚ K) := by
    constructor
    intro z
    exact ⟨(⊥ : PrimeSpectrum K), Subsingleton.elim (α := PrimeSpectrum ℚ) _ _⟩
  have hπ : Function.Surjective π := (pullback.fst X.hom (fieldSpecMap ℚ K)).surjective
  intro z
  obtain ⟨w, rfl⟩ := hπ z
  apply closure_mono _ (image_closure_subset_closure_image π.continuous
    (Set.mem_image_of_mem π (dense_closedPoints_over_field B w)))
  rintro _ ⟨y, hy, rfl⟩
  change IsClosed {y} at hy
  let q := pointOfClosedPoint (pullback.snd X.hom (fieldSpecMap ℚ K)) y hy
  have hc : (q ≫ π) ≫ X.hom = fieldSpecMap ℚ K := by
    unfold π q
    rw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp,
      Category.id_comp]
  refine ⟨Over.homMk (q ≫ π) hc, ?_⟩
  exact congrArg π (pointOfClosedPoint_apply (pullback.snd X.hom (fieldSpecMap ℚ K)) y hy
    (⊥ : PrimeSpectrum K))

end Q484.Rank
