import Q484.Projection.TorsorSection

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.AddSection

open Q484.Geometry

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    {U : Over (Spec (.of K))} [IsAffine U.left] (f : U ⟶ A.variety)

theorem chartSection : ∃ s : U ⟶ E.total, s ≫ E.projection = f :=
  Q484.Projection.affineLift E f

/-- Translate an affine lift by its value at the marked point. The
translation lies in the kernel, so the projection is unchanged. -/
theorem pointedChartSection (u : fieldSource K ⟶ U) (hu : u ≫ f = 1) :
    ∃ s : U ⟶ E.total, s ≫ E.projection = f ∧ u ≫ s = 1 := by
  obtain ⟨s, hs⟩ := chartSection E f
  let p : U ⟶ fieldSource K := Over.homMk U.hom (Category.comp_id _)
  have hp : u ≫ p = 𝟙 (fieldSource K) := by
    apply Over.OverMorphism.ext
    exact Over.w u
  let c := p ≫ u ≫ s
  have hc : c ≫ E.projection = 1 := by
    rw [show c = p ≫ u ≫ s from rfl, Category.assoc, Category.assoc, hs, hu,
      MonObj.comp_one]
  have huc : u ≫ c = u ≫ s := by
    rw [show c = p ≫ u ≫ s from rfl, ← Category.assoc, hp, Category.id_comp]
  refine ⟨s / c, ?_, ?_⟩
  · have h := map_sub (E.project U) (Additive.ofMul s) (Additive.ofMul c)
    change Additive.ofMul ((s / c) ≫ E.projection) =
      Additive.ofMul (s ≫ E.projection) - Additive.ofMul (c ≫ E.projection) at h
    rw [hs, hc, show Additive.ofMul (1 : U ⟶ A.variety) = 0 from rfl, sub_zero] at h
    exact congrArg Additive.toMul h
  · have h := map_sub (restrictPoints E.total u) (Additive.ofMul s) (Additive.ofMul c)
    change Additive.ofMul (u ≫ (s / c)) =
      Additive.ofMul (u ≫ s) - Additive.ofMul (u ≫ c) at h
    rw [huc, sub_self] at h
    exact congrArg Additive.toMul h

end Q484.AddSection
