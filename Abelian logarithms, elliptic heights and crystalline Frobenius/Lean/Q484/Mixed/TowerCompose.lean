import Q484.Readout.Tower

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Mixed
open Q484.Geometry Q484.Readout

theorem towerPoints_mono {K L : Type} [Field K] [Field L] [Algebra K L]
    {F M : IntermediateField K L} (hFM : F ≤ M)
    (X : Over (Spec (.of K))) [GrpObj X]
    {y : schemePoints X (Over.mk (fieldSpecMap K L))}
    (hy : ∃ x, towerPoints K F L X x = y) :
    ∃ x, towerPoints K M L X x = y := by
  obtain ⟨x, rfl⟩ := hy
  let j := CommRingCat.ofHom (IntermediateField.inclusion hFM).toRingHom
  let u : Over.mk (fieldSpecMap K M) ⟶ Over.mk (fieldSpecMap K F) :=
    Over.homMk (Spec.map j) (by
      change Spec.map j ≫ Spec.map (CommRingCat.ofHom (algebraMap K F)) =
        Spec.map (CommRingCat.ofHom (algebraMap K M))
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      ext k
      rfl)
  have hu : towerArrow K M L ≫ u = towerArrow K F L := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (algebraMap M L)) ≫ Spec.map j =
      Spec.map (CommRingCat.ofHom (algebraMap F L))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext t
    rfl
  refine ⟨restrictPoints X u x, ?_⟩
  change Additive.ofMul (towerArrow K M L ≫ u ≫ x.toMul) =
    Additive.ofMul (towerArrow K F L ≫ x.toMul)
  rw [← Category.assoc, hu]

end Q484.Mixed
