import Q484.Rank.ComponentVariety

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski

theorem component_variety_dense_of_multiple {K : Type} [Field K] (A B : AbelianVariety K)
    (f : B.variety ⟶ A.variety) [IsMonHom f] [IsClosedImmersion f.left] (x : A.points)
    (hr : (B.trivialExtension.pointMap A.trivialExtension f).range =
      componentIn (pointClosure (AddSubgroup.zmultiples x)
        (pointTranslation_continuous A.variety) (pointNegation_continuous A.variety))
        (pointTranslation_continuous A.variety) (pointNegation_continuous A.variety))
    (a : ℕ) (ha : 0 < a) (y : B.points)
    (hy : B.trivialExtension.pointMap A.trivialExtension f y = a • x) :
    B.cyclicDense y := by
  let i : B.points →+ A.points := B.trivialExtension.pointMap A.trivialExtension f
  have hi : Function.Injective i := by
    intro u v h
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    apply (cancel_mono f.left).mp
    exact congrArg (fun z : A.points => z.toMul.left) h
  have hclosed : IsClosed (Set.range i) := by
    change IsClosed (i.range : Set A.points)
    change i.range = _ at hr
    rw [hr]
    exact (closed_connected_component (AddSubgroup.zmultiples x)
      (pointTranslation_continuous A.variety) (pointNegation_continuous A.variety)).1
  have hind : Topology.IsInducing i := by
    let s : B.points → B.variety.left := fun y => pointSupport B.variety y.toMul
    let t : A.points → A.variety.left := fun y => pointSupport A.variety y.toMul
    have hs : Topology.IsInducing s := ⟨rfl⟩
    have h := (Scheme.Hom.isClosedEmbedding f.left).isInducing.comp hs
    constructor
    change _ = TopologicalSpace.induced i (TopologicalSpace.induced t _)
    rw [induced_compose]
    exact h.eq_induced
  have he : Topology.IsClosedEmbedding i := ⟨⟨hind, hi⟩, hclosed⟩
  change i y = a • x at hy
  have hsub : (AddSubgroup.zmultiples (a • x) : Set A.points) ⊆
      i '' closure (AddSubgroup.zmultiples y : Set B.points) := by
    intro w hw
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hw
    exact ⟨n • y, subset_closure (AddSubgroup.mem_zmultiples_iff.mpr ⟨n, rfl⟩),
      by rw [map_zsmul, hy]⟩
  intro b
  have hb : i b ∈ i.range := ⟨b, rfl⟩
  change i.range = _ at hr
  rw [hr] at hb
  obtain ⟨c, hmem, heq⟩ := closure_minimal hsub (he.isClosedMap _ isClosed_closure)
    (component_subset_multiple (pointTranslation_continuous A.variety)
      (pointNegation_continuous A.variety) x ha hb)
  exact hi heq ▸ hmem

end Q484.Rank
