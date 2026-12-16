import Q484.Rank.ComponentDense
import Q484.Rank.PowerProjection
import Q484.Geometry.LogNatural
import Q484.Geometry.Trivial
import Q484.Geometry.AbelianTopology

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski

theorem component_variety_dense {K : Type} [Field K] (A B : AbelianVariety K)
    (f : B.variety ⟶ A.variety) [IsMonHom f] [IsClosedImmersion f.left] (x : A.points)
    (hr : (B.trivialExtension.pointMap A.trivialExtension f).range =
      componentIn (pointClosure (AddSubgroup.zmultiples x)
        (pointTranslation_continuous A.variety) (pointNegation_continuous A.variety))
        (pointTranslation_continuous A.variety) (pointNegation_continuous A.variety)) :
    ∃ (a : ℕ) (y : B.points), 0 < a ∧
      B.trivialExtension.pointMap A.trivialExtension f y = a • x ∧ B.cyclicDense y := by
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
  have := A.noetherian_points
  exact component_dense_multiple (pointTranslation_continuous A.variety)
    (pointNegation_continuous A.variety) x i hi he.isClosedMap hr

end Q484.Rank
