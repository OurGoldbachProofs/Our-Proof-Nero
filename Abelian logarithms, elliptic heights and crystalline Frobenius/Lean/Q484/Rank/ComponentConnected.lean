import Q484.Geometry.OrbitDense
import Q484.Geometry.AbelianTopology

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [IsAlgClosed K]

theorem geometric_connected_of_connected (X : Over (Spec (.of K)))
    (hc : ConnectedSpace ↥X.left) :
    ConnectedSpace ↥(pullback X.hom (fieldSpecMap K (AlgebraicClosure K)) : Scheme) := by
  let e := RingEquiv.ofBijective (algebraMap K (AlgebraicClosure K))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  letI : IsIso (fieldSpecMap K (AlgebraicClosure K)) := by
    change IsIso (Scheme.Spec.mapIso e.toCommRingCatIso.op).hom
    infer_instance
  rw [(pullback.fst X.hom (fieldSpecMap K (AlgebraicClosure K))).homeomorph.connectedSpace_iff]
  exact hc

theorem component_geometrically_connected (A : AbelianVariety K)
    {X : Over (Spec (.of K))} [LocallyOfFiniteType X.hom]
    (i : X ⟶ A.variety) [IsClosedImmersion i.left]
    (H : AddSubgroup A.points) (hH : IsConnected (H : Set A.points))
    (hr : ∀ x : A.points, x ∈ H ↔ ∃ y : fieldSource K ⟶ X, y ≫ i = x.toMul) :
    ConnectedSpace ↥(pullback X.hom (fieldSpecMap K (AlgebraicClosure K)) : Scheme) := by
  let t : A.points → A.variety.left := fun x => pointSupport A.variety x.toMul
  have ht : Topology.IsInducing t := ⟨rfl⟩
  have he : i.left '' (Set.range (pointSupport X)) = t '' (H : Set A.points) := by
    ext a
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨Additive.ofMul (y ≫ i), (hr _).mpr ⟨y, rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy⟩ := (hr x).mp hx
      exact ⟨_, ⟨y, rfl⟩, congrArg (pointSupport A.variety) hy⟩
  have hc : _root_.IsConnected (Set.range (pointSupport X)) := by
    refine ⟨⟨_, ⟨(hr 0 |>.mp H.zero_mem).choose, rfl⟩⟩, ?_⟩
    apply (Scheme.Hom.isClosedEmbedding i.left).isInducing.isPreconnected_image.mp
    rw [he]
    exact (hH.image t ht.continuous.continuousOn).isPreconnected
  apply geometric_connected_of_connected X
  rw [connectedSpace_iff_univ, ← (denseRange_pointSupport X).closure_range]
  exact hc.closure

end Q484.Rank
