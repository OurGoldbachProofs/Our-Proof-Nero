import Q484.Rank.BaseDense

namespace Q484.Rank
open CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

/-- A closed cover of the dense range covers the ambient space.
Jacobsonness places a closed point in the intersection of the two pieces. -/
theorem connected_of_closedPoints_range {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [ConnectedSpace Y] [JacobsonSpace Y] [Nonempty X]
    (f : X → Y) (hi : Topology.IsInducing f) (hd : DenseRange f)
    (hc : ∀ y : Y, IsClosed {y} → y ∈ Set.range f) : ConnectedSpace X := by
  have hp : PreconnectedSpace X := by
    apply preconnectedSpace_iff_univ.mpr
    rw [← hi.isPreconnected_image, Set.image_univ]
    apply isPreconnected_closed_iff.mpr
    rintro U V hU hV hcover ⟨x, _, hx⟩ ⟨y, _, hy⟩
    have hfull : Set.univ ⊆ U ∪ V := fun z _ =>
      closure_minimal hcover (hU.union hV) (hd z)
    obtain ⟨z, _, hz⟩ := isPreconnected_closed_iff.mp
      (isPreconnected_univ (α := Y)) U V hU hV hfull
      ⟨x, Set.mem_univ _, hx⟩ ⟨y, Set.mem_univ _, hy⟩
    obtain ⟨w, hw, hwc⟩ := nonempty_inter_closedPoints
      (show (U ∩ V).Nonempty from ⟨z, hz⟩) (hU.inter hV).isLocallyClosed
    exact ⟨w, hc w hwc, hw⟩
  exact ConnectedSpace.mk (toPreconnectedSpace := hp) inferInstance

set_option backward.isDefEq.respectTransparency false in
theorem ganzConnected (P : AbelianVariety ℚ) :
    letI := baseTopology P (AlgebraicClosure ℚ)
    ConnectedSpace (P.pointsOver (AlgebraicClosure ℚ)) := by
  letI := baseTopology P (AlgebraicClosure ℚ)
  have := P.connected
  have := LocallyOfFiniteType.jacobsonSpace
    (pullback.snd P.variety.hom (fieldSpecMap ℚ (AlgebraicClosure ℚ)))
  exact connected_of_closedPoints_range (baseSupport P (AlgebraicClosure ℚ))
    ⟨rfl⟩ (baseSupport_dense P _) (baseSupport_of_closed P _)

end Q484.Rank
