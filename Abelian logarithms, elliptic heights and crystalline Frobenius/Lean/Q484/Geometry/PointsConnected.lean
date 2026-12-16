import Q484.Geometry.Milne
import Q484.Geometry.ClosedPoint

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry

/-- A subspace containing the closed points of a connected Jacobson space
is connected. The inducing map need not be injective. -/
theorem connected_of_inducing_closedPoints {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [ConnectedSpace Y] [JacobsonSpace Y]
    {f : X → Y} (hf : Topology.IsInducing f) (h : closedPoints Y ⊆ Set.range f) :
    ConnectedSpace X := by
  apply connectedSpace_iff_univ.mpr
  refine ⟨?_, isPreconnected_closed_iff.mpr ?_⟩
  · obtain ⟨y, _, hy⟩ := nonempty_inter_closedPoints
      (Set.univ_nonempty : (Set.univ : Set Y).Nonempty) isClosed_univ.isLocallyClosed
    obtain ⟨x, _⟩ := h hy
    exact ⟨x, trivial⟩
  intro u v hu hv hcover hx hy
  obtain ⟨U, hU, rfl⟩ := hf.isClosed_iff.mp hu
  obtain ⟨V, hV, rfl⟩ := hf.isClosed_iff.mp hv
  obtain ⟨x, _, hx⟩ := hx
  obtain ⟨y, _, hy⟩ := hy
  have hUV : Set.univ ⊆ U ∪ V := by
    rw [← closure_closedPoints]
    apply (hU.union hV).closure_subset_iff.mpr
    intro z hz
    obtain ⟨w, rfl⟩ := h hz
    exact hcover (Set.mem_univ w)
  obtain ⟨z, _, hz⟩ := isPreconnected_closed_iff.mp isPreconnected_univ U V hU hV hUV
    ⟨f x, trivial, hx⟩ ⟨f y, trivial, hy⟩
  obtain ⟨w, hw, hw'⟩ := nonempty_inter_closedPoints
    (show (U ∩ V).Nonempty from ⟨z, hz⟩) (hU.inter hV).isLocallyClosed
  obtain ⟨a, rfl⟩ := h hw'
  exact ⟨a, trivial, hw⟩

theorem AbelianVariety.points_connected {K : Type} [Field K] [IsAlgClosed K]
    (A : AbelianVariety K) : @ConnectedSpace A.points (schemePointZariski A.variety) := by
  let : TopologicalSpace A.points := schemePointZariski A.variety
  have := A.connected_base
  have : JacobsonSpace ↥A.variety.left := LocallyOfFiniteType.jacobsonSpace A.variety.hom
  apply connected_of_inducing_closedPoints
    (f := fun x : A.points => pointSupport A.variety x.toMul) ⟨rfl⟩
  intro z hz
  obtain ⟨x, hx⟩ := exists_point_of_closed A.variety z hz
  exact ⟨Additive.ofMul x, hx⟩

end Q484.Geometry
