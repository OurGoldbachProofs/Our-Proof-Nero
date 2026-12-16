import Q484.Tubes.Atlas

namespace Q484.Tubes
open MeasureTheory

/-- Restrict to finitely many prepared charts using compactness of the
closed fundamental cube, before choosing any grid or scale. -/
theorem finite_boxes {Y X : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [MeasurableSpace X] {μ : Measure Y} {f : Y → ℝ} {K : Set Y}
    (hk : IsCompact K)
    (localBox : ∀ y ∈ K, ∃ b : Box μ X f, y ∈ interior b.domain) :
    ∃ (s : Finset (Box μ X f)), K ⊆ ⋃ b : ↥s, b.val.domain := by
  classical
  have hc : K ⊆ ⋃ b : Box μ X f, interior b.domain :=
    fun y hy => Set.mem_iUnion.mpr (localBox y hy)
  obtain ⟨s, hs⟩ := hk.elim_finite_subcover
    (fun b : Box μ X f => interior b.domain) (fun _ => isOpen_interior) hc
  refine ⟨s, ?_⟩
  intro y hy
  obtain ⟨b, hb, h⟩ := Set.mem_iUnion₂.mp (hs hy)
  exact Set.mem_iUnion.mpr ⟨⟨b,hb⟩, interior_subset h⟩

end Q484.Tubes
