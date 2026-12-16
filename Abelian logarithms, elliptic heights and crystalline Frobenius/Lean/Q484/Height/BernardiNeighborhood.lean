import Q484.Height.BernardiShrink

namespace Q484.Height
open Filter Topology

variable {G E : Type*} [AddCommGroup G] [AddCommGroup E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

theorem bernardi_neighborhood (f : G →+ E) {P : G → Prop}
    (near : ∀ᶠ A in comap f (𝓝 0), P A) :
    ∃ U : AddSubgroup E, IsOpen (U : Set E) ∧ ∀ A, f A ∈ U → P A := by
  obtain ⟨V,hV,h⟩ := near
  obtain ⟨U,hop,sub⟩ := bernardi_shrink hV
  exact ⟨U,hop,fun A hA => h (show A ∈ f ⁻¹' V from sub hA)⟩

theorem bernardi_neighborhood_small {K : Type*} [TopologicalSpace K] [Zero K]
    (f : G →+ E) (z : G → K) {P : G → Prop}
    (hz : Tendsto z (comap f (𝓝 0)) (𝓝 0))
    (near : ∀ᶠ A in comap f (𝓝 0), A ≠ 0 → P A) :
    ∀ V ∈ 𝓝 (0 : K), ∃ U : AddSubgroup E, IsOpen (U : Set E) ∧
      ∀ A, f A ∈ U → A ≠ 0 → z A ∈ V ∧ P A := by
  intro V hV
  apply bernardi_neighborhood
  filter_upwards [near, hz hV] with A hA h
  exact fun hn => ⟨h,hA hn⟩

end Q484.Height
