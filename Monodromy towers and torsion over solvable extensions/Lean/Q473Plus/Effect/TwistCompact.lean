import Q473Plus.Effect.TwistSearch
import Mathlib.Topology.Compactness.Compact
namespace Q473Plus.Effect
open Filter
open scoped Pointwise
variable {K S Ω X : Type} [Field K] [CommRing S] [Algebra K S] [Field Ω] [Algebra K Ω]
    [TopologicalSpace X] [CompactSpace X]

theorem twist_compact (V : Submodule K S) (T : ℕ → Submodule K S)
    (ev : X → S →ₐ[K] Ω) (coordinates : ∀ x, ∃ s ∈ V, ev x s ≠ 0)
    (step : ∀ b, T b * V ≤ T (b+1))
    (opens : ∀ b, ∀ s ∈ T b, IsOpen {x | ev x s ≠ 0})
    (sections : ∀ x, ∃ b, ∃ s ∈ T b, ev x s ≠ 0) :
    ∀ᶠ b in atTop, ∀ x, ∃ s ∈ T b, ev x s ≠ 0 := by
  let U : ℕ → Set X := fun b => ⋃ s ∈ T b, {x | ev x s ≠ 0}
  have ho : ∀ b, IsOpen (U b) := fun b =>
    isOpen_iUnion fun s => isOpen_iUnion fun hs => opens b s hs
  have hc : Set.univ ⊆ ⋃ b, U b := by
    intro x _
    obtain ⟨b,s,hs,hx⟩ := sections x
    exact Set.mem_iUnion.mpr ⟨b,Set.mem_iUnion₂.mpr ⟨s,hs,hx⟩⟩
  obtain ⟨d,hd⟩ := isCompact_univ.elim_finite_subcover U ho hc
  apply twist_generation V T ev coordinates step (fun i : d => i.val)
  intro x
  obtain ⟨b,hb,hx⟩ := Set.mem_iUnion₂.mp (hd (Set.mem_univ x))
  obtain ⟨s,hs,h⟩ := Set.mem_iUnion₂.mp hx
  exact ⟨⟨b,hb⟩,s,hs,h⟩
end Q473Plus.Effect
