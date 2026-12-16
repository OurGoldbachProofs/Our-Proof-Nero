import Mathlib

open Filter Set Topology

namespace Q473Plus.Cad

theorem parameter_open {E G : Type*} [TopologicalSpace E] [TopologicalSpace G]
    (x : E) (y : G) (φ : E → G) (ψ : G → E)
    (ht : Tendsto φ (𝓝 x) (𝓝 y))
    (hl : ∀ᶠ t in 𝓝 x, ψ (φ t) = t)
    (hr : ∀ᶠ g in 𝓝 y, φ (ψ g) = g ∧ ContinuousAt ψ g) :
    ∃ V ∈ 𝓝 x, ∀ W ⊆ V, IsOpen W → IsOpen (φ '' W) := by
  obtain ⟨U, hu, ho, hy⟩ := mem_nhds_iff.mp hr
  refine ⟨{t | ψ (φ t) = t} ∩ φ ⁻¹' U, inter_mem hl (ht (ho.mem_nhds hy)), ?_⟩
  intro W hW hw
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨t, ht', rfl⟩
  have hm : φ t ∈ U := (hW ht').2
  have hn : ψ (φ t) ∈ W := (show ψ (φ t) = t from (hW ht').1).symm ▸ ht'
  filter_upwards [ho.mem_nhds hm, (hu hm).2.preimage_mem_nhds (hw.mem_nhds hn)] with g hg hh
  exact ⟨ψ g, hh, (hu hg).1⟩

end Q473Plus.Cad
