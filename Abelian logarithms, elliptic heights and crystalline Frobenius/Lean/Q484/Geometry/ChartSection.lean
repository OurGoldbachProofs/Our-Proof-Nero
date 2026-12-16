import Mathlib

namespace Q484.Geometry
open Filter Topology

variable {H G X Y : Type*} [AddCommGroup H] [AddCommGroup G]
  [Zero X] [Zero Y] [TopologicalSpace H] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace Y]

/-- A right inverse on the coordinates lifts to a local section through zero. -/
theorem chart_local_section_of_rightInverse (π : H →+ G) (f : H → X) (g : G → Y)
    (s : X → H) (L : X → Y) (i : Y → X) (hπ : Continuous π)
    (hg : ContinuousAt g 0) (hg0 : g 0 = 0)
    (hs : ContinuousAt s 0) (hs0 : s 0 = 0)
    (hfs : ∀ᶠ z in 𝓝 0, f (s z) = z)
    (hinj : ∃ U ∈ 𝓝 (0 : G), Set.InjOn g U)
    (hi : ContinuousAt i 0) (hi0 : i 0 = 0) (hLi : Function.RightInverse i L)
    (hcompat : ∀ᶠ x in 𝓝 0, L (f x) = g (π x)) :
    ∃ σ : G → H, ContinuousAt σ 0 ∧ σ 0 = 0 ∧ ∀ᶠ y in 𝓝 0, π (σ y) = y := by
  let σ := fun y => s (i (g y))
  have hσ0 : σ 0 = 0 := by simp only [σ, hg0, hi0, hs0]
  have tg : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [hg0] using hg.tendsto
  have ti : Tendsto i (𝓝 0) (𝓝 0) := by simpa only [hi0] using hi.tendsto
  have ts : Tendsto s (𝓝 0) (𝓝 0) := by simpa only [hs0] using hs.tendsto
  have tσ : Tendsto σ (𝓝 0) (𝓝 0) := ts.comp (ti.comp tg)
  have tπ : Tendsto π (𝓝 0) (𝓝 0) := by simpa only [map_zero] using hπ.tendsto 0
  refine ⟨σ, ?_, hσ0, ?_⟩
  · exact show Tendsto σ (𝓝 0) (𝓝 (σ 0)) from hσ0.symm ▸ tσ
  · obtain ⟨U, hU, hu⟩ := hinj
    filter_upwards [hU, (tπ.comp tσ) hU, tσ.eventually hcompat,
      (ti.comp tg).eventually hfs] with y hy hpy he hz
    apply hu hpy hy
    exact he.symm.trans ((congrArg L hz).trans (hLi (g y)))

theorem chart_local_section (π : H →+ G) (f : H → X) (g : G → Y)
    (s : X → H) (L : X → Y) (i : Y → X) (hπ : Continuous π)
    (_hf : ContinuousAt f 0) (_hf0 : f 0 = 0)
    (hg : ContinuousAt g 0) (hg0 : g 0 = 0)
    (hs : ContinuousAt s 0) (hs0 : s 0 = 0)
    (hfs : ∀ᶠ z in 𝓝 0, f (s z) = z)
    (hinj : ∃ U ∈ 𝓝 (0 : G), Set.InjOn g U)
    (hi : ContinuousAt i 0) (hi0 : i 0 = 0) (hLi : Function.RightInverse i L)
    (hcompat : ∀ᶠ x in 𝓝 0, L (f x) = g (π x)) :
    ∃ σ : G → H, ContinuousAt σ 0 ∧ σ 0 = 0 ∧ ∀ᶠ y in 𝓝 0, π (σ y) = y :=
  chart_local_section_of_rightInverse π f g s L i hπ hg hg0 hs hs0 hfs hinj hi hi0 hLi hcompat

end Q484.Geometry
