import Mathlib

namespace Q484.Geometry
open Filter Topology

variable {G V : Type*} [TopologicalSpace G] [Zero G] [TopologicalSpace V] [Zero V]

/-- Lift a local inverse of the coordinate expression of E. Injectivity of
the chart is used only after shrinking so that both points lie in its domain. -/
theorem chart_inverse_of_composite (E : V → G) (t : G → V) (w : V → V)
    (hE : ContinuousAt E 0) (hE0 : E 0 = 0)
    (ht : ContinuousAt t 0) (ht0 : t 0 = 0)
    (hinj : ∃ U ∈ 𝓝 (0 : G), Set.InjOn t U)
    (hw : ContinuousAt w 0) (hw0 : w 0 = 0)
    (hr : ∀ᶠ v in 𝓝 (0 : V), (t ∘ E) (w v) = v) :
    ContinuousAt (E ∘ w) 0 ∧ (E ∘ w) 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0 : G), (E ∘ w) (t x) = x) ∧
      (∀ᶠ v in 𝓝 (0 : V), t ((E ∘ w) v) = v) := by
  have hs : ContinuousAt (E ∘ w) 0 := ContinuousAt.comp (by rw [hw0]; exact hE) hw
  have hs0 : (E ∘ w) 0 = 0 := by rw [Function.comp_apply, hw0, hE0]
  refine ⟨hs, hs0, ?_, hr⟩
  obtain ⟨U, hU, hi⟩ := hinj
  have ht' : Tendsto t (𝓝 0) (𝓝 0) := ht0 ▸ ht.tendsto
  have hs' : Tendsto (E ∘ w) (𝓝 0) (𝓝 0) := hs0 ▸ hs.tendsto
  filter_upwards [hU, (hs'.comp ht').eventually hU, ht'.eventually hr] with x hx hy he
  exact hi hy hx he

end Q484.Geometry
