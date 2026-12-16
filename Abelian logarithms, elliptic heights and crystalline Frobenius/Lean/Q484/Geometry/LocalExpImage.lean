import Q484.Geometry.InverseCoordinates
import Q484.Geometry.LocalInverse

namespace Q484.Geometry
open Filter Topology

variable {G V L : Type*} [TopologicalSpace G] [Zero G]
  [NontriviallyNormedField L] [NormedAddCommGroup V] [NormedSpace L V] [CompleteSpace V]

theorem local_exp_image (exp : V → G) (t : G → V)
    (he : ContinuousAt exp 0) (he0 : exp 0 = 0)
    (ht : ContinuousAt t 0) (ht0 : t 0 = 0)
    (hinj : ∃ U ∈ 𝓝 (0 : G), Set.InjOn t U)
    (ha : AnalyticAt L (t ∘ exp) 0)
    (hd : HasFDerivAt (t ∘ exp) (ContinuousLinearMap.id L V) 0) :
    ∀ W ∈ 𝓝 (0 : V), exp '' W ∈ 𝓝 (0 : G) := by
  have hz : (t ∘ exp) 0 = 0 := by rw [Function.comp_apply, he0, ht0]
  have hs : HasStrictFDerivAt (t ∘ exp) (ContinuousLinearMap.id L V) 0 := by
    rw [← hd.fderiv]
    exact ha.hasStrictFDerivAt
  obtain ⟨w, hw, hw0, hr, _, _⟩ := inverse_coordinates hz hs
  obtain ⟨_, _, hl, _⟩ := chart_inverse_of_composite exp t w he he0 ht ht0 hinj hw hw0 hr
  have ht' : Tendsto t (𝓝 0) (𝓝 0) := ht0 ▸ ht.tendsto
  have hw' : Tendsto w (𝓝 0) (𝓝 0) := by simpa only [hw0] using hw.tendsto
  intro W hW
  filter_upwards [(hw'.comp ht').eventually hW, hl] with x hx heq
  exact ⟨w (t x), hx, heq⟩

end Q484.Geometry
