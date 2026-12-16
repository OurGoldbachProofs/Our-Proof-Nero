import Q484.Geometry.ComplexAddDerivative
import Q484.Geometry.ComplexLocalAdd

open Filter Topology
namespace Q484.Geometry

theorem linearLift_of_chart {S T G : Type*}
    [NormedAddCommGroup S] [NormedSpace ℂ S] [NormedAddCommGroup T] [NormedSpace ℂ T]
    [AddCommGroup G] [TopologicalSpace G]
    (e : T →+ G) (k : S →+ G) (ho : IsOpenMap e) (hk : Continuous k)
    (c : G → T) (hc : AnalyticAt ℂ (fun v => c (k v)) 0) (hc0 : c 0 = 0)
    (w : T → T) (hw : AnalyticAt ℂ w 0) (hw0 : w 0 = 0)
    (hl : ∀ᶠ z in 𝓝 0, w (c (e z)) = z)
    {U : Set T} (hU : U ∈ 𝓝 0) (hi : Set.InjOn e U) :
    ∃ u : S →ₗ[ℂ] T, ∀ x, e (u x) = k x := by
  let f := fun v => w (c (k v))
  have hf : AnalyticAt ℂ f 0 := by
    exact hw.comp_of_eq hc (by rw [map_zero, hc0])
  have hz : f 0 = 0 := by simp only [f, map_zero, hc0, hw0]
  have he : ∀ᶠ x in 𝓝 0, e (f x) = k x := by
    have hm : e '' {z | w (c (e z)) = z} ∈ 𝓝 (k 0) := by
      rw [map_zero, ← map_zero e]
      exact ho.image_mem_nhds hl
    filter_upwards [hk.continuousAt.preimage_mem_nhds hm] with x hx
    obtain ⟨z,hz',he'⟩ := hx
    change w (c (e z)) = z at hz'
    unfold f
    rw [← he', hz']
  have ha := complexLocalAdd e k f hf.continuousAt hz hU hi he
  have hd := complex_add_derivative hf.differentiableAt.hasFDerivAt hz ha
  refine ⟨(fderiv ℂ f 0).toLinearMap, complexGlobalLift e k _ ?_⟩
  filter_upwards [hd,he] with x hx hy
  exact (congrArg e hx).symm.trans hy

end Q484.Geometry

