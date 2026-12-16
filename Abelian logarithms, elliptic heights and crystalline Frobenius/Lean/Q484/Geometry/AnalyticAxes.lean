import Q484.Geometry.AdditionDerivative

namespace Q484.Geometry
open Filter Topology

variable {G V : Type*} [AddCommGroup G] [TopologicalSpace G]
  [NormedAddCommGroup V]

theorem chart_addition_axes (t : G → V) (s : V → G) (F : V × V → V)
    (ht : t 0 = 0) (hs : Tendsto s (𝓝 0) (𝓝 0))
    (hinv : ∀ᶠ x : V in 𝓝 0, t (s x) = x)
    (hadd : ∀ᶠ z : G × G in 𝓝 0, F (t z.1, t z.2) = t (z.1 + z.2)) :
    (∀ᶠ x : V in 𝓝 0, F (x, 0) = x) ∧ (∀ᶠ x : V in 𝓝 0, F (0, x) = x) := by
  have hl : Tendsto (fun x => (s x, (0 : G))) (𝓝 0) (𝓝 (0 : G × G)) :=
    hs.prodMk_nhds tendsto_const_nhds
  have hr : Tendsto (fun x => ((0 : G), s x)) (𝓝 0) (𝓝 (0 : G × G)) :=
    tendsto_const_nhds.prodMk_nhds hs
  constructor
  · filter_upwards [hinv, hl.eventually hadd] with x hx he
    simpa only [ht, add_zero, hx] using he
  · filter_upwards [hinv, hr.eventually hadd] with x hx he
    simpa only [ht, zero_add, hx] using he

theorem chart_addition_derivative {K : Type*} [NontriviallyNormedField K]
    [NormedSpace K V] (t : G → V) (s : V → G) (F : V × V → V)
    (ht : t 0 = 0) (hs : Tendsto s (𝓝 0) (𝓝 0))
    (hinv : ∀ᶠ x : V in 𝓝 0, t (s x) = x)
    (hadd : ∀ᶠ z : G × G in 𝓝 0, F (t z.1, t z.2) = t (z.1 + z.2))
    (ha : AnalyticAt K F 0) :
    ∀ z : V × V, fderiv K F 0 z = z.1 + z.2 := by
  obtain ⟨hl, hr⟩ := chart_addition_axes t s F ht hs hinv hadd
  exact addition_derivative ha hl hr

end Q484.Geometry
