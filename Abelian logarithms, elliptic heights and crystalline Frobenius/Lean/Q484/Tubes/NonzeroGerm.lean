import Mathlib

namespace Q484.Tubes

open Filter Metric
open scoped Topology

/-- Local positive multiples of norms of analytic functions cannot vanish
on an open set unless they vanish everywhere. -/
theorem nonzero_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → ℝ)
    (hloc : ∀ x, ∃ (g : E → ℝ) (h : E → ℂ), AnalyticAt ℝ h x ∧
      ∀ᶠ y in 𝓝 x, 0 < g y ∧ f y = g y * ‖h y‖)
    (hne : ∃ x, f x ≠ 0) (x : E) : ¬ ∀ᶠ y in 𝓝 x, f y = 0 := by
  let S := {a : E | ∀ᶠ y in 𝓝 a, f y = 0}
  have hs : IsClosed S := by
    refine isClosed_iff_frequently.mpr ?_
    intro a ha
    obtain ⟨g, h, hh, hf⟩ := hloc a
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hh.eventually_analyticAt.and hf)
    have han : AnalyticOnNhd ℝ h (ball a r) := fun _ hy => (hball hy).1
    obtain ⟨b, hb, hbr⟩ := (ha.and_eventually (ball_mem_nhds a hr)).exists
    change ∀ᶠ y in 𝓝 b, f y = 0 at hb
    have hz : h =ᶠ[𝓝 b] (fun _ => (0 : ℂ)) := by
      filter_upwards [hb, isOpen_ball.mem_nhds hbr] with y hy hyr
      obtain ⟨hp, he⟩ := (hball hyr).2
      exact norm_eq_zero.mp ((mul_eq_zero.mp (he.symm.trans hy)).resolve_left hp.ne')
    have hzero := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball a r).isPreconnected hbr hz
    change ∀ᶠ y in 𝓝 a, f y = 0
    filter_upwards [ball_mem_nhds a hr] with y hy
    have hhy : h y = 0 := hzero hy
    rw [(hball hy).2.2, hhy, norm_zero, mul_zero]
  have hc : IsClopen S := ⟨hs, isOpen_setOfPred_eventually_nhds⟩
  intro hx
  obtain ⟨b, hb⟩ := hne
  have hmem : b ∈ S := (hc.eq_univ ⟨x, hx⟩).symm ▸ Set.mem_univ b
  change ∀ᶠ y in 𝓝 b, f y = 0 at hmem
  exact hb hmem.self_of_nhds

end Q484.Tubes
