import Mathlib

namespace Q484.Tubes

open Filter Topology

/-- Near the chart center, the pullback is continuous and every vertical
slice is analytic at the corresponding last coordinate. -/
theorem analytic_direction {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {g : ℕ} (e : V ≃L[ℂ] ((Fin g → ℂ) × ℂ)) {x : V} {f : V → ℂ}
    (hf : AnalyticAt ℂ f x) :
    ∀ᶠ p in 𝓝 (e x), ContinuousAt (f ∘ e.symm) p ∧
      AnalyticAt ℂ (fun z => f (e.symm (p.1, z))) p.2 := by
  have ha : AnalyticAt ℂ (f ∘ e.symm) (e x) := by
    have h : AnalyticAt ℂ f (e.symm (e x)) := by simpa using hf
    exact h.comp (e.symm.toContinuousLinearMap.analyticAt (e x))
  filter_upwards [ha.eventually_analyticAt] with p hp
  have hs : AnalyticAt ℂ (fun z : ℂ => (p.1, z)) p.2 := by fun_prop
  have hslice := hp.comp hs
  exact ⟨hp.continuousAt, hslice⟩

end Q484.Tubes

