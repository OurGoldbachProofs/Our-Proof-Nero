import Mathlib

namespace Q484.Tubes

open Filter Topology Metric

/-- A nonzero analytic germ stays nonzero along some complex line. -/
theorem exists_nonzero_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [Nontrivial V] {f : V → ℂ} {x : V} (hf : AnalyticAt ℂ f x)
    (hne : ¬ ∀ᶠ y in 𝓝 x, f y = 0) :
    ∃ v : V, v ≠ 0 ∧ ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f (x + z • v) = 0 := by
  by_cases hx : f x = 0
  · obtain ⟨r, hr, ha⟩ := hf.exists_ball_analyticOnNhd
    obtain ⟨y, hy, hfy⟩ : ∃ y ∈ ball x r, f y ≠ 0 := by
      by_contra! h
      apply hne
      filter_upwards [ball_mem_nhds x hr] with y hy
      exact h y hy
    refine ⟨y - x, sub_ne_zero.mpr (fun h => hfy ((congrArg f h).trans hx)), ?_⟩
    intro hzero
    have hline : AnalyticOnNhd ℂ (fun z : ℂ => f (x + z • (y - x)))
        (closedBall (0 : ℂ) 1) := by
      intro z hz
      have hm : x + z • (y - x) ∈ ball x r := by
        rw [mem_closedBall, dist_zero_right] at hz
        rw [mem_ball, dist_eq_norm] at hy
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hz) hy
      have hl : AnalyticAt ℂ (fun w : ℂ => x + w • (y - x)) z := by fun_prop
      exact (ha _ hm).comp_of_eq hl rfl
    have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp [mem_closedBall]
    have he := hline.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_closedBall (0 : ℂ) 1).isPreconnected
      (mem_closedBall_self zero_le_one) hzero h1
    apply hfy
    simpa only [one_smul, add_sub_cancel, Pi.zero_apply] using he
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    refine ⟨v, hv, fun h => hx ?_⟩
    simpa using h.self_of_nhds

end Q484.Tubes
