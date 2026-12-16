import Mathlib

namespace Q484.Tubes

open Filter Topology Metric

/-- A nonzero real restriction admits a real direction with nonzero complex germ. -/
theorem exists_nonzero_real_line (g : ℕ) (x : Fin (g + 1) → ℝ)
    (f : (Fin (g + 1) → ℂ) → ℂ)
    (hf : AnalyticAt ℂ f (fun i => (x i : ℂ)))
    (hne : ¬ (fun y : Fin (g + 1) → ℝ => f (fun i => (y i : ℂ))) =ᶠ[𝓝 x] 0) :
    ∃ v : Fin (g + 1) → ℝ, v ≠ 0 ∧
      ¬ (fun z : ℂ => f ((fun i => (x i : ℂ)) + z • (fun i => (v i : ℂ)))) =ᶠ[𝓝 0] 0 := by
  let c : (Fin (g + 1) → ℝ) → (Fin (g + 1) → ℂ) := fun y i => (y i : ℂ)
  have hc : Continuous c := by unfold c; fun_prop
  change AnalyticAt ℂ f (c x) at hf
  change ¬ ∀ᶠ y in 𝓝 x, f (c y) = 0 at hne
  by_cases hx : f (c x) = 0
  · obtain ⟨r, hr, ha⟩ := hf.exists_ball_analyticOnNhd
    obtain ⟨y, hy, hfy⟩ : ∃ y, c y ∈ ball (c x) r ∧ f (c y) ≠ 0 := by
      by_contra! h
      apply hne
      filter_upwards [(hc.tendsto x) (ball_mem_nhds (c x) hr)] with y hy
      exact h y hy
    refine ⟨y - x, sub_ne_zero.mpr (fun h => hfy (by rw [h, hx])), ?_⟩
    change ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f (c x + z • c (y - x)) = 0
    have hsub : c (y - x) = c y - c x := by ext i : 1; simp [c]
    rw [hsub]
    intro hzero
    have hline : AnalyticOnNhd ℂ (fun z : ℂ => f (c x + z • (c y - c x)))
        (closedBall (0 : ℂ) 1) := by
      intro z hz
      have hm : c x + z • (c y - c x) ∈ ball (c x) r := by
        rw [mem_closedBall, dist_zero_right] at hz
        rw [mem_ball, dist_eq_norm] at hy
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hz) hy
      have hl : AnalyticAt ℂ (fun w : ℂ => c x + w • (c y - c x)) z := by fun_prop
      exact (ha _ hm).comp_of_eq hl rfl
    have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp [mem_closedBall]
    have he := hline.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_closedBall (0 : ℂ) 1).isPreconnected
      (mem_closedBall_self zero_le_one) hzero h1
    apply hfy
    simpa only [one_smul, add_sub_cancel, Pi.zero_apply] using he
  · refine ⟨1, one_ne_zero, ?_⟩
    change ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f (c x + z • c 1) = 0
    intro h
    exact hx (by simpa using h.self_of_nhds)

end Q484.Tubes
