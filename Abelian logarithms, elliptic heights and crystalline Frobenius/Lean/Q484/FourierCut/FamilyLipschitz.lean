import Q484.Tubes.Lipschitz

namespace Q484.FourierCut
open Filter Metric Q484.Tubes
open scoped Topology NNReal

theorem family_lipschitz {d : ℕ} (f : ℝ → (Fin d → ℝ) → ℝ)
    (hloc : ∀ p : ℝ × (Fin d → ℝ),
      ∃ (m : ℝ × (Fin d → ℝ) → ℝ) (h : ℝ × (Fin d → ℝ) → ℂ),
        ContDiffAt ℝ 1 m p ∧ ContDiffAt ℝ 1 h p ∧
        ∀ᶠ q in 𝓝 p, f q.1 q.2 = m q * ‖h q‖) :
    ∃ (g : ℝ → (Fin d → ℝ) → ℝ) (L : ℝ≥0), (∀ t, LipschitzWith L (g t)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (fun _ => (0:ℝ)) (fun _ => 1),
        ∀ᶠ q in 𝓝 (t,x), g q.1 q.2 = f q.1 q.2 := by
  obtain ⟨L,hL⟩ := lipschitzOn_factor_norm (isCompact_closedBall 0 3)
    (Function.uncurry f) (fun p _ => hloc p)
  obtain ⟨g,hg,he⟩ := hL.extend_real
  refine ⟨Function.curry g,L,?_,?_⟩
  · intro t
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Function.curry, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      using hg.dist_le_mul (t,x) (t,y)
  intro t ht x hx
  have ht' : dist t 0 ≤ 1 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2
  have hx' : dist x 0 ≤ 1 := by
    apply (dist_pi_le_iff zero_le_one).mpr
    intro i
    rw [Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_nonneg (hx.1 i)]
    exact hx.2 i
  have hh : (t,x) ∈ ball (0 : ℝ × (Fin d → ℝ)) 3 := by
    rw [mem_ball, Prod.dist_eq]
    exact lt_of_le_of_lt (max_le ht' hx') (by norm_num)
  filter_upwards [isOpen_ball.mem_nhds hh] with y hy
  exact (he (ball_subset_closedBall hy)).symm

end Q484.FourierCut
