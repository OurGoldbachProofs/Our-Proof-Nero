import Mathlib.Analysis.Complex.AbsMax

namespace Q484.Tubes

open Metric

/-- A boundary bound controls the zero-free factor throughout the disk,
even when roots coincide. -/
theorem unit_lower_bound {u : ℕ} {c : ℂ} {ρ δ : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (f g : ℂ → ℂ) (root : Fin u → ℂ)
    (hr : ∀ i, root i ∈ closedBall c ρ)
    (hg : DiffContOnCl ℂ g (ball c ρ))
    (hn : ∀ z ∈ closedBall c ρ, g z ≠ 0)
    (hfac : ∀ z ∈ closedBall c ρ, f z = g z * ∏ i, (z - root i))
    (hb : ∀ z ∈ sphere c ρ, δ ≤ ‖f z‖)
    (z : ℂ) (hz : z ∈ closedBall c ρ) :
    δ / (2 * ρ)^u ≤ ‖g z‖ := by
  have hinv : DiffContOnCl ℂ (fun w => (g w)⁻¹) (ball c ρ) :=
    ⟨hg.differentiableOn.inv (fun w hw => hn w (ball_subset_closedBall hw)),
      hg.continuousOn.inv₀ (fun w hw => hn w (closure_ball_subset_closedBall hw))⟩
  have hp : 0 < (2 * ρ)^u := pow_pos (mul_pos zero_lt_two hρ) _
  have hq := div_pos hδ hp
  apply (inv_le_inv₀ (norm_pos_iff.mpr (hn z hz)) hq).mp
  rw [← norm_inv]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hinv ?_
    (by rwa [closure_ball c hρ.ne'])
  intro w hw
  have hs : w ∈ sphere c ρ := frontier_ball_subset_sphere hw
  have hc : w ∈ closedBall c ρ := sphere_subset_closedBall hs
  change ‖(g w)⁻¹‖ ≤ _
  rw [norm_inv, inv_le_inv₀ (norm_pos_iff.mpr (hn w hc)) hq, div_le_iff₀ hp]
  refine (hb w hs).trans ?_
  rw [hfac w hc, norm_mul, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∏ _i : Fin u, (2 * ρ) := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      rw [← dist_eq_norm, two_mul]
      exact (dist_triangle_right w (root i) c).trans
        (add_le_add (mem_closedBall.mp hc) (mem_closedBall.mp (hr i)))
    _ = _ := by simp

end Q484.Tubes
