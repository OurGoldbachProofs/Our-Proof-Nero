import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Q484.Tubes
open Metric

/-- Each extracted root in the inner disc costs a factor of at least 3/2
when passing to a boundary maximum of the remaining holomorphic factor. -/
theorem outer_growth {u : ℕ} {c w : ℂ} {r δ M : ℝ} {f g : ℂ → ℂ}
    (root : Fin u → ℂ) (hr : 0 < r) (hw : w ∈ closedBall c r)
    (hroot : ∀ i, root i ∈ closedBall c r)
    (hg : DiffContOnCl ℂ g (ball c (4 * r)))
    (hfac : ∀ z ∈ closedBall c (4 * r), f z = g z * ∏ i, (z - root i))
    (hl : δ ≤ ‖f w‖) (hb : ∀ z ∈ sphere c (4 * r), ‖f z‖ ≤ M) :
    δ * (3 / 2 : ℝ) ^ u ≤ M := by
  have hwi : w ∈ ball c (4 * r) :=
    mem_ball.mpr (by linarith [mem_closedBall.mp hw])
  obtain ⟨z, hz, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    isBounded_ball ⟨w, hwi⟩ hg
  have hzs : z ∈ sphere c (4 * r) := frontier_ball_subset_sphere hz
  have hgz : ‖g w‖ ≤ ‖g z‖ := hmax (subset_closure hwi)
  have hp : (∏ i, ‖w - root i‖ * (3 / 2 : ℝ)) ≤ ∏ i, ‖z - root i‖ := by
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) ?_
    intro i _
    rw [← dist_eq_norm, ← dist_eq_norm]
    linarith [dist_triangle w c (root i), dist_triangle z (root i) c,
      dist_comm c (root i), mem_closedBall.mp hw, mem_closedBall.mp (hroot i),
      mem_sphere.mp hzs]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
  refine (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (3 / 2 : ℝ) ^ u)).trans
    (le_trans ?_ (hb z hzs))
  rw [hfac w (ball_subset_closedBall hwi), hfac z (sphere_subset_closedBall hzs),
    norm_mul, norm_mul, norm_prod, norm_prod, mul_assoc]
  exact mul_le_mul hgz hp (by positivity) (norm_nonneg _)

/-- The bound depends only on the two norm thresholds. -/
theorem outer_uniform_bound {δ : ℝ} (hδ : 0 < δ) (M : ℝ) :
    ∃ N : ℕ, ∀ u : ℕ, δ * (3 / 2 : ℝ) ^ u ≤ M → u ≤ N := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (M / δ) (by norm_num : (1 : ℝ) < 3 / 2)
  refine ⟨N, fun u hu => ?_⟩
  by_contra! h
  have hlt := hN.trans_le (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) h.le)
  exact (not_lt_of_ge hu) (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hlt)

end Q484.Tubes
