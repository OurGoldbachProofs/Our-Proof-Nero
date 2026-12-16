import Q484.Tubes.Roots
import Q484.Tubes.Pad
import Q484.Tubes.Outer
import Q484.Tubes.Minimum

namespace Q484.Tubes
open Metric

theorem disk_preparation {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (M : ℝ) :
    ∃ (u : ℕ) (a : ℝ), 0 < u ∧ 0 < a ∧ ∀ (c : ℂ) (f : ℂ → ℂ),
    AnalyticOnNhd ℂ f (closedBall c (4*r)) →
    (∀ z ∈ sphere c (4*r), ‖f z‖ ≤ M) → (∀ z ∈ sphere c r, δ ≤ ‖f z‖) →
    ∃ roots : Fin u → ℂ, ∀ z ∈ closedBall c r,
      a * (∏ i, ‖z - roots i‖) ≤ ‖f z‖ := by
  obtain ⟨N,hN⟩ := outer_uniform_bound hδ M
  let u := N+1
  let q := δ / (max 1 (2*r))^u
  have hq : 0 < q := by unfold q; positivity
  refine ⟨u,q / (max 1 r)^u,Nat.succ_pos _,by positivity,?_⟩
  intro c f hf hb hl
  have hle : r ≤ 4*r := by linarith
  obtain ⟨n,a,g,ha,hg,hn,hfac⟩ := disk_roots hr hle hf
    (fun z hz => norm_pos_iff.mp (hδ.trans_le (hl z hz)))
  have fac : ∀ z ∈ closedBall c (4*r), f z = g z * ∏ i, (z-a i) :=
    fun z hz => (hfac z hz).trans (mul_comm _ _)
  have hgc : DiffContOnCl ℂ g (ball c (4*r)) :=
    ⟨hg.differentiableOn.mono ball_subset_closedBall,
      hg.continuousOn.mono closure_ball_subset_closedBall⟩
  have hw : c + (r : ℂ) ∈ sphere c r := by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
  have hnu : n ≤ u := Nat.le_succ_of_le (hN n (outer_growth a hr
    (sphere_subset_closedBall hw) ha hgc fac (hl _ hw) hb))
  obtain ⟨p,hp⟩ := padRoots hnu a c r q hq.le
  refine ⟨p, ?_⟩
  intro z hz
  have hs := closedBall_subset_closedBall (x := c) hle
  have hgi : DiffContOnCl ℂ g (ball c r) :=
    ⟨hg.differentiableOn.mono (ball_subset_closedBall.trans hs),
      hg.continuousOn.mono (closure_ball_subset_closedBall.trans hs)⟩
  have hqg : q ≤ ‖g z‖ := by
    refine le_trans ?_ (unit_lower_bound hr hδ f g a ha hgi hn
      (fun y hy => fac y (hs hy)) hl z hz)
    apply div_le_div_of_nonneg_left hδ.le (by positivity)
    exact (pow_le_pow_left₀ (by positivity) (le_max_right _ _) n).trans
      (pow_le_pow_right₀ (le_max_left _ _) hnu)
  refine (hp z (by rw [← dist_eq_norm]; exact mem_closedBall.mp hz)).trans ?_
  rw [fac z (hs hz), norm_mul, norm_prod]
  exact mul_le_mul_of_nonneg_right hqg (Finset.prod_nonneg fun _ _ => norm_nonneg _)

end Q484.Tubes
