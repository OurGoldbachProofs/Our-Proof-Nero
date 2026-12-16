import Mathlib

open Filter Topology Metric

namespace Q484.FourierCut

variable {d : ℕ} {σ : Type*} [Fintype σ]

/-- The pole order and a fixed compact thickening give constants independent
of the tube width. The denominator derivative is bounded on the same compact set. -/
theorem poleBall {K : Set (Fin d → ℂ)} {δ : ℝ} (hk : IsCompact K) (hδ : 0 < δ)
    (a : ℕ) (f g : (Fin d → ℂ) → σ → ℂ) (h : (Fin d → ℂ) → ℂ)
    (hh : AnalyticOnNhd ℂ h (cthickening δ K))
    (hg : ∀ i, AnalyticOnNhd ℂ (fun y => g y i) (cthickening δ K))
    (he : ∀ y ∈ cthickening δ K, h y ≠ 0 → ∀ i, f y i = g y i / h y ^ a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ x ∈ K, η ≤ ‖h x‖ →
      (∀ i, AnalyticOnNhd ℂ (fun y => f y i) (closedBall x (η / (2 * C)))) ∧
      ∀ y ∈ closedBall x (η / (2 * C)), ∀ i, ‖f y i‖ ≤ C * (η ^ a)⁻¹ := by
  have hc : ContinuousOn g (cthickening δ K) :=
    fun y hy => (continuousAt_pi.mpr fun i => (hg i y hy).continuousAt).continuousWithinAt
  have ht : IsCompact (cthickening δ K) := hk.cthickening
  obtain ⟨B, hb⟩ := ht.exists_bound_of_continuousOn hc
  obtain ⟨L, hl⟩ := ht.exists_bound_of_continuousOn
    (show ContinuousOn (fderiv ℂ h) (cthickening δ K) from
      fun y hy => (hh y hy).fderiv.continuousAt.continuousWithinAt)
  let C := max (max 1 δ⁻¹) (max L (B * 2 ^ a))
  have h1 : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : δ⁻¹ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : L ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h4 : B * 2 ^ a ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hp : 0 < C := lt_of_lt_of_le zero_lt_one h1
  refine ⟨C, h1, ?_⟩
  intro η hη hη1 x hx hxη
  have hr : η / (2 * C) < δ := by
    apply (div_lt_iff₀ (by positivity : 0 < 2 * C)).mpr
    have hu := mul_le_mul_of_nonneg_left h2 hδ.le
    rw [mul_inv_cancel₀ hδ.ne'] at hu
    linarith
  have sub : closedBall x δ ⊆ cthickening δ K := closedBall_subset_cthickening hx δ
  have low (y : Fin d → ℂ) (hy : y ∈ closedBall x (η / (2 * C))) : η / 2 ≤ ‖h y‖ := by
    have hd := mem_closedBall.mp hy
    have hu := (convex_closedBall x δ).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℂ) (f := h) (C := C) (fun z hz => (hh z (sub hz)).differentiableAt)
      (fun z hz => (hl z (sub hz)).trans h3)
      (mem_closedBall.mpr (hd.trans hr.le)) (mem_closedBall_self hδ.le)
    rw [← dist_eq_norm x y, dist_comm x y] at hu
    have hu' := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp hd
    linarith [norm_sub_norm_le (h x) (h y)]
  constructor
  · intro i y hy
    have hball := (mem_closedBall.mp hy).trans_lt hr
    have hy' := sub (mem_closedBall.mpr hball.le)
    have hn := norm_pos_iff.mp ((half_pos hη).trans_le (low y hy))
    apply ((hg i y hy').fun_div ((hh y hy').pow a) (pow_ne_zero a hn)).congr
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hball),
      (hh y hy').continuousAt.eventually_ne hn] with z hz hzn
    exact (he z (sub (ball_subset_closedBall hz)) hzn i).symm
  · intro y hy i
    have hn := norm_pos_iff.mp ((half_pos hη).trans_le (low y hy))
    have hy' := sub (mem_closedBall.mpr ((mem_closedBall.mp hy).trans hr.le))
    rw [he y hy' hn i, norm_div, norm_pow]
    calc
      _ ≤ ‖g y i‖ / (η / 2) ^ a := div_le_div_of_nonneg_left (norm_nonneg _)
        (by positivity) (pow_le_pow_left₀ (by positivity) (low y hy) a)
      _ = (‖g y i‖ * 2 ^ a) * (η ^ a)⁻¹ := by
        rw [div_pow, div_div_eq_mul_div, div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
        ((norm_le_pi_norm (g y) i).trans (hb y hy')) (by positivity : 0 ≤ (2 : ℝ) ^ a)).trans h4)
        (by positivity)

end Q484.FourierCut
