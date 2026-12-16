import Mathlib

namespace Q484.Tubes

open Filter Topology Metric

/-- The real slice determines the complex analytic germ. For each small z
continue along the complex line through its real part in the direction of
its imaginary part, then evaluate at I. -/
theorem complex_unique {d : ℕ} {f : (Fin d → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : (fun x : Fin d → ℝ => f (fun i => (x i : ℂ))) =ᶠ[𝓝 0] 0) :
    f =ᶠ[𝓝 0] 0 := by
  obtain ⟨r, hr, ha⟩ := hf.exists_ball_analyticOnNhd
  change ∀ᶠ x in 𝓝 (0 : Fin d → ℝ), f (fun i => (x i : ℂ)) = 0 at h
  obtain ⟨s, hs, hb⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [ball_mem_nhds (0 : Fin d → ℂ) (show 0 < min r s / 2 by positivity)]
    with z hz
  rw [mem_ball, dist_zero_right] at hz
  have hsmall := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hz
  let L := fun t : ℂ => fun i : Fin d => ((z i).re : ℂ) + t * ((z i).im : ℂ)
  have bound (t : ℂ) (ht : ‖t‖ ≤ 1) : ‖L t‖ ≤ ‖z‖ * 2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hi := norm_le_pi_norm z i
    change ‖((z i).re : ℂ) + t * ((z i).im : ℂ)‖ ≤ ‖z‖ * 2
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hmul := mul_le_of_le_one_left (abs_nonneg (z i).im) ht
    linarith [Complex.abs_re_le_norm (z i), Complex.abs_im_le_norm (z i)]
  have hl : AnalyticOnNhd ℂ (fun t => f (L t)) (closedBall (0 : ℂ) 1) := by
    intro t ht
    rw [mem_closedBall, dist_zero_right] at ht
    have hm : L t ∈ ball 0 r := by
      rw [mem_ball, dist_zero_right]
      exact (bound t ht).trans_lt (lt_min_iff.mp hsmall).1
    have hal : AnalyticAt ℂ L t := by
      apply analyticAt_pi_iff.mpr
      intro i
      fun_prop
    exact (ha _ hm).comp_of_eq hal rfl
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht'
      simpa using ht'
  have hz' : ∃ᶠ t in 𝓝[≠] (0 : ℂ), f (L t) = 0 := by
    intro hn
    have he := ht.eventually hn
    have hu : Filter.Eventually (fun t : ℝ => (t : ℂ) ∈ closedBall (0 : ℂ) 1)
        (𝓝[≠] (0 : ℝ)) :=
      ht.eventually ((eventually_mem_set.mpr (closedBall_mem_nhds (0 : ℂ)
        zero_lt_one)).filter_mono nhdsWithin_le_nhds)
    obtain ⟨t, hne, hmem⟩ := (he.and hu).exists
    rw [mem_closedBall, dist_zero_right] at hmem
    let y := fun i : Fin d => (z i).re + t * (z i).im
    have ey : (fun i => (y i : ℂ)) = L t := by funext i; simp [L, y]
    have hy : y ∈ ball 0 s := by
      rw [mem_ball, dist_zero_right]
      refine lt_of_le_of_lt ?_ (lt_min_iff.mp hsmall).2
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      have hi := (norm_le_pi_norm (L t) i).trans (bound t hmem)
      rw [← ey] at hi
      simpa only [Complex.norm_real] using hi
    have hzreal : f (fun i => (y i : ℂ)) = 0 := hb hy
    rw [ey] at hzreal
    exact hne hzreal
  have hi : Complex.I ∈ closedBall (0 : ℂ) 1 := by simp [mem_closedBall]
  have he := hl.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_closedBall (0 : ℂ) 1).isPreconnected (mem_closedBall_self zero_le_one) hz' hi
  have heval : L Complex.I = z := by
    funext i
    exact (congrArg (fun w : ℂ => ((z i).re : ℂ) + w)
      (mul_comm Complex.I ((z i).im : ℂ))).trans (Complex.re_add_im (z i))
  change f (L Complex.I) = 0 at he
  rw [heval] at he
  exact he

end Q484.Tubes
