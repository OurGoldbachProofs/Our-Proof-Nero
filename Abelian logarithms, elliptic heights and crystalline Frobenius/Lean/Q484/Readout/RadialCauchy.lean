import Q484.Readout.DirectionalTaylor

namespace Q484.Readout

variable {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    {p : FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ} {R r W : ℝ}

private theorem radial_diff (h : DifferentiableOn ℂ f (Metric.ball 0 R))
    (z : Fin d → ℂ) {s : ℝ} (hs : ∀ u : ℂ, ‖u‖ < s → ‖u‖ * ‖z‖ < R) :
    DifferentiableOn ℂ (fun u : ℂ => f (u • z)) (Metric.ball 0 s) := by
  have hd : Differentiable ℂ (fun u : ℂ => u • z) := by fun_prop
  apply h.comp hd.differentiableOn
  intro u hu
  simpa only [Metric.mem_ball, dist_zero_right, norm_smul] using
    hs u (by simpa using hu)

theorem radial_cauchy (hf : HasFPowerSeriesAt f p 0)
    (h : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hb : ∀ w ∈ Metric.ball (0 : Fin d → ℂ) R, ‖f w‖ ≤ W)
    (hr : 0 < r) (hrR : r < R) (z : Fin d → ℂ) (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖p n (fun _ => z)‖ * r ^ n ≤ W := by
  have hu (u : ℂ) : ‖u‖ * ‖z‖ ≤ ‖u‖ := mul_le_of_le_one_right (norm_nonneg _) hz
  have hd := radial_diff h z (s := R) (fun u h' => (hu u).trans_lt h')
  have hc : DiffContOnCl ℂ (fun u : ℂ => f (u • z)) (Metric.ball 0 r) :=
    ⟨hd.mono (Metric.ball_subset_ball hrR.le),
      hd.continuousOn.mono (Metric.closure_ball_subset_closedBall.trans
        (Metric.closedBall_subset_ball hrR))⟩
  have hs (u : ℂ) (hm : u ∈ Metric.sphere (0 : ℂ) r) : ‖f (u • z)‖ ≤ W := by
    have he : ‖u‖ = r := by simpa using hm
    apply hb
    rw [Metric.mem_ball, dist_zero_right, norm_smul]
    exact (hu u).trans_lt (he.trans_lt hrR)
  have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hc hs
  rw [directional_taylor hf z n, norm_div, Complex.norm_natCast]
  have hn : 0 < (n.factorial : ℝ) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hn, mul_comm W]
  exact (le_div_iff₀ (by positivity : 0 < r^n)).mp he

theorem radial_hasSum (hf : HasFPowerSeriesAt f p 0)
    (h : DifferentiableOn ℂ f (Metric.ball 0 R))
    (z : Fin d → ℂ) (hz : ‖z‖ < R) :
    HasSum (fun n => p n (fun _ => z)) (f z) := by
  obtain ⟨s, hs, hsz⟩ : ∃ s : ℝ, 1 < s ∧ s * ‖z‖ < R := by
    by_cases h0 : ‖z‖ = 0
    · exact ⟨2, by norm_num, by simpa [h0] using hz⟩
    have hp := lt_of_le_of_ne (norm_nonneg z) (Ne.symm h0)
    obtain ⟨s, hs, hs'⟩ := exists_between ((lt_div_iff₀ hp).mpr (by simpa using hz : 1 * ‖z‖ < R))
    exact ⟨s, hs, (lt_div_iff₀ hp).mp hs'⟩
  have hd := radial_diff h z (s := s) fun u hu =>
    (mul_le_mul_of_nonneg_right hu.le (norm_nonneg z)).trans_lt hsz
  have ht := Complex.hasSum_taylorSeries_on_ball hd
    (show (1 : ℂ) ∈ Metric.ball 0 s by simpa using hs)
  simpa only [directional_taylor hf z, sub_zero, one_pow, one_smul, smul_eq_mul,
    div_eq_inv_mul, one_mul] using ht

end Q484.Readout

