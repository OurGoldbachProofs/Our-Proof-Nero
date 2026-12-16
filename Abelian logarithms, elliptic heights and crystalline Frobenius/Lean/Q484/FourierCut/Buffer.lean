import Q484.FourierCut.Support

open Filter Topology

namespace Q484.FourierCut
noncomputable section

variable {d : ℕ} (U : Set (Fin d → ℝ)) (η : ℝ)

def buffer (x : Fin d → ℝ) : ℂ :=
  ↑(max 0 (min 1 ((Metric.infDist x Uᶜ - 7 * η / 4) / (η / 2))))

theorem buffer_continuous : Continuous (buffer U η) := by
  unfold buffer
  exact Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min
    (((Metric.continuous_infDist_pt Uᶜ).sub continuous_const).div_const _)))

theorem buffer_norm_le_one (x : Fin d → ℝ) : ‖buffer U η x‖ ≤ 1 := by
  rw [buffer, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

variable {η} {r : ℝ} {q : ℕ} {x : Fin d → ℝ}

private theorem box_dist {y : Fin d → ℝ} (hr : 0 < r)
    (hq : (q : ℝ) * r ≤ η / 2) (hy : ∀ i, |y i - x i| ≤ (q : ℝ) * r) :
    dist y x ≤ η / 2 := by
  rw [dist_eq_norm]
  apply le_trans _ hq
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simpa [Real.norm_eq_abs] using hy i

theorem axesAvg_buffer_zero_nhds (hη : 0 < η) (hr : 0 < r)
    (hq : (q : ℝ) * r ≤ η / 2) (hx : Metric.infDist x Uᶜ ≤ η) :
    ∀ᶠ z in 𝓝 x, axesAvg r q (List.finRange d) (buffer U η) z = 0 := by
  filter_upwards [Metric.ball_mem_nhds x (by positivity : 0 < η / 4)] with z hz
  change dist z x < η / 4 at hz
  apply axesAvg_const_box hr
  intro y hy
  have h : Metric.infDist y Uᶜ ≤ 7 * η / 4 := by
    linarith [Metric.infDist_le_infDist_add_dist (s := Uᶜ) (x := y) (y := x),
      dist_triangle y z x, box_dist hr hq hy]
  have h' : (Metric.infDist y Uᶜ - 7 * η / 4) / (η / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity)
  rw [buffer, max_eq_left ((min_le_right _ _).trans h'), Complex.ofReal_zero]

theorem axesAvg_buffer_one_nhds (hη : 0 < η) (hr : 0 < r)
    (hq : (q : ℝ) * r ≤ η / 2) (hx : 3 * η ≤ Metric.infDist x Uᶜ) :
    ∀ᶠ z in 𝓝 x, axesAvg r q (List.finRange d) (buffer U η) z = 1 := by
  filter_upwards [Metric.ball_mem_nhds x (by positivity : 0 < η / 4)] with z hz
  change dist z x < η / 4 at hz
  apply axesAvg_const_box hr
  intro y hy
  have h : 9 * η / 4 ≤ Metric.infDist y Uᶜ := by
    have he := Metric.infDist_le_infDist_add_dist (s := Uᶜ) (x := x) (y := y)
    rw [dist_comm x y] at he
    linarith [dist_triangle y z x, box_dist hr hq hy]
  have h' : 1 ≤ (Metric.infDist y Uᶜ - 7 * η / 4) / (η / 2) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  rw [buffer, min_eq_left h', max_eq_right zero_le_one, Complex.ofReal_one]

end
end Q484.FourierCut

