import Q484.FourierCut.Buffer

namespace Q484.FourierCut

open Filter Topology

variable {d q : ℕ} {η r B ρ δ : ℝ}
    {U : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → ℂ}

noncomputable def chartCut (U : Set (Fin d → ℝ)) (η r : ℝ) (q : ℕ)
    (F : (Fin d → ℝ) → ℂ) : (Fin d → ℝ) → ℂ :=
  F * axesAvg r q (List.finRange d) (buffer U η)

theorem chartCut_zero (hη : 0 < η) (hr : 0 < r) (hq : (q : ℝ) * r ≤ η / 2)
    {x : Fin d → ℝ} (hx : Metric.infDist x Uᶜ ≤ η) :
    chartCut U η r q F =ᶠ[𝓝 x] (fun _ => 0) := by
  filter_upwards [axesAvg_buffer_zero_nhds U hη hr hq hx] with y hy
  simp only [chartCut, Pi.mul_apply, hy, mul_zero]

theorem chartCut_recover (hη : 0 < η) (hr : 0 < r) (hq : (q : ℝ) * r ≤ η / 2)
    {x : Fin d → ℝ} (hx : 3 * η ≤ Metric.infDist x Uᶜ) :
    chartCut U η r q F =ᶠ[𝓝 x] F := by
  filter_upwards [axesAvg_buffer_one_nhds U hη hr hq hx] with y hy
  simp only [chartCut, Pi.mul_apply, hy, mul_one]

theorem chartCut_continuous (hη : 0 < η) (hr : 0 < r) (hq : (q : ℝ) * r ≤ η / 2)
    (hc : ∀ x, η < Metric.infDist x Uᶜ → ContinuousAt F x) :
    Continuous (chartCut U η r q F) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases le_or_gt (Metric.infDist x Uᶜ) η with hx | hx
  · exact continuousAt_const.congr (chartCut_zero (F := F) hη hr hq hx).symm
  exact (hc x hx).mul (axesAvg_continuous r q (List.finRange d)
    (buffer_continuous U η)).continuousAt

theorem chartCut_norm (hη : 0 < η) (hr : 0 < r) (hq : (q : ℝ) * r ≤ η / 2)
    (hB : 0 ≤ B) (hb : ∀ x, η < Metric.infDist x Uᶜ → ‖F x‖ ≤ B)
    (x : Fin d → ℝ) : ‖chartCut U η r q F x‖ ≤ B := by
  rcases le_or_gt (Metric.infDist x Uᶜ) η with hx | hx
  · rw [(chartCut_zero (F := F) hη hr hq hx).eq_of_nhds, norm_zero]
    exact hB
  rw [chartCut, Pi.mul_apply, norm_mul]
  exact (mul_le_mul (hb x hx)
    (axesAvg_norm_le hr q (List.finRange d) (buffer_norm_le_one U η) x)
    (norm_nonneg _) hB).trans_eq (mul_one B)

theorem chartCut_support (hη : 0 < η) (hr : 0 < r) (hq : (q : ℝ) * r ≤ η / 2)
    (hu : ∀ x ∈ U, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ)
    (x : Fin d → ℝ) (hn : chartCut U η r q F x ≠ 0) :
    ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ := by
  apply hu
  by_contra h
  have hz : Metric.infDist x Uᶜ ≤ η := by
    rw [Metric.infDist_zero_of_mem (show x ∈ Uᶜ from h)]
    exact hη.le
  exact hn (chartCut_zero (F := F) hη hr hq hz).eq_of_nhds

theorem chartCut_axis (hη : 0 < η) (hr : 0 < r) (hq : (q : ℝ) * r ≤ η / 2)
    (hB : 0 ≤ B)
    (han : ∀ (y : Fin d → ℝ) (i : Fin d) (t : ℝ),
      η < Metric.infDist (y + Pi.single i t) Uᶜ →
      ∃ G : ℂ → ℂ, DiffContOnCl ℂ G (Metric.ball (t : ℂ) ρ) ∧
        (∀ z ∈ Metric.sphere (t : ℂ) ρ, ‖G z‖ ≤ B) ∧
        (fun s : ℝ => F (y + Pi.single i s)) =ᶠ[𝓝 t] (fun s : ℝ => G s))
    (y : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    ∃ G : ℂ → ℂ, DiffContOnCl ℂ G (Metric.ball (t : ℂ) ρ) ∧
      (∀ z ∈ Metric.sphere (t : ℂ) ρ, ‖G z‖ ≤ B) ∧
      (fun s : ℝ => chartCut U η r q F (y + Pi.single i s)) =ᶠ[𝓝 t]
        (fun s : ℝ => G s) *
        (fun s : ℝ => axesAvg r q (List.finRange d) (buffer U η) (y + Pi.single i s)) := by
  rcases le_or_gt (Metric.infDist (y + Pi.single i t) Uᶜ) η with hx | hx
  · refine ⟨fun _ => 0, ?_, fun _ _ => by simpa using hB, ?_⟩
    · exact ⟨differentiableOn_const _, continuousOn_const⟩
    · have hc : Continuous (fun s : ℝ => y + Pi.single i s) :=
        continuous_const.add (axisSingle_continuous i)
      filter_upwards [hc.continuousAt.eventually (chartCut_zero (F := F) hη hr hq hx)]
        with s hs
      exact hs.trans (zero_mul _).symm
  obtain ⟨G, hd, hb, he⟩ := han y i t hx
  refine ⟨G, hd, hb, ?_⟩
  filter_upwards [he] with s hs
  exact congrArg (fun z => z * axesAvg r q (List.finRange d) (buffer U η)
    (y + Pi.single i s)) hs

end Q484.FourierCut
