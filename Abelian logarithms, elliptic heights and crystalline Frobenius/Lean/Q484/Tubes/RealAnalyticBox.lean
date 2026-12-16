import Q484.Tubes.RealDirection
import Q484.Tubes.RealSlice

namespace Q484.Tubes
open MeasureTheory Metric Filter Topology

theorem real_analytic_box {g : ℕ}
    (f : (Fin (g+1) → ℝ) → ℝ) (hf : Measurable f)
    (y : Fin (g+1) → ℝ) (h : (Fin (g+1) → ℂ) → ℂ)
    (ha : AnalyticAt ℂ h (complexify y)) (hn : ¬ f =ᶠ[𝓝 y] 0)
    (w : (Fin (g+1) → ℝ) → ℝ) (hw : ContinuousAt w y) (hp : 0 < w y)
    (he : ∀ᶠ z in 𝓝 y, f z = w z * ‖h (complexify z)‖) :
    ∃ chart : RealBox (Measure.pi (fun _ : Fin (g+1) => (volume : Measure ℝ))) (Fin g → ℝ) f,
      y ∈ interior chart.domain := by
  have hne : ¬ (h ∘ complexify) =ᶠ[𝓝 y] 0 := by
    intro hzero
    apply hn
    filter_upwards [he,hzero] with z hz hz'
    change h (complexify z) = 0 at hz'
    simp [hz,hz']
  obtain ⟨e,H,heq,ha',hn'⟩ := real_direction y h ha hne
  refine real_slice_box volume f hf y e H (half_pos hp) ?_ ha' hn'
  have hsmall := hw.eventually (lt_mem_nhds (half_lt_self hp))
  have ht : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
    simpa using (e.symm.continuous.tendsto (e y))
  filter_upwards [ht.eventually (he.and hsmall)] with p hpp
  rw [hpp.1, heq]
  exact mul_le_mul_of_nonneg_right (le_of_lt hpp.2) (norm_nonneg _)

end Q484.Tubes
