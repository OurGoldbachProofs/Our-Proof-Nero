import Q484.Tubes.Slice
import Q484.Tubes.AnalyticDirection
import Q484.Tubes.Direction

namespace Q484.Tubes
open MeasureTheory Metric Filter Topology

theorem analytic_box {d g : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (hd : Module.finrank ℂ V = g+1)
    (P : (Fin d → ℝ) ≃L[ℝ] V)
    (f : (Fin d → ℝ) → ℝ) (hf : Measurable f)
    (y : Fin d → ℝ) (h : V → ℂ) (ha : AnalyticAt ℂ h (P y))
    (hn : ¬ h =ᶠ[𝓝 (P y)] 0)
    (w : (Fin d → ℝ) → ℝ) (hw : ContinuousAt w y) (hp : 0 < w y)
    (he : ∀ᶠ z in 𝓝 y, f z = w z * ‖h (P z)‖) :
    ∃ chart : Box (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) (Fin g → ℂ) f,
      y ∈ interior chart.domain := by
  obtain ⟨e,hn'⟩ := exists_nonzero_direction hd ha hn
  let E := P.trans (e.toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv
  refine slice_box volume f hf y E (h ∘ e.symm) (half_pos hp) ?_
    (analytic_direction e ha) hn'
  have hsmall := hw.eventually (lt_mem_nhds (half_lt_self hp))
  have ht : Tendsto E.symm (𝓝 (E y)) (𝓝 y) := by
    simpa using (E.symm.continuous.tendsto (E y))
  filter_upwards [ht.eventually (he.and hsmall)] with p hpp
  rw [hpp.1]
  have id : P (E.symm p) = e.symm p := P.apply_symm_apply _
  rw [id]
  exact mul_le_mul_of_nonneg_right (le_of_lt hpp.2) (norm_nonneg _)

end Q484.Tubes

