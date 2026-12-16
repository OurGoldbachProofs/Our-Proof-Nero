import Q473Plus.Cad.MatrixLog

namespace Q473Plus.Exact
open NormedSpace Q473Plus.Cad Filter Topology
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A]

theorem analyticMatrixLog (hr : 0 < (expSeries ℚ_[p] A).radius) :
    AnalyticAt ℚ_[p] (matrixLog hr) 1 := by
  have h : AnalyticAt ℚ_[p] (exp : A → A) 0 :=
    analyticAt_exp_of_mem_ball 0 (by simpa only [Metric.mem_eball,edist_self] using hr)
  have e := exp_strict hr
  have a : AnalyticAt ℚ_[p] (matrixLog hr) (exp (0 : A)) :=
    (e.toOpenPartialHomeomorph exp).analyticAt_symm'
      (i := ContinuousLinearEquiv.refl ℚ_[p] A)
      e.mem_toOpenPartialHomeomorph_source h e.hasFDerivAt.fderiv
  rwa [exp_zero] at a

theorem analyticLogSeries (hr : 0 < (expSeries ℚ_[p] A).radius) :
    ∃ F : FormalMultilinearSeries ℚ_[p] A A,
      ∀ᶠ x in 𝓝 (0 : A), HasSum (fun n => F n fun _ => x) (matrixLog hr (1+x)) := by
  obtain ⟨F,r,h⟩ := analyticMatrixLog hr
  exact ⟨F,Filter.eventually_of_mem (Metric.eball_mem_nhds 0 h.r_pos)
    (fun _ hx => h.hasSum hx)⟩

end Q473Plus.Exact
