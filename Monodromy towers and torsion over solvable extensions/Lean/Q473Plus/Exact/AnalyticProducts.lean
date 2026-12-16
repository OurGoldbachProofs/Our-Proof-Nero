import Q473Plus.Exact.AnalyticLog

namespace Q473Plus.Exact
open NormedSpace Q473Plus.Cad Filter Topology
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A]

theorem analyticProducts (hr : 0 < (expSeries ℚ_[p] A).radius) :
    AnalyticAt ℚ_[p] (fun z : A × A => matrixLog hr (exp z.1 * exp z.2)) 0 ∧
    AnalyticAt ℚ_[p] (fun z : A × A =>
      matrixLog hr (exp z.1 * exp z.2 * exp (-z.1) * exp (-z.2))) 0 := by
  have e : AnalyticAt ℚ_[p] (exp : A → A) 0 :=
    analyticAt_exp_of_mem_ball 0 (by simpa only [Metric.mem_eball,edist_self] using hr)
  have a : AnalyticAt ℚ_[p] (fun z : A × A => z.1) 0 := analyticAt_fst
  have b : AnalyticAt ℚ_[p] (fun z : A × A => z.2) 0 := analyticAt_snd
  have prod : AnalyticAt ℚ_[p] (fun z : A × A => exp z.1 * exp z.2) 0 :=
    (e.comp_of_eq a rfl).mul (e.comp_of_eq b rfl)
  have comm : AnalyticAt ℚ_[p] (fun z : A × A =>
      exp z.1 * exp z.2 * exp (-z.1) * exp (-z.2)) 0 :=
    (prod.mul (e.comp_of_eq a.neg (neg_zero : -(0 : A) = 0))).mul
      (e.comp_of_eq b.neg (neg_zero : -(0 : A) = 0))
  exact ⟨(analyticMatrixLog hr).comp_of_eq prod (by simp),
    (analyticMatrixLog hr).comp_of_eq comm (by simp)⟩

theorem analyticAtOrigin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
    (f : E → A) (h : AnalyticAt ℚ_[p] f 0) :
    ∃ F : FormalMultilinearSeries ℚ_[p] E A,
      ∀ᶠ x in 𝓝 (0 : E), HasSum (fun n => F n fun _ => x) (f x) := by
  obtain ⟨F,r,hF⟩ := h
  refine ⟨F,Filter.eventually_of_mem (Metric.eball_mem_nhds 0 hF.r_pos) ?_⟩
  intro x hx
  simpa only [zero_add] using hF.hasSum hx

theorem analyticRemainders (hr : 0 < (expSeries ℚ_[p] A).radius)
    (linear quadratic : A × A → A)
    (ha : AnalyticAt ℚ_[p] linear 0) (hb : AnalyticAt ℚ_[p] quadratic 0) :
    ∃ F G : FormalMultilinearSeries ℚ_[p] (A × A) A, ∀ᶠ z in 𝓝 (0 : A × A),
      HasSum (fun n => F n fun _ => z)
        (matrixLog hr (exp z.1 * exp z.2) - linear z) ∧
      HasSum (fun n => G n fun _ => z)
        (matrixLog hr (exp z.1 * exp z.2 * exp (-z.1) * exp (-z.2)) - quadratic z) := by
  obtain ⟨hp,hc⟩ := analyticProducts hr
  obtain ⟨F,hF⟩ := analyticAtOrigin _ (hp.sub ha)
  obtain ⟨G,hG⟩ := analyticAtOrigin _ (hc.sub hb)
  exact ⟨F,G,hF.and hG⟩

end Q473Plus.Exact
