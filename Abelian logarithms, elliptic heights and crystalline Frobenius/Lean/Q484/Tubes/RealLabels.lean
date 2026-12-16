import Mathlib

namespace Q484.Tubes

lemma analytic_real_labels {d : ℕ} {x : Fin d → ℝ} {h : (Fin d → ℂ) → ℂ}
    (ha : AnalyticAt ℂ h (fun i => (x i : ℂ))) :
    AnalyticAt ℝ (fun y : Fin d → ℝ => h (fun i => (y i : ℂ))) x := by
  have hc : AnalyticAt ℝ (fun y : Fin d → ℝ => (fun i => (y i : ℂ))) x := by
    exact (ContinuousLinearMap.pi (fun i => Complex.ofRealCLM.comp
      (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ))).analyticAt x
  have hr : AnalyticAt ℝ h (fun i => (x i : ℂ)) := ha.restrictScalars
  exact hr.comp hc

end Q484.Tubes
