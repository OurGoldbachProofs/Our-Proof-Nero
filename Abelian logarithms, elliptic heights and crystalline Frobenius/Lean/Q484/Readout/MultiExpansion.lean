import Q484.Readout.CollectWords
import Q484.Readout.AnalyticExpansion

namespace Q484.Readout

theorem analyticMultiExpansion {d : ℕ} {f : (Fin d → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ (a : (Fin d → ℕ) → ℂ) (r : ℝ), 0 < r ∧ ∀ z : Fin d → ℂ, ‖z‖ < r →
      HasSum (fun k => a k * ∏ i, z i ^ k i) (f z) := by
  obtain ⟨a,r,hr,h⟩ := analyticWordExpansion hf
  exact ⟨collectWords a,r,hr,fun z hz => collectWords_hasSum a z (h z hz)⟩

end Q484.Readout
