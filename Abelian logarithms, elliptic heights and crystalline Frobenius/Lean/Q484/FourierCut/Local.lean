import Q484.FourierCut.Cauchy
import Q484.FourierCut.Product

namespace Q484.FourierCut

open Filter Topology

/-- At points outside the chart, take the local representative to be zero
on a neighbourhood on which the cutoff vanishes. -/
theorem local_product_estimate {q : ℕ} {η B S x : ℝ} {f g : ℝ → ℂ}
    (hη : 0 < η) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hg : ContDiffAt ℝ q g x)
    (bg : ∀ a ≤ q, ‖iteratedDeriv a g x‖ ≤ S ^ a)
    (F : ℂ → ℂ) (hF : DiffContOnCl ℂ F (Metric.ball (x : ℂ) η))
    (bF : ∀ z ∈ Metric.sphere (x : ℂ) η, ‖F z‖ ≤ B)
    (he : f =ᶠ[𝓝 x] (fun t : ℝ => F t) * g) :
    ContDiffAt ℝ q f x ∧ ‖f x‖ ≤ B ∧
      ‖iteratedDeriv q f x‖ ≤ B * ((q : ℝ) / η + S) ^ q := by
  have ha : AnalyticAt ℂ F (x : ℂ) :=
    hF.differentiableOn.analyticAt (Metric.ball_mem_nhds _ hη)
  have hf : ContDiffAt ℝ q (fun t : ℝ => F t) x :=
    (ha.contDiffAt.restrict_scalars ℝ).comp x Complex.ofRealCLM.contDiff.contDiffAt
  have bf : ∀ a ≤ q, ‖iteratedDeriv a (fun t : ℝ => F t) x‖ ≤ B * ((q : ℝ) / η) ^ a :=
    fun _ h => cauchy_real_axis hη hB h hF bF
  refine ⟨(hf.mul hg).congr_of_eventuallyEq he, ?_, ?_⟩
  · rw [he.eq_of_nhds, Pi.mul_apply, norm_mul]
    have hb : ‖F x‖ ≤ B := by simpa using bf 0 (Nat.zero_le _)
    have hc : ‖g x‖ ≤ 1 := by simpa using bg 0 (Nat.zero_le _)
    exact (mul_le_mul hb hc (norm_nonneg _) hB).trans_eq (mul_one B)
  · rw [he.iteratedDeriv_eq]
    exact norm_iteratedDeriv_mul_le hf hg hB (by positivity) hS bf bg

end Q484.FourierCut
