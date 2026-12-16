import Q484.Stopping.TargetScale
import Q484.Stopping.TargetSpan
import Q484.Main.UniformGraphs

namespace Q484.Stopping
open Q484.Main Q484.Scales Q484.Readout Filter
open scoped Classical

set_option maxHeartbeats 2200000 in
theorem selected_target {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ}
    {p b d : ℕ} {j q : ℕ → ℕ} (hb : 0 < b)
    (hs : ∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r)) (a : ℝ) :
    ∀ᶠ r in atTop,
      let F := stageSystem k τ U v d (level b d) (cutoff b) r (j r)
      let P := primeWindowSet (window b r (j r))
      let m := sampledIndex F P (q r)
      let D := degree b r (j r)
      ∀ {w : ℕ} (A : Matrix (Fin k → Letter ι) (Fin w) ℤ),
      equationSpace ℚ F = Submodule.span ℚ (Set.range fun i => fun y => (A y i : ℚ)) →
      ∃ u : Fin w → ℂ, ∀ g,
        ‖sample k τ U v g - ∑ i, (A g i : ℂ) * u i‖ * (2:ℝ)^(m^3) ≤
          (2:ℝ)^(-4 * precision a m D) / 2 := by
  filter_upwards [hs,target_scale (selected_scales hb hs).1 a] with r sel scale
  intro F P m D w A hQ
  let n := stageSize d (level b d r) (j r)
  obtain ⟨_,_,_,_,hm,_⟩ := sel.sampling
  have hp : 0 < ((2:ℝ)^(n^5))⁻¹ := by positivity
  have hnear := sel.close.trans_lt (show ((2:ℝ)^(n^5))⁻¹ < 2*((2:ℝ)^(n^5))⁻¹ by linarith)
  obtain ⟨x,hx,he⟩ := (Metric.infDist_lt_iff ⟨0,(equationSpace ℂ F).zero_mem⟩).mp hnear
  rw [dist_eq_norm] at he
  obtain ⟨u,hu⟩ := target_span A hQ x hx
  refine ⟨u, fun g => ?_⟩
  rw [← hu g]
  exact (mul_le_mul_of_nonneg_right
    ((norm_le_pi_norm (sample k τ U v - x) g).trans he.le)
    (by positivity : 0 ≤ (2:ℝ)^(m^3))).trans (scale n hm)

end Q484.Stopping
