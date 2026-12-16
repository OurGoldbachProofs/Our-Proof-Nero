import Q484.Spectral.PlanarGridData
import Q484.Spectral.ATG

namespace Q484.Perimeter
open Q484.Spectral Real Filter MeasureTheory Topology
open scoped Classical
noncomputable section

/-! Appendix B.1. The correction coefficient in the unaugmented grid is
the full entry cost A. In particular it is independent of the price gap. -/

set_option maxHeartbeats 2000000 in
theorem planarGridSharp (w M A L a b : ℝ) (hM : 0 ≤ M) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : a+b ≤ 2/3)
    (samples : ∀ l u : ℝ, a < l → b < u → l+u < 1 →
      Nonempty (PlanarGridData w M A L l u)) :
    w ≤ M + (a+b)*A + L*patternEntropy (a+b) := by
  apply planarOfSweep w M A L a b hL (add_nonneg ha hb) hr
  intro l u hl hu hlu
  obtain ⟨G⟩ := samples l u hl hu hlu
  let F := G.toMesh
  letI := F.finite
  let C := 2 * meshLoad F.P 0
  let B := meshFluxCoefficient F.P directionMeasure
  refine ⟨max C B, ?_⟩
  intro δ hδ
  obtain ⟨T,admissible,hT,boundary,sample⟩ := F.sample δ hδ
  obtain ⟨loss,small,bound⟩ := meshBoundaryTransfer F.P F.x F.origin direction F.i
    directionMeasure hδ admissible boundary F.b F.q F.ε l u M A L T F.sites F.dimensions
    F.positive F.error F.small F.divisible (ha.trans hl.le) (hb.trans hu.le)
    hM hA hL hT sample
  have lower := meshFluxLower F.P F.x F.origin direction F.i F.nonempty _
    directionFlip_preserving direction_flip
    (fun v => directionIntegrable _ (fun b => (direction_continuous b v).continuousOn))
    F.integrable F.member F.largest F.measurable direction_sub_le w F.weight δ hδ
  refine ⟨sweepOfUniformGrid F.r w M A L l u (max C B) δ T hT
    (ha.trans hl.le) (hb.trans hu.le) (meshFlux F.P F.x F.origin direction F.i directionMeasure δ)
    loss small ?_ ?_⟩
  · filter_upwards [lower] with R hR
    rw [← sub_le_iff_le_add, ← mul_sub]
    exact (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_right C B) hδ.le) _)
      (by positivity)).trans hR
  · filter_upwards [bound] with R hR
    exact hR.trans (add_le_add (gridUniformCost_mono (ha.trans hl.le) (hb.trans hu.le)
      hδ.le (le_max_left C B)) le_rfl)

/-- The arithmetic and the uniform bound enter only in the production of
the samples. The grid-to-entropy step does not divide by the norm of Z. -/
theorem frobeniusGridSharp {ι : Type} [Fintype ι] [Nonempty ι]
    (Y Z G : ι → ℝ) (b q : ℕ) (w M diam L : ℝ)
    (hM : 0 ≤ M) (hd : 0 ≤ diam) (hL : 0 ≤ L) :
    let a := log (1 + 3 * (frob (Y - Z - G) / frob Y)) / log 2
    let c := (b : ℝ) / (b + (q : ℝ))
    let A := diam * (log (Fintype.card ι) / log 2)
    a + c ≤ 2/3 →
    (∀ l u : ℝ, a < l → c < u → l+u < 1 → Nonempty (PlanarGridData w M A L l u)) →
    w ≤ M + (a+c)*A + L*patternEntropy (a+c) := by
  intro a c A hr samples
  have he : 0 ≤ frob (Y - Z - G) / frob Y := div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have ha : 0 ≤ a := div_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity)))
    (log_nonneg (by norm_num))
  have hc : 0 ≤ c := by unfold c; positivity
  have hi : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)
  exact planarGridSharp w M A L a c hM
    (mul_nonneg hd (div_nonneg (log_nonneg hi) (log_nonneg (by norm_num)))) hL ha hc hr samples

end
end Q484.Perimeter
