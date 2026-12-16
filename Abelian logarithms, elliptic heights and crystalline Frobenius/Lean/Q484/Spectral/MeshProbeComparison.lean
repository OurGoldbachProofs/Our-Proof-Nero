import Q484.Spectral.MeshProbeData

namespace Q484.Spectral
open Real Filter MeasureTheory Topology
open scoped Classical
noncomputable section

set_option maxHeartbeats 2000000 in
theorem meshProbeComparison {D : Type} [MeasurableSpace D] (μ : Measure D) [IsFiniteMeasure μ]
    (g : D → (ℝ × ℝ) →ₗ[ℝ] ℝ) (antipode : D → D) (hp : MeasurePreserving antipode μ μ)
    (hanti : ∀ d v, g (antipode d) v = -g d v)
    (hg : ∀ v, Integrable (fun d => g d v) μ)
    (hproj : ∀ d p q, g d p - g d q ≤ cartesianLength p q)
    (w M A L a b : ℝ) (hM : 0 ≤ M) (hA : M ≤ A) (hL : 0 ≤ L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : a+b ≤ 2/3)
    (samples : ∀ η : ℝ, 0 < η → ∃ W : ℝ, 0 ≤ W ∧ ∀ l u : ℝ, a < l → b < u →
      l+u < 1 → Nonempty (MeshProbeData μ g (w+3*W) (M+3*W+η) (A-M) (L+η) l u)) :
    (1-(a+b))*(w-M) ≤ (a+b)*(A-w) + L*patternEntropy (a+b) := by
  apply latticeProbeTwoLosses w M A L a b hL ha hb hr
  intro η hη
  obtain ⟨W,hW,ready⟩ := samples η hη
  refine ⟨W, ?_⟩
  intro l u hl hu hlu
  obtain ⟨F⟩ := ready l u hl hu hlu
  letI := F.finite
  refine ⟨2 * meshLoad F.P 0, meshFluxCoefficient F.P μ,
    mul_nonneg (by norm_num) (meshLoad_nonneg _ _), ?_⟩
  intro δ hδ
  obtain ⟨T,admissible,hT,boundary,sample⟩ := F.sample δ hδ
  obtain ⟨loss,small,bound⟩ := meshBoundaryTransfer F.P F.x F.origin g F.i μ hδ admissible
    boundary F.b F.q F.ε l u (M+3*W+η) (A-M) (L+η) T F.sites F.dimensions
    F.positive F.error F.small F.divisible (ha.trans hl.le) (hb.trans hu.le)
    (by positivity) (sub_nonneg.mpr hA) (add_nonneg hL hη.le) hT sample
  exact ⟨F.r,T,meshFlux F.P F.x F.origin g F.i μ δ,loss,hT,small,
    meshFluxLower F.P F.x F.origin g F.i F.nonempty antipode hp hanti hg F.integrable
      F.member F.largest F.measurable hproj _ F.weight δ hδ,bound⟩

end
end Q484.Spectral
