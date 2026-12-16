import Q484.Spectral.SweepThreshold

namespace Q484.Spectral
open Filter Topology

/-- Unnormalised output of the lattice construction, for a fixed mesh.
The three small costs are the log pattern count, the boundary-flux
remainder and any other sublinear transport cost. -/
structure SweepEstimates (w M A L l u C δ : ℝ) where
  scale : ℕ → ℝ
  flux : ℕ → ℝ
  cost : ℕ → ℝ
  correction : ℕ → ℝ
  patternLoss : ℕ → ℝ
  fluxLoss : ℕ → ℝ
  smallPattern : Tendsto (fun R => patternLoss R / scale R) atTop (𝓝 0)
  smallFlux : Tendsto (fun R => fluxLoss R / scale R) atTop (𝓝 0)
  positive : ∀ᶠ R in atTop, 0 < scale R
  range : ∀ᶠ R in atTop, correction R ∈ Set.Icc (0:ℝ) 1 ∧ correction R ≤ l+u
  mesh : ∀ᶠ R in atTop, scale R * w ≤ flux R + scale R * (C*δ)
  boundary : ∀ᶠ R in atTop, flux R ≤ cost R + fluxLoss R
  network : ∀ᶠ R in atTop, cost R ≤ scale R *
    (M + (l+u)*A + L*patternEntropy (correction R) + C*δ) + patternLoss R

theorem planarOfSweep (w M A L a b : ℝ) (hl : 0 ≤ L) (hn : 0 ≤ a+b) (hr : a+b ≤ 2/3)
    (sweep : ∀ l u : ℝ, a < l → b < u → l+u < 1 →
      ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → Nonempty (SweepEstimates w M A L l u C δ)) :
    w ≤ M + (a+b)*A + L*patternEntropy (a+b) := by
  apply sweepEntropyLimit w M A L a b hn hr
  intro t ht hu
  apply sweepThreshold w M A L a b t hl hr ht hu
  intro l u h₁ h₂ h₃
  obtain ⟨C, hc⟩ := sweep l u h₁ h₂ h₃
  refine ⟨2*C, ?_⟩
  intro δ hd
  obtain ⟨E⟩ := hc δ hd
  refine ⟨fun R => E.patternLoss R / E.scale R + E.fluxLoss R / E.scale R,
    E.correction, by simpa only [add_zero] using E.smallPattern.add E.smallFlux, ?_⟩
  filter_upwards [E.positive, E.range, E.mesh, E.boundary, E.network] with R hp hm hf hb hc'
  refine ⟨hm.1, hm.2, ?_⟩
  rw [← add_div, ← sub_le_iff_le_add', le_div_iff₀ hp]
  linarith only [hf, hb, hc']

end Q484.Spectral
