import Q484.Spectral.GridUniformCost
import Q484.Spectral.ProbeAssembly

namespace Q484.Spectral
open Filter Topology

/-- The dimension, mesh cost and flux sequence may depend on the requested
mesh accuracy. The coefficient of the mesh error is fixed before it. -/
theorem latticeProbeLimit (w M A L a b : ℝ) (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : a+b ≤ 2/3)
    (grid : ∀ η : ℝ, 0 < η → ∃ W : ℝ, ∀ l u : ℝ, a < l → b < u → l+u < 1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ →
        ∃ (r : ℕ) (T : ℝ) (flux loss : ℕ → ℝ), 0 ≤ T ∧
          Tendsto (fun R => loss R / (R : ℝ)^(r+2)) atTop (𝓝 0) ∧
          (∀ᶠ (R : ℕ) in atTop, (R : ℝ)^(r+2) * (w+3*W) ≤
            flux R + (R : ℝ)^(r+2) * (C*δ)) ∧
          (∀ᶠ (R : ℕ) in atTop, flux R ≤
            gridUniformCost r R (M+3*W+η) (A-M) (L+η) l u C δ T + loss R)) :
    (1-(a+b))*(w-M) ≤ (a+b)*(A-w) + L*patternEntropy (a+b) := by
  apply planarOfProbe w M A L a b hL (add_nonneg ha hb) hr
  intro η hη
  obtain ⟨W, hW⟩ := grid η hη
  refine ⟨W, ?_⟩
  intro l u hl hu hlu
  obtain ⟨C, _, hC⟩ := hW l u hl hu hlu
  refine ⟨C, ?_⟩
  intro δ hδ
  obtain ⟨r, T, flux, loss, ht, small, mesh, boundary⟩ := hC δ hδ
  exact ⟨sweepOfUniformGrid r (w+3*W) (M+3*W+η) (A-M) (L+η) l u C δ T ht
    (ha.trans hl.le) (hb.trans hu.le) flux loss small mesh boundary⟩

end Q484.Spectral
