import Mathlib

namespace Q484.Spectral

variable {ι : Type*}

/-- Lines 4856–4862. Include the final identity edge in the same sum.
Here C and H are the logarithms of the two index sizes. -/
theorem chainCostBound (s : Finset ι) (cost u len : ι → ℝ) (C H γ ε : ℝ)
    (hstep : ∀ i ∈ s, cost i ≤ u i * C + len i * H + len i * ε)
    (hu : ∑ i ∈ s, u i = 1) (hlen : ∑ i ∈ s, len i = 1 + 2 * γ) :
    ∑ i ∈ s, cost i ≤ C + H + 2 * γ * H + (1 + 2 * γ) * ε := by
  calc
    _ ≤ ∑ i ∈ s, (u i * C + len i * H + len i * ε) := Finset.sum_le_sum hstep
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.sum_mul, ← Finset.sum_mul, hu, hlen]
      ring

/-- Lines 4833–4863. The ideal estimate may lose δ, the dimension
bound may lose ε, and each transport step may lose its length times ε. -/
theorem chainCostSaving (s : Finset ι) (cost u len : ι → ℝ) (C H γ ε : ℝ)
    (hstep : ∀ i ∈ s, cost i ≤ u i * C + len i * H + len i * ε)
    (hu : ∑ i ∈ s, u i = 1) (hlen : ∑ i ∈ s, len i = 1 + 2 * γ)
    (scale data ideal δ : ℝ) (hγ : 0 ≤ γ)
    (hdim : C + H ≤ scale + data + ε) (hgap : 1 ≤ scale - 2 * H)
    (hideal : (1 + γ) * scale + data - δ ≤ ideal)
    (hslack : ε + (1 + 2 * γ) * ε + δ ≤ γ / 2) :
    ∑ i ∈ s, cost i ≤ ideal - γ / 2 := by
  refine (chainCostBound s cost u len C H γ ε hstep hu hlen).trans ?_
  linarith only [hdim, hideal, hslack, mul_le_mul_of_nonneg_left hgap hγ]

end Q484.Spectral
