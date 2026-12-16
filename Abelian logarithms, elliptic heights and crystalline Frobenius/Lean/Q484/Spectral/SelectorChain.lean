import Q484.Spectral.Selector
import Q484.Spectral.Cost

namespace Q484.Spectral

open Real

/- Lines 4830–4863 and 5220–5230. The last edge carries the identity.
Only the other edges use the two-term spectral inequality. C and H are
the binary logarithms of the two index sizes. -/
set_option maxRecDepth 4096 in
theorem selectorChainCostSaving {ι : Type*} (s : Finset ι) (last : ι)
    (cost u len a main corr : ι → ℝ) (U C H γ scale data ideal δ : ℝ)
    (hU : 4 ≤ U) (hc : C ≤ U)
    (hlast : cost last ≤ u last * C + len last * H) (hn : 0 ≤ len last)
    (hl : ∀ i ∈ s, i ≠ last → (U ^ 4)⁻¹ ≤ len i)
    (hu : ∀ i ∈ s, i ≠ last → u i ≤ len i)
    (hd : ∀ i ∈ s, i ≠ last → len i - u i ≤ 2 * (U ^ 20)⁻¹)
    (ha : ∀ i ∈ s, i ≠ last → 0 ≤ a i)
    (hscale : ∀ i ∈ s, i ≠ last → a i ≤ 2 * len i)
    (hm : ∀ i ∈ s, i ≠ last → main i ≤ u i * C + len i * H)
    (hr : ∀ i ∈ s, i ≠ last →
      corr i ≤ len i * (1 + C + H - 500 * (log U / log 2)) + 2 * (U ^ 20)⁻¹ * C)
    (hs : ∀ i ∈ s, i ≠ last → 0 < a i → exp (cost i * log 2 / a i) ≤
      exp (main i * log 2 / a i) + exp (corr i * log 2 / a i))
    (hz : ∀ i ∈ s, i ≠ last → a i = 0 → cost i ≤ max (main i) (corr i))
    (hproj : ∑ i ∈ s, u i = 1) (hlen : ∑ i ∈ s, len i = 1 + 2 * γ)
    (hγ : 0 ≤ γ) (hdim : C + H ≤ scale + data + (U ^ 100)⁻¹)
    (hgap : 1 ≤ scale - 2 * H) (hideal : (1 + γ) * scale + data - δ ≤ ideal)
    (hslack : (U ^ 100)⁻¹ + (1 + 2 * γ) * (U ^ 100)⁻¹ + δ ≤ γ / 2) :
    ∑ i ∈ s, cost i ≤ ideal - γ / 2 := by
  refine chainCostSaving s cost u len C H γ (U ^ 100)⁻¹ ?_ hproj hlen
    scale data ideal δ hγ hdim hgap hideal hslack
  intro i hi
  by_cases he : i = last
  · subst i
    exact hlast.trans (le_add_of_nonneg_right (mul_nonneg hn (by positivity)))
  · exact selectorStep hU (hl i hi he) (hu i hi he) (hd i hi he) hc
      (ha i hi he) (hscale i hi he) (hm i hi he) (hr i hi he)
      (hs i hi he) (hz i hi he)

end Q484.Spectral
