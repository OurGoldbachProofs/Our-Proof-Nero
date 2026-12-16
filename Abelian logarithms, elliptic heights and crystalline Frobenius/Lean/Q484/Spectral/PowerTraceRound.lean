import Q484.Spectral.PowerTraceError
import Q484.Spectral.SampleTraceRound

namespace Q484.Spectral

open scoped Classical

/-- Section 13, case (1). The Frobenius discrepancy after taking the
number-field trace, rounding the selected powers and truncating the result. -/
theorem power_trace_to_dyadic {K ι : Type*} [Field K] [NumberField K] [Fintype ι]
    (a b : K →ₐ[ℚ] ℂ) (T : ι → K)
    (Z : (K →ₐ[ℚ] ℂ) → ι → ℂ) (ξ : K) (t : ℕ)
    (s : Finset (K →ₐ[ℚ] ℂ)) (Y : (Fin t → ι) → ℝ)
    (powers : (Fin t → ι) → Finset ℤ) (c : (Fin t → ι) → ℤ → ℤ) (m : ℕ)
    (δ r R M ε η : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (he : 0 ≤ ε)
    (hY : ‖realToArray Y - (1/2 : ℂ) •
      (tracePower (a ∘ T) t + tracePower (b ∘ T) t)‖ ≤ δ)
    (hsmall : ∀ i ∉ s, ‖i ξ - ((if i = a then (1/2 : ℂ) else 0) +
        (if i = b then (1/2 : ℂ) else 0))‖ ≤ r)
    (hT : ∀ i : K →ₐ[ℚ] ℂ, arrayNorm (i ∘ T) ≤ M)
    (ha : a ∉ s) (hb : b ∉ s)
    (hlarge : ∀ i ∈ s, ‖i ξ‖ ≤ R)
    (hZ : ∀ i ∈ s, arrayNorm (Z i) ≤ M)
    (happrox : ∀ i ∈ s, arrayNorm ((i ∘ T) - Z i) ≤ ε)
    (hround : ‖(-(∑ i ∈ s, i ξ • tracePower (Z i) t)) -
      realToArray (fun j => ∑ k ∈ powers j, (c j k : ℝ) * (2 : ℝ) ^ k)‖ ≤ η) :
    frob (Y - (fun j => dyadicTrunc (powers j) (c j) m) -
      (fun j => (Algebra.trace ℚ K (ξ * ∏ k, T (j k)) : ℝ))) ≤
      δ + (Fintype.card (K →ₐ[ℚ] ℂ) : ℝ) *
        (r * M ^ t + R * ((t : ℝ) * M ^ (t-1) * ε)) + η +
        Real.sqrt ((∑ j, (∑ k ∈ powers j, |(c j k : ℝ)|) ^ 2) /
          (2 ^ (m + 1)) ^ 2) := by
  exact trace_to_dyadic_error Y (fun j => ξ * ∏ k, T (j k)) _ powers c m _ η
    (power_trace_error a b T Z ξ t s (realToArray Y) δ r R M ε hr hR hM he
      hY hsmall hT ha hb hlarge hZ happrox) hround

end Q484.Spectral
