import Mathlib

namespace Q484.Readout

/-- Conjugate pairing of Gaussian integer coefficients, lines 4792–4793. -/
theorem pairIntegral (p : Polynomial ℂ)
    (hp : ∀ i, ∃ a b : ℤ, p.coeff i = (a : ℂ) + (b : ℂ) * Complex.I)
    (i : ℕ) :
    ∃ n : ℤ, (p + p.map (starRingEnd ℂ)).coeff i = (n : ℂ) := by
  obtain ⟨a, b, h⟩ := hp i
  refine ⟨a + a, ?_⟩
  rw [Polynomial.coeff_add, Polynomial.coeff_map, h, map_add, map_mul,
    map_intCast, map_intCast, Complex.conj_I, Int.cast_add]
  ring

end Q484.Readout
