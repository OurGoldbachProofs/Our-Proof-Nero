import Mathlib

namespace Q484.Signed
open Module PowerSeries

/-- The elementary summand with exponent e contributes the residues of
1, X, ..., X^(e-1). The unit need only have nonzero constant coefficient,
as a p-power may occur before localization at (X). -/
theorem signed_elementary_length {K R V H ι : Type*} [Field K] [CommRing R]
    [Fintype ι] [AddCommGroup V] [Module K V] [AddCommGroup H] [Module K H]
    (e : ι → ℕ) (blocks : Basis (Σ i, Fin (e i)) K V)
    {r : ℕ} (points : Basis (Fin r) K H)
    {ξ u : PowerSeries R} (hu : constantCoeff u ≠ 0)
    (hξ : ξ = (∏ i, X ^ e i) * u) (ho : ξ.order = r) :
    finrank K V = finrank K H := by
  have he : ξ.order = ↑(∑ i, e i) := by
    rw [hξ, Finset.prod_pow_eq_pow_sum]
    refine PowerSeries.order_eq_nat.mpr ⟨?_, ?_⟩
    · simpa [coeff_X_pow_mul'] using hu
    · intro k hk
      simp [coeff_X_pow_mul', not_le.mpr hk]
  have h : ∑ i, e i = r := by exact_mod_cast he.symm.trans ho
  rw [finrank_eq_card_basis blocks, finrank_eq_card_basis points, Fintype.card_sigma]
  simpa using h

end Q484.Signed
