import Q484.Quant.SmallInput

namespace Q484.Quant

variable {ι M : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField M] [CharZero M] [IsUltrametricDist M]

/-- The single exceptional sequence at degree d*r suffices for both
the integral and bounded coefficient-field assertions. -/
theorem field_or_small_input (z : ι → M) (hz : AlgebraicIndependent ℚ z)
    (p : ℕ) (hp : p.Prime)
    (hnorm : ∀ x : ℤ, ‖(x : M)‖ = (padicNorm p (x : ℚ) : ℝ))
    {r d : ℕ} (hr : 0 < r) (hd : 0 < d) {E : ℝ}
    (he : criticalExponent (Fintype.card ι) (d*r) < E) :
    (IntegralMeasure z (d*r) E ∧ FieldMeasure z r d E) ∨
    ∃ x : QuantitativeInput (d*r) (stoppingDimension (Fintype.card ι) (d*r)) E z,
      x.SmallValue := by
  rcases integral_or_small_input z hz p hp hnorm (Nat.mul_pos hd hr) he with h | h
  · have hE : 0 < E := lt_of_le_of_lt (by unfold criticalExponent; positivity) he
    exact Or.inl ⟨h,h.toField hE⟩
  · exact Or.inr h

end Q484.Quant
