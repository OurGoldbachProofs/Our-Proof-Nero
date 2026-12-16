import Q484.Katz.Eleven
import Q484.Katz.Family

namespace Q484.Katz.ShortFamily

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
variable {F K : Type*} [Field F] [Field K] [Algebra F K]
    [CharZero F] [CharZero K] [IsAlgClosed K] [Algebra ℚ_[11] K]

/-- Mohajer, Example 7.7, supplies the ordinary zero on this residue disc.
The conclusion is about the original element of ℚ₁₁. -/
theorem eleven (D : ShortFamily F K) (tr : D.transport) (sample : D.sampling)
    (slope : ∀ x y, D.ordinary x y → D.generator x y ≠ 0 ∧
      ∃ u : K, (D.frob x y).mulVec (D.generator x y) = u • D.generator x y)
    (sb83 : ∀ j, D.zeroAt j → j ≠ 0 → j ≠ 1728 →
      D.scalarEnd (shortG₂ j) (shortG₃ j))
    (j : ℚ_[11]) (disc : ∃ z : ℤ_[11], j = 7 + 11 * (z : ℚ_[11]))
    (hz : D.zeroAt (algebraMap ℚ_[11] K j)) : Transcendental ℚ j := by
  obtain ⟨z,rfl⟩ := disc
  obtain ⟨h0,h1728⟩ := elevenAvoidsMap K z
  intro hj
  apply D.zero_transcendental tr sample slope sb83 hz h0 h1728
  exact (hj.isIntegral.map (IsScalarTower.toAlgHom ℚ ℚ_[11] K)).isAlgebraic

end Q484.Katz.ShortFamily
