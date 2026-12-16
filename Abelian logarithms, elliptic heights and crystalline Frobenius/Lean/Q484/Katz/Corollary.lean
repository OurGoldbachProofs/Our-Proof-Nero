import Q484.Katz.Identification
import Q484.Katz.Separation
import Q484.Katz.Example
import Q484.Katz.Weierstrass

namespace Q484.Katz.ShortFamily

variable {F K : Type*} [Field F] [NormedField K] [Algebra F K]
    [CharZero F] [CharZero K] [IsAlgClosed K] (D : ShortFamily F K)

/-- The (7.5) curve has the given invariant, and a zero of the value
in (7.1) gives the zero predicate used by the family argument. -/
theorem zero_of_formula (hs : D.slopeZero) {j : K} (h0 : j ≠ 0) (h1728 : j ≠ 1728)
    (ho : D.ordinary (shortG₂ j) (shortG₃ j))
    (hz : unitCoordinate (D.frob (shortG₂ j) (shortG₃ j)) (0 / 12)) :
    D.zeroAt j ∧ (letI := shortCurve_elliptic h0 h1728; (shortCurve j).j = j) := by
  refine ⟨?_, shortCurve_j h0 h1728⟩
  have h := (D.identify hs ho hz).symm
  simpa [zeroAt,h0,h1728] using
    (show D.zeroModel (shortG₂ j) (shortG₃ j) from ⟨ho,h⟩)

theorem isogeny (hs : D.slopeZero) (tr : D.transport) (sample : D.sampling)
    (sb83 : ∀ j, D.zeroAt j → j ≠ 0 → j ≠ 1728 →
      D.scalarEnd (shortG₂ j) (shortG₃ j))
    (EndQ : K → Type*) [∀ t, Field (EndQ t)] [∀ t, Algebra ℚ (EndQ t)]
    (isog : K → K → Prop)
    (sb810 : ∀ j k, D.zeroAt j → D.zeroAt k → j ≠ k → isog j k →
      IsAlgebraic ℚ j ∧ IsAlgebraic ℚ k)
    (conjugate : ∀ j k, isog j k → Nonempty (EndQ j ≃ₐ[ℚ] EndQ k))
    (i : EndQ 1728) (hi : i ^ 2 = -1)
    (w : EndQ 0) (hw : w ^ 2 = -3)
    (span : ∀ x : EndQ 0, ∃ a b : ℚ,
      x = algebraMap ℚ (EndQ 0) a + algebraMap ℚ (EndQ 0) b * w)
    {j k : K} (hj : D.zeroAt j) (hk : D.zeroAt k) (hne : j ≠ k) :
    ¬ isog j k :=
  separate_ordinary_zeros EndQ isog hne (sb810 j k hj hk hne)
    (D.zero_transcendental tr sample (D.slope_eigen hs) sb83 hj)
    (D.zero_transcendental tr sample (D.slope_eigen hs) sb83 hk)
    (conjugate j k) i hi w hw span

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem j11 [Algebra ℚ_[11] K] (hs : D.slopeZero) (tr : D.transport)
    (sample : D.sampling)
    (sb83 : ∀ j, D.zeroAt j → j ≠ 0 → j ≠ 1728 →
      D.scalarEnd (shortG₂ j) (shortG₃ j))
    (j : ℚ_[11]) (disc : ∃ z : ℤ_[11], j = 7 + 11 * (z : ℚ_[11]))
    (ho : D.ordinary (shortG₂ (algebraMap ℚ_[11] K j)) (shortG₃ (algebraMap ℚ_[11] K j)))
    (hz : unitCoordinate (D.frob (shortG₂ (algebraMap ℚ_[11] K j))
      (shortG₃ (algebraMap ℚ_[11] K j))) (0 / 12)) : Transcendental ℚ j := by
  apply D.eleven tr sample (D.slope_eigen hs) sb83 j disc
  obtain ⟨z,rfl⟩ := disc
  obtain ⟨h0,h1728⟩ := elevenAvoidsMap K z
  exact (D.zero_of_formula hs h0 h1728 ho hz).1

end Q484.Katz.ShortFamily
