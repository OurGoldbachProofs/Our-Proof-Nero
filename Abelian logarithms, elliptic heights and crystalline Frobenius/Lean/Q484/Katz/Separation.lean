import Q484.Katz.CM
import Q484.Crystal.Katz

namespace Q484.Katz

/-- On the ordinary zero locus, combine SB 8.10 with the two exceptional
endomorphism fields. The isogeny comparison can be given in either direction. -/
theorem separate_ordinary_zeros {K : Type*} [Field K] [CharZero K]
    (EndQ : K → Type*) [∀ t, Field (EndQ t)] [∀ t, Algebra ℚ (EndQ t)]
    (isog : K → K → Prop) {j k : K} (hne : j ≠ k)
    (sb : isog j k → IsAlgebraic ℚ j ∧ IsAlgebraic ℚ k)
    (hj : j ≠ 0 → j ≠ 1728 → Transcendental ℚ j)
    (hk : k ≠ 0 → k ≠ 1728 → Transcendental ℚ k)
    (transport : isog j k → Nonempty (EndQ j ≃ₐ[ℚ] EndQ k))
    (i : EndQ 1728) (hi : i ^ 2 = -1)
    (w : EndQ 0) (hw : w ^ 2 = -3)
    (span : ∀ x : EndQ 0, ∃ a b : ℚ,
      x = algebraMap ℚ (EndQ 0) a + algebraMap ℚ (EndQ 0) b * w) :
    ¬ isog j k := by
  refine Q484.Crystal.katz_zero_separation hne (isog j k) sb hj hk ?_
  intro pair h
  obtain ⟨e⟩ := transport h
  have sep := gaussian_eisenstein_not_isomorphic i hi w hw span
  rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact sep.false e.symm
  · exact sep.false e

end Q484.Katz
