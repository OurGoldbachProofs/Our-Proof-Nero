import Q484.Rank.ConjugateOpen
import Q484.Rank.KrullDefinition

namespace Q484.Rank
open Q484.Geometry
open scoped CategoryTheory.MonObj

theorem geometric_end_definition (A : AbelianVariety ℚ) (K : Type)
    [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [Countable (geometricEndomorphisms A K)]
    (s : AddMonoid.End (A.pointsOver K)) (hs : s ∈ geometricEndomorphisms A K) :
    ∃ (r : ℕ) (a : Fin r → K),
      ∀ σ : K ≃ₐ[ℚ] K, (∀ i, σ (a i) = a i) → ∀ x, s (σ • x) = σ • s x := by
  apply finite_definition_of_open K s
  refine conjugateFix_open s ?_ (geometric_conjugacy_finite A K s hs)
  simp only [conjugateAdd_fix_iff]
  exact baseStabilizer_closed K A s

end Q484.Rank
