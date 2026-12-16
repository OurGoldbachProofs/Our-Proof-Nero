import Q484.Main.Waldschmidt
import Q484.Geometry.AllBasis

open Q484.Spectral Q484.Tensor Q484.Geometry Q484.Rank
open scoped Classical CategoryTheory.MonObj
namespace Q484.Main

/-- Theorem 1.1 in arbitrary prescribed algebraic tangent bases at both levels. -/
theorem logarithms_in_every_basis (refs : LogarithmReferences)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (T : ImageTarget) (hT : T.ordinary) (embedding : ℝ × ℝ → T.Y)
    (iso : ∀ x y, T.dist (embedding x) (embedding y) = cartesianLength x y)
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (A : AbelianVariety K) (E : VectorExtension A) (hu : E.universal) :
    basisLogarithmsAt K p L A E := by
  have h := logarithms_all_places refs targets ord ext flux T hT embedding iso
  exact all_places_basis_logarithms h.1 h.2 K p L hd A E hu (refs.dimension A)

end Q484.Main
#print axioms Q484.Main.logarithms_in_every_basis
