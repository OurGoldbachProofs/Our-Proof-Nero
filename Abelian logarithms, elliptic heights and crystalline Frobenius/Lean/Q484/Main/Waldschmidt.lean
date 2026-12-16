import Q484.Main.UniversalLogarithm
import Q484.Geometry.BostUniversal
import Q484.Rank.WaldschmidtAll

open Q484.Spectral Q484.Tensor Q484.Geometry Q484.Rank
open scoped Classical CategoryTheory.MonObj
namespace Q484.Main

/-- The two logarithm assertions of Theorem 1.1 with the same inputs at every prime. -/
theorem logarithms_all_places (refs : LogarithmReferences)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (T : ImageTarget) (hT : T.ordinary) (embedding : ℝ × ℝ → T.Y)
    (iso : ∀ x y, T.dist (embedding x) (embedding y) = cartesianLength x y) :
    allPlacesUniversalLogarithm ∧ allPlacesAbelianLogarithm := by
  have h := universal_logarithm refs targets ord ext flux T hT embedding iso
  refine ⟨h, abelian_of_bost_universal ?_ h⟩
  intro K _ _ _ _ A
  exact refs.dimension A

/-- Corollary 1.2. One analytic chart works for all subgroups at the given prime. -/
theorem waldschmidt (refs : LogarithmReferences)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (T : ImageTarget) (hT : T.ordinary) (embedding : ℝ × ℝ → T.Y)
    (iso : ∀ x y, T.dist (embedding x) (embedding y) = cartesianLength x y)
    (ganz : ∀ P : AbelianVariety ℚ, ganzKernelIntersection P (AlgebraicClosure ℚ))
    (p : ℕ) [Fact p.Prime] (A : AbelianVariety ℚ)
    (simple : simpleOnGeometricSubgroups A (AlgebraicClosure ℚ))
    [Module.Finite ℤ A.points] : waldschmidtAllSubgroups p A :=
  waldschmidt_all_subgroups p
    (logarithms_all_places refs targets ord ext flux T hT embedding iso).2 ganz A simple

end Q484.Main
#print axioms Q484.Main.logarithms_all_places
#print axioms Q484.Main.waldschmidt
