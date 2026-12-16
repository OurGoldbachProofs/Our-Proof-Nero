import Q473Plus.Cad.RationalMap
import Mathlib.RingTheory.Nullstellensatz

open UniformBombieriLang.BirationalTypes
open UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial Set

namespace Q473Plus.Cad

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] {n m : ℕ}

theorem affine_dominance (ξ : Fin n → L)
    (w : Fin m → L) (hw : ∀ i, ∃ a b : MvPolynomial (Fin n) k,
      aeval ξ b ≠ 0 ∧ w i = aeval ξ a / aeval ξ b)
    (W : IntermediateField k L) (gen : W = IntermediateField.adjoin k (Set.range w))
    (hne : W ≠ ⊥) (hg : GeneralType k W) :
    ∃ e, Dominates e (zeroLocus k (RingHom.ker (aeval (R := k) ξ))) := by
  refine dominant_rational_map _ ξ ?_ w hw W gen hne hg
  intro P
  let I := RingHom.ker (aeval (R := k) ξ)
  haveI : I.IsPrime := RingHom.ker_isPrime (aeval (R := k) ξ)
  change P ∈ I ↔ P ∈ vanishingIdeal k (zeroLocus k I)
  rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]

theorem affine_weight (I : Ideal (MvPolynomial (Fin n) k)) (d : ℕ) :
    ∃ σ, n ≤ σ ∧ d ≤ σ ∧ CutOutInWeight σ (zeroLocus k I) := by
  classical
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian I
  refine ⟨max n (max d (s.sup totalDegree)), le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _), ↑s, ?_, ?_⟩
  · intro P hP
    exact (Finset.le_sup (f := totalDegree) (show P ∈ s from hP)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · change Ideal.span (↑s : Set (MvPolynomial (Fin n) k)) = I at hs
    rw [← hs, zeroLocus_span]
    rfl

end Q473Plus.Cad
