import Q484.Local.IntersectionSources

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

/-- The fixed-subvariety estimate of Fan–Wan p.80 in the two ambient
presentations A and A^k. The closed subset need not be irreducible. -/
def closedTorsionSource (K L : Type) [Field K] [CharZero K] [Field L]
    [CharZero L] [IsAlgClosed L] : Prop :=
  ∀ (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (d : ℕ),
    (∀ Z : Set A.variety.left, IsClosed Z → topologicalKrullDim Z ≤ d →
      ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∃ B : Finset (Over.mk s ⟶ A.variety),
        (∀ x : Over.mk s ⟶ A.variety, x ^ N = 1 →
          x.left (⊥ : PrimeSpectrum L) ∈ Z → x ∈ B) ∧ B.card ≤ C * N ^ (2*d)) ∧
    (∀ k : ℕ, ∀ Z : Set (incidencePower (Fin k) A.variety).left,
      IsClosed Z → topologicalKrullDim Z ≤ d →
      ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∃ T : Finset (Fin k → (Over.mk s ⟶ A.variety)),
        (∀ u : Fin k → (Over.mk s ⟶ A.variety), (∀ i, u i ^ N = 1) →
          (Pi.lift u).left (⊥ : PrimeSpectrum L) ∈ Z → u ∈ T) ∧
        T.card ≤ C * N ^ (2*d))

def divisorDimensions (K : Type) [Field K] : Prop :=
  ∀ (A : AbelianVariety K) (E : Over (Spec (.of K))) (j : E ⟶ A.variety)
    (g : ℕ), 0 < g → Module.finrank K (lieSpace A.variety A.origin) = g →
    EffectiveCartierImmersion j.left →
    topologicalKrullDim (Set.range j.left) ≤ ((g-1 : ℕ) : WithBot ℕ∞) ∧
    topologicalKrullDim (closure (Set.range (incidenceMap (Fin (g+1)) j).left)) ≤
      ((g + (g+1)*(g-1) : ℕ) : WithBot ℕ∞)

theorem geometricIntersection_of_closed {K L : Type} [Field K] [CharZero K]
    [Field L] [CharZero L] [IsAlgClosed L]
    (count : closedTorsionSource K L) (dim : divisorDimensions K) :
    geometricIntersectionInput K L := by
  apply geometricIntersection_of_sources
  · intro A E j g hg hd hc s
    have : IsClosedImmersion j.left := hc.1
    exact (count A s (g-1)).1 _ j.left.isClosedEmbedding.isClosed_range
      (dim A E j g hg hd hc).1
  · intro A E j g hg hd hc s
    exact (count A s (g + (g+1)*(g-1))).2 (g+1) _ isClosed_closure
      (dim A E j g hg hd hc).2

end Q484.Local
