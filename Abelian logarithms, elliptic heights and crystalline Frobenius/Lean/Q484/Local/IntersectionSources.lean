import Q484.Local.GeometricIntersection

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

/-- Fan–Wan p.80, preceding Lemma 19.2, specialized to the support
of one fixed divisor of dimension at most g-1. -/
def divisorIntersectionSource (K L : Type) [Field K] [CharZero K] [Field L]
    [CharZero L] [IsAlgClosed L] : Prop :=
  ∀ (A : AbelianVariety K) (E : Over (Spec (.of K))) (j : E ⟶ A.variety)
    (g : ℕ), 0 < g → Module.finrank K (lieSpace A.variety A.origin) = g →
    EffectiveCartierImmersion j.left →
    ∀ s : Spec (.of L) ⟶ Spec (.of K), ∃ C : ℕ, ∀ N : ℕ, 0 < N →
      ∃ B : Finset (Over.mk s ⟶ A.variety),
        (∀ x : Over.mk s ⟶ A.variety, x ^ N = 1 →
          x.left (⊥ : PrimeSpectrum L) ∈ Set.range j.left → x ∈ B) ∧
        B.card ≤ C * N ^ (2 * (g-1))

/-- Fan–Wan p.80, first paragraph of the proof of Lemma 19.2.
The fixed incidence image is the image of A × E^(g+1) under
(x,y) ↦ (y_i-x)_i. Its dimension is at most g+(g+1)(g-1). -/
def incidenceIntersectionSource (K L : Type) [Field K] [CharZero K] [Field L]
    [CharZero L] [IsAlgClosed L] : Prop :=
  ∀ (A : AbelianVariety K) (E : Over (Spec (.of K))) (j : E ⟶ A.variety)
    (g : ℕ), 0 < g → Module.finrank K (lieSpace A.variety A.origin) = g →
    EffectiveCartierImmersion j.left →
    ∀ s : Spec (.of L) ⟶ Spec (.of K), ∃ C : ℕ, ∀ N : ℕ, 0 < N →
      ∃ T : Finset (Fin (g+1) → (Over.mk s ⟶ A.variety)),
        (∀ u : Fin (g+1) → (Over.mk s ⟶ A.variety), (∀ i, u i ^ N = 1) →
          (Pi.lift u).left (⊥ : PrimeSpectrum L) ∈
            closure (Set.range (incidenceMap (Fin (g+1)) j).left) → u ∈ T) ∧
        T.card ≤ C * N ^ (2 * (g + (g+1)*(g-1)))

theorem geometricIntersection_of_sources {K L : Type} [Field K] [CharZero K] [Field L]
    [CharZero L] [IsAlgClosed L] (d : divisorIntersectionSource K L)
    (i : incidenceIntersectionSource K L) : geometricIntersectionInput K L := by
  intro A E j g hg hd hc s
  obtain ⟨C,hC⟩ := d A E j g hg hd hc s
  obtain ⟨D,hD⟩ := i A E j g hg hd hc s
  refine ⟨max C D, fun N hN => ?_⟩
  obtain ⟨B,hB,b⟩ := hC N hN
  obtain ⟨T,hT,t⟩ := hD N hN
  exact ⟨⟨B,hB,b.trans (Nat.mul_le_mul_right _ (le_max_left _ _))⟩,
    ⟨T,hT,t.trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩⟩

theorem fixedIncidence_of_source {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (i : incidenceIntersectionSource K K) : fixedIncidenceIntersectionInput K := by
  intro A E j g hg hd hc
  exact i A E j g hg hd hc (𝟙 (Spec (.of K)))

end Q484.Local
