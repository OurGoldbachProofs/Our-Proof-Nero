import Q484.Local.CartierIntersection

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

variable {K L : Type} [Field K] [Field L] (A : AbelianVariety K)
    {E : Over (Spec (.of K))} (j : E ⟶ A.variety)
    (s : Spec (.of L) ⟶ Spec (.of K)) (g C N : ℕ)

/-- Both geometric counts refer to the same fixed divisor, over a single
embedding. The second set counts tuples in the closed incidence image. -/
def geometricIntersectionAt : Prop :=
  (∃ B : Finset (Over.mk s ⟶ A.variety),
    (∀ x : Over.mk s ⟶ A.variety, x ^ N = 1 →
      x.left (⊥ : PrimeSpectrum L) ∈ Set.range j.left → x ∈ B) ∧
    B.card ≤ C * N ^ (2 * (g-1))) ∧
  (∃ T : Finset (Fin (g+1) → (Over.mk s ⟶ A.variety)),
    (∀ u : Fin (g+1) → (Over.mk s ⟶ A.variety), (∀ i, u i ^ N = 1) →
      (Pi.lift u).left (⊥ : PrimeSpectrum L) ∈
        closure (Set.range (incidenceMap (Fin (g+1)) j).left) → u ∈ T) ∧
    T.card ≤ C * N ^ (2 * (g + (g+1)*(g-1))))

theorem geometricIntersectionAt_mono {C D : ℕ} (h : C ≤ D)
    (hc : geometricIntersectionAt A j s g C N) : geometricIntersectionAt A j s g D N := by
  obtain ⟨⟨B,hB,b⟩,⟨T,hT,t⟩⟩ := hc
  exact ⟨⟨B,hB,b.trans (Nat.mul_le_mul_right _ h)⟩,
    ⟨T,hT,t.trans (Nat.mul_le_mul_right _ h)⟩⟩

/-- Fan–Wan p.80, torsion intersections for the divisor and its associated
incidence locus over a fixed algebraically closed extension. No uniformity
in the ground-field embedding is requested from the external theorem. -/
def geometricIntersectionInput (K L : Type) [Field K] [CharZero K] [Field L]
    [CharZero L] [IsAlgClosed L] : Prop :=
  ∀ (A : AbelianVariety K) (E : Over (Spec (.of K))) (j : E ⟶ A.variety)
    (g : ℕ), 0 < g → Module.finrank K (lieSpace A.variety A.origin) = g →
    EffectiveCartierImmersion j.left →
    ∀ s : Spec (.of L) ⟶ Spec (.of K), ∃ C : ℕ, ∀ N : ℕ, 0 < N →
      geometricIntersectionAt A j s g C N

theorem geometricIntersection_uniform [CharZero K] [CharZero L] [IsAlgClosed L]
    [Finite (Spec (.of L) ⟶ Spec (.of K))]
    (fw : geometricIntersectionInput K L)
    (hg : 0 < g) (hdim : Module.finrank K (lieSpace A.variety A.origin) = g)
    (hc : EffectiveCartierImmersion j.left) :
    ∃ C : ℕ, ∀ s : Spec (.of L) ⟶ Spec (.of K), ∀ N : ℕ, 0 < N →
      geometricIntersectionAt A j s g C N := by
  letI := Fintype.ofFinite (Spec (.of L) ⟶ Spec (.of K))
  choose d hd using fw A E j g hg hdim hc
  refine ⟨Finset.univ.sup d, fun s N hN => ?_⟩
  exact geometricIntersectionAt_mono A j s g N
    (Finset.le_sup (f := d) (Finset.mem_univ s)) (hd s N hN)

end Q484.Local
