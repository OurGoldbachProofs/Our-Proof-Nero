import Q484.Division.Family
import Q484.Division.Milne
import Q484.Readout.MarkedFields

open CategoryTheory AlgebraicGeometry Filter NumberField
open scoped CategoryTheory.MonObj

namespace Q484.Division
open Q484.Geometry Q484.Readout

variable {K : Type} [Field K] [NumberField K]
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω] [IsGalois K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} {Idx V : Type} [Fintype Idx] [AddCommGroup V] [Module ℂ V]

/-- §2, lines 217–232. The same number field supplies all row entries,
the cyclotomic labels, and the absolute growth bound. The external
arithmetic statements are the finite flat multiplication theorem, the
unramified marked fiber statement, and the general different estimate. -/
theorem division_fields (E : VectorExtension A) (R : E.points) (N : ℕ → ℕ)
    (hN : ∀ᶠ r in atTop, 0 < N r) (hMilne : A.MilneFiniteFlat)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (hgood : milneMarkedField (A := A) Ω (E.project _ R) S)
    (hFW : ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (T : Finset ℕ),
      fwDifferentBound K L T)
    (e : (Idx → ℂ) ≃ₗ[ℂ] V) (exp : V →+ fieldRows E.total ℂ)
    (onto : Function.Surjective exp)
    (ker : ∀ z : Idx → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) :
    ∃ L : ℕ → IntermediateField K Ω, ∃ _nf : ∀ r, NumberField (L r),
      (∀ r, FiniteDimensional K (L r)) ∧ (∀ r, Normal K (L r)) ∧
      (∀ᶠ r in atTop,
        (∀ y : fieldRows E.total Ω, N r • y = 0 → ∃ x, towerPoints K (L r) Ω E.total x = y) ∧
        (∀ c : fieldRows E.total ℂ, N r • c = 0 → ∃ x, towerPoints K Ω ℂ E.total x = c) ∧
        ∃ x : fieldRows E.total (L r), N r • towerPoints K (L r) Ω E.total x =
          restrictPoints E.total (fieldPointArrow K Ω) R) ∧
      (∀ᶠ r in atTop, ∀ z : Ω, z ^ N r = 1 → z ∈ L r) ∧
      (∀ᶠ r in atTop, Module.finrank K (L r) ≤ N r ^ (Fintype.card Idx ^ 2 + Fintype.card Idx + 1)) ∧
      (∀ᶠ r in atTop, unramifiedOutside K (L r) (S ∪ (N r).primeFactors)) ∧
      (∀ᶠ r in atTop, (Module.finrank ℚ (L r) : ℝ) + rootDiscr (L r) ≤
        divisionBoundConstant K S * (N r : ℝ) ^ (Fintype.card Idx ^ 2 + Fintype.card Idx + 1 + 1)) := by
  obtain ⟨L, hf, hn, hav, hd, hz, hb, hl⟩ := level_family E R N hN hMilne
    (towerPoints K Ω ℂ E.total) (complexTower_injective Ω E)
    (complex_torsion_of_milne Ω E hMilne) e exp onto ker
  letI : ∀ r, FiniteDimensional K (L r) := hf
  letI : ∀ r, Normal K (L r) := hn
  letI nf : ∀ r, NumberField (L r) := fun r => by
    haveI : FiniteDimensional ℚ (L r) := Module.Finite.trans K (L r)
    constructor
  have hg (r : ℕ) : IsGalois K (L r) := by
    have : Normal K (L r) := hn r
    have : FiniteDimensional K (L r) := hf r
    constructor
  have hu : ∀ᶠ r in atTop, unramifiedOutside K (L r) (S ∪ (N r).primeFactors) := by
    filter_upwards [hl, hN] with r hr hnr
    have : IsGalois K (L r) := hg r
    obtain ⟨Q, hQ, he, hc⟩ := hr
    have : FiniteDimensional K (L r) := hf r
    exact marked_level_unramified E R S hgood hnr Q hQ (L r) he hc
  refine ⟨L, nf, hf, hn, marked_fields E R N L hav hd, hz, hb, hu, ?_⟩
  filter_upwards [hu, hN, hb] with r hur hnr hbr
  exact division_bound_of_unramified K (L r) S (N r) _ hnr hbr (hg r) hS hur (hFW (L r) _)

end Q484.Division
