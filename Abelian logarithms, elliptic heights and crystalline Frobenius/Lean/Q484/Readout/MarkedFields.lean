import Q484.Readout.ComplexTower
import Q484.Division.Torsion

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ] [IsAlgClosed Ω] [CharZero Ω]
  {A : AbelianVariety K}

theorem complex_torsion_of_milne (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra Ω ℂ]
    [IsScalarTower K Ω ℂ] [IsAlgClosed Ω] [CharZero Ω]
    (E : VectorExtension A) (hMilne : A.MilneFiniteFlat) (n : ℕ) (hn : 0 < n) :
    ∀ c : fieldRows E.total ℂ, n • c = 0 → ∃ x, towerPoints K Ω ℂ E.total x = c :=
  complexTower_torsion Ω E hn.ne' (Q484.Division.torsion_descends Ω A hMilne hn.ne')

theorem marked_fields (E : VectorExtension A) (R : E.points) (N : ℕ → ℕ)
    (L : ℕ → IntermediateField K Ω)
    (avail : ∀ᶠ r in atTop, 0 < N r ∧
      (∀ b : fieldRows E.total Ω, N r • b = 0 → ∃ a, towerPoints K (L r) Ω E.total a = b) ∧
      (∀ c : fieldRows E.total ℂ, N r • c = 0 → ∃ x, towerPoints K Ω ℂ E.total x = c))
    (div : ∀ᶠ r in atTop, ∃ q : fieldRows E.total (L r),
      N r • towerPoints K (L r) Ω E.total q = restrictPoints E.total (fieldPointArrow K Ω) R) :
    ∀ᶠ r in atTop,
      (∀ y : fieldRows E.total Ω, N r • y = 0 → ∃ x, towerPoints K (L r) Ω E.total x = y) ∧
      (∀ c : fieldRows E.total ℂ, N r • c = 0 → ∃ x, towerPoints K Ω ℂ E.total x = c) ∧
      ∃ x : fieldRows E.total (L r), N r • towerPoints K (L r) Ω E.total x =
        restrictPoints E.total (fieldPointArrow K Ω) R := by
  filter_upwards [avail, div] with r ha hd
  exact ⟨ha.2.1, ha.2.2, hd⟩

end Q484.Readout
