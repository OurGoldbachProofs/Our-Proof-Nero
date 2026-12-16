import Q484.Readout.MarkedGrid
import Q484.Readout.ComplexTower
import Q484.Readout.PeriodTensor

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj TensorProduct

namespace Q484.Readout
open Q484.Geometry

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {A : AbelianVariety K} {Idx V : Type} [Fintype Idx]
    [AddCommGroup V] [Module ℂ V] [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ] [IsAlgClosed Ω] [CharZero Ω]

theorem bost_grid_choices (E : VectorExtension A) (R : E.points) (N : ℕ → ℕ)
    (L : ℕ → Type) [∀ r, Field (L r)] [∀ r, Algebra K (L r)]
    [∀ r, Algebra (L r) Ω] [∀ r, IsScalarTower K (L r) Ω]
    (exp : V →+ fieldRows E.total ℂ) (onto : Function.Surjective exp)
    (b : Module.Basis Idx ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] V)
    (inclusion : ∀ x : exp.ker, comparison (1 ⊗ₜ[ℤ] x) = (x : V))
    (desc : ∀ n : ℕ, n ≠ 0 → ∀ a : A.pointsOver ℂ, n • a = 0 →
      ∃ t : A.pointsOver Ω, towerPoints K Ω ℂ A.variety t = a)
    (avail : ∀ᶠ r in atTop, 0 < N r ∧
      ∀ t : fieldRows E.total Ω, N r • t = 0 → ∃ a, towerPoints K (L r) Ω E.total a = t)
    (div : ∀ᶠ r in atTop, ∃ q : fieldRows E.total (L r),
      N r • towerPoints K (L r) Ω E.total q = restrictPoints E.total (fieldPointArrow K Ω) R) :
    ∃ (e : (Idx → ℂ) ≃ₗ[ℂ] V) (u : V),
    ∃ Q : ∀ r, fieldRows E.total (L r),
    ∃ label : ∀ r, (Idx → ZMod (N r)) →+ fieldRows E.total (L r),
      (∀ z : Idx → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) ∧
      exp u = restrictPoints E.total (fieldPointArrow K ℂ) R ∧
      (∀ᶠ r in atTop, towerPoints K Ω ℂ E.total (towerPoints K (L r) Ω E.total (Q r)) = exp ((N r : ℂ)⁻¹ • u)) ∧
      (∀ᶠ r in atTop, ∀ v, towerPoints K Ω ℂ E.total (towerPoints K (L r) Ω E.total (label r v)) =
        periodValue (exp.comp e.toLinearMap.toAddMonoidHom) (N r) v) ∧
      ∀ᶠ r in atTop,
        N r • towerPoints K (L r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) R ∧
        Function.Injective (label r) ∧
        ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ v, label r v = t := by
  obtain ⟨e, ker⟩ := period_basis_tensor exp b comparison inclusion
  obtain ⟨u, hu⟩ := onto (restrictPoints E.total (fieldPointArrow K ℂ) R)
  have ha := avail.mono fun r hr =>
    And.intro hr.1 (And.intro hr.2 (complexTower_torsion Ω E hr.1.ne' (desc (N r) hr.1.ne')))
  obtain ⟨Q, label, hQ, hl, hdata⟩ :=
    marked_grid_choices E R N L (towerPoints K Ω ℂ E.total) (complexTower_injective Ω E)
      e exp onto ker u (hu.trans (complexTower_extend Ω E R).symm) ha div
  exact ⟨e, u, Q, label, ker, hu, hQ, hl, hdata⟩

end Q484.Readout
