import Q484.Readout.ActualPeriod
import Q484.Readout.PeriodBasisExact
import Q484.Readout.PeriodTensor
import Q484.Readout.ComplexTower

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace Q484.Readout
open Q484.Geometry Matrix

variable {K : Type} [Field K] [Algebra K ℂ]
  {A : AbelianVariety K} {Idx V : Type} [Fintype Idx] [DecidableEq Idx]
  [AddCommGroup V] [Module ℂ V]

/-- The integral basis, its comparison, and the marked logarithm all
refer to the same exponential on the chosen extension. -/
theorem marked_period (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra Ω ℂ]
    [IsScalarTower K Ω ℂ] (E : VectorExtension A) (R : E.points)
    (exp : V →+ fieldRows E.total ℂ) (onto : Function.Surjective exp)
    (b : Module.Basis Idx ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] V)
    (inclusion : ∀ x : exp.ker, comparison (1 ⊗ₜ[ℤ] x) = (x : V))
    (t : V ≃ₗ[ℂ] (Idx → ℂ)) {τ : ℂ} (hτ : τ ≠ 0) :
    ∃ (e : (Idx → ℂ) ≃ₗ[ℂ] V) (u : V),
      (∀ z : Idx → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ n : ℤ, z i = n) ∧
      exp u = towerPoints K Ω ℂ E.total (restrictPoints E.total (fieldPointArrow K Ω) R) ∧
      IsUnit (scaledPeriod e t τ).det ∧
      (∀ i, e (Pi.single i 1) = (b i : V)) ∧
      IsUnit (periodMatrix e t).det ∧
      scaledPeriod e t τ *ᵥ t u = τ • e.symm u ∧
      periodComparison (periodMatrix e t) (t u)
        (τ, -(scaledPeriod e t τ *ᵥ t u), scaledPeriod e t τ) =
        (τ, 0, τ • (1 : Matrix Idx Idx ℂ)) := by
  obtain ⟨hi, hs⟩ := period_tensor exp b comparison inclusion
  obtain ⟨e, he, ker⟩ := period_basis_exact exp b hi hs
  obtain ⟨u, hu⟩ := onto (towerPoints K Ω ℂ E.total (restrictPoints E.total (fieldPointArrow K Ω) R))
  exact ⟨e, u, ker, hu, scaledPeriod_unit e t hτ, he, periodMatrix_unit e t,
    scaledPeriod_marked e t τ u, actualPeriod_readout e t τ u⟩

end Q484.Readout
