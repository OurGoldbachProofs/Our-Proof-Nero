import Q484.Readout.PeriodChoices
import Q484.Readout.PeriodBasis
import Q484.Readout.ExpOpen
import Q484.Readout.PeriodTensor

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct Topology

namespace Q484.Readout
open Q484.Geometry

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {Idx V : Type} [Fintype Idx]
    [AddCommGroup V] [Module ℂ V]

/-- Bost §5.3.3, (5.17), at the chosen complex embedding.
The geometric extension must be universal. The analytic topology and
the local openness of the exponential are separate inputs. -/
theorem bost_coordinates [TopologicalSpace (fieldRows E.total ℂ)]
    [IsTopologicalAddGroup (fieldRows E.total ℂ)] [ConnectedSpace (fieldRows E.total ℂ)]
    (exp : V →+ fieldRows E.total ℂ)
    (local_image : (exp.range : Set (fieldRows E.total ℂ)) ∈ 𝓝 (0 : fieldRows E.total ℂ))
    (b : Module.Basis Idx ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] V)
    (inclusion : ∀ x : exp.ker, comparison (1 ⊗ₜ[ℤ] x) = (x : V))
    (R : E.points) :
    Function.Surjective exp ∧
    (∃ e : (Idx → ℂ) ≃ₗ[ℂ] V, ∀ z : Idx → ℂ,
      exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) ∧
    ∃ u : V, exp u = restrictPoints E.total (fieldPointArrow K ℂ) R := by
  have onto := exp_surjective_of_range_mem_nhds exp local_image
  obtain ⟨hi, hs⟩ := period_tensor exp b comparison inclusion
  exact ⟨onto, period_basis exp b hi hs, onto _⟩

end Q484.Readout
