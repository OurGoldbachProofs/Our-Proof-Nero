import Q484.Projection.GGKComparison

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj

namespace Q484.AddChange
set_option backward.isDefEq.respectTransparency false

theorem bounded_projection_of_ggk {K I : Type} [Field K] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom) (i : I) [Fintype I] [NumberField K]
    (R : E.points) (hggk : GGKComparison (K := K) A) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      (Y : E.ambientPoints F) (n j : ℕ), 0 < n → j ≤ n →
      n • Y = j • restrictPoints E.total (fieldPointArrow K F) R →
      ∀ (hy : (E.project _ Y).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i),
      affineHeight (pivotRatios e i (E.project _ Y) hy) ≤ H :=
  bounded_projection E e he i R (silvermanHeight_of_ggk hggk)

end Q484.AddChange
