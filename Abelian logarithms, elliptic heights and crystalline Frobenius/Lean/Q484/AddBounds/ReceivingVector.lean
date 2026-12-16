import Q484.AddBounds.VectorPower
import Q484.AddBounds.Restriction

open CategoryTheory AlgebraicGeometry NumberField Filter
open Q484.Geometry Q484.AddSection Q484.Projection.ProjectiveChart

namespace Q484.AddBounds

theorem standard_vector_receiving {I K : Type} [Field K] [NumberField K] [Fintype I]
    {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i) :
    ∃ B : FinitePlace K → ℝ, (∀ v, 1 ≤ B v) ∧ (∀ᶠ v in cofinite, B v = 1) ∧
      ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L] [Algebra K L],
        ∃ v : FinitePlace K, ∃ t : ℝ, 0 < t ∧
          (∀ z : K, ‖algebraMap K L z‖ = (v z)^t) ∧ standardErrorBound E e s L ((B v)^t) := by
  obtain ⟨B,hB,hf,h⟩ := standard_vector_power E e he s hs
  refine ⟨B,hB,hf,?_⟩
  intro p hp L inst normed alg
  have hu : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  obtain ⟨v,t,ht,hv⟩ := finitePlace_restriction K p L
  exact ⟨v,t,ht,hv,h v t ht L hv⟩

end Q484.AddBounds
