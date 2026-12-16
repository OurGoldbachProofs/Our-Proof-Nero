import Q484.AddBounds.StandardVector
import Q484.AddBounds.RealPower

open CategoryTheory AlgebraicGeometry NumberField Filter
open Q484.Geometry Q484.AddSection Q484.Projection.ProjectiveChart

namespace Q484.AddBounds

theorem standard_vector_power {I K : Type} [Field K] [NumberField K] [Fintype I]
    {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i) :
    ∃ B : FinitePlace K → ℝ, (∀ v, 1 ≤ B v) ∧ (∀ᶠ v in cofinite, B v = 1) ∧
      ∀ (v : FinitePlace K) (t : ℝ), 0 < t →
      ∀ (L : Type) [NormedField L] [IsUltrametricDist L] [Algebra K L],
        (∀ z : K, ‖algebraMap K L z‖ = (v z)^t) → standardErrorBound E e s L ((B v)^t) := by
  classical
  obtain ⟨P,hP⟩ := standard_error_polynomials E e he s hs
  refine ⟨finiteEvalBound P,fun v => (finiteEvalBound_spec P v).1,almost_finiteEvalBound P,?_⟩
  intro v t ht L inst ult alg hv
  exact hP L _ (finite_eval_le_rpow P v t ht L hv)

end Q484.AddBounds
