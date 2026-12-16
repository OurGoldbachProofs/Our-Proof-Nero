import Q484.AddChange.Presentation
import Q484.AddChange.Eval

open NumberField Filter
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
variable {K I D : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (hs0 : ∀ i (u : fieldSource K ⟶ standardObject A e i),
      u ≫ standardMap A e i = 1 → u ≫ s i = 1)
    (i : I) (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i) ≤ V)

variable [Fintype I] (f : D → Γ(E.total.left,V))

def FixedBound (L : Type) [NormedField L] [Algebra K L] (C : ℝ) (d : ℕ) : Prop :=
  ∀ (b : E.ambientPoints L) (c : MaxChart e (E.project _ b)) (R : ℝ),
    1 ≤ R → 1 ≤ R * ‖c.coord i‖ → ‖chartVector E e s b c‖ ≤ R →
    ∃ hb : b.toMul.left (⊥ : PrimeSpectrum L) ∈ V,
      ∀ j, ‖ambientEval V b.toMul hb (f j)‖ ≤ C * R ^ d

include he hs hs0 hV in
theorem fixed_bounds [NumberField K] [Finite D] :
    ∃ (d : ℕ) (C : ℝ) (B : FinitePlace K → ℝ),
      1 ≤ C ∧ (∀ v, 1 ≤ B v) ∧ (∀ᶠ v in cofinite, B v = 1) ∧
      (∀ [Algebra K ℂ], FixedBound E e s i V f ℂ C d) ∧
      (∀ (v : FinitePlace K) (t : ℝ), 0 < t →
        ∀ (L : Type) [NormedField L] [IsUltrametricDist L] [Algebra K L],
          (∀ z : K, ‖algebraMap K L z‖ = (v z)^t) →
          FixedBound E e s i V f L ((B v)^t) d) := by
  classical
  obtain ⟨T,hT⟩ := presentation E e he s hs hs0 i V hV f
  obtain ⟨d,C,B,hC,hB,hf,harch,hfin⟩ := eval_bounds T
  refine ⟨d,C,B,hC,hB,hf,?_,?_⟩
  · intro _ b c R hR hsep hv
    obtain ⟨hb,a,u,hu,heq⟩ := hT ℂ b c R hR hsep hv
    refine ⟨hb,fun j => ?_⟩
    rw [← heq]
    exact harch (a,j) u R hR hu
  · intro v t ht L _ _ _ h b c R hR hsep hv
    obtain ⟨hb,a,u,hu,heq⟩ := hT L b c R hR hsep hv
    refine ⟨hb,fun j => ?_⟩
    rw [← heq]
    exact hfin v t ht L h (a,j) u R hR hu

end Q484.AddChange
