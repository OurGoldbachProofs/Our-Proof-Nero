import Q484.AddChange.Bounds
import Q484.AddSection.FiniteDivision
import Q484.AddSection.ArchDivision

open NumberField Filter Q484.Main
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

variable [Fintype I] [NumberField K] [Finite D] (f : D → Γ(E.total.left,V))

include he hV in
theorem division_bounds (R : E.points) :
    ∃ (d : ℕ) (C H : ℝ) (B G : FinitePlace K → ℝ),
      1 ≤ C ∧ 1 ≤ H ∧ (∀ v, 1 ≤ B v) ∧ (∀ v, 1 ≤ G v) ∧
      (∀ᶠ v in cofinite, B v = 1 ∧ G v = 1) ∧
      (∀ [Algebra K ℂ] (Y : E.ambientPoints ℂ) (c : MaxChart e (E.project _ Y))
        (n j : ℕ), 0 < n → n • Y = j • restrictPoints E.total (fieldPointArrow K ℂ) R →
        j ≤ n → ∀ r : ℝ, 1 ≤ r → 1 ≤ r * ‖c.coord i‖ →
        ∃ h : Y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V,
          ∀ k, ‖ambientEval V Y.toMul h (f k)‖ ≤ C * (max r H)^d) ∧
      (∀ (v : FinitePlace K) (t : ℝ), 0 < t →
        ∀ (L : Type) [NormedField L] [IsUltrametricDist L] [Algebra K L],
          (∀ z : K, ‖algebraMap K L z‖ = (v z)^t) →
          ∀ (Y : E.ambientPoints L) (c : MaxChart e (E.project _ Y)) (n j : ℕ),
          0 < n → n • Y = j • restrictPoints E.total (fieldPointArrow K L) R →
          ∀ r : ℝ, 1 ≤ r → 1 ≤ r * ‖c.coord i‖ →
          ∃ h : Y.toMul.left (⊥ : PrimeSpectrum L) ∈ V,
            ∀ k, ‖ambientEval V Y.toMul h (f k)‖ ≤ (B v)^t * (max r ((G v)^t / ‖(n:L)‖))^d) := by
  obtain ⟨s,hs,hs0⟩ := standardSections E e
  obtain ⟨d,C,B,hC,hB,hb,harch,hfin⟩ := fixed_bounds E e he s hs hs0 i V hV f
  obtain ⟨H,hH,ha⟩ := archDivision E e he s hs hs0 R
  obtain ⟨G,hG,hg,hf⟩ := finiteDivision E e he s hs hs0 R
  refine ⟨d,C,H,B,G,hC,hH,hB,hG,hb.and hg,?_,?_⟩
  · intro _ Y c n j hn heq hj r hr hsep
    exact harch Y c (max r H) (hr.trans (le_max_left _ _))
      (hsep.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      ((ha Y c n j hn heq hj).trans (le_max_right _ _))
  · intro v t ht L _ _ _ hv Y c n j hn heq r hr hsep
    exact hfin v t ht L hv Y c (max r ((G v)^t / ‖(n:L)‖)) (hr.trans (le_max_left _ _))
      (hsep.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      ((hf v t ht L hv Y c n j hn heq).trans (le_max_right _ _))

end Q484.AddChange
