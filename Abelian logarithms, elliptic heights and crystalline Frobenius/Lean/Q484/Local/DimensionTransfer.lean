import Q484.Local.ClosedTorsion
import Q484.Local.ImageDimension
import Q484.Local.ProductDimension
import Q484.Projection.Integral
import Q484.Local.CartierProper
import Q484.Local.ProperIncidence

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open Order TopologicalSpace Topology
open scoped ENat

namespace Q484.Local

theorem dimensionTransfer {K : Type} [Field K] (A : AbelianVariety K)
    {E : Over (Spec (.of K))} (j : E ⟶ A.variety) [IsClosedImmersion j.left]
    (g : ℕ) (hg : 0 < g) (hp : Set.range j.left ≠ Set.univ)
    (hd : topologicalKrullDim A.variety.left ≤ (g : WithBot ℕ∞))
    (hc : IsClosedMap (incidenceMap (Fin (g+1)) j).left)
    (prodDim : topologicalKrullDim (Set.range j.left) ≤ ((g-1 : ℕ) : WithBot ℕ∞) →
      topologicalKrullDim (A.variety ⨯ incidencePower (Fin (g+1)) E).left ≤
        ((g + (g+1)*(g-1) : ℕ) : WithBot ℕ∞)) :
    topologicalKrullDim (Set.range j.left) ≤ ((g-1 : ℕ) : WithBot ℕ∞) ∧
    topologicalKrullDim (closure (Set.range (incidenceMap (Fin (g+1)) j).left)) ≤
      ((g + (g+1)*(g-1) : ℕ) : WithBot ℕ∞) := by
  have : AlgebraicGeometry.IsIntegral A.variety.left := Q484.Projection.abelian_integral A
  have he := properClosedDimension j.left.isClosedEmbedding.isClosed_range hp hg hd
  exact ⟨he, (closedImageDimension (incidenceMap (Fin (g+1)) j).left
    (incidenceMap (Fin (g+1)) j).left.continuous hc).trans (prodDim he)⟩

/-- The only dimension comparisons used here are the dimension at a smooth
identity and subadditivity for products of finite type schemes over a field. -/
theorem divisorDimensions_of_product {K : Type} [Field K]
    (smoothDim : ∀ A : AbelianVariety K, topologicalKrullDim A.variety.left ≤
      (Module.finrank K (lieSpace A.variety A.origin) : WithBot ℕ∞))
    (productDim : ∀ (X Y Z : Over (Spec (.of K))) [IsProper X.hom] [IsProper Y.hom]
      (i : Y ⟶ Z) [IsClosedImmersion i.left]
      (a b k : ℕ), topologicalKrullDim X.left ≤ (a : WithBot ℕ∞) →
        topologicalKrullDim (Set.range i.left) ≤ (b : WithBot ℕ∞) →
        topologicalKrullDim (X ⨯ incidencePower (Fin k) Y).left ≤
          ((a+k*b : ℕ) : WithBot ℕ∞)) : divisorDimensions K := by
  intro A E j g hg hd hc
  have : AlgebraicGeometry.IsIntegral A.variety.left := Q484.Projection.abelian_integral A
  have : IsClosedImmersion j.left := hc.1
  have : IsProper E.hom := by rw [← Over.w j]; infer_instance
  have h := smoothDim A
  rw [hd] at h
  apply dimensionTransfer A j g hg (cartier_proper j.left hc) h (incidenceMap_isClosedMap A j g)
  intro he
  exact productDim A.variety E A.variety j g (g-1) (g+1) h he

end Q484.Local
