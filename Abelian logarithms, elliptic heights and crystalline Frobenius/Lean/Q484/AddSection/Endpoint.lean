import Q484.AddSection.Polynomial
import Q484.AddSection.Vector

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.AddSection
open Q484.Geometry
attribute [local instance] sectionAlgebra

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    {T : Over (Spec (.of K))} {U : Fin 3 → Over (Spec (.of K))}
    (f : ∀ i, U i ⟶ A.variety) (p : ∀ i, T ⟶ U i)
    (h : (Additive.ofMul (p 0 ≫ f 0) : schemePoints A.variety T) +
      Additive.ofMul (p 1 ≫ f 1) = Additive.ofMul (p 2 ≫ f 2))
    (s : ∀ i, U i ⟶ E.total) (hs : ∀ i, s i ≫ E.projection = f i)
    {J : Type} (X : J → Γ(T.left, ⊤))
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) X))

include h hs gen in
theorem graphVectorPolynomials :
    ∃ P : Fin E.degree → MvPolynomial J K,
      ∀ (L : Type) [Field L] [Algebra K L] (u : Over.mk (fieldSpecMap K L) ⟶ T)
        (a b : E.ambientPoints L),
        E.project _ a = Additive.ofMul (u ≫ p 0 ≫ f 0) →
        E.project _ b = Additive.ofMul (u ≫ p 1 ≫ f 1) →
        vectorAt E (a + b) (Additive.ofMul (u ≫ p 2 ≫ s 2)) =
          vectorAt E a (Additive.ofMul (u ≫ p 0 ≫ s 0)) +
          vectorAt E b (Additive.ofMul (u ≫ p 1 ≫ s 1)) +
          (fun i => MvPolynomial.aeval (fun j => sectionScalar T L (X j) u) (P i)) := by
  obtain ⟨P, hP⟩ := graphPolynomials E f p h s hs X gen
  refine ⟨P, ?_⟩
  intro L _ _ u a b ha hb
  have hp (i : Fin 3) : E.project _ (Additive.ofMul (u ≫ p i ≫ s i)) =
      Additive.ofMul (u ≫ p i ≫ f i) := by
    change Additive.ofMul ((u ≫ p i ≫ s i) ≫ E.projection) = _
    rw [Category.assoc, Category.assoc, hs]
  exact vectorAt_add E a b _ _ _ (ha.trans (hp 0).symm) (hb.trans (hp 1).symm) _ (hP L u)

end Q484.AddSection
