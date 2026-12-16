import Q484.AddSection.Regular
import Q484.AddSection.Eval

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
theorem graphPolynomials :
    ∃ P : Fin E.degree → MvPolynomial J K,
      ∀ (L : Type) [Field L] [Algebra K L] (u : Over.mk (fieldSpecMap K L) ⟶ T),
        (Additive.ofMul (u ≫ p 0 ≫ s 0) + Additive.ofMul (u ≫ p 1 ≫ s 1) -
          Additive.ofMul (u ≫ p 2 ≫ s 2) : E.ambientPoints L) =
        E.ambientKernel L (fun i => MvPolynomial.aeval (fun j => sectionScalar T L (X j) u) (P i)) := by
  obtain ⟨W, hw, _⟩ := graphRegular E f p h s hs
  choose P hP using fun i => gen (W i)
  refine ⟨P, ?_⟩
  intro L _ _ u
  refine (graphRegular_eval E p s W hw u).trans (congrArg (E.ambientKernel L) ?_)
  funext i
  exact (congrArg (ev u) (hP i).symm).trans (ev_aeval u X (P i))

end Q484.AddSection
