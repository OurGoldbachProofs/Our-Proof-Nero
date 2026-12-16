import Q484.AddSection.Endpoint
import Q484.AddBounds.Uniform

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.AddBounds
open Q484.Geometry Q484.AddSection
attribute [local instance] sectionAlgebra

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    {T : Over (Spec (.of K))} {U : Fin 3 → Over (Spec (.of K))}
    (f : ∀ i, U i ⟶ A.variety) (p : ∀ i, T ⟶ U i)
    (h : (Additive.ofMul (p 0 ≫ f 0) : schemePoints A.variety T) +
      Additive.ofMul (p 1 ≫ f 1) = Additive.ofMul (p 2 ≫ f 2))
    (s : ∀ i, U i ⟶ E.total) (hs : ∀ i, s i ≫ E.projection = f i)
    {J : Type} (X : J → Γ(T.left, ⊤))
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) X))

/- Choose the graph polynomials over K before choosing the normed extension.
The evaluation bound may depend on the place. -/
include h hs gen in
theorem graphVectorBounds :
    ∃ P : Fin E.degree → MvPolynomial J K,
      ∀ (L : Type) [NormedField L] [Algebra K L] (C : ℝ),
        (∀ x : J → L, (∀ j, ‖x j‖ ≤ 1) → ∀ i, ‖MvPolynomial.aeval x (P i)‖ ≤ C) →
        ∀ (u : Over.mk (fieldSpecMap K L) ⟶ T) (a b : E.ambientPoints L),
          E.project _ a = Additive.ofMul (u ≫ p 0 ≫ f 0) →
          E.project _ b = Additive.ofMul (u ≫ p 1 ≫ f 1) →
          (∀ j, ‖sectionScalar T L (X j) u‖ ≤ 1) →
          ∀ i, ‖vectorAt E (a + b) (Additive.ofMul (u ≫ p 2 ≫ s 2)) i -
            vectorAt E a (Additive.ofMul (u ≫ p 0 ≫ s 0)) i -
            vectorAt E b (Additive.ofMul (u ≫ p 1 ≫ s 1)) i‖ ≤ C := by
  obtain ⟨P, hP⟩ := graphVectorPolynomials E f p h s hs X gen
  refine ⟨P, ?_⟩
  intro L _ _ C hC u a b ha hb hx i
  rw [hP L u a b ha hb, Pi.add_apply, Pi.add_apply]
  refine le_trans (le_of_eq ?_) (hC (fun j => sectionScalar T L (X j) u) hx i)
  congr 1
  abel

/-- A common bound for a family whose charts may have different sets of
generators. The input family stays fixed as L varies. -/
theorem familyVectorEval {B : Type} [Fintype B] {V : B → Type}
    (P : ∀ t, Fin E.degree → MvPolynomial (V t) K)
    (L : Type) [NormedField L] [Algebra K L] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t (x : V t → L), (∀ j, ‖x j‖ ≤ 1) →
      ∀ i, ‖MvPolynomial.aeval x (P t i)‖ ≤ C := by
  classical
  choose c hc h using fun t => uniform_eval (L := L) (P t)
  have hn (t : B) : 0 ≤ c t := zero_le_one.trans (hc t)
  refine ⟨1 + ∑ t, c t, le_add_of_nonneg_right (Finset.sum_nonneg fun t _ => hn t), ?_⟩
  intro t x hx i
  exact (h t i x hx).trans
    ((Finset.single_le_sum (f := c) (fun k _ => hn k) (Finset.mem_univ t)).trans
      (le_add_of_nonneg_left zero_le_one))

end Q484.AddBounds
