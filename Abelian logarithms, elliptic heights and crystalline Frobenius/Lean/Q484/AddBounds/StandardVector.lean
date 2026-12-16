import Q484.AddBounds.VectorPlaces
import Q484.AddSection.Standard
import Q484.Main.ProjectiveCoordinates

open CategoryTheory AlgebraicGeometry NumberField Filter
open scoped CategoryTheory.MonObj
open Q484.Geometry Q484.AddGraph Q484.AddSection Q484.Main Q484.Projection.ProjectiveChart

namespace Q484.AddBounds
noncomputable section
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {I K : Type} [Field K] [Fintype I] {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)

def standardErrorBound (L : Type) [NormedField L] [Algebra K L] (C : ℝ) : Prop :=
  ∀ (a : Fin 3 → I) (y : Fin 3 → A.pointsOver L)
    (hy : ∀ r, (y r).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K (a r))
    (x : Fin 3 → I → L), (∀ r, Normalized ((y r).toMul.left ≫ e) (x r)) →
    (∀ r, x r (a r) = 1) → y 0 + y 1 = y 2 →
    ∀ b c : E.ambientPoints L, E.project _ b = y 0 → E.project _ c = y 1 →
    ∀ i, ‖vectorAt E (b + c) (sectionValueAt E e s (a 2) (y 2) (hy 2)) i -
      vectorAt E b (sectionValueAt E e s (a 0) (y 0) (hy 0)) i -
      vectorAt E c (sectionValueAt E e s (a 1) (y 1) (hy 1)) i‖ ≤ C

include he hs in
theorem standard_error_polynomials :
    ∃ P : ((Fin 3 → I) × Fin E.degree) → MvPolynomial (Fin 3 × I) K,
    ∀ (L : Type) [NormedField L] [Algebra K L] (C : ℝ),
      (∀ t (x : Fin 3 × I → L), (∀ j, ‖x j‖ ≤ 1) →
        ‖MvPolynomial.aeval x (P t)‖ ≤ C) → standardErrorBound E e s L C := by
  choose P hP using fun a => standardPolynomials E e he s hs a
  refine ⟨fun t => P t.1 t.2,?_⟩
  intro L inst alg C hC a y hy x hx ha hadd b c hb hc i
  have hbnd (j : Fin 3 × I) :
      ‖ambientEval _ (y j.1).toMul (hy j.1) (ratios A e a j.1 j.2)‖ ≤ 1 := by
    have heq := (hx j.1).chart (a j.1) (hy j.1) j.2
    rw [ha, one_mul] at heq
    unfold ratios
    rw [chartEval]
    exact (congrArg norm heq.symm).le.trans ((hx j.1).bound j.2)
  rw [hP a L y hy hadd b c hb hc, Pi.add_apply, Pi.add_apply]
  refine le_trans (le_of_eq ?_) (hC (a,i) _ hbnd)
  congr 1
  abel

include he hs in
theorem standard_vector_places [NumberField K] :
    (∃ C : ℝ, 1 ≤ C ∧ ∀ [Algebra K ℂ], standardErrorBound E e s ℂ C) ∧
    ∃ B : FinitePlace K → ℝ, (∀ v, 1 ≤ B v) ∧ (∀ᶠ v in cofinite, B v = 1) ∧
      ∀ (v : FinitePlace K) (L : Type) [NormedField L] [IsUltrametricDist L] [Algebra K L],
        (∀ z : K, ‖algebraMap K L z‖ = v z) → standardErrorBound E e s L (B v) := by
  classical
  obtain ⟨P,hP⟩ := standard_error_polynomials E e he s hs
  obtain ⟨C,hC,h⟩ := vectorComplexEval P
  refine ⟨⟨C,hC,?_⟩,finiteEvalBound P,fun v => (finiteEvalBound_spec P v).1,
    almost_finiteEvalBound P,?_⟩
  · intro alg
    exact hP ℂ C h
  · intro v L inst ult alg hv
    exact hP L _ (finite_eval_le P v L hv)

end
end Q484.AddBounds
