import Q484.AddSection.StandardPoint

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.AddSection
open Q484.Geometry Q484.AddGraph Q484.Local Q484.Projection.ProjectiveChart
attribute [local instance] sectionAlgebra
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {K I : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)

include he hs in
theorem standardPolynomials (a : Fin 3 → I) :
    ∃ P : Fin E.degree → MvPolynomial (Fin 3 × I) K,
      ∀ (L : Type) [Field L] [Algebra K L] (y : Fin 3 → A.pointsOver L)
        (hy : ∀ r, (y r).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K (a r)),
      y 0 + y 1 = y 2 →
      ∀ b c : E.ambientPoints L, E.project _ b = y 0 → E.project _ c = y 1 →
        vectorAt E (b + c) (sectionValueAt E e s (a 2) (y 2) (hy 2)) =
          vectorAt E b (sectionValueAt E e s (a 0) (y 0) (hy 0)) +
          vectorAt E c (sectionValueAt E e s (a 1) (y 1) (hy 1)) +
          (fun i => MvPolynomial.aeval (fun j : Fin 3 × I =>
            ambientEval _ (y j.1).toMul (hy j.1) (ratios A e a j.1 j.2)) (P i)) := by
  obtain ⟨P, hP⟩ := graphChartPolynomials E (B := rings A e a) (chartMap A e a)
    (fun r => s (a r)) (fun r => hs (a r)) (ratios A e a)
    (fun r => chartGen A.variety e he (a r))
  refine ⟨P, ?_⟩
  intro L _ _ y hy hyadd b c hb hc
  let φ : ∀ r, rings A e a r →ₐ[K] L :=
    fun r => ambientEval (e ⁻¹ᵁ U K (a r)) (y r).toMul (hy r)
  have hφ (r : Fin 3) : chartPull (φ r) ≫ chartMap A e a r = (y r).toMul :=
    chartPoint_eq e (a r) (y r) (hy r)
  exact hP L φ (by rw [hφ, hφ, hφ]; exact congrArg Additive.toMul hyadd)
    b c (by rw [hφ]; exact hb) (by rw [hφ]; exact hc)

end
end Q484.AddSection
