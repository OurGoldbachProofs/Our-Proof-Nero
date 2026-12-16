import Q484.AddSection.MaxChart
import Q484.AddSection.Standard
import Q484.AddGraph.ChartEval

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.AddChange
open Q484.Geometry Q484.AddGraph Q484.AddSection Q484.Local
open Q484.Projection.ProjectiveChart Q484.Main
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

variable {K I : Type} [Field K] {A : AbelianVariety K}

theorem ratio_norm {L : Type} [NormedField L] [Algebra K L]
    (e : A.variety.left ⟶ space I K) (y : A.pointsOver L)
    (c : MaxChart e y) (i : I)
    (hi : y.toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K i)
    (R : ℝ) (hsep : 1 ≤ R * ‖c.coord i‖) (j : I) :
    ‖ambientEval _ y.toMul hi
      (e.app (U K i) (sectionEquiv K i (ratio K i j)))‖ ≤ R := by
  rw [chartEval e i y.toMul hi j]
  have hp : 0 < ‖c.coord i‖ := norm_pos_iff.mpr ((c.normed.mem i).mpr hi)
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_comm R] at hsep
  have hh := (c.normed.bound j).trans hsep
  rw [c.normed.chart i hi j, norm_mul] at hh
  exact hh

variable (E : VectorExtension A) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (hs0 : ∀ i (u : fieldSource K ⟶ standardObject A e i),
      u ≫ standardMap A e i = 1 → u ≫ s i = 1)

/- Evaluate the addition law at Y + 0 = Y. The polynomial family is fixed
over the base field before choosing the valued extension or the point. -/
include he hs hs0 in
theorem transition [Fintype I] :
    ∃ P : ((Fin 3 → I) × Fin E.degree) → MvPolynomial (Fin 3 × I) K,
      ∀ (L : Type) [NormedField L] [Algebra K L] (b : E.ambientPoints L)
        (c : MaxChart e (E.project _ b)) (i : I)
        (hi : (E.project _ b).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K i)
        (R : ℝ), 1 ≤ R → 1 ≤ R * ‖c.coord i‖ →
        ∃ (a : Fin 3 → I) (x : Fin 3 × I → L), (∀ j, ‖x j‖ ≤ R) ∧
          ∀ k, vectorAt E b (sectionValueAt E e s i (E.project _ b) hi) k =
            chartVector E e s b c k + MvPolynomial.aeval x (P (a,k)) := by
  choose P hP using standardPolynomials E e he s hs
  refine ⟨fun t => P t.1 t.2, ?_⟩
  intro L _ _ b c i hi R hR hsep
  let d := chosenChart e (0 : A.pointsOver L)
  let a : Fin 3 → I := ![c.idx, d.idx, i]
  let y : Fin 3 → A.pointsOver L := ![E.project _ b, 0, E.project _ b]
  have hy (r : Fin 3) : (y r).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K (a r) := by
    fin_cases r
    · exact c.mem
    · exact d.mem
    · exact hi
  let x := fun j : Fin 3 × I =>
    ambientEval _ (y j.1).toMul (hy j.1) (ratios A e a j.1 j.2)
  refine ⟨a, x, ?_, ?_⟩
  · rintro ⟨r,j⟩
    fin_cases r
    · exact ratio_norm e _ c _ c.mem R (by rw [c.unit, norm_one, mul_one]; exact hR) j
    · exact ratio_norm e _ d _ d.mem R (by rw [d.unit, norm_one, mul_one]; exact hR) j
    · exact ratio_norm e _ c i hi R hsep j
  have hh := hP a L y hy (add_zero (E.project _ b)) b 0 rfl
    (map_zero (E.project (Over.mk (fieldSpecMap K L))))
  change vectorAt E (b + 0) (sectionValueAt E e s i (E.project _ b) hi) =
    chartVector E e s b c + vectorAt E 0 (sectionValueAt E e s d.idx 0 d.mem) +
      (fun k => MvPolynomial.aeval x (P a k)) at hh
  rw [add_zero, vectorAt_zero E e s hs0, add_zero] at hh
  exact fun k => congrFun hh k

end Q484.AddChange
