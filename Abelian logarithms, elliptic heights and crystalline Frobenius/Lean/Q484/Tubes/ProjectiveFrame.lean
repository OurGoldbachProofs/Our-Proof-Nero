import Q484.Tubes.ProjectivePull
import Q484.Tubes.ProjectiveNorm
import Q484.PositiveSection.Affine
import Q484.Geometry.AffineEval
import Q484.Projection.ProjectiveChartEquiv

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.Main
open Q484.Projection.ProjectiveChart MvPolynomial
open scoped CategoryTheory.MonObj

namespace Q484.Tubes
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
attribute [local instance] MvPolynomial.weightedGradedAlgebra sectionAlgebra

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {n : ℕ}

theorem projectiveFrame_eq (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin n) K) (j : Fin n)
    (q : poly K j →ₐ[K] Γ(A.variety.left, e ⁻¹ᵁ U K j))
    (hq : ∀ r, q r = e.app (U K j) (chartEquiv K j r))
    (p : fieldRows E.total ℂ) (hp : inChart (projectPoint E e p) j) :
    ‖PositiveSection.frame (fun l : {l : Fin n // l ≠ j} => q (X l))
      (ambientEval (e ⁻¹ᵁ U K j) (p.toMul ≫ E.projection) hp)‖ =
      projectiveNorm (projectPoint E e p) j := by
  let f (i : Fin n) := ‖affineCoord (projectPoint E e p) j hp i‖ ^ 2
  have he (l : {l : Fin n // l ≠ j}) :
      ambientEval (e ⁻¹ᵁ U K j) (p.toMul ≫ E.projection) hp (q (X l)) =
        affineCoord (projectPoint E e p) j hp l.val := by
    rw [hq, chartEquiv_X]
    rfl
  have hs : (∑ i, f i) = 1 + ∑ l : {l : Fin n // l ≠ j}, f l.val := by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ j),
      show f j = 1 by simp [f, affineCoord_self]]
    congr 1
    symm
    apply Finset.sum_bij (fun l _ => l.val)
    · intro l _
      exact Finset.mem_erase.mpr ⟨l.property, Finset.mem_univ _⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro i hi
      exact ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩
    · intros
      rfl
  rw [projectiveNorm_eq _ j j hp, affineCoord_self, norm_one, one_div]
  unfold PositiveSection.frame
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [he]
  exact congrArg (fun t : ℝ => (Real.sqrt t)⁻¹) hs.symm

end Q484.Tubes
