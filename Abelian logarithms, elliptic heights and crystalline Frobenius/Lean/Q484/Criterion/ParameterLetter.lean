import Q484.Criterion.CorrectedMass
import Q484.General.PolynomialWordEval

namespace Q484.Criterion
open MvPolynomial NumberField
open scoped Classical
noncomputable section
variable {I S F V : Type} [Field F] [Fintype I] [DecidableEq I]

def parameterLetter (s : Finset S) (p : S → MvPolynomial V F) (U : S → Matrix I I F) :
    Matrix I I (MvPolynomial V F) :=
  Matrix.of fun i j => ∑ a ∈ s, C (U a i j) * p a

theorem parameterLetter_correct (s : Finset S) (p : S → MvPolynomial V F)
    (U : S → Matrix I I F) (R : Matrix I I F) :
    parameterLetter s p U * R.map C = parameterLetter s p (fun a => U a * R) := by
  ext i j : 1
  simp only [parameterLetter, Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply,
    Finset.sum_mul, map_sum, map_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring

theorem parameterLetter_eval (s : Finset S) (p : S → MvPolynomial V F)
    (U : S → Matrix I I F) (x : V → F) :
    (parameterLetter s p U).map (eval x) = ∑ a ∈ s, eval x (p a) • U a := by
  ext i j
  simp [parameterLetter, Matrix.sum_apply, mul_comm]

theorem parameterLetter_coeff (s : Finset S) (p : S → MvPolynomial V F)
    (U : S → Matrix I I F) (d : V →₀ ℕ) (i j : I) :
    (parameterLetter s p U i j).coeff d = ∑ a ∈ s, U a i j * (p a).coeff d := by
  simp [parameterLetter, MvPolynomial.coeff_sum, coeff_C_mul]

theorem parameterLetter_degree (s : Finset S) (p : S → MvPolynomial V F)
    (U : S → Matrix I I F) {D : ℕ} (hd : ∀ a ∈ s, (p a).totalDegree ≤ D) (i j : I) :
    (parameterLetter s p U i j).totalDegree ≤ D := by
  change (∑ a ∈ s, C (U a i j) * p a).totalDegree ≤ D
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  exact (totalDegree_mul _ _).trans (by simpa using hd a ha)

theorem parameterLetter_bound (s : Finset S) (p : S → MvPolynomial V F)
    (U : S → Matrix I I F) (R : Matrix I I F) (ψ : F →+* ℂ) (d : V →₀ ℕ)
    {B M : ℝ} (hb : 0 ≤ B) (hu : ∀ a ∈ s, ∀ i j, ‖ψ ((U a * R) i j)‖ ≤ B)
    (hp : ∑ a ∈ s, ‖ψ ((p a).coeff d)‖ ≤ M) (i j : I) :
    ‖ψ (((parameterLetter s p U * R.map C : Matrix I I (MvPolynomial V F)) i j).coeff d)‖ ≤
      B * M := by
  rw [parameterLetter_correct, parameterLetter_coeff, map_sum]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hp hb))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [map_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (hu a ha i j) (norm_nonneg _)

end
end Q484.Criterion
