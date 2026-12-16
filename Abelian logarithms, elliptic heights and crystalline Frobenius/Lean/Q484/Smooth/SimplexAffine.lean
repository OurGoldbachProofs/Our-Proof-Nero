import Mathlib

namespace Q484.Smooth

open MvPolynomial
noncomputable section

variable {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (b : ι → ℂ)

def simplexAffineVar (i : ι) : MvPolynomial ι ℂ :=
  (∑ j, C (A i j) * X j) + C (b i)

def simplexAffine : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
  aeval (simplexAffineVar A b)

theorem simplexAffine_expand (p : MvPolynomial ι ℂ) :
    simplexAffine A b p = ∑ d ∈ p.support, C (p.coeff d) *
      ∏ j ∈ d.support, (simplexAffineVar A b j) ^ d j := by
  conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  exact aeval_monomial (simplexAffineVar A b) d (p.coeff d)

theorem simplexAffineVar_eval (i : ι) (x : ι → ℂ) :
    eval x (simplexAffineVar A b i) = (A.mulVec x + b) i := by
  simp [simplexAffineVar, Matrix.mulVec, dotProduct]

theorem simplexAffine_eval (p : MvPolynomial ι ℂ) (x : ι → ℂ) :
    eval x (simplexAffine A b p) = eval (A.mulVec x + b) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [simplexAffine, aeval_C]
    change eval x (C c) = eval (A.mulVec x + b) (C c)
    simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    rw [simplexAffine, aeval_X, simplexAffineVar_eval, eval_X]

theorem simplexAffineVar_degree (i : ι) : (simplexAffineVar A b i).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine totalDegree_finsetSum_le fun j _ => ?_
  exact (totalDegree_mul _ _).trans (by simp)

theorem simplexAffine_degree (p : MvPolynomial ι ℂ) :
    (simplexAffine A b p).totalDegree ≤ p.totalDegree := by
  rw [simplexAffine_expand]
  refine totalDegree_finsetSum_le fun d hd => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree hd))
  change _ ≤ ∑ j ∈ d.support, d j
  refine Finset.sum_le_sum fun j _ => ?_
  exact (totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left (d j) (simplexAffineVar_degree A b j)).trans_eq (Nat.mul_one _))

end
end Q484.Smooth

