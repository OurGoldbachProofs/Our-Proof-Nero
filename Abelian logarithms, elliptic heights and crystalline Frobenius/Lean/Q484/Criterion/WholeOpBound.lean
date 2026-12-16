import Mathlib

namespace Q484.Criterion
open MvPolynomial

variable {I V F : Type*} [Field F] [Fintype I]

theorem wholeOpBound (τ : F →+* ℂ) (x : V → F)
    (shift : Matrix I I (MvPolynomial V F)) (corr lift : Matrix I I F)
    {S C₀ L : ℝ} (hs : ∀ i j, ‖τ (eval x (shift i j))‖ ≤ S)
    (hc : ∀ i j, ‖τ (corr i j)‖ ≤ C₀) (hl : ∀ i j, ‖τ (lift i j)‖ ≤ L)
    (i j : I) :
    ‖τ (eval x ((shift * corr.map C + lift.map C : Matrix I I (MvPolynomial V F)) i j))‖ ≤
      Fintype.card I * S * C₀ + L := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, map_add,
    map_sum, map_mul, eval_C]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hl i j))
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k : I, S * C₀ := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul]
      exact mul_le_mul (hs i k) (hc k j) (norm_nonneg _) ((norm_nonneg _).trans (hs i k))
    _ = _ := by simp [mul_assoc]

theorem wholeEvalBound (τ : F →+* ℂ) (x : V → F) (P : MvPolynomial V F)
    {R M : ℝ} {d : ℕ} (hr : 1 ≤ R) (hx : ∀ i, ‖τ (x i)‖ ≤ R)
    (hd : P.totalDegree ≤ d) (hm : (∑ e ∈ P.support, ‖τ (P.coeff e)‖) ≤ M) :
    ‖τ (eval x P)‖ ≤ M * R ^ d := by
  classical
  rw [MvPolynomial.eval_eq, map_sum]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right hm (pow_nonneg (zero_le_one.trans hr) d)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun e he => ?_
  have h : e.sum (fun _ m => m) ≤ d :=
    le_trans (Finset.le_sup (f := fun a : V →₀ ℕ => a.sum (fun _ m => m)) he) hd
  rw [map_mul, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine le_trans ?_ (pow_le_pow_right₀ hr h)
  simp only [Finsupp.sum, map_prod, map_pow, norm_prod, norm_pow]
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) ?_
  intro k _
  exact pow_le_pow_left₀ (norm_nonneg _) (hx k) _

theorem wholeOpBound_coeff (τ : F →+* ℂ) (x : V → F)
    (shift : Matrix I I (MvPolynomial V F)) (corr lift : Matrix I I F)
    {M R C₀ L : ℝ} {d : ℕ} (hr : 1 ≤ R) (hx : ∀ i, ‖τ (x i)‖ ≤ R)
    (hd : ∀ i j, (shift i j).totalDegree ≤ d)
    (hm : ∀ i j, (∑ e ∈ (shift i j).support, ‖τ ((shift i j).coeff e)‖) ≤ M)
    (hc : ∀ i j, ‖τ (corr i j)‖ ≤ C₀) (hl : ∀ i j, ‖τ (lift i j)‖ ≤ L)
    (i j : I) :
    ‖τ (eval x ((shift * corr.map C + lift.map C : Matrix I I (MvPolynomial V F)) i j))‖ ≤
      Fintype.card I * (M * R ^ d) * C₀ + L :=
  wholeOpBound τ x shift corr lift
    (fun u v => wholeEvalBound τ x _ hr hx (hd u v) (hm u v)) hc hl i j

end Q484.Criterion
