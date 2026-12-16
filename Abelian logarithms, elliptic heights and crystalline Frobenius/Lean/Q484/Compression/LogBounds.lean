import Mathlib

noncomputable section
namespace Q484.Compression
open Polynomial

/-- The term of degree zero vanishes by the convention for division by zero. -/
def truncatedLog (J : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (J + 1), C ((-1 : ℂ) ^ (k + 1) / k) * X ^ k

theorem logTerm_norm (k : ℕ) : ‖(-1 : ℂ) ^ (k + 1) / k‖ ≤ 1 := by
  cases k with
  | zero => simp
  | succ n =>
    have h : (1 : ℝ) ≤ (↑(n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast, one_div]
    exact inv_le_one_of_one_le₀ h

theorem truncatedLog_pow_bound (J n d : ℕ) :
    ‖((truncatedLog J) ^ n).coeff d‖ ≤ ((J : ℝ) + 1) ^ n := by
  induction n generalizing d with
  | zero =>
    by_cases h : d = 0 <;> simp [coeff_one, h]
  | succ n ih =>
    rw [pow_succ, truncatedLog, Finset.mul_sum, finsetSum_coeff]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ Finset.range (J + 1), ((J : ℝ) + 1) ^ n := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← mul_assoc, coeff_mul_X_pow']
        split
        · rw [coeff_mul_C, norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (logTerm_norm k)).trans
            (ih (d - k))
        · rw [norm_zero]; positivity
      _ = _ := by simp [pow_succ, mul_comm]

def logSubstitutionMatrix (J : ℕ) : Matrix (Fin (J+1)) (Fin (J+1)) ℂ :=
  Matrix.of fun d n => (truncatedLog J ^ n.val).coeff d.val

def tensorLogSubstitution (ι : Type*) [Fintype ι] (J : ℕ) :
    Matrix (ι → Fin (J+1)) (ι → Fin (J+1)) ℂ :=
  Matrix.of fun d n => ∏ i, logSubstitutionMatrix J (d i) (n i)

theorem tensorLogSubstitution_bound {ι : Type*} [Fintype ι] {J : ℕ}
    (d n : ι → Fin (J+1)) :
    ‖tensorLogSubstitution ι J d n‖ ≤ ((J : ℝ) + 1) ^ (∑ i, (n i).val) := by
  rw [tensorLogSubstitution, Matrix.of_apply, norm_prod, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    fun i _ => truncatedLog_pow_bound J (n i).val (d i).val

end Q484.Compression
