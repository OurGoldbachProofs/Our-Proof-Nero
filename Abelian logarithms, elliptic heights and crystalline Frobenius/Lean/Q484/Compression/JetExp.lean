import Q484.Compression.JetBounds

noncomputable section
namespace Q484.Compression
open Polynomial Q484.Smooth

/-- Taylor polynomial of exp(X) - 1, including the zero constant term. -/
def truncatedExpMinusOne (J : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (J + 1), C (if k = 0 then 0 else (k.factorial : ℂ)⁻¹) * X ^ k

theorem expMinusOneTerm_norm (k : ℕ) :
    ‖(if k = 0 then 0 else (k.factorial : ℂ)⁻¹)‖ ≤ 1 := by
  split
  · simp
  · rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos k)

theorem truncatedExpMinusOne_pow_bound (J n d : ℕ) :
    ‖(truncatedExpMinusOne J ^ n).coeff d‖ ≤ ((J : ℝ) + 1) ^ n := by
  induction n generalizing d with
  | zero =>
    by_cases h : d = 0 <;> simp [coeff_one, h]
  | succ n ih =>
    rw [pow_succ, truncatedExpMinusOne, Finset.mul_sum, finsetSum_coeff]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ Finset.range (J + 1), ((J : ℝ) + 1) ^ n := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← mul_assoc, coeff_mul_X_pow']
        by_cases h : k ≤ d
        · rw [if_pos h, coeff_mul_C, norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (expMinusOneTerm_norm k)).trans
            (ih (d - k))
        · rw [if_neg h, norm_zero]; positivity
      _ = _ := by simp [pow_succ, mul_comm]

def expSubstitutionMatrix (J : ℕ) : Matrix (Fin (J+1)) (Fin (J+1)) ℂ :=
  Matrix.of fun d n => (truncatedExpMinusOne J ^ n.val).coeff d.val

def tensorExpSubstitution (ι : Type*) [Fintype ι] (J : ℕ) :
    Matrix (ι → Fin (J+1)) (ι → Fin (J+1)) ℂ :=
  Matrix.of fun d n => ∏ i, expSubstitutionMatrix J (d i) (n i)

theorem tensorExpSubstitution_bound {ι : Type*} [Fintype ι] {J : ℕ}
    (d n : ι → Fin (J+1)) :
    ‖tensorExpSubstitution ι J d n‖ ≤ ((J : ℝ) + 1) ^ (∑ i, (n i).val) := by
  rw [tensorExpSubstitution, Matrix.of_apply, norm_prod, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    fun i _ => truncatedExpMinusOne_pow_bound J (n i).val (d i).val

def jetExp (d J : ℕ) : Matrix (JetIndex d J) (JetIndex d J) ℂ :=
  (tensorExpSubstitution (Fin d) J).submatrix jetBoxIndex jetBoxIndex

variable {d J : ℕ}

theorem jetExp_degree_bound (a b : JetIndex d J) :
    ‖jetExp d J a b‖ ≤ ((J : ℝ) + 1) ^ jetDegree b.val :=
  tensorExpSubstitution_bound (jetBoxIndex a) (jetBoxIndex b)

theorem jetExp_bound (a b : JetIndex d J) :
    ‖jetExp d J a b‖ ≤ ((J : ℝ) + 1) ^ J :=
  (jetExp_degree_bound a b).trans (pow_le_pow_right₀ (by simp) b.property.le)

end Q484.Compression
