import Q484.Arch.Polydisc
import Q484.Arch.Taylor

/-! Section 3.1, lines 866–868. Multiply a section polynomial by the
truncated exponential, retaining the degree and coefficient estimates. -/
noncomputable section
namespace Q484.Arch
open MvPolynomial

variable {σ : Type*}

def expPolynomial (Z : MvPolynomial σ ℂ) (M : ℕ) : MvPolynomial σ ℂ :=
  ∑ k ∈ Finset.range M, Z ^ k * C ((k.factorial : ℂ)⁻¹)

theorem eval_expPolynomial (z : σ → ℂ) (Z : MvPolynomial σ ℂ) (M : ℕ) :
    eval z (expPolynomial Z M) =
      ∑ k ∈ Finset.range M, (eval z Z) ^ k / (k.factorial : ℂ) := by
  simp only [expPolynomial, map_sum, map_mul, map_pow, eval_C, div_eq_mul_inv]

theorem expPolynomial_totalDegree (Z : MvPolynomial σ ℂ) (M : ℕ) :
    (expPolynomial Z M).totalDegree ≤ M * Z.totalDegree := by
  have hp (k : ℕ) : (Z ^ k).totalDegree ≤ k * Z.totalDegree := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.succ_mul]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_right ih _)
  unfold expPolynomial
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro k hk
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]
  exact (hp k).trans (Nat.mul_le_mul_right _ (Finset.mem_range.mp hk).le)

theorem sectionPolynomial_totalDegree (P Z : MvPolynomial σ ℂ) (M : ℕ) :
    (P * expPolynomial Z M).totalDegree ≤ P.totalDegree + M * Z.totalDegree :=
  (MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add_left (expPolynomial_totalDegree Z M) _)

theorem expPolynomial_norm_eval (z : σ → ℂ) (Z : MvPolynomial σ ℂ) (M : ℕ) :
    ‖eval z (expPolynomial Z M)‖ ≤ Real.exp ‖eval z Z‖ := by
  rw [eval_expPolynomial]
  exact (norm_sum_le _ _).trans (expTaylor_coeff_sum _ _)

theorem sectionPolynomial_coeff_le [Fintype σ] (P Z : MvPolynomial σ ℂ)
    (M : ℕ) (k : σ →₀ ℕ) {B R : ℝ}
    (hP : ∀ z : σ → ℂ, (∀ i, ‖z i‖ = 1) → ‖eval z P‖ ≤ B)
    (hZ : ∀ z : σ → ℂ, (∀ i, ‖z i‖ = 1) → ‖eval z Z‖ ≤ R) :
    ‖(P * expPolynomial Z M).coeff k‖ ≤ B * Real.exp R := by
  apply polydisc_coeff_le
  intro z hz
  rw [map_mul, norm_mul]
  exact mul_le_mul (hP z hz)
    ((expPolynomial_norm_eval z Z M).trans (Real.exp_le_exp.mpr (hZ z hz)))
    (norm_nonneg _) ((norm_nonneg _).trans (hP z hz))

theorem sectionPolynomial_error (P Z : MvPolynomial σ ℂ) (M : ℕ) (z : σ → ℂ)
    (h : 8 * ‖eval z Z‖ ≤ (M : ℝ)) :
    ‖eval z P * Complex.exp (eval z Z) - eval z (P * expPolynomial Z M)‖ ≤
      ‖eval z P‖ * ((1 / 2 : ℝ) ^ M * 2) := by
  rw [map_mul, eval_expPolynomial, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (expTaylor_error _ _ h) (norm_nonneg _)

end Q484.Arch
