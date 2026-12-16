import Mathlib

noncomputable section
namespace Q484.Mixed

variable {T : Type*} [Fintype T]

def complexCharacter (r : T → ℤ) (b : T → ℂ) (x : ℂ) (y : T → ℂ) : ℂ :=
  (∏ i, y i ^ r i) * Complex.exp (-x * ∑ i, (r i : ℂ) * b i)

theorem complexCharacter_eval (r : T → ℤ) (b : T → ℂ) (x : ℂ) (ζ : T → ℂ) :
    complexCharacter r b x (fun i => ζ i * Complex.exp (x * b i)) =
      ∏ i, ζ i ^ r i := by
  have he : (∏ i, Complex.exp (x * b i) ^ r i) =
      Complex.exp (x * ∑ i, (r i : ℂ) * b i) := by
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_left_comm x (r i : ℂ), Complex.exp_int_mul]
  unfold complexCharacter
  simp only [mul_zpow, Finset.prod_mul_distrib, he]
  rw [mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, mul_one]

theorem complexCharacter_coeff_bound (r : T → ℤ) (b : T → ℂ) (m : ℝ)
    (h : ∀ i, |(r i : ℝ)| ≤ m) :
    ‖∑ i, (r i : ℂ) * b i‖ ≤ m * ∑ i, ‖b i‖ := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

end Q484.Mixed
