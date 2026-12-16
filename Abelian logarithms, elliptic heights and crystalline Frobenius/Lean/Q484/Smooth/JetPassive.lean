import Q484.Smooth.JetPower

namespace Q484.Smooth
open scoped Kronecker

variable {A α : Type*} [Fintype A] [DecidableEq A]
    (B : Type*) [Fintype B] [DecidableEq B]

private theorem jetPassive_pow (P : Matrix A A ℂ) (n : ℕ) :
    (P ⊗ₖ (1 : Matrix B B ℂ)) ^ n = (P ^ n) ⊗ₖ (1 : Matrix B B ℂ) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    ext ⟨a,b⟩ ⟨c,e⟩ : 1
    by_cases ha : a = c <;> by_cases hb : b = e <;>
      simp [Matrix.kronecker_apply, Matrix.one_apply, ha, hb]
  | succ n ih =>
    rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, Matrix.one_mul, pow_succ]

theorem jetSeries_passive (T : ℕ) (P : Matrix A A ℂ) :
    jetSeries T (P ⊗ₖ (1 : Matrix B B ℂ)) =
      jetSeries T P ⊗ₖ (1 : Matrix B B ℂ) := by
  unfold jetSeries
  simp only [jetPassive_pow]
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  simp only [Matrix.kronecker_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul, mul_assoc]

theorem jetPassive [Fintype α] (T : ℕ) (M : α → Matrix A A ℂ) (c : α → ℂ) :
    jetSeries T (∑ i, c i • (M i ⊗ₖ (1 : Matrix B B ℂ))) =
      jetSeries T (∑ i, c i • M i) ⊗ₖ (1 : Matrix B B ℂ) := by
  rw [← jetSeries_passive]
  apply congrArg (jetSeries T)
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  simp only [Matrix.kronecker_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul, mul_assoc]

end Q484.Smooth
