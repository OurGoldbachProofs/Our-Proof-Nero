import Mathlib

namespace Q484.Criterion

variable {J F : Type*} [Fintype J] [Field F] [NumberField F]

/-- Lines 4780–4800. Separate the original approximation from the change
of model, including both parameter rounding and Laurent truncation. -/
theorem traceErrorSplit (Y rounded model : J → ℝ) (X : J → F) (i : J) :
    Y i - (Algebra.trace ℚ F (X i) : ℝ) - rounded i =
      (Y i - (Algebra.trace ℚ F (X i) : ℝ) - model i) + (model i - rounded i) := by
  ring

/-- A uniform coordinate budget sufficient for the strict threshold in TraceData.err. -/
theorem traceErrUniform (Y rounded : J → ℝ) (X : J → F) {ε : ℝ}
    (h : ∀ i, |Y i - (Algebra.trace ℚ F (X i) : ℝ) - rounded i| ≤ ε)
    (budget : (Fintype.card J : ℝ) * ε ^ 2 < 1) :
    ∑ i, (Y i - (Algebra.trace ℚ F (X i) : ℝ) - rounded i)^2 < 1 := by
  refine lt_of_le_of_lt (b := ∑ _i : J, ε ^ 2) (Finset.sum_le_sum ?_) ?_
  · intro i _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  · simpa using budget

/-- Use the two squared Frobenius budgets directly, without paying for
the number of coordinates a second time. -/
theorem traceErrFrobenius (Y rounded model : J → ℝ) (X : J → F) {a b : ℝ}
    (ha : ∑ i, (Y i - (Algebra.trace ℚ F (X i) : ℝ) - model i)^2 ≤ a)
    (hb : ∑ i, (model i - rounded i)^2 ≤ b)
    (budget : 2 * (a + b) < 1) :
    ∑ i, (Y i - (Algebra.trace ℚ F (X i) : ℝ) - rounded i)^2 < 1 := by
  have bound (x y : ℝ) : (x + y)^2 ≤ 2 * (x^2 + y^2) := by
    nlinarith [sq_nonneg (x - y)]
  refine lt_of_le_of_lt (le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add ha hb) (by norm_num : (0 : ℝ) ≤ 2))) budget
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [traceErrorSplit Y rounded model X i]
  exact bound _ _

end Q484.Criterion
