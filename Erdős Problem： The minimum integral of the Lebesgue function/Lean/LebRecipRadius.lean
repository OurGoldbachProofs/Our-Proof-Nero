import LebRecipBasic
open Real MeasureTheory Filter
open scoped Real BigOperators
noncomputable section
namespace Leb
variable {n : ℕ}
theorem recip_radius (hn : 20 ≤ n) :
    0 < r n ∧ r n < 1 ∧ log n / (1-r n) ≤ 2*n ∧ r n^(2*n-2) ≤ 1/(n:ℝ)^19 := by
  have h20 : 20 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hl := log_pos (show 1 < (n:ℝ) by linarith)
  have hh : 0 < h n := by unfold h; positivity
  have ht : r n < 1 := exp_lt_one_iff.mpr (by linarith)
  refine ⟨exp_pos _,ht,?_,?_⟩
  · have est := Real.add_one_le_exp (h n)
    have he : (1+h n)*r n ≤ 1 := by
      rw [r,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
      linarith
    have hm := mul_le_mul_of_nonneg_right he hp.le
    have hh' : h n * n = 10 * log n := div_mul_cancel₀ _ hp.ne'
    have hb : 10*log n * r n ≤ n * (1 - r n) := by
      rw [← hh']; nlinarith
    rw [div_le_iff₀ (sub_pos.mpr ht)]
    nlinarith [mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos hp) (sub_pos.mpr ht).le]
  · rw [r,← exp_nat_mul,one_div,← Real.exp_log (pow_pos hp 19),Real.log_pow,← exp_neg]
    rw [exp_le_exp]
    rw [Nat.cast_sub (by omega : 2 ≤ 2*n),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
    unfold h
    push_cast
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h20 hl.le]
#print axioms recip_radius
end Leb
