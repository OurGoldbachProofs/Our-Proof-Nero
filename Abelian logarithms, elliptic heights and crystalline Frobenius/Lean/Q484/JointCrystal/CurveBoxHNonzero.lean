import Q484.HeightGrid.HValue

namespace Q484.JointCrystal
open Q484.HeightGrid PowerSeries

variable {K : Type*} [NormedField K] [CompleteSpace K]

theorem curveBoxHNonzero {P : PowerSeries K} {A B : ℝ} {q : K}
    (h0 : constantCoeff P = 1) (hP : ∀ n, ‖P.coeff n‖ ≤ A * B^n)
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hq : (A+1)*B*‖q‖ < 1) :
    hValue P q ≠ 0 := by
  let r := B * ‖q‖
  have hr : 0 ≤ r := mul_nonneg hB (norm_nonneg _)
  have hs : (A + 1) * r < 1 := by simpa only [r, mul_assoc] using hq
  have hr1 : r < 1 := (le_mul_of_one_le_left hr (by linarith : 1 ≤ A+1)).trans_lt hs
  have ht := hValue_summable hP hB hr1
  have hu : Summable (fun n : ℕ => ‖P.coeff (n+1) * q ^ (n+1)‖) :=
    (summable_nat_add_iff 1).mpr ht
  have hg := (hasSum_geometric_of_lt_one hr hr1).mul_left (A*r)
  have hlt : ‖∑' n : ℕ, P.coeff (n+1) * q ^ (n+1)‖ < 1 := by
    refine (norm_tsum_le_tsum_norm hu).trans_lt
      ((hu.tsum_le_tsum ?_ hg.summable).trans_lt ?_)
    · intro n
      rw [norm_mul, norm_pow]
      refine (mul_le_mul_of_nonneg_right (hP (n+1)) (by positivity : 0 ≤ ‖q‖^(n+1))).trans_eq ?_
      change A * B ^ (n+1) * ‖q‖ ^ (n+1) = A*r*r^n
      rw [mul_assoc, ← mul_pow, pow_succ]
      unfold r
      ring
    · rw [hg.tsum_eq, ← div_eq_mul_inv]
      exact (div_lt_one (sub_pos.mpr hr1)).mpr (by linarith)
  intro he
  unfold hValue at he
  rw [ht.of_norm.tsum_eq_zero_add, pow_zero, mul_one, coeff_zero_eq_constantCoeff, h0] at he
  rw [eq_neg_of_add_eq_zero_right he, norm_neg, norm_one] at hlt
  exact lt_irrefl _ hlt

end Q484.JointCrystal
