import Mathlib

namespace Q484.HeightGrid
noncomputable section
variable {K : Type*} [NormedField K] [CompleteSpace K]

def hValue (P : PowerSeries K) (q : K) : K :=
  ∑' n : ℕ, P.coeff n * q ^ n

theorem hValue_summable {P : PowerSeries K} {A B : ℝ} {q : K}
    (hP : ∀ n, ‖P.coeff n‖ ≤ A * B^n) (hB : 0 ≤ B) (hq : B * ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖P.coeff n * q ^ n‖) := by
  have hs := (summable_geometric_of_lt_one (mul_nonneg hB (norm_nonneg q)) hq).mul_left A
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs
  rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hP n) (by positivity)

theorem hValue_mul {P Q : PowerSeries K} {q : K}
    (hp : Summable (fun n : ℕ => ‖P.coeff n * q ^ n‖))
    (hq : Summable (fun n : ℕ => ‖Q.coeff n * q ^ n‖)) :
    hValue (P*Q) q = hValue P q * hValue Q q := by
  unfold hValue
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hp hq]
  apply tsum_congr
  intro n
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hn : ij.1 + ij.2 = n := by simpa using hij
  rw [← hn, pow_add]
  ring

theorem hValue_cocycle {X Y R Z : PowerSeries K} {q : K} {A B : ℝ}
    (h : X * Y = R * Z) (hX : ∀ n, ‖X.coeff n‖ ≤ A * B^n)
    (hY : ∀ n, ‖Y.coeff n‖ ≤ A * B^n) (hR : ∀ n, ‖R.coeff n‖ ≤ A * B^n)
    (hZ : ∀ n, ‖Z.coeff n‖ ≤ A * B^n) (hB : 0 ≤ B) (hq : B * ‖q‖ < 1) :
    hValue X q * hValue Y q = hValue R q * hValue Z q := by
  rw [← hValue_mul (hValue_summable hX hB hq) (hValue_summable hY hB hq), h,
      hValue_mul (hValue_summable hR hB hq) (hValue_summable hZ hB hq)]

omit [CompleteSpace K] in
theorem hCoeff_mul [IsUltrametricDist K] {P Q : PowerSeries K} {A C B : ℝ}
    (hP : ∀ n, ‖P.coeff n‖ ≤ A * B^n) (hQ : ∀ n, ‖Q.coeff n‖ ≤ C * B^n)
    (hB : 0 ≤ B) (n : ℕ) : ‖(P*Q).coeff n‖ ≤ A*C*B^n := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hP 0)
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hQ 0)
  rw [PowerSeries.coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro i hi
  have he : i.1 + i.2 = n := by simpa using hi
  rw [norm_mul]
  refine (mul_le_mul (hP i.1) (hQ i.2) (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, ← pow_add, he]

end
end Q484.HeightGrid
