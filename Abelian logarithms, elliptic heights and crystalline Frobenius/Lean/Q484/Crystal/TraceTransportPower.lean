import Mathlib

namespace Q484.Crystal
variable {K ι : Type*} [NormedField K] [IsUltrametricDist K] [Fintype ι]

theorem trace_transport_matrix_mul_bound (A B : Matrix ι ι K)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ i j, ‖A i j‖ ≤ a) (hB : ∀ i j, ‖B i j‖ ≤ b) (i j : ι) :
    ‖(A * B) i j‖ ≤ a*b := by
  rw [Matrix.mul_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb)
  intro k _
  rw [norm_mul]
  exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ha

theorem trace_transport_matrix_pow_bound [DecidableEq ι] (A : Matrix ι ι K)
    (a : ℝ) (ha : 0 ≤ a) (hA : ∀ i j, ‖A i j‖ ≤ a)
    (n : ℕ) (i j : ι) : ‖(A^n) i j‖ ≤ a^n := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero,pow_zero,Matrix.one_apply]
    split <;> simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact trace_transport_matrix_mul_bound (A^n) A (a^n) a (pow_nonneg ha _) ha ih hA i j

theorem trace_transport_power (q : ℕ) (F V : Matrix (Fin 2) (Fin 2) K)
    (hF : ∀ i j, ‖F i j‖ ≤ 1) (hV : ∀ i j, ‖V i j‖ ≤ 1)
    (bound : ‖(q : K)⁻¹‖ ≤ (q : ℝ)) (n : ℕ) (i j : Fin 2) :
    ‖(F^n) i j‖ ≤ 1 ∧ ‖(((q : K)⁻¹ • V)^n) i j‖ ≤ (q : ℝ)^n := by
  constructor
  · simpa only [one_pow] using trace_transport_matrix_pow_bound F 1 zero_le_one hF n i j
  · refine trace_transport_matrix_pow_bound _ _ (Nat.cast_nonneg q) ?_ n i j
    intro k l
    change ‖(q : K)⁻¹ * V k l‖ ≤ (q : ℝ)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hV k l)).trans bound

end Q484.Crystal
