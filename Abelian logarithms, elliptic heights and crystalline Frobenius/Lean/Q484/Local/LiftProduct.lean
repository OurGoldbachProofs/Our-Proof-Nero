import Mathlib

namespace Q484.Local

variable {K I H : Type*} [NormedField K] [Fintype I] [Fintype H]

/-- Lines 1001–1013. The inner dimension does not enter the receiving
error when both scaled factors are integral. -/
theorem integral_product_lift
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (A A' : Matrix I H K) (B B' : Matrix H I K)
    {ε : ℝ} (he : 0 ≤ ε)
    (ha : ∀ i k, ‖A' i k‖ ≤ 1) (hb : ∀ k j, ‖B k j‖ ≤ 1)
    (da : ∀ i k, ‖A i k - A' i k‖ ≤ ε)
    (db : ∀ k j, ‖B k j - B' k j‖ ≤ ε) :
    (A' * B').rank ≤ Fintype.card H ∧
    ∀ i j, ‖(A * B - A' * B') i j‖ ≤ ε := by
  classical
  refine ⟨(Matrix.rank_mul_le_left _ _).trans A'.rank_le_card_width, ?_⟩
  intro i j
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  suffices ∀ s : Finset H, ‖∑ k ∈ s, (A i k * B k j - A' i k * B' k j)‖ ≤ ε from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using he
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    refine (ultra _ _).trans (max_le ?_ ih)
    rw [show A i k * B k j - A' i k * B' k j =
      (A i k - A' i k) * B k j + A' i k * (B k j - B' k j) by ring]
    apply (ultra _ _).trans
    rw [norm_mul, norm_mul]
    exact max_le
      ((mul_le_mul (da i k) (hb k j) (norm_nonneg _) he).trans (mul_one ε).le)
      ((mul_le_mul (ha i k) (db k j) (norm_nonneg _) zero_le_one).trans (one_mul ε).le)

end Q484.Local
