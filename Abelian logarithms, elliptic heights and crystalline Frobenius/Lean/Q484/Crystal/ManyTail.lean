import Mathlib

namespace Q484.Crystal

open scoped BigOperators

/-- Section 7, many frames. The same Gauss bound controls both a factor
and its retained part. Each replacement costs at most ε times that bound. -/
theorem manyTail_product {ι K : Type*} [NormedField K]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (s : Finset ι) (f g : ι → K) (B : ι → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ B i)
    (hg : ∀ i ∈ s, ‖g i‖ ≤ B i)
    (he : ∀ i ∈ s, ‖f i - g i‖ ≤ ε * B i) :
    ‖(∏ i ∈ s, f i) - (∏ i ∈ s, g i)‖ ≤ ε * ∏ i ∈ s, B i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hε
  | @insert a s ha ih =>
    have hsub : s ⊆ insert a s := Finset.subset_insert _ _
    have hfa := hf a (Finset.mem_insert_self _ _)
    have hea := he a (Finset.mem_insert_self _ _)
    have htail := ih (fun i hi => hf i (hsub hi))
      (fun i hi => hg i (hsub hi)) (fun i hi => he i (hsub hi))
    have hprod : ‖∏ i ∈ s, g i‖ ≤ ∏ i ∈ s, B i := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i hi => hg i (hsub hi))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha,
      show f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
        f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) +
        (f a - g a) * (∏ i ∈ s, g i) by ring]
    apply (ultra _ _).trans
    rw [norm_mul, norm_mul]
    apply max_le
    · rw [mul_left_comm ε]
      exact mul_le_mul hfa htail (norm_nonneg _) ((norm_nonneg _).trans hfa)
    · rw [← mul_assoc ε]
      exact mul_le_mul hea hprod (norm_nonneg _) ((norm_nonneg _).trans hea)

/-- The coefficient of the truncation length in the exponent is unchanged. -/
theorem manyTail_exp {ι K : Type*} [NormedField K]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (s : Finset ι) (f g : ι → K) (cost loss : ℝ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ Real.exp cost)
    (hg : ∀ i ∈ s, ‖g i‖ ≤ Real.exp cost)
    (he : ∀ i ∈ s, ‖f i - g i‖ ≤ Real.exp (cost - loss)) :
    ‖(∏ i ∈ s, f i) - (∏ i ∈ s, g i)‖ ≤ Real.exp (s.card * cost - loss) := by
  have h := manyTail_product ultra s f g (fun _ => Real.exp cost)
    (Real.exp (-loss)) (Real.exp_pos _).le hf hg (by
      intro i hi
      rw [← Real.exp_add, add_comm, ← sub_eq_add_neg]
      exact he i hi)
  rw [Finset.prod_const, ← Real.exp_nat_mul, ← Real.exp_add, add_comm,
    ← sub_eq_add_neg] at h
  exact h

end Q484.Crystal
