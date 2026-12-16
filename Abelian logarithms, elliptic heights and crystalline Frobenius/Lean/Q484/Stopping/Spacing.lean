import Mathlib

namespace Q484.Stopping

/-- In a fixed frequency class the exceptional nodes have distinct labels.
Here a label records the integral vector away from the distinguished coordinate. -/
theorem close_count {ι κ : Type*} (s : Finset ι) (labels : Finset κ)
    (label : ι → κ) (node : ι → ℂ) (x : ℂ) (r : ℝ)
    (hl : ∀ i ∈ s, label i ∈ labels)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, label i = label j → i ≠ j →
      2 * r ≤ ‖node i - node j‖) :
    (s.filter fun i => ‖x - node i‖ < r).card ≤ labels.card := by
  apply Finset.card_le_card_of_injOn label
  · exact fun i hi => hl i (Finset.mem_filter.mp hi).1
  intro i hi j hj hij
  obtain ⟨hi, hix⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj, hjx⟩ := Finset.mem_filter.mp hj
  by_contra hne
  have ht := norm_sub_le (x - node j) (x - node i)
  rw [sub_sub_sub_cancel_left] at ht
  have hs := hsep i hi j hj hij hne
  rw [two_mul] at hs
  exact (not_lt_of_ge hs) (ht.trans_lt (add_lt_add hjx hix))

/-- Separate large and small denominators before multiplying. -/
theorem inverse_product {ι κ : Type*} (s : Finset ι) (labels : Finset κ)
    (label : ι → κ) (node : ι → ℂ) (x : ℂ) (r A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hl : ∀ i ∈ s, label i ∈ labels)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, label i = label j → i ≠ j →
      2 * r ≤ ‖node i - node j‖)
    (hfar : ∀ i ∈ s, r ≤ ‖x - node i‖ → ‖x - node i‖⁻¹ ≤ Real.exp A)
    (hall : ∀ i ∈ s, ‖x - node i‖⁻¹ ≤ Real.exp B) :
    ∏ i ∈ s, ‖x - node i‖⁻¹ ≤ Real.exp (s.card * A + labels.card * B) := by
  classical
  calc
    _ ≤ ∏ i ∈ s, Real.exp (A + if ‖x - node i‖ < r then B else 0) := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) ?_
      intro i hi
      split
      · exact (hall i hi).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left hA))
      · rename_i h
        rw [add_zero]
        exact hfar i hi (le_of_not_gt h)
    _ ≤ _ := by
      rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.sum_filter,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      exact Real.exp_le_exp.mpr (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
          (close_count s labels label node x r hl hsep)) hB))

end Q484.Stopping


