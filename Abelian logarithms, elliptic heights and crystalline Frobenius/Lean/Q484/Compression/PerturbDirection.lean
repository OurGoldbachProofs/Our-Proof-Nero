import Q484.Compression.DirectionGap
import Q484.Compression.IntegerDirection

namespace Q484.Compression

theorem perturb_direction {ι : Type*} [Fintype ι] (s : Finset (ι → ℤ))
    (u : (ι → ℤ) →+ ℂ) (M : ℕ) {δ : ℝ} (hd : 0 < δ)
    (hs : ∀ x ∈ s, ∀ i, |x i| ≤ (M : ℤ)) :
    ∃ w : (ι → ℤ) →+ ℂ, (∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ / 3 ≤ ‖w x - w y‖) ∧
      ∀ x, ‖w x - u x‖ ≤ (s.card : ℝ)^2 * δ *
        (2 * (M : ℝ) + 1)^Fintype.card ι * ∑ i, ‖(x i : ℂ)‖ := by
  classical
  obtain ⟨c, hc, sep⟩ := integer_direction (ι := ι) M
  let v : (ι → ℤ) →+ ℂ := {
    toFun := fun x => ((∑ i, c i * x i : ℤ) : ℂ)
    map_zero' := by simp
    map_add' := by intros; simp [mul_add, Finset.sum_add_distrib] }
  let pairs := (s ×ˢ s).filter (fun p => p.1 ≠ p.2)
  have hv : ∀ p ∈ pairs, (1 : ℝ) ≤ ‖v p.1 - v p.2‖ := by
    intro p hp
    obtain ⟨hm, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hm
    change (1 : ℝ) ≤ ‖((∑ i, c i * p.1 i : ℤ) : ℂ) - ((∑ i, c i * p.2 i : ℤ) : ℂ)‖
    rw [← Int.cast_sub, Complex.norm_intCast]
    exact_mod_cast sep _ _ (hs _ hx) (hs _ hy) hne
  obtain ⟨t, ht, hgap⟩ := direction_pair_gap pairs u v hd zero_lt_one hv
  refine ⟨u + ((t : ℂ) * (δ : ℂ)) • v, ?_, ?_⟩
  · intro x hx y hy hne
    have h := hgap (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩, hne⟩)
    rw [mul_one] at h
    exact h
  · intro x
    have ht' : (t : ℝ) ≤ (s.card : ℝ)^2 := by
      have h := ht.trans (Finset.card_filter_le _ _)
      rw [Finset.card_product, ← sq] at h
      exact_mod_cast h
    have hvx : ‖v x‖ ≤ (2 * (M : ℝ) + 1)^Fintype.card ι * ∑ i, ‖(x i : ℂ)‖ := by
      change ‖((∑ i, c i * x i : ℤ) : ℂ)‖ ≤ _
      rw [Int.cast_sum, Finset.mul_sum]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [Int.cast_mul, norm_mul, Complex.norm_intCast]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact_mod_cast hc i
    change ‖u x + (t : ℂ) * (δ : ℂ) * v x - u x‖ ≤ _
    rw [add_comm, add_sub_cancel_right, norm_mul, norm_mul, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, mul_assoc ((s.card : ℝ)^2 * δ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right ht' hd.le) hvx (norm_nonneg _)
      (by positivity)

end Q484.Compression
