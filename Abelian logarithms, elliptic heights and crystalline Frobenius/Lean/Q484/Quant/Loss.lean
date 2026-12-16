import Mathlib

namespace Q484.Quant

variable {K ι α : Type*} [NormedField K]

/-- At fixed logarithms the sum of the norms of the allowed monomials
is independent of the coefficient field and of the embedding. -/
theorem conjugate_eval_le (s : Finset α) (coeff monomial : α → K)
    (hc : ∀ a ∈ s, ‖coeff a‖ ≤ 1) :
    ‖∑ a ∈ s, coeff a * monomial a‖ ≤ ∑ a ∈ s, ‖monomial a‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hc a ha)

/-- The multiplier covers the optional doubling of a height-one norm.
The distinguished conjugate includes the clearing integer. -/
theorem normProduct_loss (s : Finset ι) (i : ι) (hi : i ∈ s)
    (factor : ι → K) (multiplier clearing value : K)
    (hm : ‖multiplier‖ ≤ 1) (hd : ‖clearing‖ ≤ 1)
    (he : factor i = clearing * value) (B : ℝ)
    (hb : ∀ j ∈ s, j ≠ i → ‖factor j‖ ≤ B) :
    ‖multiplier * ∏ j ∈ s, factor j‖ ≤ ‖value‖ * B ^ (s.card - 1) := by
  classical
  rw [norm_mul, ← Finset.mul_prod_erase s factor hi, norm_mul, norm_prod]
  have hp : 0 ≤ ∏ j ∈ s.erase i, ‖factor j‖ :=
    Finset.prod_nonneg fun _ _ => norm_nonneg _
  refine (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) hp) hm).trans ?_
  refine mul_le_mul ?_ ?_ hp (norm_nonneg _)
  · rw [he, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hd
  · have aux (t : Finset ι) (ht : t ⊆ s.erase i) :
        (∏ j ∈ t, ‖factor j‖) ≤ B ^ t.card := by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert j t hj ih =>
        have h := Finset.mem_erase.mp (ht (Finset.mem_insert_self j t))
        have hjB := hb j h.2 h.1
        rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, pow_succ']
        exact mul_le_mul hjB (ih fun _ hk => ht (Finset.mem_insert_of_mem hk))
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans hjB)
    simpa only [Finset.card_erase_of_mem hi] using aux (s.erase i) (fun _ h => h)

theorem normProduct_lower (s : Finset ι) (i : ι) (hi : i ∈ s)
    (factor : ι → K) (multiplier clearing value : K)
    (hm : ‖multiplier‖ ≤ 1) (hd : ‖clearing‖ ≤ 1)
    (he : factor i = clearing * value) (B : ℝ) (hB : 0 < B)
    (hb : ∀ j ∈ s, j ≠ i → ‖factor j‖ ≤ B)
    (L : ℝ) (hl : L ≤ ‖multiplier * ∏ j ∈ s, factor j‖) :
    L / B ^ (s.card - 1) ≤ ‖value‖ :=
  (div_le_iff₀ (pow_pos hB _)).mpr
    (hl.trans (normProduct_loss s i hi factor multiplier clearing value hm hd he B hb))

/-- One fixed finite list of monomials suffices for all the conjugates,
including zero coefficients for absent terms. -/
theorem conjugate_product_lower (s : Finset ι) (i : ι) (hi : i ∈ s)
    (t : Finset α) (coeff : ι → α → K) (monomial : α → K)
    (hc : ∀ j ∈ s, j ≠ i → ∀ a ∈ t, ‖coeff j a‖ ≤ 1)
    (multiplier clearing value : K)
    (hm : ‖multiplier‖ ≤ 1) (hd : ‖clearing‖ ≤ 1)
    (he : (∑ a ∈ t, coeff i a * monomial a) = clearing * value)
    (L : ℝ) (hl : L ≤ ‖multiplier * ∏ j ∈ s, ∑ a ∈ t, coeff j a * monomial a‖) :
    L / (1 + ∑ a ∈ t, ‖monomial a‖) ^ (s.card - 1) ≤ ‖value‖ := by
  have hn : 0 ≤ ∑ a ∈ t, ‖monomial a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine normProduct_lower s i hi (fun j => ∑ a ∈ t, coeff j a * monomial a)
    multiplier clearing value hm hd he _ (add_pos_of_pos_of_nonneg zero_lt_one hn) ?_ L hl
  intro j hj hji
  exact (conjugate_eval_le t (coeff j) monomial (hc j hj hji)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem integral_norm_le_one [IsUltrametricDist K] {x : K} (hx : IsIntegral ℤ x) :
    ‖x‖ ≤ 1 := by
  obtain ⟨q, hq, hroot⟩ := hx
  by_contra! h
  have hs : (∑ j ∈ Finset.range q.natDegree, (q.coeff j : K) * x ^ j) +
      x ^ q.natDegree = 0 := by
    change Polynomial.aeval x q = 0 at hroot
    conv_lhs at hroot => rw [q.as_sum_range_C_mul_X_pow]
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X] at hroot
    simpa [Finset.sum_range_succ, hq.coeff_natDegree] using hroot
  have bound (t : Finset ℕ) (ht : t ⊆ Finset.range q.natDegree) :
      ‖∑ j ∈ t, (q.coeff j : K) * x ^ j‖ < ‖x‖ ^ q.natDegree := by
    induction t using Finset.induction_on with
    | empty => simpa using pow_pos (zero_lt_one.trans h) q.natDegree
    | @insert j t hj ih =>
      rw [Finset.sum_insert hj]
      have tri (a b : K) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := by
        simpa [dist_eq_norm_sub] using IsUltrametricDist.dist_triangle_max (a+b) b 0
      refine (tri _ _).trans_lt (max_lt ?_ (ih fun _ hk => ht (Finset.mem_insert_of_mem hk)))
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
        (IsUltrametricDist.norm_intCast_le_one K _)).trans_lt
        (pow_lt_pow_right₀ h (Finset.mem_range.mp (ht (Finset.mem_insert_self j t))))
  have bad := bound _ (Finset.Subset.refl _)
  rw [eq_neg_of_add_eq_zero_left hs, norm_neg, norm_pow] at bad
  exact (lt_irrefl _) bad

end Q484.Quant
