import Q484.Spectral.ATG

namespace Q484.Perimeter
open Q484.Spectral Real

/-- Every multiple of a positive power of two is at least as far from a
binary entry as zero is. -/
theorem binary_entry_dist {y : ℝ} (hy : y = 0 ∨ y = 1) {q : ℕ} (hq : 0 < q) (n : ℤ) :
    |y| ≤ |y - 2 ^ q * (n : ℝ)| := by
  rcases hy with rfl | rfl
  · rw [abs_zero]
    exact abs_nonneg _
  rw [abs_one]
  rcases le_or_gt n 0 with hn | hn
  · have h : (n : ℝ) ≤ 0 := by exact_mod_cast hn
    have ht : (2 : ℝ)^q * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    exact le_trans (by linarith only [ht] : (1 : ℝ) ≤ 1 - 2 ^ q * n) (le_abs_self _)
  · have h : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
    have hp : (2 : ℝ) ≤ 2 ^ q := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ q from hq))
    have ht : (2 : ℝ) ≤ 2 ^ q * n := by
      simpa using (mul_le_mul hp h (by norm_num) (by positivity))
    exact le_trans (by linarith only [ht] : (1 : ℝ) ≤ -(1 - 2 ^ q * n)) (neg_le_abs _)

variable {ι : Type*} [Fintype ι] {Y Z G : ι → ℝ} {q : ℕ}

theorem binary_frob_dist (hb : ∀ i, Y i = 0 ∨ Y i = 1) (hq : 0 < q)
    (hg : ∀ i, ∃ n : ℤ, G i = 2 ^ q * (n : ℝ)) :
    frob Y ≤ frob (Y - G) := by
  unfold frob
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨n,hn⟩ := hg i
  rw [Pi.sub_apply, hn]
  exact sq_le_sq.mpr (binary_entry_dist (hb i) hq n)

/-- Appendix B.1. The error threshold excludes the zero approximant even
before adding the denominator term to the logarithmic error. -/
theorem binary_error_ne_zero (hy : Y ≠ 0) (hb : ∀ i, Y i = 0 ∨ Y i = 1) (hq : 0 < q)
    (hg : ∀ i, ∃ n : ℤ, G i = 2 ^ q * (n : ℝ))
    (he : log (1 + 3 * (frob (Y - Z - G) / frob Y)) / log 2 ≤ 2 / 3) :
    Z ≠ 0 := by
  rintro rfl
  rw [sub_zero] at he
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  have hp : 0 < frob Y := by
    unfold frob
    apply Real.sqrt_pos.mpr
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (show Y i ≠ 0 from hi))
      (Finset.single_le_sum (f := fun j => (Y j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have hr : 1 ≤ frob (Y - G) / frob Y :=
    (one_le_div hp).mpr (binary_frob_dist hb hq hg)
  have hl : log 2 ≤ log (1 + 3 * (frob (Y - G) / frob Y)) :=
    log_le_log (by norm_num) (by linarith only [hr])
  have ht : 1 ≤ log (1 + 3 * (frob (Y - G) / frob Y)) / log 2 :=
    (one_le_div (log_pos (by norm_num))).mpr hl
  exact (by norm_num : ¬ (1 : ℝ) ≤ 2 / 3) (ht.trans he)

end Q484.Perimeter

