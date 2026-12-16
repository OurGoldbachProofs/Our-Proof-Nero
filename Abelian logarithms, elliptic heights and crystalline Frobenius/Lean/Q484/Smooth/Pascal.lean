import Mathlib

open Polynomial

namespace Q484.Smooth

noncomputable section

def characterPascal (J : ℕ) (a : ℂ) : Matrix (Fin J) (Fin J) ℂ :=
  fun k i => a ^ (i.val - k.val) * i.val.choose k.val

theorem characterPascal_column {J : ℕ} (a : ℂ) (i : Fin J) (p : ℂ[X]) :
    (p + C a) ^ i.val =
      ∑ k : Fin J, p ^ k.val * C (characterPascal J a k i) := by
  let f := fun k : ℕ => p ^ k * C (a ^ (i.val - k) * (i.val.choose k : ℂ))
  change _ = ∑ k : Fin J, f k.val
  rw [Fin.sum_univ_eq_sum_range f J, add_pow]
  refine Eq.trans ?_ (Finset.sum_subset (Finset.range_mono i.isLt)
    (f := f) ?_)
  · apply Finset.sum_congr rfl
    intro k _
    simp [f, mul_assoc]
  · intro k _ hk
    have h : i.val < k := by simp only [Finset.mem_range] at hk; omega
    simp [f, Nat.choose_eq_zero_of_lt h]

theorem characterPascal_cancel (J : ℕ) (a : ℂ) :
    characterPascal J a * characterPascal J (-a) = 1 := by
  ext k i
  have h := congrArg (fun p : ℂ[X] => p.coeff k.val)
    (characterPascal_column (-a) i (X + C a))
  simp only [map_neg, add_neg_cancel_right, finsetSum_coeff, coeff_mul_C,
    coeff_X_add_C_pow, coeff_X_pow] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  simpa [characterPascal, Fin.ext_iff, eq_comm] using h.symm

theorem characterPascal_inverse (J : ℕ) :
    characterPascal J 1 * characterPascal J (-1) = 1 ∧
    characterPascal J (-1) * characterPascal J 1 = 1 :=
  ⟨characterPascal_cancel J 1, by simpa using characterPascal_cancel J (-1)⟩

theorem characterPascal_bound {J : ℕ} {a : ℂ} (ha : ‖a‖ = 1) (k i : Fin J) :
    ‖characterPascal J a k i‖ ≤ (2 : ℝ) ^ i.val := by
  simp only [characterPascal, norm_mul, norm_pow, ha, one_pow, one_mul,
    Complex.norm_natCast]
  exact_mod_cast Nat.choose_le_two_pow i.val k.val

theorem characterPascal_total_bound {d J : ℕ} {a : ℂ} (ha : ‖a‖ = 1)
    (k i : Fin d → Fin J) (hi : ∑ j, (i j).val < J) :
    ‖∏ j, characterPascal J a (k j) (i j)‖ ≤ (2 : ℝ) ^ J := by
  rw [norm_prod]
  refine le_trans (b := ∏ j, (2 : ℝ) ^ (i j).val) ?_ ?_
  · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun j _ => characterPascal_bound ha (k j) (i j))
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ (by norm_num) hi.le

end

end Q484.Smooth
