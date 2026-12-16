import Mathlib

namespace Q484.TraceFull

open Real

/-- Section 3.5, one sample. The extra logarithm pays for the coordinate
bound used by discSampleBound. The set of good embeddings is local. -/
theorem sampleBounds {I : Type*} [Fintype I] {Z : Type*} [NormedAddCommGroup Z]
    (good : I → Prop) [DecidablePred good] (X : I → Z) (dim t : ℕ)
    (P R B D M gap : ℝ) (hM : 0 ≤ M) (hx : ∀ j, ‖X j‖ ≤ M)
    (hg : 0 ≤ gap) (hgap : gap ≤ (2 : ℝ) ^ (-(P * R ^ D)))
    (hsize : logb 2 (1 + (Fintype.card I : ℝ)) + logb 2 (1 + Real.sqrt dim) +
      (t : ℝ) * logb 2 (2 + M) ≤ P * R ^ (B - 1)) :
    (∑ j ∈ Finset.univ.filter (fun j => ¬ good j),
      Real.sqrt dim * ‖X j‖ ^ t) ≤ (2 : ℝ) ^ (P * R ^ (B - 1)) ∧
    (∑ j ∈ Finset.univ.filter good, Real.sqrt dim *
      (t * gap * (‖X j‖ + 1) ^ t)) ≤
      (2 : ℝ) ^ (-(P * R ^ D) + 2 * P * R ^ (B - 1)) := by
  have hwhole : (1 + (Fintype.card I : ℝ)) * (1 + Real.sqrt dim) * (2 + M) ^ t ≤
      (2 : ℝ) ^ (P * R ^ (B - 1)) := by
    refine (Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num)
      (by positivity : 0 < (1 + (Fintype.card I : ℝ)) * (1 + Real.sqrt dim) *
        (2 + M) ^ t)).symm.le.trans ?_
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
      logb_pow]
    exact hsize
  have hsum (s : Finset I) :
      (∑ _j ∈ s, Real.sqrt dim * (2 + M) ^ t) ≤ (2 : ℝ) ^ (P * R ^ (B - 1)) := by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    have hc : (s.card : ℝ) ≤ Fintype.card I := by exact_mod_cast Finset.card_le_univ s
    refine le_trans ?_ hwhole
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hc.trans (le_add_of_nonneg_left zero_le_one))
        (le_add_of_nonneg_left zero_le_one) (Real.sqrt_nonneg _) (by positivity)) (by positivity)
  have ht : (t : ℝ) ≤ (2 : ℝ) ^ (P * R ^ (B - 1)) := by
    have htwo : (t : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
    refine htwo.trans ((pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (le_add_of_nonneg_right hM) t).trans (le_trans ?_ hwhole))
    exact le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
  constructor
  · refine le_trans (Finset.sum_le_sum ?_) (hsum _)
    intro j _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((hx j).trans (le_add_of_nonneg_left (by norm_num))) t) (Real.sqrt_nonneg _)
  · calc
      _ ≤ ∑ _j ∈ Finset.univ.filter good,
          t * gap * (Real.sqrt dim * (2 + M) ^ t) := by
        apply Finset.sum_le_sum
        intro j _
        rw [← mul_assoc, mul_comm (Real.sqrt dim), mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith [hx j]) t) (Real.sqrt_nonneg _))
          (by positivity)
      _ ≤ (2 : ℝ) ^ (P * R ^ (B - 1)) * (2 : ℝ) ^ (-(P * R ^ D)) *
          (2 : ℝ) ^ (P * R ^ (B - 1)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul (mul_le_mul ht hgap hg (by positivity)) (hsum _)
          (by positivity) (by positivity)
      _ = _ := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring

end Q484.TraceFull
