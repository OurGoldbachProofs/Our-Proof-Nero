import Q484.Spectral.PowerError

namespace Q484.Spectral
noncomputable section
variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

def powerVector (T : ι → ℂ) (t : ℕ) : EuclideanSpace ℂ (Fin t → ι) :=
  WithLp.toLp 2 (arrayPower T t)

/-- Section 13. A unit of slack above the sample norm also controls the model. -/
theorem powerVector_error (T Z : ι → ℂ) (t : ℕ) (M P : ℝ)
    (hp : 0 ≤ P) (ht : arrayNorm T + 1 ≤ M)
    (he : arrayNorm (T - Z) ≤ (2 : ℝ) ^ (-P)) :
    ‖powerVector T t - powerVector Z t‖ ≤
      (t : ℝ) * M ^ (t - 1) * (2 : ℝ) ^ (-P) := by
  have h1 : (2 : ℝ) ^ (-P) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hp)
  have hn : arrayNorm (Z - T) = arrayNorm (T - Z) := by
    unfold arrayNorm arraySq
    simp only [Pi.sub_apply, norm_sub_rev (Z _) (T _)]
  have hz := arrayNorm_add_le T (Z - T)
  rw [show T + (Z - T) = Z by abel, hn] at hz
  have hm : max (arrayNorm T) (arrayNorm Z) ≤ M := max_le (by linarith) (by linarith)
  have h0 : 0 ≤ max (arrayNorm T) (arrayNorm Z) :=
    (arrayNorm_nonneg T).trans (le_max_left _ _)
  rw [EuclideanSpace.norm_eq]
  change arrayNorm (arrayPower T t - arrayPower Z t) ≤ _
  exact (arrayNorm_power_sub T Z t).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hm _) (Nat.cast_nonneg _))
    he (arrayNorm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (h0.trans hm) _)))

/-- Section 13, lines 4772–4781. B counts samples and embeddings, L bounds
the lifted multipliers, H pays for the tensor-power amplification. -/
theorem weighted_power_error (T Z : Ω → ι → ℂ) (c : Ω → ℂ) (t : ℕ)
    (M P B L H : ℝ) (hp : 0 ≤ P)
    (ht : ∀ i, arrayNorm (T i) + 1 ≤ M)
    (he : ∀ i, arrayNorm (T i - Z i) ≤ (2 : ℝ) ^ (-P))
    (hc : ∀ i, ‖c i‖ ≤ (2 : ℝ) ^ L)
    (hb : (Fintype.card Ω : ℝ) ≤ (2 : ℝ) ^ B)
    (hh : (t : ℝ) * M ^ (t - 1) ≤ (2 : ℝ) ^ H) :
    ‖∑ i, c i • (powerVector (T i) t - powerVector (Z i) t)‖ ≤
      (2 : ℝ) ^ (-P + B + L + H) := by
  have two : (0 : ℝ) < 2 := by norm_num
  calc
    _ ≤ ∑ _i : Ω, (2 : ℝ) ^ L * (2 ^ H * 2 ^ (-P)) := by
      apply (norm_sum_le _ _).trans
      refine Finset.sum_le_sum ?_
      intro i _
      rw [norm_smul]
      exact mul_le_mul (hc i) ((powerVector_error _ _ t M P hp (ht i) (he i)).trans
        (mul_le_mul_of_nonneg_right hh (by positivity))) (norm_nonneg _) (by positivity)
    _ ≤ (2 : ℝ) ^ B * (2 ^ L * (2 ^ H * 2 ^ (-P))) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by
      rw [← Real.rpow_add two, ← Real.rpow_add two, ← Real.rpow_add two]
      congr 1
      ring

end
/-- A two-bit margin on each of the three terms suffices for the final
section 13 precision. The two scale assumptions are stated in log units. -/
theorem trace_precision_budget (U q P B L H D J : ℝ) (hu : 2 ≤ U)
    (hd : D + J + U ^ 380 + 2 ≤ q)
    (hp : B + L + H + U ^ 380 + 2 ≤ P) :
    (2 : ℝ) ^ (-(U ^ 390)) + 2 ^ D * 2 ^ (-q) * 2 ^ J +
      2 ^ (-P + B + L + H) ≤ 2 ^ (-(U ^ 380)) := by
  have two : (0 : ℝ) < 2 := by norm_num
  have small (x : ℝ) (h : x ≤ -(U ^ 380) - 2) :
      (2 : ℝ) ^ x ≤ 2 ^ (-(U ^ 380)) / 4 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h).trans ?_
    rw [Real.rpow_sub two]
    norm_num
  have h10 : (3 : ℝ) ≤ U ^ 10 :=
    le_trans (by norm_num : (3 : ℝ) ≤ 2 ^ 10) (pow_le_pow_left₀ (by norm_num) hu _)
  have h380 : (1 : ℝ) ≤ U ^ 380 := one_le_pow₀ (by linarith)
  have gap : -(U ^ 390) ≤ -(U ^ 380) - 2 := by
    rw [show 390 = 380 + 10 by rfl, pow_add]
    nlinarith [mul_le_mul_of_nonneg_left h10 (by linarith : 0 ≤ U ^ 380)]
  rw [← Real.rpow_add two, ← Real.rpow_add two]
  have h1 := small _ gap
  have h2 := small (D + -q + J) (by linarith)
  have h3 := small (-P + B + L + H) (by linarith)
  linarith [Real.rpow_pos_of_pos two (-(U ^ 380))]
end Q484.Spectral
