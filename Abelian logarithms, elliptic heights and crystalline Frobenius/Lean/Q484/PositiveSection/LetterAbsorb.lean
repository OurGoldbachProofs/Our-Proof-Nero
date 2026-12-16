import Q484.Scales.LogScale

namespace Q484.PositiveSection
open Filter Q484.Scales

theorem letterLogSmooth :
    ∀ᶠ m : ℕ in atTop, Real.log (m : ℝ) ≤ smoothR m := by
  have ht : Tendsto (fun m : ℕ => Real.log (Real.log (m : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 1, ht.eventually (eventually_ge_atTop (Real.log 2))]
    with m hm hu
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : Real.log (Real.log 2) ≤ 0 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.log_le_sub_one_of_pos h₂]
  have hp : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm)
  have he : Real.log (smoothR m) =
      (Real.log (Real.log (m : ℝ)) - Real.log (Real.log 2)) ^ 2 / Real.log 2 := by
    unfold smoothR X Real.logb
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_div hp.ne' h₂.ne']
    field_simp
  rw [← Real.log_le_log_iff hp (smoothR_pos m), he, le_div_iff₀ h₂, sq]
  exact mul_le_mul (by linarith) (by linarith) h₂.le (by linarith)

theorem letterAbsorb (A : ℝ) (k C : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ M J : ℕ, (M : ℝ) ≤ (m : ℝ) * smoothR m ^ C →
      (J : ℝ) ≤ (m : ℝ) * smoothR m ^ C →
      A * ((M : ℝ) + J + 1) * (smoothR m + Real.log ((m^k : ℕ) : ℝ) +
        Real.log ((J : ℝ) + 1) + 1) ≤ (m : ℝ) * smoothR m ^ (C + 4) := by
  filter_upwards [letterLogSmooth, eventually_ge_atTop 1,
    smooth_top.eventually (eventually_ge_atTop 1),
    smooth_top.eventually (eventually_ge_atTop (3 * |A| * ((k : ℝ) + C + 4)))]
    with m hl hm hr ha
  intro M J hM hJ
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hp : 0 < (m : ℝ) := by linarith
  have hs := smoothR_pos m
  have hw : 1 ≤ (m : ℝ) * smoothR m ^ C :=
    hm'.trans (le_mul_of_one_le_right hp.le (one_le_pow₀ hr))
  have hj : Real.log ((J : ℝ) + 1) ≤ ((C : ℝ) + 2) * smoothR m := by
    have h := Real.log_le_log (by positivity : 0 < (J : ℝ) + 1)
      (show (J : ℝ) + 1 ≤ 2 * ((m : ℝ) * smoothR m ^ C) by linarith)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul hp.ne' (by positivity),
      Real.log_pow] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hs) (Nat.cast_nonneg (α := ℝ) C)]
  rw [Nat.cast_pow, Real.log_pow]
  have hn := Real.log_nonneg hm'
  have hn' := Real.log_nonneg (show 1 ≤ (J : ℝ) + 1 by simp)
  calc
    _ ≤ |A| * (3 * ((m : ℝ) * smoothR m ^ C)) *
        (((k : ℝ) + C + 4) * smoothR m) := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact mul_le_mul (le_abs_self A) (by linarith) (by positivity) (abs_nonneg A)
      · linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) k)]
    _ = (m : ℝ) * smoothR m ^ C * smoothR m * (3 * |A| * ((k : ℝ) + C + 4)) := by ring
    _ ≤ (m : ℝ) * smoothR m ^ C * smoothR m * smoothR m ^ 3 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact ha.trans (by simpa using pow_le_pow_right₀ hr (show 1 ≤ (3 : ℕ) by decide))
    _ = _ := by rw [pow_add]; ring

end Q484.PositiveSection
