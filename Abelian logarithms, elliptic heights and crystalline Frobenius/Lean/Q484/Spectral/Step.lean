import Mathlib

namespace Q484.Spectral

open Real

/- Lines 5224–5230. The paper uses binary logs. After change of base,
   2^(-350 ℓ log₂ U / a) is exp (-350 ℓ log U / a). -/
theorem selectorExcess {U a ℓ : ℝ} (hU : 1 ≤ U) (ha : 0 < a)
    (hscale : a ≤ 2 * ℓ) :
    a * (log (1 + exp (-350 * ℓ * log U / a)) / log 2) ≤
      2 * ℓ * (log (1 + (U ^ 175)⁻¹) / log 2) := by
  have hpos : 0 < U := by linarith
  have he : exp (-350 * ℓ * log U / a) ≤ (U ^ 175)⁻¹ := by
    rw [← Real.le_log_iff_exp_le (by positivity), Real.log_inv, Real.log_pow]
    push_cast
    apply (div_le_iff₀ ha).2
    nlinarith only [mul_le_mul_of_nonneg_right hscale (Real.log_nonneg hU)]
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  exact mul_le_mul hscale
    (div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (add_le_add le_rfl he)) hlog.le)
    (div_nonneg (Real.log_nonneg (by exact le_add_of_nonneg_right (Real.exp_pos _).le)) hlog.le)
    (ha.le.trans hscale)

/- Lines 4856–4857. log 2 ≥ 1/2 follows by applying log x ≤ x-1 at 1/2. -/
set_option maxRecDepth 4096 in
theorem selectorSavings {U ℓ : ℝ} (hU : 4 ≤ U) (hl : 0 ≤ ℓ) :
    2 * ℓ * (log (1 + (U ^ 175)⁻¹) / log 2) ≤ ℓ * (U ^ 100)⁻¹ := by
  have hu : 0 < U := by linarith
  have hlog : 1 / 2 ≤ log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith
  have hp : 4 * U ^ 100 ≤ U ^ 175 := by
    have h75 : 4 ≤ U ^ 75 := by
      apply hU.trans
      simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ U by linarith) (show 1 ≤ (75 : ℕ) by norm_num)
    rw [show 175 = 75 + 100 by norm_num, pow_add]
    exact mul_le_mul_of_nonneg_right h75 (by positivity)
  have hi : 4 * (U ^ 175)⁻¹ ≤ (U ^ 100)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    exact hp
  rw [mul_comm 2 ℓ, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hl
  rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < log 2)]
  have hi' : 0 ≤ (U ^ 175)⁻¹ := (inv_pos.mpr (pow_pos hu 175)).le
  have hb := Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg one_pos hi')
  linarith only [hb, hi, mul_le_mul_of_nonneg_left hlog
    (inv_pos.mpr (pow_pos hu 100)).le]

/- Lines 4849–4855 after expansion in binary logs. The smallness
   inequality on η is the only asymptotic input here. -/
theorem correctionSaving {ℓ u η U c h : ℝ}
    (hUp : 0 ≤ U) (hl : 0 ≤ ℓ) (hu : u ≤ ℓ) (hd : ℓ - u ≤ 2 * η)
    (hc : c ≤ U) (hU : 1 ≤ log U / log 2)
    (hη : 4 * η * U ≤ 149 * ℓ * (log U / log 2)) :
    ℓ * (1 + c + h - 500 * (log U / log 2)) + 2 * η * c ≤
      u * c + ℓ * h - 350 * ℓ * (log U / log 2) := by
  nlinarith only [hη, mul_le_mul_of_nonneg_left hU hl,
    mul_le_mul_of_nonneg_left hc (show 0 ≤ ℓ - u + 2 * η by linarith),
    mul_le_mul_of_nonneg_right hd hUp]

/- Lines 4859–4863. Both error terms together consume at most γ/2. -/
theorem chainSaving {s d h γ E w : ℝ} (hg : 0 ≤ γ)
    (hs : 1 ≤ s - 2 * h) (hw : (1 + γ) * s + d + E - γ / 2 ≤ w) :
    s + d + 2 * γ * h + E ≤ w - γ / 2 := by
  nlinarith only [hw, mul_le_mul_of_nonneg_left hs hg]

theorem correctionSavingAtStations {ℓ u U c h : ℝ} (hU : 2 ≤ U)
    (hl : (U ^ 4)⁻¹ ≤ ℓ) (hu : u ≤ ℓ) (hd : ℓ - u ≤ 2 * (U ^ 20)⁻¹)
    (hc : c ≤ U) :
    ℓ * (1 + c + h - 500 * (log U / log 2)) + 2 * (U ^ 20)⁻¹ * c ≤
      u * c + ℓ * h - 350 * ℓ * (log U / log 2) := by
  have hp : 0 < U := by linarith
  have hlog : 1 ≤ log U / log 2 := by
    rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)), one_mul]
    exact Real.log_le_log (by norm_num) hU
  have hn : 0 ≤ ℓ := le_trans (by positivity) hl
  apply correctionSaving hp.le hn hu hd hc hlog
  have hs : (U ^ 20)⁻¹ * U ≤ (U ^ 4)⁻¹ := by
    rw [inv_mul_eq_div, div_le_iff₀ (by positivity), inv_mul_eq_div,
      le_div_iff₀ (by positivity), ← pow_succ']
    exact pow_le_pow_right₀ (by linarith : 1 ≤ U) (by norm_num)
  nlinarith only [hs, hl, hn, mul_le_mul_of_nonneg_left hlog hn]

end Q484.Spectral
