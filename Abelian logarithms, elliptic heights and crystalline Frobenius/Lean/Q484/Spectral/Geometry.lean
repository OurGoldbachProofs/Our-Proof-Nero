import Q484.Spectral.Obstruction

namespace Q484.Spectral

/-- §13. Rationalizing the broken-path excess gives a lower bound
without a Taylor expansion. -/
theorem pathExcessLower (η : ℝ) (h : η ^ 2 ≤ 1) :
    η ^ 2 / 2 ≤ (Real.sqrt (1 + 4 * η ^ 2) - 1) / 2 := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 + 4 * η ^ 2 by positivity)
  have hcmp : (1 + η ^ 2)^2 ≤ (Real.sqrt (1 + 4 * η ^ 2))^2 := by
    nlinarith only [hs, sq_nonneg η, mul_le_mul_of_nonneg_right h (sq_nonneg η)]
  have hb : 1 + η ^ 2 ≤ Real.sqrt (1 + 4 * η ^ 2) := by
    nlinarith only [hcmp, Real.sqrt_nonneg (1 + 4 * η ^ 2), sq_nonneg η]
  linarith only [hb]

/-- At η = U⁻²⁰ and t ≥ U¹⁰⁰ the saving is at least U⁶⁰/4. -/
theorem pathSaving (U t γ : ℝ) (hu : 1 ≤ U) (ht : U ^ 100 ≤ t)
    (hg : γ = (Real.sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2) :
    U ^ 60 / 4 ≤ t * γ / 2 := by
  have hp : 0 < U := by linarith
  have hi : ((U ^ 20)⁻¹)^2 ≤ 1 := by
    rw [inv_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ hu))
  have hl := pathExcessLower _ hi
  rw [← hg] at hl
  have he : U ^ 100 * ((U ^ 20)⁻¹)^2 = U ^ 60 := by
    rw [inv_pow, ← pow_mul, show (100 : ℕ) = 60 + 20 * 2 by decide, pow_add,
      mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hb := mul_le_mul ht hl (by positivity) ((pow_nonneg hp.le 100).trans ht)
  rw [← mul_div_assoc, he] at hb
  linarith only [hb]

theorem pathObstruction (U w z ρ A B C t γ bound : ℝ)
    (hu : 1 ≤ U) (ht : U ^ 100 ≤ t)
    (hg : γ = (Real.sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2)
    (upper : z ≤ w - t * γ / 2 + C)
    (atg : (1 - ρ) * w - z ≤ ρ * A + B)
    (size : 0 ≤ w + A) (err : ρ ≤ bound)
    (small : bound * (w + A) ≤ 1)
    (budget : 1 + B + C < U ^ 60 / 4) : False :=
  obstructionOfBounds w z ρ A B C t γ bound upper atg size err small
    (budget.trans_le (pathSaving U t γ hu ht hg))

end Q484.Spectral
