import Q484.Quant.Failure

namespace Q484.Quant
open Filter MvPolynomial Asymptotics

theorem ratio_precision {K : Type*} [NormedField K] [CharZero K]
    {F : ℕ → K} {a : ℕ → ℤ} {H P : ℕ → ℝ} {C e : ℝ}
    (hH : Tendsto H atTop atTop)
    (ha : ∀ n, a n ≠ 0)
    (hb : ∀ n, ‖(a n : K)‖⁻¹ ≤ C * H n)
    (small : ∀ (P A : ℕ → ℝ) (B : ℝ), 0 < B →
      (∀ᶠ n in atTop, 0 < P n) →
      (fun n => Real.log (P n)) =O[atTop] (fun n => Real.log (H n) ^ e) →
      (∀ᶠ n in atTop, 0 < A n ∧ Real.log (A n) ≤ B * Real.log (H n)) →
      ∀ᶠ n in atTop, ‖F n‖ * A n ≤ (2 : ℝ) ^ (-40 * P n))
    (hp : ∀ᶠ n in atTop, 0 < P n)
    (hg : (fun n => Real.log (P n)) =O[atTop] (fun n => Real.log (H n) ^ e)) :
    ∀ᶠ n in atTop, ‖F n / (a n : K)‖ ≤ (2 : ℝ) ^ (-40 * P n) := by
  have hlog : ∀ᶠ n in atTop, 0 < ‖(a n : K)‖⁻¹ ∧
      Real.log ‖(a n : K)‖⁻¹ ≤ 2 * Real.log (H n) := by
    filter_upwards [hH.eventually (eventually_ge_atTop C),
      hH.eventually (eventually_gt_atTop 0)] with n hC hn
    have ha' : (a n : K) ≠ 0 := by exact_mod_cast ha n
    have hpos := inv_pos.mpr (norm_pos_iff.mpr ha')
    have hle := Real.log_le_log hpos ((hb n).trans (mul_le_mul_of_nonneg_right hC hn.le))
    rw [Real.log_mul hn.ne' hn.ne', ← two_mul] at hle
    exact ⟨hpos,hle⟩
  filter_upwards [small P _ 2 (by norm_num) hp hg hlog] with n hn
  rwa [norm_div, div_eq_mul_inv]

end Q484.Quant
