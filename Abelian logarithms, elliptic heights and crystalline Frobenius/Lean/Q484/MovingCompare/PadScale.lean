import Q484.MovingCompare.TileScale

namespace Q484.MovingCompare
open Q484.Scales Filter Real

theorem eventual_pad_size {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ} (hk : 0 < k)
    (W : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop, ∀ w f : ℕ, w ≤ W → 0 < f → f ≤ auxU k (m i) →
      (w:ℝ)*log 2 + log f + log 2 + 30*log (smoothR (m i)) ≤ η/2 * log (D i) := by
  filter_upwards [eventual_tile_size scale hk W 0 (show 0 < η/2 by positivity),
    scale.D_top.eventually (eventually_ge_atTop 1),
    (scale.log_R.const_mul_left (30:ℝ)).bound (show 0 < η/4 by positivity)]
    with i ht hd hr
  intro w f hw hf hfu
  have hD : (1:ℝ) ≤ D i := by exact_mod_cast hd
  change ‖(30:ℝ)*log (smoothR (m i))‖ ≤ η/4 * ‖log (D i:ℝ)‖ at hr
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hD)] at hr
  have hs := ht w f hw hf hfu
  rw [Nat.cast_zero, zero_mul, add_zero] at hs
  linarith only [hs,(le_abs_self _).trans hr]

theorem pad_budget {Q idx f w : ℕ} {R D η : ℝ}
    (hidx : 0 < idx) (hf : 0 < f) (hR : 0 < R)
    (hbudget : (Q:ℝ)/idx ≤ (2:ℝ)^w * exp (-(η/2 * log D)))
    (hsize : (w:ℝ)*log 2 + log f + log 2 + 30*log R ≤ η/2 * log D) :
    (Q:ℝ)*f*2*R^30 ≤ idx := by
  have hd' : (0:ℝ) < idx := by exact_mod_cast hidx
  have hf' : (0:ℝ) < f := by exact_mod_cast hf
  have hc : (2:ℝ)^w * exp (-(η/2 * log D)) * (f*2*R^30) ≤ 1 := by
    apply (Real.log_le_log_iff (by positivity) zero_lt_one).mp
    rw [Real.log_one,Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_exp,
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Nat.cast_ofNat]
    linarith only [hsize]
  have hm := (mul_le_mul_of_nonneg_right hbudget
    (by positivity : 0 ≤ (f:ℝ)*2*R^30)).trans hc
  rw [div_mul_eq_mul_div,div_le_iff₀ hd',one_mul,← mul_assoc,← mul_assoc] at hm
  exact hm

end Q484.MovingCompare
