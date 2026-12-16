import Q484.MovingCompare.RoundSize

namespace Q484.MovingCompare

theorem orbit_tensor_precision {H B p : ℝ} {t q : ℕ}
    (hH : 0 ≤ H) (hB : 0 ≤ B) (hb : B ≤ 2^(2*H)) (hp : 1 ≤ p)
    (hq : (2*H+2)*t + 3*((7*p/4+1)/3) ≤ q) :
    (t:ℝ) * (1/2:ℝ)^q * (B+(1/2:ℝ)^q)^(t-1) ≤
      (2:ℝ)^(-3*((7*p/4+1)/3)) := by
  have hsmall : (1/2:ℝ)^q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ha := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ B + (1/2:ℝ)^q) (add_le_add hb hsmall) (t-1))
    (Nat.cast_nonneg t)).trans (round_amp t (by positivity : 0 ≤ 2*H))
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (1/2:ℝ)^q)).trans ?_
  rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hq])

end Q484.MovingCompare
