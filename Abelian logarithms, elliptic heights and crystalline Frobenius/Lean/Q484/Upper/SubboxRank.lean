import Q484.Smooth.SimplexInterpolationNorm

namespace Q484.Upper
set_option maxHeartbeats 700000

theorem subboxRank {L J rank a proper full m Ω X : ℕ} {R : ℝ}
    (hL : 0 < L) (hJ : 0 < J) (hR : 2 ≤ R)
    (hr : L * J * rank ≤ L * a + J * (proper * (full * (m-1)) * Ω))
    (he : Ω = X) (ha : 4 * R^3 * a ≤ (J:ℝ) * X)
    (hb : R^18 * ((proper * (full*m) : ℕ):ℝ) ≤ L) :
    2 * R^3 * rank ≤ (X:ℝ) := by
  subst Ω
  have hp : 0 ≤ R := by linarith
  have hpow : 4 * R^3 ≤ R^18 := by
    have hsq : 4 ≤ R^2 := by nlinarith
    calc
      _ ≤ R^2 * R^3 := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = R^5 := by ring
      _ ≤ R^18 := pow_le_pow_right₀ (by linarith) (by decide)
  have hb' : 4 * R^3 * ((proper * (full*(m-1)) : ℕ):ℝ) ≤ L := by
    refine le_trans (mul_le_mul hpow ?_ (Nat.cast_nonneg _) (by positivity)) hb
    exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  have hr' : (L:ℝ) * J * rank ≤ (L:ℝ) * a +
      (J:ℝ) * (((proper * (full*(m-1)) : ℕ):ℝ) * X) := by exact_mod_cast hr
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2 * L * J)
  linarith only [mul_le_mul_of_nonneg_left hr' (by positivity : (0:ℝ) ≤ 4 * R^3),
    mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg L),
    mul_le_mul_of_nonneg_left hb' (by positivity : (0:ℝ) ≤ J * (X:ℝ))]

theorem subboxRankZero {L J rank proper full m Ω X : ℕ} {R : ℝ}
    (hL : 0 < L) (hJ : 0 < J) (hR : 2 ≤ R)
    (hr : L * J * rank ≤ L * 0 + J * (proper * (full * (m-1)) * Ω))
    (he : Ω = X) (hb : R^18 * ((proper * (full*m) : ℕ):ℝ) ≤ L) :
    2 * R^3 * rank ≤ (X:ℝ) :=
  subboxRank hL hJ hR hr he (by rw [Nat.cast_zero, mul_zero]; positivity) hb

theorem subboxRankNat {L J rank a proper full m Ω X r : ℕ}
    (hL : 0 < L) (hJ : 0 < J) (hr : 2 ≤ r)
    (hrank : L * J * rank ≤ L * a + J * (proper * (full * (m-1)) * Ω))
    (he : Ω = X) (ha : 4 * r^3 * a ≤ J * X)
    (hb : r^18 * (proper * (full*m)) ≤ L) :
    2 * r^3 * rank ≤ X := by
  have result := subboxRank hL hJ (R := (r:ℝ)) (by exact_mod_cast hr) hrank he
    (by exact_mod_cast ha) (by exact_mod_cast hb)
  exact_mod_cast result

end Q484.Upper


