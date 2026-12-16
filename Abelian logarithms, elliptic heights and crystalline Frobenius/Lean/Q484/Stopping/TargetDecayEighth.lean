import Q484.Smooth.GlobalShiftDecay
import Q484.Scales.Paper

namespace Q484.Stopping
open Q484.Smooth Q484.Scales Filter

theorem target_decay_eighth (n M : ℕ) (H : ℝ) (hH : 0 ≤ H)
    (h : (2*H+2)*n + ((M/8:ℕ):ℝ) ≤ ((M/4:ℕ):ℝ)) :
    let ε := (1/2:ℝ)^(M/4)
    (n:ℝ)*ε*(Real.exp H+ε)^(n-1) ≤ (1/2:ℝ)^(M/8) := by
  intro ε
  refine (globalShiftDecay n M H (((M/8:ℕ):ℝ)/3) hH (by linarith only [h])).trans ?_
  rw [show -3 * (((M/8:ℕ):ℝ)/3) = -((M/8:ℕ):ℝ) by ring,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast, one_div, inv_pow]

theorem target_decay_eighth_scale {m D n d₀ : ℕ} {H C R : ℝ}
    (hm : 1 ≤ (m:ℝ)) (hr : 16 ≤ R) (hc : 2*C+2 ≤ R)
    (hd : 3 ≤ d₀) (hh : H ≤ (m:ℝ)*C) (hn : (n:ℝ) ≤ R) :
    let M := ⌈precision 0 m D * R^((d₀+2:ℕ):ℝ)⌉₊
    (2*H+2)*n + ((M/8:ℕ):ℝ) ≤ ((M/4:ℕ):ℝ) := by
  intro M
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 ≤ R := zero_le_one.trans hr1
  have ha : 2*H+2 ≤ (m:ℝ)*R := by
    linarith only [hm, hh, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg m)]
  have hb := (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n)).trans
    (mul_le_mul_of_nonneg_left hn (mul_nonneg (Nat.cast_nonneg m) hr0))
  have hs := one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ hr1 (n := 2))
  have hl := mul_le_mul_of_nonneg_left hr
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg R))
  have hp : (m:ℝ)*R^3 ≤ M := by
    unfold M
    simp only [precision, mul_zero, Real.rpow_zero, mul_one, Real.rpow_natCast]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (show 3 ≤ d₀+2 by omega))
      (Nat.cast_nonneg m)).trans (Nat.le_ceil _)
  have hdiv : (M:ℝ) + 8*((M/8:ℕ):ℝ) ≤ 8*((M/4:ℕ):ℝ) + 7 := by
    exact_mod_cast (show M + 8*(M/8) ≤ 8*(M/4) + 7 by omega)
  linarith only [hb, hs, hl, hp, hdiv]

end Q484.Stopping
