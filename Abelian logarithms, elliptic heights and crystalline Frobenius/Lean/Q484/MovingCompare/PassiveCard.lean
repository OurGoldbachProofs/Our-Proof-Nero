import Mathlib

namespace Q484.MovingCompare
open Real

set_option maxHeartbeats 1200000

private theorem passive_exp {x y : ℝ} (hx : 0 ≤ x) (h : log x ≤ y) : x ≤ exp y := by
  rcases hx.eq_or_lt with h0 | h0
  · exact h0.symm.le.trans (exp_pos _).le
  · exact (Real.exp_log h0).symm.le.trans (Real.exp_le_exp.mpr h)

private theorem passive_choose {J d : ℕ} {y : ℝ} (h : log ((J : ℝ) + d) ≤ y) :
    ((Nat.choose (J-1+d) d : ℕ) : ℝ) ≤ exp ((d : ℝ)*y) := by
  have hc : Nat.choose (J-1+d) d ≤ (J+d)^d :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  rw [Real.exp_nat_mul]
  exact (show ((Nat.choose (J-1+d) d : ℕ) : ℝ) ≤ ((J : ℝ)+d)^d by exact_mod_cast hc).trans
    (pow_le_pow_left₀ (by positivity) (passive_exp (by positivity) h) _)

theorem passive_card {N J J' d k L p B : ℕ} {C X : ℝ}
    (hk : 2 ≤ k) (hL : 1 ≤ L)
    (hN : log (N : ℝ) ≤ C*X)
    (hJ : log ((J : ℝ)+d) ≤ C*X)
    (hJ' : log ((J' : ℝ)+p) ≤ C*X)
    (hp : p ≤ B*L^(k-1)) :
    log (((N^d * Nat.choose (J-1+d) d)^(k*L) *
      N^p * Nat.choose (J'-1+p) p : ℕ) : ℝ) ≤
      (2*(k : ℝ)*d + 2*B)*C*(L : ℝ)^(k-1)*X := by
  have hy : 0 ≤ C*X := by
    apply le_trans _ hN
    by_cases hn : N = 0
    · simp [hn]
    · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hpow (v : ℕ) : (N : ℝ)^v ≤ exp ((v : ℝ)*(C*X)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (passive_exp (by positivity) hN) _
  have block := mul_le_mul (hpow d) (passive_choose hJ) (by positivity) (by positivity)
  have rest := mul_le_mul (hpow p) (passive_choose hJ') (by positivity) (by positivity)
  have hvol := mul_le_mul (pow_le_pow_left₀ (by positivity) block (k*L)) rest
    (by positivity) (by positivity)
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add,
    Nat.cast_mul] at hvol
  have hL' : (L : ℝ) ≤ (L : ℝ)^(k-1) := by
    simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ L by exact_mod_cast hL)
      (show 1 ≤ k-1 by omega)
  have hp' : (p : ℝ) ≤ (B : ℝ)*(L : ℝ)^(k-1) := by exact_mod_cast hp
  have hbound : (k : ℝ)*L*(d*(C*X) + d*(C*X)) + (p*(C*X) + p*(C*X)) ≤
      (2*(k : ℝ)*d + 2*B)*C*(L : ℝ)^(k-1)*X := by
    linarith only [mul_le_mul_of_nonneg_left hL'
      (show 0 ≤ 2*(k : ℝ)*d*(C*X) by positivity), mul_le_mul_of_nonneg_right hp' hy]
  push_cast
  rw [mul_assoc _ ((N : ℝ)^p) _]
  by_cases hz : ((N : ℝ)^d * (Nat.choose (J-1+d) d : ℝ))^(k*L) *
      ((N : ℝ)^p * (Nat.choose (J'-1+p) p : ℝ)) = 0
  · rw [hz, Real.log_zero]
    exact le_trans (by positivity) hbound
  · exact (Real.log_le_log (lt_of_le_of_ne (by positivity) (Ne.symm hz)) hvol).trans
      (by rw [Real.log_exp]; exact hbound)

end Q484.MovingCompare
